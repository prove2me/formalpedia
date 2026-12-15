-- Prove2me | Definitions.hex_75.hex_97.Def_NCTBatch042
-- name    : NCTBatch042
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:06:54.420945+00:00
-- url     : https://prove2.me/theorems/75970d73-be5a-5c6c-afa7-25d4fcc57eeb
-- title:
--   Repeated conditional distributions and the support of a game
-- statement:
--   Direct sums of families of conditionally linear functions realize the sampler for several copies. Restricting a game to questions of positive probability preserves all scores that enter the test.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/GameRestrict.lean
--   Companion modules in the same revision include MIPRE.Foundations.CL.Repeat, MIPRE.Foundations.Introspection.SamplingPrefix.

import Definitions.hex_f4.hex_19.Def_NCTSof02

/- MIPRE.Foundations.CL.Repeat -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Direct sums of families of CL functions: the repeated sampler's functions

The `k`-fold direct sum of a family of `ℓ`-level CL presentations on `F^ι`, as an `ℓ`-level
presentation on `F^κ` for any `κ` in bijection with `Fin k × ι` (`CLFun.famSum`): stage by
stage, the register subspaces are the unions of the blocks' and the maps act blockwise. This is
`lem:cl-closure` (direct sums) iterated over `k` summands, in the form the repeated sampler of
`thm:parallel-repetition` needs: its CL function at index `n` is the direct sum of `k` copies
of the input sampler's on `𝔽₂^{k s(n)}`, `κ = Fin (k · s(n))` and `e = finProdFinEquiv`.

Everything the sampler's query interface asks is blockwise (the four `runs_*` clauses of
`MIPRE.CL.Sampler`), and everything the game needs is blockwise too, so the lemmas are stated
at the level of evaluation rather than as equalities of presentations:

* `eval_famSum`: `(⊕ᵢ Pᵢ)(x) = join (fun i => Pᵢ (block i x))`;
* `eval_truncate_famSum`, `factorOfPrefix_famSum`, `mapOfPrefix_famSum`: the marginals, factor
  spaces and stage maps read off a prefix are blockwise;
* `exactlyOn_famSum`: exactness is inherited (`lem:cl-kth`, item (2));
* `clDist_famSum`: the conditionally linear distribution of a direct sum is the product of the
  blocks' — the repeated game is the direct repetition.

The vocabulary: `block e i x` is the `i`-th block of `x : κ → F`, `join e v` assembles blocks,
and `blockSet e T` is the register subspace assembled from one per block.
-/

namespace MIPRE.CL

-- The block vocabulary is stated once for all the instances the file uses; the linter would
-- otherwise ask for an `omit` on every other lemma.
set_option linter.unusedSectionVars false

universe u v w

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] [Fintype ι] {κ : Type w}
  [DecidableEq κ] [Fintype κ] {k : ℕ}

/-! ## Blocks -/

section Blocks

variable (e : Fin k × ι ≃ κ)

/-- The `i`-th block of a vector on `κ ≃ Fin k × ι`. -/
def block (i : Fin k) (x : κ → F) : ι → F := fun j => x (e (i, j))

/-- The vector assembled from `k` blocks. -/
def join (v : Fin k → ι → F) : κ → F := fun p => v (e.symm p).1 (e.symm p).2

@[simp] theorem block_join (v : Fin k → ι → F) (i : Fin k) : block e i (join e v) = v i := by
  funext j; simp [block, join]

@[simp] theorem join_block (x : κ → F) : (join e fun i => block e i x) = x := by
  funext p; simp [block, join]

@[simp] theorem block_add (i : Fin k) (x y : κ → F) :
    block e i (x + y) = block e i x + block e i y := rfl

@[simp] theorem block_zero (i : Fin k) : block e i (0 : κ → F) = 0 := rfl

@[simp] theorem join_apply (v : Fin k → ι → F) (p : κ) :
    join e v p = v (e.symm p).1 (e.symm p).2 := rfl

@[simp] theorem join_apply_e (v : Fin k → ι → F) (i : Fin k) (j : ι) :
    join e v (e (i, j)) = v i j := by simp [join]

theorem join_eq_iff (v : Fin k → ι → F) (x : κ → F) : join e v = x ↔ ∀ i, v i = block e i x := by
  constructor
  · rintro rfl i; simp
  · intro h; rw [← join_block e x]; congr 1; funext i; exact h i

/-- The blocks of a vector, as an equivalence. -/
def blockEquiv : (κ → F) ≃ (Fin k → ι → F) where
  toFun x i := block e i x
  invFun := join e
  left_inv x := join_block e x
  right_inv v := funext fun i => block_join e v i

/-- The register subspace assembled from one register subspace per block. -/
def blockSet (T : Fin k → Finset ι) : Finset κ :=
  Finset.univ.filter fun p => (e.symm p).2 ∈ T (e.symm p).1

@[simp] theorem mem_blockSet (T : Fin k → Finset ι) (p : κ) :
    p ∈ blockSet e T ↔ (e.symm p).2 ∈ T (e.symm p).1 := by simp [blockSet]

theorem e_mem_blockSet (T : Fin k → Finset ι) (i : Fin k) (j : ι) :
    e (i, j) ∈ blockSet e T ↔ j ∈ T i := by simp

theorem blockSet_compl (T : Fin k → Finset ι) : (blockSet e T)ᶜ = blockSet e fun i => (T i)ᶜ := by
  ext p; simp

theorem blockSet_sdiff (T T' : Fin k → Finset ι) :
    blockSet e T \ blockSet e T' = blockSet e fun i => T i \ T' i := by
  ext p; simp

theorem blockSet_subset {T T' : Fin k → Finset ι} (h : ∀ i, T i ⊆ T' i) :
    blockSet e T ⊆ blockSet e T' := fun p hp => by
  rw [mem_blockSet] at hp ⊢; exact h _ hp

theorem blockSet_eq_empty_iff (T : Fin k → Finset ι) : blockSet e T = ∅ ↔ ∀ i, T i = ∅ := by
  constructor
  · intro h i
    ext j
    simp only [Finset.notMem_empty, iff_false]
    intro hj
    have : e (i, j) ∈ blockSet e T := (e_mem_blockSet e T i j).2 hj
    rw [h] at this
    exact Finset.notMem_empty _ this
  · intro h
    ext p
    simp [h]

@[simp] theorem blockSet_univ : blockSet e (fun _ => (Finset.univ : Finset ι)) = Finset.univ := by
  ext p; simp

theorem block_proj (T : Fin k → Finset ι) (i : Fin k) (x : κ → F) :
    block e i (proj (blockSet e T) x) = proj (T i) (block e i x) := by
  funext j
  simp [block, proj_apply]

end Blocks

/-! ## Direct sums of register-linear maps -/

namespace RegLinear

variable (e : Fin k × ι ≃ κ)

/-- The direct sum of a family of maps, one per block. -/
def blockSum {T : Fin k → Finset ι} (L : (i : Fin k) → RegLinear F (T i)) :
    RegLinear F (blockSet e T) where
  toLinearMap :=
    { toFun := fun x => join e fun i => L i (block e i x)
      map_add' := fun x y => by
        funext p
        simp only [join_apply, block_add, map_add, Pi.add_apply]
      map_smul' := fun c x => by
        funext p
        have : ∀ i, block e i (c • x) = c • block e i x := fun i => rfl
        simp only [join_apply, this, map_smul, RingHom.id_apply, Pi.smul_apply] }
  proj_comp_proj' := fun x => by
    funext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, join_apply, block_proj, RegLinear.apply_proj]
    rw [MIPRE.CL.proj_apply]
    by_cases h : p ∈ blockSet e T
    · rw [if_pos h]; rfl
    · rw [if_neg h]
      rw [mem_blockSet] at h
      have := congrFun ((L (e.symm p).1).proj_apply (block e (e.symm p).1 x)) (e.symm p).2
      rw [MIPRE.CL.proj_apply, if_neg h] at this
      exact this

@[simp] theorem blockSum_apply {T : Fin k → Finset ι} (L : (i : Fin k) → RegLinear F (T i))
    (x : κ → F) : blockSum e L x = join e fun i => L i (block e i x) := rfl

end RegLinear

/-! ## Direct sums of families of presentations -/

namespace CLFun

variable {ℓ : ℕ}

/-- The register subspace at the head of a presentation of positive level. -/
def hdS : CLFun F ι (ℓ + 1) → Finset ι
  | cons S _ _ => S

/-- The map at the head of a presentation of positive level. -/
def hdL : (P : CLFun F ι (ℓ + 1)) → RegLinear F P.hdS
  | cons _ L₁ _ => L₁

/-- The continuation of a presentation of positive level. -/
def tl : CLFun F ι (ℓ + 1) → (ι → F) → CLFun F ι ℓ
  | cons _ _ next => next

theorem eta (P : CLFun F ι (ℓ + 1)) : P = cons P.hdS P.hdL P.tl := by
  cases P; rfl

variable (e : Fin k × ι ≃ κ)

/-- The direct sum of a family of presentations, one per block, on `F^κ`, `κ ≃ Fin k × ι`. -/
def famSum : (ℓ : ℕ) → (Fin k → CLFun F ι ℓ) → CLFun F κ ℓ
  | 0, _ => zero
  | ℓ + 1, P =>
    cons (blockSet e fun i => (P i).hdS) (RegLinear.blockSum e fun i => (P i).hdL)
      fun v => famSum ℓ fun i => (P i).tl (block e i v)

@[simp] theorem famSum_zero (P : Fin k → CLFun F ι 0) : famSum e 0 P = zero := rfl

theorem famSum_succ (S : Fin k → Finset ι) (L : (i : Fin k) → RegLinear F (S i))
    (next : Fin k → (ι → F) → CLFun F ι ℓ) :
    famSum e (ℓ + 1) (fun i => cons (S i) (L i) (next i)) =
      cons (blockSet e S) (RegLinear.blockSum e L) fun v =>
        famSum e ℓ fun i => next i (block e i v) := rfl

/-- **Evaluation is blockwise.** -/
theorem eval_famSum : ∀ (ℓ : ℕ) (P : Fin k → CLFun F ι ℓ) (x : κ → F),
    (famSum e ℓ P).eval x = join e fun i => (P i).eval (block e i x)
  | 0, P, x => by
    funext p
    simp [(P _).eq_zero]
  | ℓ + 1, P, x => by
    have hP : P = fun i => cons (P i).hdS (P i).hdL (P i).tl := funext fun i => (P i).eta
    rw [hP, famSum_succ, eval_cons, eval_famSum ℓ]
    funext p
    simp only [Pi.add_apply, RegLinear.blockSum_apply, join_apply, block_join, blockSet_compl,
      block_proj, eval_cons]

/-- **Support is blockwise.** -/
theorem supportedOn_famSum : ∀ (ℓ : ℕ) (P : Fin k → CLFun F ι ℓ) (T : Fin k → Finset ι),
    (∀ i, (P i).SupportedOn (T i)) → (famSum e ℓ P).SupportedOn (blockSet e T)
  | 0, _, _, _ => trivial
  | ℓ + 1, P, T, h => by
    have hP : P = fun i => cons (P i).hdS (P i).hdL (P i).tl := funext fun i => (P i).eta
    rw [hP] at h ⊢
    rw [famSum_succ]
    refine ⟨blockSet_subset e fun i => (h i).1, fun v => ?_⟩
    rw [blockSet_sdiff]
    exact supportedOn_famSum ℓ _ _ fun i => (h i).2 _

/-- **Exactness is blockwise** (`lem:cl-kth`, item (2), for the direct sum). -/
theorem exactlyOn_famSum : ∀ (ℓ : ℕ) (P : Fin k → CLFun F ι ℓ) (T : Fin k → Finset ι),
    (∀ i, (P i).ExactlyOn (T i)) → (famSum e ℓ P).ExactlyOn (blockSet e T)
  | 0, P, T, h => by
    show blockSet e T = ∅
    rw [blockSet_eq_empty_iff]
    intro i
    have := h i
    rw [(P i).eq_zero] at this
    exact this
  | ℓ + 1, P, T, h => by
    have hP : P = fun i => cons (P i).hdS (P i).hdL (P i).tl := funext fun i => (P i).eta
    rw [hP] at h ⊢
    rw [famSum_succ]
    refine ⟨blockSet_subset e fun i => (h i).1, fun v => ?_⟩
    rw [blockSet_sdiff]
    exact exactlyOn_famSum ℓ _ _ fun i => (h i).2 _

/-- **The marginals are blockwise.** -/
theorem eval_truncate_famSum : ∀ (j ℓ : ℕ) (P : Fin k → CLFun F ι ℓ) (x : κ → F),
    ((famSum e ℓ P).truncate j).eval x = join e fun i => ((P i).truncate j).eval (block e i x)
  | 0, _, P, x => by
    funext p
    simp
  | j + 1, 0, P, x => by
    funext p
    simp [eval_truncate_zero]
  | j + 1, ℓ + 1, P, x => by
    have hP : P = fun i => cons (P i).hdS (P i).hdL (P i).tl := funext fun i => (P i).eta
    rw [hP, famSum_succ, truncate_succ_cons, eval_cons, eval_truncate_famSum j ℓ]
    funext p
    simp only [Pi.add_apply, RegLinear.blockSum_apply, join_apply, block_join, blockSet_compl,
      block_proj, truncate_succ_cons, eval_cons]

/-- **The factor spaces read off a prefix are blockwise.** -/
theorem factorOfPrefix_famSum : ∀ (ℓ : ℕ) (P : Fin k → CLFun F ι ℓ) (j : ℕ) (u : κ → F),
    (famSum e ℓ P).factorOfPrefix j u = blockSet e fun i => (P i).factorOfPrefix j (block e i u)
  | 0, P, j, u => by
    show (∅ : Finset κ) = _
    ext p
    simp [(P _).eq_zero]
  | ℓ + 1, P, j, u => by
    have hP : P = fun i => cons (P i).hdS (P i).hdL (P i).tl := funext fun i => (P i).eta
    rw [hP, famSum_succ]
    cases j with
    | zero => rfl
    | succ j =>
      rw [factorOfPrefix_cons_succ, factorOfPrefix_famSum ℓ]
      congr 1
      funext i
      rw [factorOfPrefix_cons_succ, block_proj, blockSet_compl, block_proj]

/-- **The stage maps read off a prefix are blockwise.** -/
theorem mapOfPrefix_famSum : ∀ (ℓ : ℕ) (P : Fin k → CLFun F ι ℓ) (j : ℕ) (u y : κ → F),
    (famSum e ℓ P).mapOfPrefix j u y = join e fun i => (P i).mapOfPrefix j (block e i u) (block e i y)
  | 0, P, j, u, y => by
    funext p
    simp [(P _).eq_zero]
  | ℓ + 1, P, j, u, y => by
    have hP : P = fun i => cons (P i).hdS (P i).hdL (P i).tl := funext fun i => (P i).eta
    rw [hP, famSum_succ]
    cases j with
    | zero => rfl
    | succ j =>
      rw [mapOfPrefix_cons_succ, mapOfPrefix_famSum ℓ]
      congr 1
      funext i
      rw [mapOfPrefix_cons_succ, block_proj, blockSet_compl, block_proj]

end CLFun

/-! ## The paper's statement, and the distribution -/

/-- `lem:cl-closure` (direct sums), `k` summands: the blockwise assembly of `ℓ`-level CL functions
on `V_{T i}` is an `ℓ`-level CL function on the assembled register subspace. -/
theorem IsCLFun.famSum (e : Fin k × ι ≃ κ) {ℓ : ℕ} {T : Fin k → Finset ι}
    {f : Fin k → (ι → F) → (ι → F)} (hf : ∀ i, IsCLFun ℓ (T i) (f i)) :
    IsCLFun ℓ (blockSet e T) fun x => join e fun i => f i (block e i x) := by
  choose P hP hPf using hf
  refine ⟨CLFun.famSum e ℓ P, CLFun.supportedOn_famSum e ℓ P T hP, funext fun x => ?_⟩
  rw [CLFun.eval_famSum]
  congr 1
  funext i
  rw [hPf]

/-- **The CL distribution of a direct sum is the product of the blocks' distributions.** -/
theorem clDist_famSum [Fintype F] [DecidableEq F] (e : Fin k × ι ≃ κ) {ℓ : ℕ}
    (L R : Fin k → CLFun F ι ℓ) (a b : κ → F) :
    clDist (CLFun.famSum e ℓ L).eval (CLFun.famSum e ℓ R).eval a b =
      ∏ i, clDist (L i).eval (R i).eval (block e i a) (block e i b) := by
  simp only [clDist]
  rw [Finset.prod_div_distrib]
  congr 1
  · rw [← Nat.cast_prod, ← Fintype.card_piFinset]
    congr 1
    refine Finset.card_equiv (blockEquiv e) fun x => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      CLFun.eval_famSum, join_eq_iff, blockEquiv, Equiv.coe_fn_mk]
    exact forall_and.symm
  · rw [← Nat.cast_prod]
    congr 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fun,
      ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

end MIPRE.CL

end

/- MIPRE.Foundations.Introspection.SamplingPrefix -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Reading prefixes from arbitrary claimed CL outputs

The sampling test coarse-grains the entire answer alphabet, not merely the
image of the CL map. The prefix map therefore follows the claimed output's
coordinate branches and does not apply the stage linear maps again.
-/

namespace MIPRE.CL.CLFun

open Finset

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- Extract the first `k` register components from any claimed output. -/
def outputPrefix : {ℓ : ℕ} → CLFun F ι ℓ → ℕ → (ι → F) → (ι → F)
  | _, _, 0, _ => 0
  | _, .zero, _ + 1, _ => 0
  | _, .cons S _ next, k + 1, y =>
    proj S y + (next (proj S y)).outputPrefix k (proj Sᶜ y)

@[simp] theorem outputPrefix_zero (P : CLFun F ι ℓ) (y : ι → F) :
    P.outputPrefix 0 y = 0 := by cases P <;> rfl

@[simp] theorem outputPrefix_cons (S : Finset ι) (L : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    (cons S L next).outputPrefix (k + 1) y =
      proj S y + (next (proj S y)).outputPrefix k (proj Sᶜ y) := rfl

/-- An honest output's first register and remainder recover the two construction branches. -/
theorem SupportedOn.proj_eval_cons {S T : Finset ι} {L : RegLinear F S}
    {next : (ι → F) → CLFun F ι ℓ} (hP : (cons S L next).SupportedOn T) (z : ι → F) :
    proj S ((cons S L next).eval z) = L z ∧
      proj Sᶜ ((cons S L next).eval z) = (next (L z)).eval (proj Sᶜ z) := by
  have h := hP.proj_eval_truncate_succ ℓ z
  simpa only [truncate_self] using h

/-- The sampling check can compute the honest marginal from the complete claimed output. -/
theorem SupportedOn.outputPrefix_eval {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (z : ι → F) :
    P.outputPrefix k (P.eval z) = (P.truncate k).eval z := by
  induction P generalizing T k z with
  | zero => cases k <;> simp [outputPrefix]
  | cons S L next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨hfirst, hrest⟩ := hP.proj_eval_cons z
      rw [outputPrefix_cons, hfirst, hrest, truncate_succ_cons, eval_cons,
        ih _ (hP.2 _) k (proj Sᶜ z)]

/-- No image-membership condition is used to compute prefixes of claimed answers. -/
theorem ExactlyOn.outputPrefix_self {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.ExactlyOn T) (y : ι → F) : P.outputPrefix ℓ (proj T y) = proj T y := by
  induction P generalizing T y with
  | zero =>
    have hT : T = ∅ := hP
    simp [hT, outputPrefix]
  | cons S L next ih =>
    obtain ⟨hS, hnext⟩ := hP
    rw [outputPrefix_cons, proj_proj_of_subset hS]
    have hp : proj Sᶜ (proj T y) = proj (T \ S) y := by
      rw [proj_proj, inter_comm, ← sdiff_eq_inter_compl]
    rw [hp, ih _ (hnext _) y]
    have hp' : proj (T \ S) y = proj Sᶜ (proj T y) := hp.symm
    rw [hp', ← proj_proj_of_subset hS y, proj_add_proj_compl]

/-- For a full CL presentation, the full claimed prefix is every answer vector. -/
theorem ExactlyOn.outputPrefix_univ {P : CLFun F ι ℓ} (hP : P.ExactlyOn univ) (y : ι → F) :
    P.outputPrefix ℓ y = y := by
  simpa only [proj_univ] using hP.outputPrefix_self y

end MIPRE.CL.CLFun

end

/- MIPRE.Foundations.GameRestrict -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Restricting a game to the support of its question distribution

The counterpart for questions of `quantumValue_extendAnswers`: a game whose question
distribution is supported on the image of embeddings `X' ↪ X`, `Y' ↪ Y` has the same quantum
value as its restriction to `X' × Y'`, with the distribution and the decision predicate pulled
back (`quantumValue_restrictQuestions`). From the large game to the small one a strategy is
played through the embeddings (`TensorProductStrategy.relabel`, which accepts any question
maps); from the small one to the large one it is played through a retraction
(`Function.invFun`), the questions off the image carrying no weight either way.

The consumer is the class verifier of the polynomial-time halting reduction
(`Halting/Paper/ClassMain.lean`): its game has every string of length at most `B` as a
question, while its sampler only ever produces the strings of length `s(C)` — the compressed
sampler's questions at the fixed level — and the two games have the same value.
-/

namespace MIPRE

open Matrix Kronecker
open scoped ComplexOrder

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

namespace TensorProductStrategy

/-- Playing a strategy of `G` on the restriction `G'` through the embeddings keeps the value,
when `G`'s distribution is supported on the image. -/
theorem value_relabel_of_support {X' Y' : Type*} [Fintype X'] [Fintype Y'] {G : Game X Y A B}
    (S : TensorProductStrategy G) (G' : Game X' Y' A B) (eX : X' ↪ X) (eY : Y' ↪ Y)
    (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eY y'))
    (hμ0 : ∀ x y, G.μ x y ≠ 0 → (∃ x', eX x' = x) ∧ (∃ y', eY y' = y))
    (hD : ∀ x' y' a b, G'.D x' y' a b = G.D (eX x') (eY y') a b) :
    (S.relabel G' eX eY (Equiv.refl A) (Equiv.refl B)).value = S.value := by
  unfold value
  show (∑ x', ∑ y', ∑ a, ∑ b, G'.μ x' y' * (if G'.D x' y' a b then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M (eX x') a ⊗ₖ S.PB.M (eY y') b) *ᵥ S.ψ)).re) =
    ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map eX)) ?_, Finset.sum_map]
  swap
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    have h0 : G.μ x y = 0 := by
      by_contra h
      obtain ⟨x', hx'⟩ := (hμ0 x y h).1
      exact hx (Finset.mem_map.2 ⟨x', Finset.mem_univ _, hx'⟩)
    simp [h0]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map eY)) ?_, Finset.sum_map]
  swap
  · intro y _ hy
    have h0 : G.μ (eX x') y = 0 := by
      by_contra h
      obtain ⟨y', hy'⟩ := (hμ0 _ y h).2
      exact hy (Finset.mem_map.2 ⟨y', Finset.mem_univ _, hy'⟩)
    simp [h0]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [hμ, hD]

/-- Playing a strategy of the restriction `G'` on `G` through retractions of the embeddings
keeps the value, when `G`'s distribution is supported on the image. -/
theorem value_relabel_invFun {X' Y' : Type*} [Fintype X'] [Fintype Y'] [Nonempty X']
    [Nonempty Y'] {G' : Game X' Y' A B} (S' : TensorProductStrategy G') (G : Game X Y A B)
    (eX : X' ↪ X) (eY : Y' ↪ Y)
    (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eY y'))
    (hμ0 : ∀ x y, G.μ x y ≠ 0 → (∃ x', eX x' = x) ∧ (∃ y', eY y' = y))
    (hD : ∀ x' y' a b, G'.D x' y' a b = G.D (eX x') (eY y') a b) :
    (S'.relabel G (Function.invFun eX) (Function.invFun eY) (Equiv.refl A)
      (Equiv.refl B)).value = S'.value := by
  unfold value
  show (∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      (star S'.ψ ⬝ᵥ ((S'.PA.M (Function.invFun eX x) a ⊗ₖ
        S'.PB.M (Function.invFun eY y) b) *ᵥ S'.ψ)).re) =
    ∑ x', ∑ y', ∑ a, ∑ b, G'.μ x' y' * (if G'.D x' y' a b then 1 else 0) *
      (star S'.ψ ⬝ᵥ ((S'.PA.M x' a ⊗ₖ S'.PB.M y' b) *ᵥ S'.ψ)).re
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map eX)) ?_, Finset.sum_map]
  swap
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    have h0 : G.μ x y = 0 := by
      by_contra h
      obtain ⟨x', hx'⟩ := (hμ0 x y h).1
      exact hx (Finset.mem_map.2 ⟨x', Finset.mem_univ _, hx'⟩)
    simp [h0]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map eY)) ?_, Finset.sum_map]
  swap
  · intro y _ hy
    have h0 : G.μ (eX x') y = 0 := by
      by_contra h
      obtain ⟨y', hy'⟩ := (hμ0 _ y h).2
      exact hy (Finset.mem_map.2 ⟨y', Finset.mem_univ _, hy'⟩)
    simp [h0]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [hμ, hD, Function.leftInverse_invFun eX.injective x',
    Function.leftInverse_invFun eY.injective y']

end TensorProductStrategy

/-- **Restriction to the support.** A game whose question distribution is supported on the
image of embeddings `X' ↪ X`, `Y' ↪ Y` has the quantum value of its restriction to
`X' × Y'`: the game `G'` with `G'.μ x' y' = G.μ (eX x') (eY y')` and
`G'.D x' y' = G.D (eX x') (eY y')`. -/
theorem quantumValue_restrictQuestions {X' Y' : Type*} [Fintype X'] [Fintype Y'] [Nonempty X']
    [Nonempty Y'] (G : Game X Y A B) (G' : Game X' Y' A B) (eX : X' ↪ X) (eY : Y' ↪ Y)
    (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eY y'))
    (hμ0 : ∀ x y, G.μ x y ≠ 0 → (∃ x', eX x' = x) ∧ (∃ y', eY y' = y))
    (hD : ∀ x' y' a b, G'.D x' y' a b = G.D (eX x') (eY y') a b) :
    quantumValue G' = quantumValue G := by
  apply le_antisymm
  · refine Real.iSup_le (fun S' => ?_) (quantumValue_nonneg _)
    rw [← S'.value_relabel_invFun G eX eY hμ hμ0 hD]
    exact le_ciSup (TensorProductStrategy.bddAbove_range_value G) _
  · refine Real.iSup_le (fun S => ?_) (quantumValue_nonneg _)
    rw [← S.value_relabel_of_support G' eX eY hμ hμ0 hD]
    exact le_ciSup (TensorProductStrategy.bddAbove_range_value G') _

/-- The restriction of a game along question maps whose images carry the whole distribution:
the same distribution and decision predicate, pulled back. -/
noncomputable def Game.restrict {X' Y' : Type*} [Fintype X'] [Fintype Y'] (G : Game X Y A B)
    (eX : X' → X) (eY : Y' → Y) (h : ∑ x', ∑ y', G.μ (eX x') (eY y') = 1) :
    Game X' Y' A B where
  μ x' y' := G.μ (eX x') (eY y')
  μ_nonneg _ _ := G.μ_nonneg _ _
  μ_sum_one := h
  D x' y' a b := G.D (eX x') (eY y') a b

end MIPRE

end


