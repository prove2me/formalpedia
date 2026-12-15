-- Prove2me | Definitions.hex_97.hex_c7.Def_NCTBatch166
-- name    : NCTBatch166
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:35:46.004296+00:00
-- url     : https://prove2.me/theorems/97c71421-8a4e-5185-9945-042c12d2c1b8
-- title:
--   Bipartite models for the last Pauli basis checks
-- statement:
--   The state and measurement conventions of the final checks are expressed in the bipartite model. Uniform averaging and order inequalities compare the resulting consistency errors.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/PauliBasis.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.PhysModel, MIPRE.Background.QLD.Uniform, MIPRE.Background.QLD.Legalize, MIPRE.Background.QLD.Simul.

import Definitions.hex_9c.hex_b7.Def_NCTBatch152
import Definitions.hex_df.hex_11.Def_NCTBatch085
import Definitions.hex_7c.hex_69.Def_NCTBatch111
import Definitions.hex_32.hex_ae.Def_NCTBatch153
import Definitions.hex_41.hex_9f.Def_NCTBatch149
import Definitions.hex_00.hex_7f.Def_NCTBatch099
import Definitions.hex_1b.hex_3f.Def_NCTBatch094

/- MIPRE.Background.QLD.PhysModel -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The models of the Pauli basis test's stages 4 and 5

The soundness analysis of the Pauli basis test runs, from stage 2 on, in the register model
`N.reg I` of a bipartite model `N`: an EPR register `I`, whose first half `A'` the first player
holds and whose second half `A''` the second player holds. Stages 4 and 5 adjoin more registers,
and read one state along several assignments of the registers to the players. This file builds
those models once, generically in the register type `I` (the analysis takes `I := Anc F m`), and
the maps between them. The names of the registers are the paper's: `A` is the first player's own
space (the algebra `𝒜`), `A'` and `A''` the two halves of the pair, `Ea` the padding register;
`B`, `B'`, `B''`, `Eb` for the second player.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The matrix analysis built each
of these states as an explicit vector on a product of index sets and moved between them by
`Matrix.reindex` along regroupings of those sets (`PadReg`, `padState`, `extVec2`, `mirrorVec`,
`physLiftEquiv`, `outerPairEquiv`, `endEquiv`). Here every state is an extension `N.expand e` of
the bipartite model by finite registers in a joint vector `e`, only the finite registers are ever
regrouped, and a regrouping is a local isometry or an isomorphism of models
(`MIPRE/Foundations/ModelEmbedding.lean`, `MIPRE/Foundations/ModelIso.lean`); several readings of
one extended state are readings (`BipartiteModel.recut`, `MIPRE/Foundations/ModelReading.lean`)
of one state model.

## Stage 4: the Halmos-dilated padded strategy

* **The padding register** `PadAnc F m d K`: the ancilla `DilationAncilla` of the Halmos dilation
  of a POVM with the seeded test's answers as outcomes, with reference vector `t₀` at the zero
  answer `ansZero`. Both players' dilations are taken on it with one common `K`.
* **The padded model** `padModel I F m d N K`: the register model `N.reg I` extended by the padding
  register of each player, in the product basis vector `|t₀⟩ ⊗ |t₀⟩`. A projective strategy of it
  is the two one-sided Halmos dilations, and its Born probabilities are those of the reference
  entries (`BipartiteModel.bornProb_expand_basisVec`).
* **Where the seeded test's soundness is applied** (`soundIn_padModel`): the padded model is the
  extension of `N` by the registers `(Ea, A')` and `(Eb, A'')` in the flattened vector `padE`, by
  associativity (`BipartiteModel.assocIso`), so the test's soundness in every extension of `N` by
  a unit vector gives it in the padded model; and, the test being symmetric in the players, in the
  padded model of `N.swap` (`soundIn_padModel_swap`).

## Stage 5: the physical state and its readings

* **The physical registers** `PhysReg I F m d K = I × (PadAnc F m d K × I)` of each player,
  `(A'', (Ea, A'))` and `(B'', (Eb, B'))`, in the **physical state** `physE`: each player's own
  EPR pair `(A'', A')`, `(B'', B')`, and the two padding registers in `|t₀⟩ ⊗ |t₀⟩`. The physical
  model is `phys I F m d N K = N.expand (physE …)`. The state is symmetric in the two players'
  blocks (`physE_symm`), a unit vector (`norm_physE`), and each player's pair satisfies the mirror
  identity (`physE_mirror_A`, `physE_mirror_B`, and their product forms): an operator on the near
  half acts on the state as its transpose on the far half.
* **The first cut** `cut1 I F m d N K`: the reading of the physical state model that hands the first
  player's far half `A''` to the second player, `A A' Ea | B A'' Eb (B' B'')`. It has the physical
  model's space, state and representation; only the players' operators differ, and the reading
  lemmas `cut1_πA`, `cut1_πB` write its operators as physical ones. The second cut is `cut1` of
  `N.swap`, a reading of the same state model with the second player's registers first.
* **The stage-4 models embed in the first cut**: `j₁` embeds the padded model, and `ι₁` the
  register model (with `ι₁_ΦA`, `ι₁_ΦB`), each carrying the state to the physical state.
* **Item 1's cut** `tgt I F m d N K`: the extension of `N` by the padded registers, with an EPR
  register `(A'', B'')` outside; `unassoc` regroups the physical registers into it, with no state
  condition.
* **The exchange of the blocks** `blockSwapIso`: the physical model of `N.swap` is the physical
  model of `N` with the players exchanged, the players' algebras unchanged.
-/

noncomputable section

namespace MIPRE.QLD

open Matrix OperatorMatrix Introspection
open scoped Kronecker

/-! ## The padding register -/

section Padding

variable {F : Type*} [Field F] {m d K : ℕ}

/-- The zero answer to the seeded test at `(q, 4m, d, 1)`: the reference answer of the Halmos
dilation of the padded strategy. -/
def ansZero : LIDT.CL.Answer F (4 * m) d 1 := LIDT.CL.Answer.values fun _ => 0

variable (F m d K) in
/-- **The padding register** `Ea` (and `Eb`): the ancilla of the Halmos dilation of a POVM with the
seeded test's answers as outcomes (`DilationAncilla`), with `K + 1` terms. Both players' dilations
are taken on it with one common `K`, so that the two runs of stage 4 read one physical state. -/
abbrev PadAnc := DilationAncilla (LIDT.CL.Answer F (4 * m) d 1) K

/-- The reference vector of the padding register: the zero answer, at the first term, where the
dilation compresses to the POVM it dilates (`exists_pvm_dilation_ge`). -/
def t₀ : PadAnc F m d K := Sum.inl (ansZero, 0)

variable [Fintype F] [DecidableEq F]

instance instFintypePadAnc : Fintype (PadAnc F m d K) :=
  inferInstanceAs (Fintype (DilationAncilla (LIDT.CL.Answer F (4 * m) d 1) K))

/-- Decidable equality on the padding register, assembled once. -/
instance instDecidableEqPadAnc : DecidableEq (PadAnc F m d K) :=
  inferInstanceAs (DecidableEq (DilationAncilla (LIDT.CL.Answer F (4 * m) d 1) K))

end Padding

/-! ## The padded model, where the seeded test's soundness is applied -/

section PaddedModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {I : Type*} [Fintype I] [DecidableEq I] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m d : ℕ}

variable (I F m d) in
/-- **The joint state of the padded model's registers**, flattened: the first player's `(Ea, A')`
and the second player's `(Eb, A'')`, the padding registers in `|t₀⟩ ⊗ |t₀⟩` and the EPR pair
across. -/
def padE (K : ℕ) : (PadAnc F m d K × I) × (PadAnc F m d K × I) → ℂ :=
  fun q => basisVec t₀ t₀ (q.1.1, q.2.1) * registerEPR I (q.1.2, q.2.2)

omit [Fintype F] in
/-- The product condition of the associativity from the padded model (`padModel`). -/
theorem padE_apply {K : ℕ} (q : (PadAnc F m d K × I) × (PadAnc F m d K × I)) :
    padE I F m d K q = basisVec t₀ t₀ (q.1.1, q.2.1) * registerEPR I (q.1.2, q.2.2) := rfl

omit [Fintype F] in
/-- The flattened padded state is the expanded vector of the two padding vectors and the pair. -/
theorem padE_eq_expVec {K : ℕ} :
    padE I F m d K = expVec (basisVec (t₀ : PadAnc F m d K) t₀) (registerEPR I) := rfl

/-- The flattened padded state is a unit vector. -/
theorem norm_padE [Nonempty I] {K : ℕ} : ‖evec (padE I F m d K)‖ = 1 := by
  rw [padE_eq_expVec, norm_evec_expVec, norm_basisVec, registerEPR_norm, one_mul]

variable (I F m d) in
/-- **The model of the Halmos-dilated padded strategy**: the register model `N.reg I` extended by
the padding register of each player, in the product basis vector `|t₀⟩ ⊗ |t₀⟩`. Each player's
dilation acts on that player's padding register only, so the two dilations are one-sided; a Born
probability of the padded model is that of the two reference entries
(`BipartiteModel.bornProb_expand_basisVec`). -/
abbrev padModel (N : BipartiteModel 𝒞 𝒜 ℬ) (K : ℕ) :=
  (N.reg I).expand (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K))

end PaddedModel

section Sound

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [StarProper 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {F : Type} [Field F] [Fintype F]
  [DecidableEq F] {m d : ℕ} {N : BipartiteModel 𝒞 𝒜 ℬ}

/-- **The seeded test is sound in the padded model** as soon as it is sound in every extension of
`N` by a unit vector: the padded model is the extension of `N` by the registers `(Ea, A')` and
`(Eb, A'')` in the flattened vector `padE`, by associativity (`BipartiteModel.assocIso`). -/
theorem soundIn_padModel
    (hL : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → LIDT.Simul.SoundIn (N.expand e)) (K : ℕ) :
    LIDT.Simul.SoundIn (padModel I F m d N K) :=
  LIDT.Simul.SoundIn.of_iso
    (N.assocIso (registerEPR I) (basisVec t₀ t₀) (padE I F m d K) padE_apply)
    (@hL _ _ _ _ _ _ (padE I F m d K) norm_padE)

/-- **The seeded test is sound in the padded model of the model with the players exchanged**, from
its soundness in the extensions of `N`: the test is symmetric in the players
(`LIDT.Simul.soundIn_swap_expand_of_norm`). -/
theorem soundIn_padModel_swap
    (hL : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → LIDT.Simul.SoundIn (N.expand e)) (K : ℕ) :
    LIDT.Simul.SoundIn (padModel I F m d N.swap K) :=
  soundIn_padModel (N := N.swap) (fun e he => LIDT.Simul.soundIn_swap_expand_of_norm hL e he) K

end Sound

/-! ## The physical registers and the physical state -/

section Physical

variable {I : Type*} [Fintype I] [DecidableEq I] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m d : ℕ}

variable (I F m d) in
/-- **One player's physical registers** `(A'', (Ea, A'))`: the far half of the player's own EPR
pair, then the padding register and the near half. -/
abbrev PhysReg (K : ℕ) := I × (PadAnc F m d K × I)

instance instFintypePhysReg (K : ℕ) : Fintype (PhysReg I F m d K) := instFintypeProd _ _

/-- Decidable equality on the physical registers, assembled by hand once. -/
instance instDecidableEqPhysReg (K : ℕ) : DecidableEq (PhysReg I F m d K) :=
  @instDecidableEqProd _ _ inferInstance inferInstance

variable (I F m d) in
/-- **The physical state of the registers**: each player's own EPR pair, `(A'', A')` and
`(B'', B')`, and the two padding registers in `|t₀⟩ ⊗ |t₀⟩`. -/
def physE (K : ℕ) : PhysReg I F m d K × PhysReg I F m d K → ℂ := fun p =>
  registerEPR I (p.1.1, p.1.2.2) * registerEPR I (p.2.1, p.2.2.2) *
    basisVec t₀ t₀ (p.1.2.1, p.2.2.1)

omit [Fintype F] in
/-- The physical state, entry by entry. -/
theorem physE_apply {K : ℕ} (p : PhysReg I F m d K × PhysReg I F m d K) :
    physE I F m d K p = registerEPR I (p.1.1, p.1.2.2) * registerEPR I (p.2.1, p.2.2.2) *
      basisVec t₀ t₀ (p.1.2.1, p.2.2.1) := rfl

omit [Fintype F] in
/-- **The physical state is symmetric in the two players' blocks**: exchanging the blocks exchanges
the two pairs and the two padding registers, which are in the same state. -/
theorem physE_symm {K : ℕ} (p : PhysReg I F m d K × PhysReg I F m d K) :
    physE I F m d K p.swap = physE I F m d K p := by
  show registerEPR I (p.2.1, p.2.2.2) * registerEPR I (p.1.1, p.1.2.2) *
      basisVec t₀ t₀ (p.1.2.1, p.2.2.1).swap = _
  rw [basisVec_swap, mul_comm (registerEPR I (p.2.1, p.2.2.2))]
  rfl

/-- The regrouping of the physical registers as the three pairs `((A'', B''), Ea)` and
`((A', B'), Eb)`, along which the physical state is a product. -/
def physSplit (K : ℕ) : PhysReg I F m d K × PhysReg I F m d K ≃
    ((I × I) × PadAnc F m d K) × ((I × I) × PadAnc F m d K) where
  toFun p := (((p.1.1, p.2.1), p.1.2.1), ((p.1.2.2, p.2.2.2), p.2.2.1))
  invFun q := ((q.1.1.1, (q.1.2, q.2.1.1)), (q.1.1.2, (q.2.2, q.2.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype F] in
/-- The physical state, read along `physSplit`, is the product of the two pairs and the padding
vector. -/
theorem physE_eq_comp {K : ℕ} : physE I F m d K =
    expVec (expVec (registerEPR I) (registerEPR I)) (basisVec (t₀ : PadAnc F m d K) t₀) ∘
      physSplit K := rfl

/-- **The physical state is a unit vector.** -/
theorem norm_physE [Nonempty I] {K : ℕ} : ‖evec (physE I F m d K)‖ = 1 := by
  have h : ‖evec (physE I F m d K)‖ = ‖evec (expVec (expVec (registerEPR I) (registerEPR I))
      (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K)))‖ := by
    rw [physE_eq_comp, evec, evec, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp (physSplit K) fun q => ‖expVec (expVec (registerEPR I) (registerEPR I))
      (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K)) q‖ ^ 2
  rw [h, norm_evec_expVec, norm_evec_expVec, registerEPR_norm, norm_basisVec, one_mul, one_mul]

/-! ### The mirror identities of the two pairs -/

/-- A register operator of the first factor, on a vector of the pair of registers. -/
private theorem kronecker_one_mulVec_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (L : Matrix α α ℂ) (v : α × β → ℂ) (p : α × β) :
    ((L ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ v) p = (L *ᵥ fun a => v (a, p.2)) p.1 := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single p.2]
  · rw [kroneckerMap_apply, one_apply_eq, mul_one]
  · intro b _ hb
    rw [kroneckerMap_apply, one_apply_ne (Ne.symm hb), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A register operator of the second factor, on a vector of the pair of registers. -/
private theorem one_kronecker_mulVec_apply {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (L : Matrix β β ℂ) (v : α × β → ℂ) (p : α × β) :
    (((1 : Matrix α α ℂ) ⊗ₖ L) *ᵥ v) p = (L *ᵥ fun b => v (p.1, b)) p.2 := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single p.1, mulVec, dotProduct]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [kroneckerMap_apply, one_apply_eq, one_mul]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [kroneckerMap_apply, one_apply_ne (Ne.symm ha), zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The EPR pair's contraction with a matrix, read on either half. -/
private theorem sum_mul_registerEPR (P : Matrix I I ℂ) (a b : I) (z : ℂ) :
    ∑ c, P b c * (registerEPR I (a, c) * z) = ∑ c, Pᵀ a c * (registerEPR I (c, b) * z) := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp only [registerEPR, transpose_apply]
  · intro c _ hc
    simp only [registerEPR, if_neg hc, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    simp only [registerEPR, if_neg (Ne.symm hc), zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The mirror identity of the first player's pair**, on the registers: an operator `P` on the
near half `A'` acts on the physical state as its transpose on the far half `A''`, whatever acts on
the second player's registers. -/
theorem physE_mulVec_mirror_A {K : ℕ} (P : Matrix I I ℂ)
    (Q : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℂ) :
    (((1 : Matrix I I ℂ) ⊗ₖ ((1 : Matrix (PadAnc F m d K) (PadAnc F m d K) ℂ) ⊗ₖ P)) ⊗ₖ Q)
        *ᵥ physE I F m d K
      = ((Pᵀ ⊗ₖ (1 : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) ℂ)) ⊗ₖ Q)
        *ᵥ physE I F m d K := by
  have hsplit : ∀ L : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℂ,
      L ⊗ₖ Q = ((1 : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℂ) ⊗ₖ Q) *
        (L ⊗ₖ (1 : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℂ)) := fun L => by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hsplit ((1 : Matrix I I ℂ) ⊗ₖ ((1 : Matrix (PadAnc F m d K) (PadAnc F m d K) ℂ) ⊗ₖ P)),
    hsplit (Pᵀ ⊗ₖ (1 : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) ℂ)),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext ⟨⟨a, e, b⟩, p₂⟩
  rw [kronecker_one_mulVec_apply, kronecker_one_mulVec_apply, one_kronecker_mulVec_apply,
    one_kronecker_mulVec_apply, kronecker_one_mulVec_apply]
  simp only [mulVec, dotProduct, physE_apply, mul_assoc]
  exact sum_mul_registerEPR P a b _

/-- **The mirror identity of the second player's pair**, on the registers: an operator `P` on the
near half `B'` acts on the physical state as its transpose on the far half `B''`, whatever acts on
the first player's registers. -/
theorem physE_mulVec_mirror_B {K : ℕ} (Q : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℂ)
    (P : Matrix I I ℂ) :
    (Q ⊗ₖ ((1 : Matrix I I ℂ) ⊗ₖ ((1 : Matrix (PadAnc F m d K) (PadAnc F m d K) ℂ) ⊗ₖ P)))
        *ᵥ physE I F m d K
      = (Q ⊗ₖ (Pᵀ ⊗ₖ (1 : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) ℂ)))
        *ᵥ physE I F m d K := by
  have hsplit : ∀ L : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℂ,
      Q ⊗ₖ L = (Q ⊗ₖ (1 : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℂ)) *
        ((1 : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℂ) ⊗ₖ L) := fun L => by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hsplit ((1 : Matrix I I ℂ) ⊗ₖ ((1 : Matrix (PadAnc F m d K) (PadAnc F m d K) ℂ) ⊗ₖ P)),
    hsplit (Pᵀ ⊗ₖ (1 : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) ℂ)),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext ⟨p₁, a, e, b⟩
  rw [one_kronecker_mulVec_apply, one_kronecker_mulVec_apply, one_kronecker_mulVec_apply,
    one_kronecker_mulVec_apply, kronecker_one_mulVec_apply]
  simp only [mulVec, dotProduct, physE_apply]
  have h : ∀ c, registerEPR I (p₁.1, p₁.2.2) * registerEPR I (a, c) * basisVec t₀ t₀ (p₁.2.1, e)
      = registerEPR I (a, c) * (registerEPR I (p₁.1, p₁.2.2) * basisVec t₀ t₀ (p₁.2.1, e)) :=
    fun c => by ring
  have h' : ∀ c, registerEPR I (p₁.1, p₁.2.2) * registerEPR I (c, b) * basisVec t₀ t₀ (p₁.2.1, e)
      = registerEPR I (c, b) * (registerEPR I (p₁.1, p₁.2.2) * basisVec t₀ t₀ (p₁.2.1, e)) :=
    fun c => by ring
  simp only [h, h']
  exact sum_mul_registerEPR P a b _

end Physical

/-! ## The physical model and its first cut -/

section PhysicalModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {I : Type*} [Fintype I] [DecidableEq I] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m d : ℕ}

variable (I F m d) in
/-- **The physical model**: `N` with each player's physical registers `(A'', (Ea, A'))` and
`(B'', (Eb, B'))`, in the physical state. The first player's operators are the matrices over `𝒜`
on the first player's physical registers, the second's over `ℬ` on the second's. -/
abbrev phys (N : BipartiteModel 𝒞 𝒜 ℬ) (K : ℕ) := N.expand (physE I F m d K)

variable {N : BipartiteModel 𝒞 𝒜 ℬ} {K : ℕ}

/-- **The mirror identity of the first player's pair**, in the physical model: an operator of the
first player that acts as `P` on the near half `A'` acts on the state as the one that acts as `Pᵀ`
on the far half `A''`, whatever the second player applies. -/
theorem physE_mirror_smulKron_A (X : 𝒜) (Y : ℬ) (P : Matrix I I ℂ)
    (Q : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℂ) :
    (phys I F m d N K).π ((phys I F m d N K).πA
        (smulKron X ((1 : Matrix I I ℂ) ⊗ₖ ((1 : Matrix (PadAnc F m d K) (PadAnc F m d K) ℂ) ⊗ₖ P)))
        * (phys I F m d N K).πB (smulKron Y Q)) (phys I F m d N K).ψ
      = (phys I F m d N K).π ((phys I F m d N K).πA
        (smulKron X (Pᵀ ⊗ₖ (1 : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) ℂ)))
        * (phys I F m d N K).πB (smulKron Y Q)) (phys I F m d N K).ψ := by
  rw [BipartiteModel.expand_π_smulKron_ψ, BipartiteModel.expand_π_smulKron_ψ,
    physE_mulVec_mirror_A]

/-- **The mirror identity of the second player's pair**, in the physical model: an operator of the
second player that acts as `P` on the near half `B'` acts on the state as the one that acts as
`Pᵀ` on the far half `B''`, whatever the first player applies. -/
theorem physE_mirror_smulKron_B (X : 𝒜) (Y : ℬ)
    (Q : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℂ) (P : Matrix I I ℂ) :
    (phys I F m d N K).π ((phys I F m d N K).πA (smulKron X Q) * (phys I F m d N K).πB
        (smulKron Y
          ((1 : Matrix I I ℂ) ⊗ₖ ((1 : Matrix (PadAnc F m d K) (PadAnc F m d K) ℂ) ⊗ₖ P))))
        (phys I F m d N K).ψ
      = (phys I F m d N K).π ((phys I F m d N K).πA (smulKron X Q) * (phys I F m d N K).πB
        (smulKron Y (Pᵀ ⊗ₖ (1 : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) ℂ))))
        (phys I F m d N K).ψ := by
  rw [BipartiteModel.expand_π_smulKron_ψ, BipartiteModel.expand_π_smulKron_ψ,
    physE_mulVec_mirror_B]

/-- **The mirror identity of the first player's pair** (`reg_mirror` for the physical model): a
matrix `P` on the near half `A'` acts on the state as its transpose on the far half `A''`. -/
theorem physE_mirror_A (P : Matrix I I ℂ) :
    (phys I F m d N K).π ((phys I F m d N K).πA
        (smulKron 1
          ((1 : Matrix I I ℂ) ⊗ₖ ((1 : Matrix (PadAnc F m d K) (PadAnc F m d K) ℂ) ⊗ₖ P))))
        (phys I F m d N K).ψ
      = (phys I F m d N K).π ((phys I F m d N K).πA
        (smulKron 1 (Pᵀ ⊗ₖ (1 : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) ℂ))))
        (phys I F m d N K).ψ := by
  have h := physE_mirror_smulKron_A (N := N) (F := F) (m := m) (d := d) (K := K) (1 : 𝒜) (1 : ℬ)
    P 1
  rwa [smulKron_one_one, map_one, mul_one, mul_one] at h

/-- **The mirror identity of the second player's pair** (`reg_mirror` for the physical model): a
matrix `P` on the near half `B'` acts on the state as its transpose on the far half `B''`. -/
theorem physE_mirror_B (P : Matrix I I ℂ) :
    (phys I F m d N K).π ((phys I F m d N K).πB
        (smulKron 1
          ((1 : Matrix I I ℂ) ⊗ₖ ((1 : Matrix (PadAnc F m d K) (PadAnc F m d K) ℂ) ⊗ₖ P))))
        (phys I F m d N K).ψ
      = (phys I F m d N K).π ((phys I F m d N K).πB
        (smulKron 1 (Pᵀ ⊗ₖ (1 : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) ℂ))))
        (phys I F m d N K).ψ := by
  have h := physE_mirror_smulKron_B (N := N) (F := F) (m := m) (d := d) (K := K) (1 : 𝒜) (1 : ℬ)
    1 P
  rwa [smulKron_one_one, map_one, one_mul, one_mul] at h

variable (I F m d N K) in
/-- **The first cut**, `A A' Ea | B A'' Eb (B' B'')`: the reading of the physical state model that
hands the first player's far half `A''` to the second player. It has the physical model's space,
state and representation; the first player's operators act on `(Ea, A')`, the second player's on
`(A'', (B'', (Eb, B')))`. -/
abbrev cut1 := N.recut (physE I F m d K) (moveEquiv I (PadAnc F m d K × I) (PhysReg I F m d K))

/-- **Reading lemma for the first player of the first cut**: an operator `X` of `(Ea, A')` is the
physical operator `1_{A''} ⊗ X`. -/
theorem cut1_πA (X : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) 𝒜) :
    (cut1 I F m d N K).πA X = (phys I F m d N K).πA (compHom (diagonal fun _ : I => X)) :=
  N.recut_move_πA (physE I F m d K) X

/-- **Reading lemma for the second player of the first cut**: an operator that is a product
`Q ⊗ Y` of a matrix `Q` on the moved half `A''` and an operator `Y` of the second player's
physical registers is the product of the physical first-player operator `Q ⊗ 1` and the physical
second-player operator `Y`. -/
theorem cut1_πB (Y : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℬ) (Q : Matrix I I ℂ) :
    (cut1 I F m d N K).πB (compHom (smulKron Y Q))
      = (phys I F m d N K).πA
          (compHom (smulKron (1 : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) 𝒜) Q))
        * (phys I F m d N K).πB Y :=
  N.recut_move_πB (physE I F m d K) Y Q

end PhysicalModel

/-! ## The stage-4 models in the first cut -/

section Embeddings

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {I : Type*} [Fintype I] [DecidableEq I] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m d : ℕ}

variable (I) in
/-- The second player's pair `(B'', B')`, adjoined to the padded model's registers with nothing for
the first player. -/
def pair2 : Unit × (I × I) → ℂ := fun p => registerEPR I p.2

/-- The adjoined pair is a unit vector. -/
theorem norm_pair2 [Nonempty I] : ‖evec (pair2 I)‖ = 1 := by
  rw [← registerEPR_norm (I := I), evec, evec, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.punitProd (I × I)) _ _ fun _ => rfl

variable (I F m d) in
/-- The registers of the first cut before their regrouping: the first player's `((), (Ea, A'))`,
the second player's `((B'', B'), (Eb, A''))`, in the product of the adjoined pair and the flattened
padded state. -/
def pairPadE (K : ℕ) :
    (Unit × (PadAnc F m d K × I)) × ((I × I) × (PadAnc F m d K × I)) → ℂ :=
  fun q => pair2 I (q.1.1, q.2.1) * padE I F m d K (q.1.2, q.2.2)

omit [Fintype F] in
/-- The product condition of the associativity adjoining the second player's pair. -/
theorem pairPadE_apply {K : ℕ}
    (q : (Unit × (PadAnc F m d K × I)) × ((I × I) × (PadAnc F m d K × I))) :
    pairPadE I F m d K q = pair2 I (q.1.1, q.2.1) * padE I F m d K (q.1.2, q.2.2) := rfl

variable (I F m d) in
/-- The regrouping of the second player's registers of the first cut: `(A'', (B'', (Eb, B')))` as
`((B'', B'), (Eb, A''))`. -/
def cutRelabel (K : ℕ) : I × PhysReg I F m d K ≃ (I × I) × (PadAnc F m d K × I) where
  toFun p := ((p.2.1, p.2.2.2), (p.2.2.1, p.1))
  invFun q := (q.2.2, (q.1.1, (q.2.1, q.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype F] in
/-- **The relabelling condition of the first cut**: the physical state, read along the first cut,
is the adjoined pair times the flattened padded state, regrouped. -/
theorem physE_comp_moveEquiv_symm {K : ℕ}
    (p : (PadAnc F m d K × I) × (I × PhysReg I F m d K)) :
    (physE I F m d K ∘ (moveEquiv I (PadAnc F m d K × I) (PhysReg I F m d K)).symm) p =
      pairPadE I F m d K ((Equiv.punitProd _).symm p.1, cutRelabel I F m d K p.2) := by
  obtain ⟨⟨e, a'⟩, a'', b'', eb, b'⟩ := p
  have h : registerEPR I (a'', a') = registerEPR I (a', a'') := registerEPR_swap (a', a'')
  show registerEPR I (a'', a') * registerEPR I (b'', b') * basisVec t₀ t₀ (e, eb) =
    registerEPR I (b'', b') * (basisVec t₀ t₀ (e, eb) * registerEPR I (a', a''))
  rw [h]
  ring

variable (I F m d) in
/-- **The padded model embeds in the first cut**: flatten the padded registers
(`BipartiteModel.assocEmb`), adjoin the second player's pair (`BipartiteModel.inertEmb`), flatten
again, regroup the second player's registers (`BipartiteModel.relabelEmb`), and read the result
as the first cut (`BipartiteModel.recutEmb`). -/
def j₁ [Nonempty I] (N : BipartiteModel 𝒞 𝒜 ℬ) (K : ℕ) :
    (padModel I F m d N K).Embedding (cut1 I F m d N K) :=
  (N.recutEmb (physE I F m d K) (moveEquiv I (PadAnc F m d K × I) (PhysReg I F m d K))).comp
    ((N.relabelEmb (pairPadE I F m d K)
        (physE I F m d K ∘ (moveEquiv I (PadAnc F m d K × I) (PhysReg I F m d K)).symm)
        (Equiv.punitProd _).symm (cutRelabel I F m d K) physE_comp_moveEquiv_symm).comp
      ((N.assocEmb (padE I F m d K) (pair2 I) (pairPadE I F m d K) pairPadE_apply).comp
        (((N.expand (padE I F m d K)).inertEmb (pair2 I) norm_pair2).comp
          (N.assocEmb (registerEPR I) (basisVec (t₀ : PadAnc F m d K) t₀) (padE I F m d K)
            padE_apply))))

variable (I F m d) in
/-- **The register model embeds in the first cut**: the padding registers in `|t₀⟩ ⊗ |t₀⟩`
(`BipartiteModel.inertEmb`), then `j₁`. Both runs of stage 4 carry the register state to the one
physical state. -/
def ι₁ [Nonempty I] (N : BipartiteModel 𝒞 𝒜 ℬ) (K : ℕ) : (N.reg I).Embedding (cut1 I F m d N K) :=
  (j₁ I F m d N K).comp ((N.reg I).inertEmb (basisVec (t₀ : PadAnc F m d K) t₀) norm_basisVec)

variable [Nonempty I] {N : BipartiteModel 𝒞 𝒜 ℬ} {K : ℕ}

/-- The first player's operators of the padded model, in the first cut: the flattening. -/
@[simp]
theorem j₁_ΦA (X : Matrix (PadAnc F m d K) (PadAnc F m d K) (Matrix I I 𝒜)) :
    (j₁ I F m d N K).ΦA X = compHom X := by
  ext p q
  simp only [j₁, BipartiteModel.Embedding.comp_ΦA, BipartiteModel.inertEmb_ΦA,
    BipartiteModel.assocEmb_ΦA, BipartiteModel.relabelEmb_ΦA, BipartiteModel.recutEmb_ΦA,
    submatrix_apply, Equiv.punitProd_symm_apply, compHom_apply, diagonal_apply_eq]

/-- **The first player's register operators, in the first cut**: an operator `Z` of `A'` acts as
`1_{Ea} ⊗ Z`. -/
@[simp]
theorem ι₁_ΦA (Z : Matrix I I 𝒜) :
    (ι₁ I F m d N K).ΦA Z = compHom (diagonal fun _ : PadAnc F m d K => Z) := by
  ext p q
  simp only [ι₁, j₁, BipartiteModel.Embedding.comp_ΦA, BipartiteModel.inertEmb_ΦA,
    BipartiteModel.assocEmb_ΦA, BipartiteModel.relabelEmb_ΦA, BipartiteModel.recutEmb_ΦA,
    submatrix_apply, Equiv.punitProd_symm_apply, compHom_apply, diagonal_apply_eq]

/-- **The second player's register operators, in the first cut**: an operator `Z` of `A''` acts
as `Z ⊗ 1` on `(A'', (B'', (Eb, B')))`. -/
@[simp]
theorem ι₁_ΦB (Z : Matrix I I ℬ) :
    (ι₁ I F m d N K).ΦB Z = compHom (Z.map fun y => diagonal fun _ : PhysReg I F m d K => y) := by
  ext ⟨a, b, e, c⟩ ⟨a', b', e', c'⟩
  simp only [ι₁, j₁, BipartiteModel.Embedding.comp_ΦB, BipartiteModel.inertEmb_ΦB,
    BipartiteModel.assocEmb_ΦB, BipartiteModel.relabelEmb_ΦB, BipartiteModel.recutEmb_ΦB,
    submatrix_apply, compHom_apply, cutRelabel, Equiv.coe_fn_mk, Matrix.map_apply]
  by_cases hb : b = b' <;> by_cases hc : c = c' <;> by_cases he : e = e' <;> simp [hb, hc, he]

end Embeddings

/-! ## Item 1's cut, and the exchange of the blocks -/

section Regroupings

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {I : Type*} [Fintype I] [DecidableEq I] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m d : ℕ}

variable (I F m d) in
/-- **Item 1's cut** `(A A' Ea, B B' Eb) × (A'', B'')`: the extension of `N` by the padded
registers `(Ea, A')` and `(Eb, B')`, with an EPR register `(A'', B'')` outside. -/
abbrev tgt (N : BipartiteModel 𝒞 𝒜 ℬ) (K : ℕ) := (N.expand (padE I F m d K)).reg I

variable (I F m d) in
/-- The isometry of `unassoc`: a vector of the physical registers, read with the outer registers
`(A'', B'')` of the two players outside and the inner ones `((Ea, A'), (Eb, B'))` inside. -/
def unassocIsometry (N : BipartiteModel 𝒞 𝒜 ℬ) (K : ℕ) :
    (phys I F m d N K).H →ₗᵢ[ℂ] (tgt I F m d N K).H :=
  ((N.expand (padE I F m d K)).ampl (registerEPR I)).symm.toLinearIsometry.comp
    ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : I × I =>
        (N.ampl (padE I F m d K)).symm).toLinearIsometry.comp
      ((amplCurry (ι := I × I) (κ := (PadAnc F m d K × I) × (PadAnc F m d K × I))
          (H := N.H)).comp
        ((amplReindex (H := N.H)
            (Equiv.prodProdProdComm I (PadAnc F m d K × I) I (PadAnc F m d K × I)).symm).comp
          (N.ampl (physE I F m d K)).toLinearIsometry)))

variable {N : BipartiteModel 𝒞 𝒜 ℬ} {K : ℕ}

/-- The components of `unassocIsometry`. -/
theorem ampl_unassocIsometry (w : (phys I F m d N K).H) (i : I × I)
    (q : (PadAnc F m d K × I) × (PadAnc F m d K × I)) :
    N.ampl (padE I F m d K)
        ((N.expand (padE I F m d K)).ampl (registerEPR I) (unassocIsometry I F m d N K w) i) q
      = N.ampl (physE I F m d K) w ((i.1, q.1), (i.2, q.2)) := rfl

/-- The associativity of item 1's cut undoes `unassocIsometry`. -/
theorem assoc_W_unassocIsometry (w : (phys I F m d N K).H) :
    (N.assoc (padE I F m d K) (registerEPR I) (physE I F m d K)).W
      (unassocIsometry I F m d N K w) = w :=
  N.expand_ext _ fun _ => rfl

variable (I F m d N K) in
/-- **The physical registers regrouped as item 1's cut**: the inverse of the associativity
`BipartiteModel.assoc` of item 1's cut, with no state condition --- the two cuts hold different
pairs, so it does not carry the physical state to the state of item 1's cut, and it is read on a
transported state (`LocalIsometry.bornProb_withState`). -/
def unassoc : BipartiteModel.LocalIsometry (phys I F m d N K) (tgt I F m d N K) :=
  (N.assoc (padE I F m d K) (registerEPR I) (physE I F m d K)).symm (unassocIsometry I F m d N K)
    assoc_W_unassocIsometry uncompHom compHom_uncompHom uncompHom compHom_uncompHom

@[simp]
theorem unassoc_W (w : (phys I F m d N K).H) :
    (unassoc I F m d N K).W w = unassocIsometry I F m d N K w := rfl

/-- The first player's physical operators, in item 1's cut: the block matrices over `A''`. -/
@[simp]
theorem unassoc_ΦA (X : Matrix (PhysReg I F m d K) (PhysReg I F m d K) 𝒜) :
    (unassoc I F m d N K).ΦA X = uncompHom X := rfl

/-- The second player's physical operators, in item 1's cut: the block matrices over `B''`. -/
@[simp]
theorem unassoc_ΦB (Y : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℬ) :
    (unassoc I F m d N K).ΦB Y = uncompHom Y := rfl

variable (I F m d N K) in
/-- **The exchange of the blocks**: the physical model of `N.swap` is the physical model of `N`
with the players exchanged, by the unitary exchanging the two blocks of registers
(`BipartiteModel.swapExpand`), which fixes the physical state (`physE_symm`). The players'
algebras are the same on both sides and the isomorphism is the identity on them, so the second
player's objects of one are the first player's of the other. -/
def blockSwapIso : BipartiteModel.Iso (phys I F m d N.swap K) (phys I F m d N K).swap :=
  (BipartiteModel.Iso.ofLocalIsometry (N.swapExpand (physE I F m d K) (physE I F m d K))
    (N.swapExpand_W_ψ _ _ fun p => (physE_symm p).symm)
    (fun w => (N.ampl (physE I F m d K)).symm
      (WithLp.toLp 2 fun p => N.swap.ampl (physE I F m d K) w p.swap))
    (fun _ => N.swap.expand_ext _ fun _ => rfl)
    id (fun _ => rfl) (fun _ => rfl) id (fun _ => rfl) (fun _ => rfl)).symm

@[simp]
theorem blockSwapIso_ΦA (X : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℬ) :
    (blockSwapIso I F m d N K).ΦA X = X := rfl

@[simp]
theorem blockSwapIso_ΦB (Y : Matrix (PhysReg I F m d K) (PhysReg I F m d K) 𝒜) :
    (blockSwapIso I F m d N K).ΦB Y = Y := rfl

/-- The unitary of `blockSwapIso` exchanges the two blocks of registers. -/
theorem ampl_blockSwapIso_W (w : (phys I F m d N.swap K).H)
    (p : PhysReg I F m d K × PhysReg I F m d K) :
    N.ampl (physE I F m d K) ((blockSwapIso I F m d N K).W w) p
      = N.swap.ampl (physE I F m d K) w p.swap := rfl

end Regroupings

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.Uniform -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Uniform averages and two order facts, shared by stages 4 and 5

The analysis of the Pauli basis test averages over uniform points and over the verifier's content,
and compares Born probabilities of nonnegative operators. The few facts of that kind that both
stage 4 (`lem:qld-global-dummy`, `-products`, `-linear`, `-separate`, `-complete`) and stage 5
(`lem:qld-helper` and after) use are collected here, so that stage 5 depends on stage 4 only
through the interface `MIPRE/Background/QLD/Simul.lean`:

* the uniform weights are nonnegative and sum to one (`uniform_nonneg`, `sum_uniform_eq_one`);
* the uniform content, read through its two points, is a pair of independent uniform points
  (`QLD.sum_content_blocks`);
* the Born probability is monotone in the second player's operator when the first player's is
  nonnegative (`bornProb_mono_right`), and a self-adjoint idempotent is nonnegative
  (`posSemidef_of_proj`).

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The two order facts were
statements about matrices with the Loewner order (`Matrix.PosSemidef`); here they are stated in a
bipartite model and in a star-ordered ring, whose order is the one generated by the elements
`z⋆ z` (`StarOrderedRing`). The two combinatorial facts are unchanged.
-/

noncomputable section

namespace MIPRE

open Finset

/-! ## Uniform weights -/

/-- The uniform weights sum to one. -/
theorem sum_uniform_eq_one (X : Type*) [Fintype X] [Nonempty X] : ∑ x, uniform X x = 1 := by
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The uniform weights are nonnegative. -/
theorem uniform_nonneg (X : Type*) [Fintype X] (x : X) : 0 ≤ uniform X x :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

/-! ## Two order facts -/

/-- **A self-adjoint idempotent is nonnegative**, in a star-ordered ring: it is `P⋆ P`. -/
theorem posSemidef_of_proj {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    {P : R} (hsa : star P = P) (hidem : P * P = P) : 0 ≤ P := by
  have : P = star P * P := by rw [hsa, hidem]
  rw [this]
  exact star_mul_self_nonneg P

/-- **The Born probability is monotone in the second player's operator** when the first player's
is nonnegative. -/
theorem bornProb_mono_right {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜]
    [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)
    {X : 𝒜} (hX : 0 ≤ X) {Y Y' : ℬ} (h : Y ≤ Y') : M.bornProb X Y ≤ M.bornProb X Y' := by
  have h0 := M.bornProb_nonneg hX (sub_nonneg.mpr h)
  rw [M.bornProb_sub_right] at h0
  linarith

end MIPRE

namespace MIPRE.QLD

open Finset MIPRE.LIDT

/-! ## The verifier's content, read through its two points -/

section ContentBlocks

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m : ℕ} [NeZero m]

/-- The uniform content, read through `(uX, uZ)`, is a pair of independent uniform points. -/
theorem sum_content_blocks (g : Point F m → Point F m → ℝ) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * g c.uX c.uZ
      = ∑ x, ∑ z, (uniform (Point F m) x * uniform (Point F m) z) * g x z := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : (Fintype.card (Content F m) : ℝ)
      = (Fintype.card F : ℝ) ^ m * (Fintype.card F : ℝ) ^ m * Fintype.card F
        * (Fintype.card F : ℝ) ^ m * (Fintype.card F * Fintype.card F) := by
    rw [Fintype.card_congr contentEquiv]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hsplit : ∑ c : Content F m, g c.uX c.uZ
      = (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ m * (Fintype.card F * Fintype.card F)
        * ∑ x, ∑ z, g x z := by
    rw [sum_content_split (fun c => g c.uX c.uZ)]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  simp only [uniform, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Finset.mul_sum]
  rw [hsplit, hcard]
  field_simp

end ContentBlocks

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.Legalize -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Legalizing a strategy for the Pauli basis test

The paper's strategies answer each question in the format its type prescribes: a strategy's
measurement for a `(Point, W)` question has outcomes in `F_q`, for an axis-parallel line question
outcomes of degree at most `d`, and so on. The Lean strategies of `MIPRE.QLD` are more permissive:
one answer type `Answer F m d` serves every question, so a measurement may have an element on an
answer of the wrong format. The decider rejects such an answer before running any rule
(`Question.fmtOk`), so the mass on them is controlled by the failure probability --- but "controlled
by `O(ε)`" is not "zero", and one place needs zero. `lem:qld-axis-degree` asks that the expanded
axis-parallel line measurement be *supported* on polynomials of degree at most `d`, which the
paper takes from the format and which a `dpoly` answer to an axis question breaks.

This file makes the paper's convention available at no cost. `legalize q a` keeps an answer of the
right format and replaces any other by a fixed legal default (`Question.defaultAns`); the
**legalized strategy** `legalizeStrat P` relabels every measurement along it. Four things hold, and
they are all one needs to pass to the legalized strategy without loss of generality:

* it is projective when the original is (`isPVM_legalizeStrat`);
* it has no element on an answer of the wrong format (`legalizeStrat_mats_eq_zero`,
  packaged as `LegalSupport`);
* its value in the game is at least the original's (`povmValue_le_legalizeStrat`): the decider
  rejected the answers that were changed, so no accepted pair is lost;
* every reading the rules and the conclusions use is unchanged (`rdVal_legalize_point` and its
  siblings, lifted to the measurements by `legalizeStrat_map`): the defaults read as `0`, which is
  what every reading already assigns to an ill-formatted answer. In particular the point-probe
  measurements and the hatted point measurements of the two strategies coincide
  (`ptPOVM_legalizeStrat`, `hatPtPOVM_legalizeStrat`), so a conclusion about the legalized
  strategy's point or Pauli measurements is a conclusion about the original's.

So every hypothesis of the appendix's chain holds for `legalizeStrat PA`, `legalizeStrat PB` when it
holds for `PA`, `PB`, and the extra property --- legal support --- is what
`MIPRE/Background/QLD/PaddedLines.lean` turns into the exact degree bound of `lem:qld-axis-degree`.
The campaign record had costed that lemma as "coarse-grain and pay the format-failure probability,
which changes the constants"; legalizing the strategy first costs nothing and changes no constant.

## In a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). A strategy is a family of POVMs
`P : Question F m → POVMIn (Answer F m d) R` in a player's ordered `⋆`-algebra `R`, legalizing is
the coarse-graining `POVMIn.map` along `legalize q`, and projectivity is `IsPVMIn`, which a
coarse-graining keeps (`POVMIn.isPVMIn_map`). The value comparison is the model's
(`BipartiteModel.povmValue`), by the same data processing on the Born distribution
(`BipartiteModel.sum_weight_bornProb_map`). The coarse `(Pauli, W)` measurement is unchanged by
`legalizeStrat_map` at the reading `rdPauliVec` (`rdPauliVec_legalize_pauli`,
`MIPRE/Background/QLD/Soundness.lean`). For a projective strategy `S : M.ProjStrat (qldGame hm)`
the legalized strategy is `S.adapt (qldGame hm) id id legalize legalize`, whose measurements are
`legalizeStrat S.PA` and `legalizeStrat S.PB` by definition.
-/

noncomputable section

namespace MIPRE.QLD

open Finset MIPRE MIPRE.LIDT MIPRE.LCS.MagicSquare

variable {F : Type*} [Field F] {m d : ℕ}

/-! ## The default legal answer, and the legalization of an answer -/

/-- A legal answer to each question, reading as `0` under every rule's reading. -/
def Question.defaultAns : Question F m → Answer F m d
  | .point _ _ => .val 0
  | .aline _ _ _ => .apoly 0
  | .dline _ _ _ _ => .dpoly 0
  | .pauli _ => .pauliAns 0
  | .pairB _ _ => .bit 0
  | .pair _ => .bitPair 0
  | .con _ _ => .bitTriple 0
  | .var _ _ => .bit 0

theorem fmtOk_defaultAns (q : Question F m) : q.fmtOk (q.defaultAns : Answer F m d) = true := by
  cases q <;> rfl

/-- Legalize an answer: keep it if it has the question's format, replace it by the default
otherwise. -/
def legalize (q : Question F m) (a : Answer F m d) : Answer F m d :=
  if q.fmtOk a then a else q.defaultAns

theorem legalize_of_fmtOk {q : Question F m} {a : Answer F m d} (h : q.fmtOk a = true) :
    legalize q a = a :=
  if_pos h

theorem legalize_of_not_fmtOk {q : Question F m} {a : Answer F m d} (h : q.fmtOk a = false) :
    legalize q a = q.defaultAns :=
  if_neg (by rw [h]; exact Bool.false_ne_true)

/-- A legalized answer has the question's format. -/
theorem fmtOk_legalize (q : Question F m) (a : Answer F m d) : q.fmtOk (legalize q a) = true := by
  unfold legalize
  split_ifs with h
  · exact h
  · exact fmtOk_defaultAns q

/-! ## The readings are unchanged

Each rule of `fig:decider_pauli` reads an answer through one of the maps of
`MIPRE/Background/QLD/Win.lean`, all of which send an answer of the wrong format to `0`; the
defaults read as `0` too, so legalizing commutes with every reading at the question type it is
made for. -/

theorem rdVal_legalize_point (W : Bas) (y : Point F m) (a : Answer F m d) :
    rdVal (legalize (.point W y) a) = rdVal a := by
  cases a <;> simp [legalize, Question.fmtOk, Question.defaultAns, rdVal]

theorem rdPauli_legalize_pauli (y : Point F m) (W : Bas) (a : Answer F m d) :
    rdPauli y (legalize (.pauli W) a) = rdPauli y a := by
  cases a <;> simp [legalize, Question.fmtOk, Question.defaultAns, rdPauli, MIPRE.LowDegree.ldEnc]

theorem rdBit_legalize_pairB (W : Bas) (ω : Omega F m) (a : Answer F m d) :
    rdBit (legalize (.pairB W ω) a) = rdBit a := by
  cases a <;> simp [legalize, Question.fmtOk, Question.defaultAns, rdBit]

theorem rdBit_legalize_var (j : Fin layout.s) (ω : Omega F m) (a : Answer F m d) :
    rdBit (legalize (.var j ω) a) = rdBit a := by
  cases a <;> simp [legalize, Question.fmtOk, Question.defaultAns, rdBit]

theorem rdBitPair_legalize_pair (W : Bas) (ω : Omega F m) (a : Answer F m d) :
    rdBitPair W (legalize (.pair ω) a) = rdBitPair W a := by
  cases a <;> simp [legalize, Question.fmtOk, Question.defaultAns, rdBitPair]

section Probe

variable [Algebra (ZMod 2) F]

theorem rdProbe_legalize_point (r : F) (W : Bas) (y : Point F m) (a : Answer F m d) :
    rdProbe r (legalize (.point W y) a) = rdProbe r a := by
  cases a <;> simp [legalize, Question.fmtOk, Question.defaultAns, rdProbe, prb]

end Probe

/-! ## The legalized strategy -/

section Strategy

variable [Fintype F] [DecidableEq F] {R : Type*} [Ring R] [StarRing R] [PartialOrder R]

/-- A strategy is **legally supported** when it has no measurement element on an answer of the
wrong format for the question. This is the paper's standing convention on strategies. -/
def LegalSupport (P : Question F m → POVMIn (Answer F m d) R) : Prop :=
  ∀ q a, q.fmtOk a = false → (P q).op a = 0

variable [StarOrderedRing R]

/-- **The legalized strategy**: each measurement relabelled along `legalize`. -/
def legalizeStrat (P : Question F m → POVMIn (Answer F m d) R) (q : Question F m) :
    POVMIn (Answer F m d) R :=
  (P q).map (legalize q)

theorem isPVM_legalizeStrat {P : Question F m → POVMIn (Answer F m d) R}
    (hP : ∀ q, IsPVMIn (P q).op) (q : Question F m) : IsPVMIn (legalizeStrat P q).op :=
  POVMIn.isPVMIn_map (hP q) _

/-- **An answer of the wrong format has no element in the legalized strategy.** -/
theorem legalizeStrat_mats_eq_zero (P : Question F m → POVMIn (Answer F m d) R)
    {q : Question F m} {a : Answer F m d} (h : q.fmtOk a = false) :
    (legalizeStrat P q).op a = 0 := by
  rw [legalizeStrat, POVMIn.map_op]
  refine Finset.sum_eq_zero fun a' ha' => ?_
  exfalso
  have h1 : legalize q a' = a := (Finset.mem_filter.mp ha').2
  have h2 := fmtOk_legalize q a'
  rw [h1, h] at h2
  exact Bool.false_ne_true h2

theorem legalSupport_legalizeStrat (P : Question F m → POVMIn (Answer F m d) R) :
    LegalSupport (legalizeStrat P) :=
  fun _ _ h => legalizeStrat_mats_eq_zero P h

/-- **A reading that legalization does not change reads the same measurement.** -/
theorem legalizeStrat_map (P : Question F m → POVMIn (Answer F m d) R) (q : Question F m)
    {β : Type*} [Fintype β] [DecidableEq β] (rd : Answer F m d → β)
    (h : ∀ a, rd (legalize q a) = rd a) :
    (legalizeStrat P q).map rd = (P q).map rd := by
  rw [legalizeStrat, POVMIn.map_map]
  exact congrArg (fun φ => POVMIn.map φ (P q)) (funext h)

variable [Algebra (ZMod 2) F] [NeZero m]

/-- The point-probe measurements of the legalized strategy are the original's. -/
theorem ptPOVM_legalizeStrat (hm : m ∣ Fintype.card F)
    (P : Question F m → POVMIn (Answer F m d) R) (W : Bas) (c : Content F m) :
    ptPOVM hm (legalizeStrat P) W c = ptPOVM hm P W c :=
  legalizeStrat_map P _ _ fun a => rdProbe_legalize_point (c.omega.r W) W (c.pt W) a

/-- The point observables of the legalized strategy are the original's. -/
theorem ptObs_legalizeStrat (hm : m ∣ Fintype.card F)
    (P : Question F m → POVMIn (Answer F m d) R) (W : Bas) (c : Content F m) :
    ptObs hm (legalizeStrat P) W c = ptObs hm P W c := by
  rw [ptObs_eq_obs2, ptObs_eq_obs2, ptPOVM_legalizeStrat]

variable [Algebra ℂ R] [StarModule ℂ R] [StarProper R]

/-- The hatted point measurements of the legalized strategy are the original's. -/
theorem hatPtPOVM_legalizeStrat (P : Question F m → POVMIn (Answer F m d) R) (W : Bas)
    (u : Point F m) : hatPtPOVM (legalizeStrat P) W u = hatPtPOVM P W u := by
  rw [hatPtPOVM, hatPtPOVM, legalizeStrat_map P _ _ fun a => rdVal_legalize_point W u a]

theorem hatMats_legalizeStrat (P : Question F m → POVMIn (Answer F m d) R) (W : Bas)
    (u : Point F m) : hatMats (legalizeStrat P) W u = hatMats P W u := by
  funext a
  rw [hatMats, hatMats, hatPtPOVM_legalizeStrat]

end Strategy

/-! ## The value can only go up -/

section Value

variable [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] {𝒞 𝒜 ℬ : Type*} [Ring 𝒞]
  [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ]
  [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- **Legalizing both strategies does not decrease the value.** The decider rejects an answer of
the wrong format before any rule runs, so an accepted pair consists of legal answers, which
legalization leaves alone; the accepted mass can only grow. -/
theorem povmValue_le_legalizeStrat (hm : m ∣ Fintype.card F) (M : BipartiteModel 𝒞 𝒜 ℬ)
    (PA : Question F m → POVMIn (Answer F m d) 𝒜) (PB : Question F m → POVMIn (Answer F m d) ℬ) :
    M.povmValue (qldGame hm) PA PB
      ≤ M.povmValue (qldGame hm) (legalizeStrat PA) (legalizeStrat PB) := by
  unfold BipartiteModel.povmValue
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ ((qldGame hm).μ_nonneg x y)
  unfold BipartiteModel.condWin
  have hdp := M.sum_weight_bornProb_map (PA x) (PB y) (legalize x) (legalize y)
    fun a b => if (qldGame hm).D x y a b then (1 : ℝ) else 0
  rw [show legalizeStrat PA x = (PA x).map (legalize x) from rfl,
    show legalizeStrat PB y = (PB y).map (legalize y) from rfl, hdp]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right ?_
      (M.bornProb_nonneg ((PA x).op_nonneg a) ((PB y).op_nonneg b))
  by_cases hD : (qldGame hm).D x y a b = true
  · have hleg : (qldGame hm).D x y (legalize x a) (legalize y b) = true := by
      rw [qldGame_D] at hD ⊢
      obtain ⟨ha, hb, -⟩ := of_accepts hD
      rw [legalize_of_fmtOk ha, legalize_of_fmtOk hb]
      exact hD
    rw [if_pos hD, if_pos hleg]
  · rw [if_neg hD]
    split_ifs <;> norm_num

/-- The failure probability of the legalized strategies is at most the original's: the form the
appendix's hypotheses take. -/
theorem one_sub_povmValue_legalizeStrat_le (hm : m ∣ Fintype.card F) (M : BipartiteModel 𝒞 𝒜 ℬ)
    (PA : Question F m → POVMIn (Answer F m d) 𝒜) (PB : Question F m → POVMIn (Answer F m d) ℬ)
    {ε : ℝ} (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) :
    1 - M.povmValue (qldGame hm) (legalizeStrat PA) (legalizeStrat PB) ≤ ε :=
  le_trans (sub_le_sub_left (povmValue_le_legalizeStrat hm M PA PB) 1) hfail

end Value

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.Simul -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The simultaneous pair measurement: the interface between stages 4 and 5

Stage 5 of the Pauli basis test's analysis (`lem:qld-helper`, `lem:qld-exact-paulis`,
`lem:qld-swap`, and the assembly of `thm:qld`) consumes stage 4 through one statement, the
paper's `lem:qld-4-7` (blueprint `lem:qld-simultaneous`): a *projective* measurement
`S-hat_{g_X, g_Z}` on each party's padded local space, with outcomes pairs of polynomials in `m`
variables of individual degree at most `d`, whose evaluated `X` and `Z` marginals are consistent
with the opposite party's expanded point measurements, in both register versions. This file
fixes that statement as a structure, `SimulPair`, so that stage 5 can be proved against it while
stage 4 fills it in, with no incomplete proofs in the tree at any point.

## The registers

The padded strategy does not live on the paper's registers `A A' | B A''`: the seeded soundness
theorem is applied to a projective dilation of the padded strategy, which adjoins a padding
register to each party, and stage 5 reads the result on the first cut of a physical state that
holds more registers still. So the measurement stage 4 produces lives in a model `K` that stage 5
has no reason to know. What every transfer from stages 2 and 3 needs is that an operator of the
expanded model `M.reg (Anc F m)`, carried to `K`, has there the expectation it had: the structure
is parameterized by `K` and an embedding `ι : (M.reg (Anc F m)).Embedding K` --- a local isometry
carrying the state to the state and keeping both units (`BipartiteModel.Embedding`) --- along
which every such quantity transfers exactly (`SimulPair.bornProb_aOp_aOp`,
`SimulPair.stateSqNorm_aOp`, `SimulPair.normSq_stateVecB_aOp`, `SimulPair.xSqNorm_aOp`). A
`SimulPair` moves along any further embedding of `K` (`SimulPair.transport`); stage 5 uses it on
the first cut of the physical state, `CutSimul`.

## The consistency

`consA` says that Alice's pair measurement, read through the `W`-component evaluated at a
uniformly random point `u`, agrees with Bob's expanded `(Point, W)` measurement at `u`, carried to
`K` along `ι`, up to `δ` --- the paper's `eq:qld-s-point-con-alice`; `consB` is
`eq:qld-s-point-con-bob`. Both are required, and no symmetry of the strategy is assumed.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The strategy is a projective
strategy `S : M.ProjStrat (qldGame hm)` of a bipartite model `M`, and the expanded state is the
register model `M.reg (Anc F m)` (`MIPRE/Background/QLD/Expanded.lean`). The matrix structure
carried the padded registers `EA`, `EB` and the padded state `Φ` as fields, with the one property
`Φ_reduced` (an operator on the two hat registers, extended by the identity, has the expectation
it has on `hatVec ψ`); here the model `K` and the embedding `ι` are parameters, `Φ_reduced` is
`ι.W_ψ`, and the pair measurements are POVMs in `K`'s algebras. The matrix reduction of a product
with fixed ancilla vectors (`bornProb_extVec2_aOp_aOp`) is the embedding
`BipartiteModel.inertEmb`.
-/

noncomputable section

namespace MIPRE

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

section Norms

variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

/-- Alice's squared state norm as a Born probability against the identity: the tensor-product
instance of `BipartiteModel.stateSqNorm_eq_bornProb_one`. -/
theorem stateSqNorm_eq_bornProb_one (φ : R × S → ℂ) (M : Matrix R R ℂ) :
    stateSqNorm φ M = bornProb φ (Mᴴ * M) 1 := by
  rw [stateSqNorm_eq_tensor, bornProb_eq_tensor,
    BipartiteModel.stateSqNorm_eq_bornProb_one, Matrix.star_eq_conjTranspose]

/-- Bob's squared state norm as a Born probability against the identity: the tensor-product
instance of `BipartiteModel.stateSqNorm_eq_bornProb_one` for the exchanged players. -/
theorem normSq_stateVecB_eq_one_bornProb (φ : R × S → ℂ) (M : Matrix S S ℂ) :
    ‖stateVecB φ M‖ ^ 2 = bornProb φ 1 (Mᴴ * M) := by
  rw [normSq_stateVecB_eq_tensor, bornProb_eq_tensor,
    BipartiteModel.stateSqNorm_eq_bornProb_one, BipartiteModel.bornProb_swap,
    Matrix.star_eq_conjTranspose]

end Norms

end MIPRE

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT
open scoped Kronecker ComplexOrder MatrixOrder

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

/-- Pairs of polynomials in `m` variables of individual degree at most `d`: the outcomes of the
simultaneous measurement. -/
abbrev PolyPair (F : Type*) (m d : ℕ) :=
  LowIndDegPoly (F := F) (m := m) (d := d) × LowIndDegPoly (F := F) (m := m) (d := d)

/-- The component of a pair a basis reads: `g_X` for `X`, `g_Z` for `Z`. -/
def PolyPair.proj (W : Bas) (p : PolyPair F m d) : LowIndDegPoly (F := F) (m := m) (d := d) :=
  match W with
  | .X => p.1
  | .Z => p.2

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
@[simp] theorem PolyPair.proj_X (p : PolyPair F m d) : PolyPair.proj .X p = p.1 := rfl

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
@[simp] theorem PolyPair.proj_Z (p : PolyPair F m d) : PolyPair.proj .Z p = p.2 := rfl

section EvalMarg

variable {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

/-- **The evaluated `W`-marginal** of a pair measurement at the point `u`: the paper's
`S-hat_{[eval_u(·_W) = a]}`, the POVM with outcomes in `F` that sums the pair operators whose
`W`-component takes the value `a` at `u`. -/
def evalMarg (S : POVMIn (PolyPair F m d) R) (W : Bas) (u : Point F m) : POVMIn F R :=
  S.map fun p => (PolyPair.proj W p).eval u

omit [Algebra (ZMod 2) F] [NeZero m] in
theorem evalMarg_mats (S : POVMIn (PolyPair F m d) R) (W : Bas) (u : Point F m) (a : F) :
    (evalMarg S W u).op a
      = ∑ p ∈ univ.filter fun p : PolyPair F m d => (PolyPair.proj W p).eval u = a, S.op p :=
  POVMIn.map_op _ _ _

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- The evaluated marginal of a projective pair measurement is projective. -/
theorem isPVM_evalMarg {S : POVMIn (PolyPair F m d) R} (hS : IsPVMIn S.op) (W : Bas)
    (u : Point F m) : IsPVMIn (evalMarg S W u).op :=
  POVMIn.isPVMIn_map hS _

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- The evaluated marginal of a pushed-forward pair measurement is the pushed-forward evaluated
marginal. -/
theorem evalMarg_pushforward {R' : Type*} [Ring R'] [StarRing R'] [PartialOrder R']
    [StarOrderedRing R'] [Algebra ℂ R] [Algebra ℂ R'] (f : R →⋆ₙₐ[ℂ] R') (hf : f 1 = 1)
    (S : POVMIn (PolyPair F m d) R) (W : Bas) (u : Point F m) :
    evalMarg (S.pushforward f hf) W u = (evalMarg S W u).pushforward f hf :=
  POVMIn.ext' fun a => by
    rw [POVMIn.pushforward_op, evalMarg_mats, evalMarg_mats, map_sum]
    rfl

end EvalMarg

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']

/-- **The simultaneous pair measurement** (`lem:qld-simultaneous`, the paper's `lem:qld-4-7`),
for a projective strategy `S` of the Pauli basis test in a bipartite model `M`, with error `δ`: in
each player's algebra of a model `K` into which the expanded model `M.reg (Anc F m)` embeds along
`ι`, a projective measurement with outcomes pairs of polynomials, whose evaluated marginals are
consistent on `K`'s state with the opposite party's expanded point measurements carried along
`ι`. -/
structure SimulPair {hm : m ∣ Fintype.card F} (M : BipartiteModel 𝒞 𝒜 ℬ)
    (S : M.ProjStrat (qldGame (d := d) hm)) (K : BipartiteModel 𝒞' 𝒜' ℬ')
    (ι : (M.reg (Anc F m)).Embedding K) (δ : ℝ) where
  /-- Alice's pair measurement. -/
  SA : POVMIn (PolyPair F m d) 𝒜'
  SA_proj : IsPVMIn SA.op
  /-- Bob's pair measurement (unused by stage 5, kept for `lem:qld-simultaneous`). -/
  SB : POVMIn (PolyPair F m d) ℬ'
  SB_proj : IsPVMIn SB.op
  /-- Alice's evaluated marginals track Bob's expanded point measurements. -/
  consA : ∀ W : Bas, K.inconsistency (uniform (Point F m)) (fun u => evalMarg SA W u)
    (fun u => (hatPtPOVM S.PB W u).pushforward ι.ΦB ι.ΦB_one) ≤ δ
  /-- Bob's evaluated marginals track Alice's expanded point measurements. -/
  consB : ∀ W : Bas, K.inconsistency (uniform (Point F m))
    (fun u => (hatPtPOVM S.PA W u).pushforward ι.ΦA ι.ΦA_one) (fun u => evalMarg SB W u) ≤ δ

namespace SimulPair

variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
  {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ}

/-- The error can only be weakened. -/
def mono (P : SimulPair M S K ι δ) {δ' : ℝ} (h : δ ≤ δ') : SimulPair M S K ι δ' :=
  { P with consA := fun W => le_trans (P.consA W) h, consB := fun W => le_trans (P.consB W) h }

/-- **The state of `K` is a unit vector**, the strategy's being one: the matrix structure's
`Φ_unit`. -/
theorem ψ_unit (_P : SimulPair M S K ι δ) : ‖K.ψ‖ = 1 := by
  rw [ι.norm_ψ]
  exact hatVec_unit S.ψ_unit

/-- **`K` reproduces every expectation of the expanded model**, so every conclusion of stages 2
and 3 about `M.reg (Anc F m)` transfers to `K` for operators carried along `ι`. -/
theorem bornProb_aOp_aOp (_P : SimulPair M S K ι δ) (X : Matrix (Anc F m) (Anc F m) 𝒜)
    (Y : Matrix (Anc F m) (Anc F m) ℬ) :
    K.bornProb (ι.ΦA X) (ι.ΦB Y) = (M.reg (Anc F m)).bornProb X Y :=
  ι.bornProb X Y

/-- Alice's squared state norm transfers too. -/
theorem stateSqNorm_aOp (_P : SimulPair M S K ι δ) (X : Matrix (Anc F m) (Anc F m) 𝒜) :
    K.stateSqNorm (ι.ΦA X) = (M.reg (Anc F m)).stateSqNorm X :=
  ι.stateSqNorm X

/-- Bob's squared state norm transfers. -/
theorem normSq_stateVecB_aOp (_P : SimulPair M S K ι δ) (Y : Matrix (Anc F m) (Anc F m) ℬ) :
    K.swap.stateSqNorm (ι.ΦB Y) = (M.reg (Anc F m)).swap.stateSqNorm Y :=
  ι.swap_stateSqNorm Y

/-- **The cross-party deviation of two carried operators** is the one they have on the expanded
model. -/
theorem xSqNorm_aOp (_P : SimulPair M S K ι δ) (X : Matrix (Anc F m) (Anc F m) 𝒜)
    (Y : Matrix (Anc F m) (Anc F m) ℬ) :
    K.xSqNorm (ι.ΦA X) (ι.ΦB Y) = (M.reg (Anc F m)).xSqNorm X Y :=
  ι.xSqNorm X Y

section Transport

variable {𝒞'' 𝒜'' ℬ'' : Type*} [Ring 𝒞''] [StarRing 𝒞''] [Algebra ℂ 𝒞''] [Ring 𝒜'']
  [StarRing 𝒜''] [Algebra ℂ 𝒜''] [Ring ℬ''] [StarRing ℬ''] [Algebra ℂ ℬ''] [PartialOrder 𝒜'']
  [StarOrderedRing 𝒜''] [PartialOrder ℬ''] [StarOrderedRing ℬ''] {K' : BipartiteModel 𝒞'' 𝒜'' ℬ''}

/-- **A simultaneous pair measurement moves along an embedding** of its model: the two pair
measurements are pushed forward, and the consistencies are carried unchanged. -/
def transport (P : SimulPair M S K ι δ) (j : K.Embedding K') : SimulPair M S K' (j.comp ι) δ where
  SA := P.SA.pushforward j.ΦA j.ΦA_one
  SA_proj := POVMIn.isPVMIn_pushforward _ _ P.SA_proj
  SB := P.SB.pushforward j.ΦB j.ΦB_one
  SB_proj := POVMIn.isPVMIn_pushforward _ _ P.SB_proj
  consA W := by
    have hA : (fun u => evalMarg (P.SA.pushforward j.ΦA j.ΦA_one) W u)
        = fun u => (evalMarg P.SA W u).pushforward j.ΦA j.ΦA_one :=
      funext fun u => evalMarg_pushforward _ _ _ W u
    have hB : (fun u => (hatPtPOVM S.PB W u).pushforward (j.comp ι).ΦB (j.comp ι).ΦB_one)
        = fun u => ((hatPtPOVM S.PB W u).pushforward ι.ΦB ι.ΦB_one).pushforward j.ΦB j.ΦB_one :=
      funext fun u => POVMIn.ext' fun _ => rfl
    rw [hA, hB, j.inconsistency_pushforward]
    exact P.consA W
  consB W := by
    have hA : (fun u => (hatPtPOVM S.PA W u).pushforward (j.comp ι).ΦA (j.comp ι).ΦA_one)
        = fun u => ((hatPtPOVM S.PA W u).pushforward ι.ΦA ι.ΦA_one).pushforward j.ΦA j.ΦA_one :=
      funext fun u => POVMIn.ext' fun _ => rfl
    have hB : (fun u => evalMarg (P.SB.pushforward j.ΦB j.ΦB_one) W u)
        = fun u => (evalMarg P.SB W u).pushforward j.ΦB j.ΦB_one :=
      funext fun u => evalMarg_pushforward _ _ _ W u
    rw [hA, hB, j.inconsistency_pushforward]
    exact P.consB W

@[simp]
theorem transport_SA (P : SimulPair M S K ι δ) (j : K.Embedding K') :
    (P.transport j).SA = P.SA.pushforward j.ΦA j.ΦA_one := rfl

@[simp]
theorem transport_SB (P : SimulPair M S K ι δ) (j : K.Embedding K') :
    (P.transport j).SB = P.SB.pushforward j.ΦB j.ΦB_one := rfl

end Transport

end SimulPair

/-! ## The simultaneous pair measurement on the first cut of the physical state -/

/-- **A simultaneous pair measurement on the first cut of the physical state** (padding size `K`):
the model is the first cut `cut1` of the physical model, `A A' Ea | B A'' Eb (B' B'')`, into which
the register model embeds along `ι₁` (`MIPRE/Background/QLD/PhysModel.lean`). Stage 5 runs on two
of them, one for each player (the second at the exchanged players, `N := M.swap`), reading one
physical state. -/
abbrev CutSimul {hm : m ∣ Fintype.card F} (N : BipartiteModel 𝒞 𝒜 ℬ)
    (S : N.ProjStrat (qldGame (d := d) hm)) (K : ℕ) (δ : ℝ) :=
  SimulPair N S (cut1 (Anc F m) F m d N K) (ι₁ (Anc F m) F m d N K) δ

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.PauliBasis -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The point measurement and the Pauli basis reading, on one party

The repaired proof of `lem:qld-exact-paulis` needs the strategy's `(Point, W)` measurement to be
close to the low-degree reading of its `(Pauli, W)` answer **on the same party**: the Pauli basis
answer does not depend on the sampled point, which is what lets Schwartz--Zippel be applied to a
uniform point independent of the operators.

Both inputs are items of `lem:qld-win-implications`, and both are *cross-party*: the point
measurements of the two players agree (`item_consistency` at the type `(Point, W)`), and Alice's
point answer agrees with the evaluation at the sampled point of the low-degree encoding of Bob's
Pauli basis answer (`item_pauli_consistency`). They share Alice's family, so the triangle
inequality of `BipartiteModel.swap_stateSqNorm_sub_le` leaves a statement about Bob alone, at four
times the error: `688 ε`.

Nothing here is padded: this is the bare strategy, and its reading on the expanded state, which
is the statement the mass argument of `MIPRE/Background/QLD/Multilinear.lean` consumes.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The strategy is a pair of
families of POVMs in the two players' algebras of a bipartite model `M`, Bob's squared state norm
`‖stateVecB ψ Y‖²` is `M.swap.stateSqNorm Y`, and the expanded state is the register model
`M.reg (Anc F m)`. A hatted measurement is a convolution of a family of the player's algebra with a
projective family of the register, `∑_{a + b = c} smulKron (Z a) (T b)` (register outer,
`conv`), and the shared register factor drops out of a same-party deviation exactly
(`sum_normSq_stateVecB_conv_eq`), by the two-sided factorization of Born probabilities of the
extended model (`BipartiteModel.swap_stateSqNorm_expand_smulKron_one`). The hatted Pauli basis
measurement `hatPauli` is a POVM in the register's matrices over the player's algebra.
-/

noncomputable section

namespace MIPRE

open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## A common register factor drops out of a same-party deviation -/

section Conv

variable {R : Type*} [Ring R] [Algebra ℂ R] {α C : Type*} [Fintype α] [DecidableEq α]
  [Fintype C] [DecidableEq C] [AddCommGroup C]

/-- **The convolution of a family of the player's algebra with one on a register**: the shape
every hatted measurement has, `X̂_c = ∑_{a + b = c} X_a ⊗ T_b`, as a matrix over the player's
algebra on the register (register outer). -/
def conv (Z : C → R) (T : C → Matrix α α ℂ) (c : C) : Matrix α α R :=
  ∑ p ∈ univ.filter fun p : C × C => p.1 + p.2 = c, smulKron (Z p.1) (T p.2)

/-- Against a projective register family the cross terms of `X̂⋆ X̂` vanish: the register outcome
determines the other one. -/
theorem conjTranspose_conv_mul_conv [StarRing R] [StarModule ℂ R] (Z : C → R)
    {T : C → Matrix α α ℂ} (hT : IsPVM T) (c : C) :
    star (conv Z T c) * conv Z T c = conv (fun a => star (Z a) * Z a) T c := by
  classical
  simp only [conv, star_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single p]
  · rw [star_smulKron, smulKron_mul, hT.isSelfAdjoint, hT.idem]
  · intro p' hp' hne
    have hb : p'.2 ≠ p.2 := by
      intro hb
      apply hne
      have h1 := (mem_filter.mp hp).2
      have h2 := (mem_filter.mp hp').2
      refine Prod.ext ?_ hb
      have : p'.1 + p'.2 = p.1 + p.2 := by rw [h1, h2]
      rw [hb] at this
      exact add_right_cancel this
    rw [star_smulKron, smulKron_mul, hT.isSelfAdjoint, hT.orthogonal hb, smulKron_zero_right]
  · intro hp'
    exact absurd hp hp'

/-- Summing a convolution over the outcome frees the register factor. -/
theorem sum_conv (Z : C → R) {T : C → Matrix α α ℂ} (hT : IsPVM T) :
    ∑ c, conv Z T c = smulKron (∑ a, Z a) (1 : Matrix α α ℂ) := by
  classical
  simp only [conv]
  have h : ∑ c, ∑ p ∈ univ.filter fun p : C × C => p.1 + p.2 = c, smulKron (Z p.1) (T p.2)
      = ∑ p : C × C, smulKron (Z p.1) (T p.2) :=
    Finset.sum_fiberwise univ (fun p : C × C => p.1 + p.2) fun p => smulKron (Z p.1) (T p.2)
  have hrow : ∀ a : C, (∑ b : C, smulKron (Z a) (T b)) = smulKron (Z a) (1 : Matrix α α ℂ) :=
    fun a => by rw [← smulKron_sum_right, hT.sum_eq_one]
  calc ∑ c, ∑ p ∈ univ.filter fun p : C × C => p.1 + p.2 = c, smulKron (Z p.1) (T p.2)
      = ∑ p : C × C, smulKron (Z p.1) (T p.2) := h
    _ = ∑ a : C, ∑ b : C, smulKron (Z a) (T b) := Fintype.sum_prod_type _
    _ = ∑ a : C, smulKron (Z a) (1 : Matrix α α ℂ) := Finset.sum_congr rfl fun a _ => hrow a
    _ = smulKron (∑ a, Z a) (1 : Matrix α α ℂ) := (smulKron_sum_left univ Z 1).symm

end Conv

/-- **The Kronecker product of two coarse-grainings is the coarse-graining of the product**,
along the product map on the outcomes. -/
theorem POVM.map_kron_map {dB anc' : Type*} [Fintype dB] [DecidableEq dB] [Fintype anc']
    [DecidableEq anc'] {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (Y : POVM ι dB) (P : POVM κ anc') (f : ι → ι') (g : κ → κ') :
    (Y.kron P).map (fun p => (f p.1, g p.2)) = (Y.map f).kron (P.map g) := by
  classical
  refine POVM.ext' fun q => ?_
  rw [POVM.map_mats, POVM.kron_mats, POVM.map_mats, POVM.map_mats]
  have hset : (univ.filter fun p : ι × κ => (f p.1, g p.2) = q)
      = (univ.filter fun h => f h = q.1) ×ˢ (univ.filter fun b => g b = q.2) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, Finset.mem_product, Prod.ext_iff]
  rw [hset, Finset.sum_product]
  simp only [POVM.kron_mats]
  rw [sum_kronecker_left]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [kronecker_sum_right]

section Transfer

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]
  {α β C : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype C]
  [DecidableEq C] [AddCommGroup C]

/-- **The transfer**: on an extension of a model by registers in a unit vector, the second
player's same-party deviation of two convolutions with a common projective register family is the
deviation of the two families themselves. -/
theorem sum_normSq_stateVecB_conv_eq (M : BipartiteModel 𝒞 𝒜 ℬ) {e : α × β → ℂ}
    (he : ‖evec e‖ = 1) (Z : C → ℬ) {T : C → Matrix β β ℂ} (hT : IsPVM T) :
    ∑ c, (M.expand e).swap.stateSqNorm (conv Z T c) = ∑ a, M.swap.stateSqNorm (Z a) := by
  have hterm : ∀ c, (M.expand e).swap.stateSqNorm (conv Z T c)
      = (M.expand e).swap.bornProb (conv (fun a => star (Z a) * Z a) T c) 1 := fun c => by
    rw [BipartiteModel.stateSqNorm_eq_bornProb_one, conjTranspose_conv_mul_conv Z hT]
  have hone : ∀ a, (M.expand e).swap.bornProb (smulKron (star (Z a) * Z a) 1) 1
      = M.swap.stateSqNorm (Z a) := fun a => by
    have h := M.swap_stateSqNorm_expand_smulKron_one e (Z a)
    rw [he, one_pow, one_mul, BipartiteModel.stateSqNorm_eq_bornProb_one (M.expand e).swap,
      star_smulKron_one, smulKron_mul, Matrix.one_mul] at h
    exact h
  rw [Finset.sum_congr rfl fun c _ => hterm c, ← BipartiteModel.bornProb_sum_left, sum_conv _ hT,
    smulKron_sum_left, BipartiteModel.bornProb_sum_left]
  exact Finset.sum_congr rfl fun a _ => hone a

end Transfer

end MIPRE

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LowDegree MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

section Bare

variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {PA : Question F m → POVMIn (Answer F m d) 𝒜} {PB : Question F m → POVMIn (Answer F m d) ℬ}
  {ε : ℝ}

/-- **The point measurement and the Pauli basis reading agree on Bob's side**, on average over the
verifier's content and at `688 ε`: the two cross-party items of `lem:qld-win-implications` share
Alice's point measurement, so the triangle inequality removes it. -/
theorem sum_normSq_point_sub_pauli_le (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (W : Bas) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ o : F, M.swap.stateSqNorm (((PB (c.question hm (.point W))).map rdVal).op o
          - ((PB (c.question hm (.pauli W))).map (rdPauli (c.pt W))).op o)
      ≤ 688 * ε := by
  have h1 := item_consistency (PB := PB) hM hfail (.point W) rdVal
  have h2 := item_pauli_consistency (PB := PB) hM hfail W
  rw [BipartiteModel.xPovmDist] at h1
  have hterm : ∀ c : Content F m,
      ∑ o : F, M.swap.stateSqNorm (((PB (c.question hm (.point W))).map rdVal).op o
        - ((PB (c.question hm (.pauli W))).map (rdPauli (c.pt W))).op o)
      ≤ 2 * ∑ o : F, M.xSqNorm (((PA (c.question hm (.point W))).map rdVal).op o)
            (((PB (c.question hm (.point W))).map rdVal).op o)
        + 2 * ∑ o : F, M.xSqNorm (((PA (c.question hm (.point W))).map rdVal).op o)
            (((PB (c.question hm (.pauli W))).map (rdPauli (c.pt W))).op o) := by
    intro c
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun o _ => M.swap_stateSqNorm_sub_le _ _ _
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ univ) =>
    mul_le_mul_of_nonneg_left (hterm c)
      (by positivity : (0 : ℝ) ≤ (Fintype.card (Content F m) : ℝ)⁻¹)
  have hsplit : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
      (2 * ∑ o : F, M.xSqNorm (((PA (c.question hm (.point W))).map rdVal).op o)
          (((PB (c.question hm (.point W))).map rdVal).op o)
        + 2 * ∑ o : F, M.xSqNorm (((PA (c.question hm (.point W))).map rdVal).op o)
          (((PB (c.question hm (.pauli W))).map (rdPauli (c.pt W))).op o))
      = 2 * (∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
          ∑ o : F, M.xSqNorm (((PA (c.question hm (.point W))).map rdVal).op o)
            (((PB (c.question hm (.point W))).map rdVal).op o))
        + 2 * ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
          ∑ o : F, M.xSqNorm (((PA (c.question hm (.point W))).map rdVal).op o)
            (((PB (c.question hm (.pauli W))).map (rdPauli (c.pt W))).op o) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hsplit] at hsum
  linarith

end Bare

/-! ## The Pauli basis measurement, indexed by cube data -/

/-- The cube data a `(Pauli, W)` answer reports; zero on an ill-formatted answer. -/
def rdPauliVec : Answer F m d → Anc F m
  | .pauliAns h => h
  | _ => 0

/-- The low-degree reading at a point is the pairing of the cube data with the point's indicator
vector. -/
theorem rdPauli_eq_dotF (u : Point F m) (a : Answer F m d) :
    rdPauli u a = dotF (rdPauliVec a) (indVec u) := by
  cases a with
  | pauliAns h => rw [rdPauli, rdPauliVec, dotF_indVec]
  | val _ => simp [rdPauli, rdPauliVec, dotF]
  | apoly _ => simp [rdPauli, rdPauliVec, dotF]
  | dpoly _ => simp [rdPauli, rdPauliVec, dotF]
  | bit _ => simp [rdPauli, rdPauliVec, dotF]
  | bitPair _ => simp [rdPauli, rdPauliVec, dotF]
  | bitTriple _ => simp [rdPauli, rdPauliVec, dotF]

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
theorem dotF_add_left (a b v : Anc F m) : dotF (a + b) v = dotF a v + dotF b v := by
  simp only [dotF, Pi.add_apply, add_mul]
  exact Finset.sum_add_distrib

/-- **The ancilla's Weyl measurement**, whose outcomes are the cube data themselves: the
syndrome measurements are its coarse-grainings. -/
def weylPOVM (W : Bas) : POVM (Anc F m) (Anc F m) := synOfPOVM W id

theorem weylPOVM_mats (W : Bas) (e : Anc F m) :
    (((weylPOVM (F := F) (m := m) W).mats e).val) = proj (weylOf W) e := by
  rw [weylPOVM, synOfPOVM_mats, synOf]
  rw [show (univ.filter fun c : Anc F m => id c = e) = {e} from by ext c; simp [eq_comm],
    Finset.sum_singleton]

/-- The ancilla's Weyl measurement is projective. -/
theorem isPVM_weylPOVM (W : Bas) :
    IsPVM fun e => (((weylPOVM (F := F) (m := m) W).mats e).val) :=
  isPVM_synOfPOVM W id

/-- Every syndrome measurement is a coarse-graining of it. -/
theorem synOfPOVM_eq_map {C : Type*} [Fintype C] [DecidableEq C] (W : Bas) (φ : Anc F m → C) :
    synOfPOVM (F := F) (m := m) W φ = (weylPOVM W).map φ := by
  refine POVM.ext' fun o => ?_
  rw [POVM.map_mats, synOfPOVM_mats, synOf]
  exact Finset.sum_congr rfl fun e _ => (weylPOVM_mats W e).symm

section Hat

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [PartialOrder R]
  [StarOrderedRing R] [StarProper R]

/-- **The Pauli basis measurement convolved with the ancilla's Weyl measurement**: a POVM in the
register's matrices over the player's algebra, whose outcomes are cube data and which, crucially,
does not depend on any sampled point. -/
def hatPauli (P : Question F m → POVMIn (Answer F m d) R) (W : Bas) :
    POVMIn (Anc F m) (Matrix (Anc F m) (Anc F m) R) :=
  (kronIn ((P (.pauli W)).map rdPauliVec) (weylPOVM W) (isPVM_weylPOVM W)).map
    fun p => p.1 + p.2

/-- **Reading it at a point is the hatted Pauli basis measurement at that point.** The pairing is
additive, so coarse-graining commutes with the convolution. -/
theorem hatPauli_map (P : Question F m → POVMIn (Answer F m d) R) (W : Bas) (u : Point F m) :
    (hatPauli P W).map (fun k => dotF k (indVec u))
      = (kronIn ((P (.pauli W)).map (rdPauli u)) (synPOVM W u) (isPVM_synPOVM W u)).map
          fun p => p.1 + p.2 := by
  have hsplit : (hatPauli P W).map (fun k => dotF k (indVec u))
      = ((kronIn ((P (.pauli W)).map rdPauliVec) (weylPOVM W) (isPVM_weylPOVM W)).map
          (fun r : Anc F m × Anc F m => (dotF r.1 (indVec u), dotF r.2 (indVec u)))).map
          (fun q : F × F => q.1 + q.2) := by
    rw [hatPauli, POVMIn.map_map, POVMIn.map_map]
    congr 1
    funext p
    exact dotF_add_left p.1 p.2 (indVec u)
  have hY : ((P (.pauli W)).map rdPauliVec).map (fun k => dotF k (indVec u))
      = (P (.pauli W)).map (rdPauli u) := by
    rw [POVMIn.map_map, show (fun a => dotF (rdPauliVec a) (indVec u)) = rdPauli u from
      funext fun a => (rdPauli_eq_dotF u a).symm]
  have hP : (weylPOVM (F := F) (m := m) W).map (fun k => dotF k (indVec u)) = synPOVM W u := by
    rw [synPOVM, synOfPOVM_eq_map]
  have hQ : IsPVM fun k =>
      ((((weylPOVM (F := F) (m := m) W).map (fun k => dotF k (indVec u))).mats k).val) := by
    rw [hP]
    exact isPVM_synPOVM W u
  rw [hsplit, ← kronIn_map ((P (.pauli W)).map rdPauliVec) (weylPOVM W) (isPVM_weylPOVM W)
    (fun k => dotF k (indVec u)) (fun k => dotF k (indVec u)) hQ, hY,
    kronIn_congr _ hP hQ (isPVM_synPOVM W u)]

end Hat

/-! ## Substituting one family for another inside an agreement -/

section Substitute

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- **Cauchy--Schwarz for a Born probability** with a self-adjoint first factor. -/
theorem abs_bornProb_le (M : BipartiteModel 𝒞 𝒜 ℬ) {T : 𝒜} (hT : star T = T) (D : ℬ) :
    |M.bornProb T D| ≤ M.snorm (M.πA T) * M.snorm (M.πB D) := by
  have h := M.abs_qform_πA_mul_πB_le' T D
  rw [hT] at h
  exact h

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- **The substitution estimate.** Against a projective family of one player, an agreement with a
family of the other is bounded by the root of that family's total weight: the projective family's
own weights sum to one, so one Cauchy--Schwarz over the outcomes leaves only the other root. This
is what pays for replacing one measurement by another inside the helper's agreement. -/
theorem abs_sum_bornProb_le {C : Type*} [Fintype C] {M : BipartiteModel 𝒞 𝒜 ℬ}
    (hM : ‖M.ψ‖ = 1) {T : C → 𝒜} (hT : IsPVMIn T) (D : C → ℬ) :
    |∑ c, M.bornProb (T c) (D c)| ≤ Real.sqrt (∑ c, M.swap.stateSqNorm (D c)) := by
  have h1 : |∑ c, M.bornProb (T c) (D c)|
      ≤ ∑ c, M.snorm (M.πA (T c)) * M.snorm (M.πB (D c)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun c _ => abs_bornProb_le M (hT.star_eq c) (D c))
  have h3 : ∑ c, M.snorm (M.πA (T c)) ^ 2 = 1 := by
    have hc : ∀ c, M.snorm (M.πA (T c)) ^ 2 = M.bornProb (T c) 1 := fun c => by
      show M.stateSqNorm (T c) = _
      rw [M.stateSqNorm_eq_bornProb_one, hT.star_eq, hT.idem]
    rw [Finset.sum_congr rfl fun c (_ : c ∈ univ) => hc c, ← M.bornProb_sum_left,
      hT.sum_eq_one, M.bornProb_one_one hM]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun c => M.snorm (M.πA (T c))) (fun c => M.snorm (M.πB (D c)))
  rw [h3, Real.sqrt_one, one_mul] at h2
  exact h1.trans h2

end Substitute

/-! ## The same statement on the expanded state -/

section Expanded

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [PartialOrder R]
  [StarOrderedRing R] [StarProper R]

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- The convolution shape of a hatted point measurement: the party's own reading tensored with the
ancilla's syndrome measurement, summed along the sum of outcomes. -/
theorem hatPtPOVM_mats_eq_conv (P : Question F m → POVMIn (Answer F m d) R) (W : Bas)
    (u : Point F m) (a : F) :
    (hatPtPOVM P W u).op a
      = conv (fun o => ((P (.point W u)).map rdVal).op o)
        (fun b => (((synPOVM W u).mats b).val)) a :=
  POVMIn.map_op _ _ _

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- The same shape for the Pauli basis answer read at the point. -/
theorem hatPauliPOVM_mats_eq_conv (P : Question F m → POVMIn (Answer F m d) R) (W : Bas)
    (u : Point F m) (a : F) :
    ((kronIn ((P (.pauli W)).map (rdPauli u)) (synPOVM W u) (isPVM_synPOVM W u)).map
        fun p => p.1 + p.2).op a
      = conv (fun o => ((P (.pauli W)).map (rdPauli u)).op o)
        (fun b => (((synPOVM W u).mats b).val)) a :=
  POVMIn.map_op _ _ _

end Expanded

variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {PA : Question F m → POVMIn (Answer F m d) 𝒜} {PB : Question F m → POVMIn (Answer F m d) ℬ}
  {ε : ℝ}

/-- **The same-party closeness, on the expanded state.** The hatted point measurement and the
hatted Pauli basis reading differ, on Bob's side of the register model, by what the bare
measurements differ by: the shared register factor drops out exactly, so the constant is
unchanged. -/
theorem sum_normSq_hat_point_sub_pauli_le [StarModule ℂ ℬ] [StarProper ℬ] (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (W : Bas) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ a : F, (M.reg (Anc F m)).swap.stateSqNorm ((hatPtPOVM PB W (c.pt W)).op a
          - ((kronIn ((PB (.pauli W)).map (rdPauli (c.pt W))) (synPOVM W (c.pt W))
              (isPVM_synPOVM W (c.pt W))).map fun p => p.1 + p.2).op a)
      ≤ 688 * ε := by
  have hbare := sum_normSq_point_sub_pauli_le (PB := PB) hM hfail W
  have hterm : ∀ c : Content F m,
      ∑ a : F, (M.reg (Anc F m)).swap.stateSqNorm ((hatPtPOVM PB W (c.pt W)).op a
        - ((kronIn ((PB (.pauli W)).map (rdPauli (c.pt W))) (synPOVM W (c.pt W))
            (isPVM_synPOVM W (c.pt W))).map fun p => p.1 + p.2).op a)
      = ∑ a : F, M.swap.stateSqNorm (((PB (.point W (c.pt W))).map rdVal).op a
          - ((PB (.pauli W)).map (rdPauli (c.pt W))).op a) := by
    intro c
    have hconv : ∀ a : F,
        (hatPtPOVM PB W (c.pt W)).op a
          - ((kronIn ((PB (.pauli W)).map (rdPauli (c.pt W))) (synPOVM W (c.pt W))
            (isPVM_synPOVM W (c.pt W))).map fun p => p.1 + p.2).op a
        = conv (fun o => ((PB (.point W (c.pt W))).map rdVal).op o
            - ((PB (.pauli W)).map (rdPauli (c.pt W))).op o)
          (fun b => (((synPOVM W (c.pt W)).mats b).val)) a := by
      intro a
      rw [hatPtPOVM_mats_eq_conv, hatPauliPOVM_mats_eq_conv, conv, conv, conv,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => smulKron_sub_left _ _ _
    simp only [hconv]
    exact sum_normSq_stateVecB_conv_eq M Introspection.registerEPR_norm _ (isPVM_synOfPOVM W _)
  rw [Finset.sum_congr rfl fun c (_ : c ∈ univ) => by rw [hterm c]]
  exact hbare

end MIPRE.QLD

end

end


