-- Prove2me | Definitions.hex_0a.hex_d6.Def_NCTBatch136
-- name    : NCTBatch136
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:33:17.614002+00:00
-- url     : https://prove2.me/theorems/0ad68321-ca65-5219-8b26-1cd5c0e1d548
-- title:
--   Removing types while retaining the honest permutation strategy
-- statement:
--   A typed presentation induces a presentation of the untyped game. The signed permutation strategy transports through the change of layout, preserving the constraints required by completeness.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Intro/Bits.lean
--   Companion modules in the same revision include MIPRE.Tailored.Intro.Presentation, MIPRE.Tailored.Intro.Closure.

import Definitions.hex_ac.hex_a4.Def_NCTBatch126
import Definitions.hex_58.hex_3c.Def_NCTBatch112
import Definitions.hex_13.hex_38.Def_NCTSof03
import Definitions.hex_71.hex_3f.Def_NCTBatch055
import Definitions.hex_69.hex_6a.Def_NCTBatch034
import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_00.hex_7f.Def_NCTBatch099

/- MIPRE.Tailored.Intro.Presentation -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Presenting a detyped game by a detyped tailored game

The two transports of `MIPRE.Tailored.Intro.Transport` and the two reductions to the edges of
`MIPRE.Tailored.Detyping`, put together: for a game `H` on detyped questions whose predicate
calls a typed predicate `Dt` on the edges and accepts off them (the shape of every verifier this
repository detypes, `CL.Detyping.accepts`), and typed tailored data `D`,

* `valStar_presented_le`: if on every edge a pair the typed data accepts decodes to one `Dt`
  accepts, then `val*` of the detyped tailored game is at most that of `H`;
* `hasPerfectZPC_presented`: if on every edge an accepted pair of encodable answers encodes to
  one the typed data accepts, with the typed lengths, then a perfect PCC strategy of `H` charging
  only encodable answers, whose bit observables along the encoding are signed permutations
  diagonal at the readable bits, gives a perfect permutation strategy of the detyped tailored
  game.
-/

namespace MIPRE.Tailored

open Cost MIPRE.CL MIPRE.CL.Detyping Classical

/-- A list as a vector of a given length, padded with `false`. -/
def vecOf (n : ℕ) (l : BitStr) : Fin n → Bool := fun i => l.getD i false

theorem ofFn_vecOf {n : ℕ} {l : BitStr} (h : l.length = n) : List.ofFn (vecOf n l) = l := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [vecOf, h2]

variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
  (E : T → T → Prop) [DecidableRel E] {B : ℕ}
  (H : Game (Coord T ι → ZMod 2) (Coord T ι → ZMod 2) (Verifier.Answers B) (Verifier.Answers B))
  (Dt : Question T ι → Question T ι → Verifier.Answers B → Verifier.Answers B → Bool)
  (hH : ∀ x y a b, H.D x y a b = Detyping.accepts E Dt x y a b)
  (D : TypedData T ι)

/-- The detyped tailored game, on the question distribution of `H`. -/
noncomputable abbrev presented : TailoredGame (Coord T ι → ZMod 2) :=
  D.detype E H.μ H.μ_nonneg H.μ_sum_one

include hH in
/-- **Soundness of the presentation.** -/
theorem valStar_presented_le (decT : Question T ι → BitStr → Verifier.Answers B)
    (a₀ : Verifier.Answers B)
    (h : ∀ u v a b, E u.1 v.1 → D.Accepts u v a b → Dt u v (decT u a) (decT v b) = true) :
    (presented E H D).valStar ≤ quantumValue H :=
  valStar_le_of_dec _ H (fun x a => TypedData.decD E decT a₀ x a.1) (fun _ _ => rfl)
    fun x y a b hab => by
      rw [hH]
      exact D.detype_accepts_dec E Dt decT a₀ h x y a.1 b.1 hab

variable (encT : Question T ι → Verifier.Answers B → BitStr)
  (okT : Question T ι → Verifier.Answers B → Prop) (a₀ : Verifier.Answers B)

/-- The encodable answers at a detyped question: the typed ones at a decodable view, and `a₀`
elsewhere. -/
def okD (x : Coord T ι → ZMod 2) (a : Verifier.Answers B) : Prop :=
  (∀ t, typeOf E x = some t → okT (t, pull .inr x) a) ∧ (typeOf E x = none → a = a₀)

/-- The encoding at a detyped question, as a vector of the question's length. -/
noncomputable def encV (x : Coord T ι → ZMod 2) (a : Verifier.Answers B) :
    Fin ((presented E H D).len x) → Bool :=
  vecOf _ (TypedData.encD E encT x a)

variable {encT okT}

theorem length_encD_of_okD (hlen : ∀ u a, okT u a → (encT u a).length = D.lenR u.1 + D.lenL u.1)
    {x : Coord T ι → ZMod 2} {a : Verifier.Answers B} (ha : okD E okT a₀ x a) :
    (TypedData.encD E encT x a).length = (presented E H D).len x := by
  unfold TypedData.encD TailoredGame.len
  cases hx : typeOf E x with
  | none => simp [TypedData.detype, hx]
  | some t => simp [TypedData.detype, hx, hlen _ _ (ha.1 t hx)]

include hH in
/-- **Completeness of the presentation.** -/
theorem hasPerfectZPC_presented
    (hlen : ∀ u a, okT u a → (encT u a).length = D.lenR u.1 + D.lenL u.1)
    (h : ∀ u v a b, E u.1 v.1 → okT u a → okT v b → Dt u v a b = true →
      D.Accepts u v (encT u a) (encT v b))
    (S : SyncStrategy H.doubled) (hS : S.IsPCC) (hval : S.value = 1)
    (hsupp : ∀ p a, ¬okD E okT a₀ p.2 a → S.P.M p a = 0)
    (hperm : ∀ p i, IsSignedPerm (encObs (S.P.M p) (encV E H D encT p.2) i))
    (hdiag : ∀ p (i : Fin ((presented E H D).len p.2)), i.val < (presented E H D).lenR p.2 →
      (encObs (S.P.M p) (encV E H D encT p.2) i).IsDiag) :
    (presented E H D).doubled.HasPerfectZPC := by
  refine hasPerfectZPC_of_sync (presented E H D) H (encV E H D encT) (okD E okT a₀) S hS hperm
    hdiag (fun _ _ => rfl) hval hsupp ?_
  intro x y a b ha hb hab
  rw [encV, encV, ofFn_vecOf (length_encD_of_okD E H D a₀ hlen ha),
    ofFn_vecOf (length_encD_of_okD E H D a₀ hlen hb)]
  rw [hH] at hab
  exact D.detype_accepts_enc E Dt encT okT hlen h x y a b ha.1 hb.1 hab

end MIPRE.Tailored

end

/- MIPRE.Tailored.Intro.Closure -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Signed permutations built by the honest introspection strategy

Phase 3 of `planning/aldous-lyons-track.md` (issue #281) shows that the honest strategy of the
introspection verifier is a ZPC strategy: all its observables are signed permutation matrices,
the readable ones diagonal. The strategy is assembled from Weyl operators and classical
read-outs, so the closure lemmas are:

* `isSignedPerm_wX`, `isSignedPerm_wZ`, `isDiag_wZ`: the shift `wX a` is a permutation matrix,
  the phase `wZ b` a `±1` diagonal;
* `isSignedPerm_blockDiag`: a block-diagonal matrix with signed-permutation blocks is one;
* `isSignedPerm_controlled`: so is a controlled sum `∑_z readout f z ⊗ U z`, the operator
  applying `U (f i)` on the second factor when the first is in the basis state `i`;
  `isDiag_controlled` when the blocks are diagonal.
-/

namespace MIPRE.Tailored

open Matrix Finset MIPRE.Weyl
open scoped Kronecker

set_option linter.unusedSectionVars false

/-! ## Signs -/

/-- The sign of an element of `ZMod 2` is the sign of its bit. -/
theorem sgn_eq_bitSign (x : ZMod 2) : sgn x = bitSign (decide (x = 1)) := by
  fin_cases x <;> rfl

/-! ## Weyl operators -/

section Weyl

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The shift `wX a` is the permutation matrix of the translation by `a`. -/
theorem wX_eq_signedPermMatrix (a : n → F) :
    wX a = signedPermMatrix (Equiv.addRight a) (fun _ => false) := by
  ext i j
  simp [wX, signedPermMatrix, bitSign, eq_comm]

theorem isSignedPerm_wX (a : n → F) : IsSignedPerm (wX a) :=
  ⟨_, _, wX_eq_signedPermMatrix a⟩

/-- The phase `wZ b` is a `±1` diagonal. -/
theorem wZ_eq_diagonal_bitSign (b : n → F) :
    wZ b = diagonal fun i => bitSign (decide (trDot b i = 1)) := by
  simp only [wZ, sgn_eq_bitSign]

theorem isSignedPerm_wZ (b : n → F) : IsSignedPerm (wZ b) := by
  rw [wZ_eq_diagonal_bitSign]
  exact IsSignedPerm.diagonal _

theorem isDiag_wZ (b : n → F) : (wZ b).IsDiag := by
  rw [wZ_eq_diagonal_bitSign]
  exact isDiag_diagonal _

/-! ### Linear data processing

Paper II, Corollary II:2938 (`cor:linear_data_processed_PVM_is_ZPC_and_left_multiplication`),
in the form the honest strategy uses it: an `F₂`-linear bit `φ` of the outcome of the
eigenbasis measurement of a Weyl family `w` has observable `w c`, where `c` represents `φ`
through the trace form. Every `F₂`-linear functional is such a `trDot · c`
(`exists_trDotL_eq`), since the trace form is nondegenerate. -/

/-- The trace form as a linear map to the dual. -/
noncomputable def trDotDual : (n → F) →ₗ[ZMod 2] Module.Dual (ZMod 2) (n → F) where
  toFun := trDotL
  map_add' c c' := by
    ext a
    simp [trDot_add_right]
  map_smul' r c := by
    ext a
    rcases (show r = 0 ∨ r = 1 from by revert r; decide) with rfl | rfl <;> simp

/-- **The trace form is nondegenerate**: every `F₂`-linear functional on `F_q^n` is
`trDot · c` for some `c`. -/
theorem exists_trDotL_eq (φ : Module.Dual (ZMod 2) (n → F)) : ∃ c : n → F, trDotL c = φ := by
  have : Module.Finite (ZMod 2) (n → F) := Module.Finite.of_finite
  have hinj : Function.Injective (trDotDual (F := F) (n := n)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    exact trDotL_ne_zero hne hc
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm |>.mp hinj) φ

/-- **The observable of the bit `trDot · c` of the eigenbasis measurement of `w` is `w c`.** -/
theorem encObs_proj_trDot (w : (n → F) → Matrix (n → F) (n → F) ℂ) {k : ℕ} (c : Fin k → n → F)
    (i : Fin k) :
    encObs (proj w) (fun e j => decide (trDot e (c j) = 1)) i = w (c i) := by
  rw [eq_sum_proj (w := w) (c i), encObs, pvmObs]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sgn_eq_bitSign, trDot_comm]

/-- **Linear data processing** (II:2938): the observable of an `F₂`-linear bit of the outcome
of the eigenbasis measurement of `w` is an operator of the family. -/
theorem exists_encObs_proj_linear (w : (n → F) → Matrix (n → F) (n → F) ℂ) {k : ℕ}
    (φ : Fin k → Module.Dual (ZMod 2) (n → F)) (i : Fin k) :
    ∃ c : n → F, encObs (proj w) (fun e j => decide (φ j e = 1)) i = w c := by
  choose c hc using fun j => exists_trDotL_eq (φ j)
  refine ⟨c i, ?_⟩
  rw [← encObs_proj_trDot w c i]
  congr 1
  funext e j
  rw [← hc j, trDotL_apply]

/-- The `X`-basis measurement's linear bits are permutation matrices. -/
theorem isSignedPerm_encObs_xProj {k : ℕ} (φ : Fin k → Module.Dual (ZMod 2) (n → F))
    (i : Fin k) : IsSignedPerm (encObs (xProj (F := F) (n := n)) (fun e j => decide (φ j e = 1)) i) := by
  obtain ⟨c, hc⟩ := exists_encObs_proj_linear wX φ i
  rw [show (xProj (F := F) (n := n)) = proj wX from rfl, hc]
  exact isSignedPerm_wX c

/-- The `Z`-basis measurement's bits, linear or not, are `±1` diagonals. -/
theorem isSignedPerm_encObs_zProj {k : ℕ} (enc : (n → F) → Fin k → Bool) (i : Fin k) :
    IsSignedPerm (encObs (zProj (F := F) (n := n)) enc i) ∧
      (encObs (zProj (F := F) (n := n)) enc i).IsDiag := by
  have : encObs (zProj (F := F) (n := n)) enc i = diagonal fun e => bitSign (enc e i) := by
    rw [encObs, pvmObs]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, zProj, diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [this]
  exact ⟨IsSignedPerm.diagonal _, isDiag_diagonal _⟩

end Weyl

/-! ## Block-diagonal and controlled sums -/

section Blocks

variable {Ω Ω' : Type*} [DecidableEq Ω] [DecidableEq Ω']

/-- The block-diagonal matrix with blocks `V i`. -/
def blockDiag (V : Ω → Matrix Ω' Ω' ℂ) : Matrix (Ω × Ω') (Ω × Ω') ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then V p.1 p.2 q.2 else 0

/-- **A block-diagonal matrix with signed-permutation blocks is a signed permutation.** -/
theorem isSignedPerm_blockDiag (V : Ω → Matrix Ω' Ω' ℂ) (hV : ∀ i, IsSignedPerm (V i)) :
    IsSignedPerm (blockDiag V) := by
  choose σ s hσ using hV
  refine ⟨Equiv.prodShear (Equiv.refl Ω) σ, fun q => s q.1 q.2, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockDiag, of_apply, signedPermMatrix, Equiv.prodShear_apply, Equiv.refl_apply,
    Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    rw [hσ i]
    simp [signedPermMatrix]
  · simp [hij, Ne.symm hij]

theorem isDiag_blockDiag (V : Ω → Matrix Ω' Ω' ℂ) (hV : ∀ i, (V i).IsDiag) :
    (blockDiag V).IsDiag := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hne
  simp only [blockDiag, of_apply]
  by_cases hij : i = j
  · subst hij
    have hab : a ≠ b := fun h => hne (by rw [h])
    simp [hV i hab]
  · simp [hij]

variable [Fintype Ω] {K : Type*} [Fintype K] [DecidableEq K]

/-- A controlled sum is block diagonal. -/
theorem controlled_eq_blockDiag (f : Ω → K) (U : K → Matrix Ω' Ω' ℂ) :
    ∑ z, Introspection.readout f z ⊗ₖ U z = blockDiag fun i => U (f i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Introspection.readout, diagonal_apply,
    blockDiag, of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- **A controlled sum of signed permutations is a signed permutation.** -/
theorem isSignedPerm_controlled (f : Ω → K) (U : K → Matrix Ω' Ω' ℂ)
    (hU : ∀ z, IsSignedPerm (U z)) : IsSignedPerm (∑ z, Introspection.readout f z ⊗ₖ U z) := by
  rw [controlled_eq_blockDiag]
  exact isSignedPerm_blockDiag _ fun i => hU (f i)

theorem isDiag_controlled (f : Ω → K) (U : K → Matrix Ω' Ω' ℂ) (hU : ∀ z, (U z).IsDiag) :
    (∑ z, Introspection.readout f z ⊗ₖ U z).IsDiag := by
  rw [controlled_eq_blockDiag]
  exact isDiag_blockDiag _ fun i => hU (f i)

/-- **The bit observables of a controlled measurement are controlled bit observables**: if the
measurement is `readout f z ⊗ Q z a` at the outcome `(z, a)`, the observable of a bit is the
controlled sum of the bit observables of the `Q z`. -/
theorem encObs_controlled [Fintype Ω'] {Λ : Type*} [Fintype Λ] {k : ℕ}
    (f : Ω → K) (Q : K → Λ → Matrix Ω' Ω' ℂ) (enc : K × Λ → Fin k → Bool) (i : Fin k) :
    encObs (fun za : K × Λ => Introspection.readout f za.1 ⊗ₖ Q za.1 za.2) enc i =
      ∑ z, Introspection.readout f z ⊗ₖ encObs (Q z) (fun a => enc (z, a)) i := by
  rw [encObs, pvmObs, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  ext ⟨u, u'⟩ ⟨v, v'⟩
  simp [encObs, pvmObs, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

end Blocks

/-! ## Relabellings and ancillas -/

section Relabel

variable {Ω Ω' : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']
variable {Λ : Type*} [Fintype Λ] {k : ℕ}

/-- Bit observables commute with a relabelling of the space. -/
theorem encObs_submatrix (P : Λ → Matrix Ω Ω ℂ) (e : Ω' → Ω) (enc : Λ → Fin k → Bool)
    (i : Fin k) :
    encObs (fun a => (P a).submatrix e e) enc i = (encObs P enc i).submatrix e e := by
  ext u v
  simp [encObs, pvmObs, Matrix.sum_apply]

/-- Bit observables commute with adding an ancilla on which the measurement is the identity. -/
theorem encObs_kronecker_one (P : Λ → Matrix Ω Ω ℂ) (enc : Λ → Fin k → Bool) (i : Fin k) :
    encObs (fun a => P a ⊗ₖ (1 : Matrix Ω' Ω' ℂ)) enc i = encObs P enc i ⊗ₖ 1 := by
  ext u v
  simp [encObs, pvmObs, Matrix.sum_apply, Finset.sum_mul, mul_assoc]

theorem IsSignedPerm.kronecker_one {M : Matrix Ω Ω ℂ} (hM : IsSignedPerm M) :
    IsSignedPerm (M ⊗ₖ (1 : Matrix Ω' Ω' ℂ)) :=
  hM.kronecker IsSignedPerm.one

theorem IsSignedPerm.submatrix_equiv {M : Matrix Ω Ω ℂ} (hM : IsSignedPerm M) (e : Ω' ≃ Ω) :
    IsSignedPerm (M.submatrix e e) := by
  simpa [Matrix.reindex_apply] using hM.reindex e.symm

theorem isDiag_submatrix_equiv {M : Matrix Ω Ω ℂ} (hM : M.IsDiag) (e : Ω' ≃ Ω) :
    (M.submatrix e e).IsDiag :=
  hM.submatrix e.injective

theorem isDiag_kronecker_one {M : Matrix Ω Ω ℂ} (hM : M.IsDiag) :
    (M ⊗ₖ (1 : Matrix Ω' Ω' ℂ)).IsDiag :=
  hM.kronecker isDiag_one

end Relabel

end MIPRE.Tailored

end

/- MIPRE.Tailored.Intro.Bits -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The observable of one bit of an outcome

Phase 3c of `planning/aldous-lyons-track.md` (issue #281) computes, question by question, the
bit observables `encObs P enc i` of the honest strategy of the introspection verifier. Each is
the observable of one Boolean function of the outcome, `bitObs P f = ∑_λ (-1)^{f λ} P_λ`, and the
computation goes through the constructions the honest strategy is assembled from:

* `bitObs_congr`: only the outcomes with a nonzero projection matter;
* `bitObs_merge`, `bitObs_fibSum`, `bitObs_extend`, `bitObs_submatrix`, `bitObs_kronecker_one`:
  coarse-graining, zero extension, relabelling and an ancilla act on the bit function;
* `bitObs_const`, `bitObs_xor`: a constant bit is `±1`, and the observable of an exclusive or is
  the product;
* `bitObs_mul_fst`, `bitObs_mul_snd`: a bit of one factor of a joint measurement;
* `bitObs_kronecker`: a bit of an adaptive tensor `P a ⊗ Q a b` is controlled by `P`;
* `bitObs_readout`: a bit of a classical read-out is a `±1` diagonal.

`IsZBit P f` (a signed permutation, diagonal) and `IsXBit P f` (a signed permutation) are the two
properties the ZPC strategy needs of a readable and of a linear bit.
-/

namespace MIPRE.Tailored

open Finset Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false

section General

variable {R : Type*} [Ring R] [Algebra ℂ R] {Λ : Type*} [Fintype Λ]

/-- The observable of the bit `f` of the outcome of `P`: `∑_λ (-1)^{f λ} P_λ`. -/
noncomputable def bitObs (P : Λ → R) (f : Λ → Bool) : R := pvmObs P fun l => bitSign (f l)

theorem encObs_eq_bitObs (P : Λ → R) {k : ℕ} (enc : Λ → Fin k → Bool) (i : Fin k) :
    encObs P enc i = bitObs P fun l => enc l i := rfl

/-- **Only the outcomes with a nonzero projection matter.** -/
theorem bitObs_congr {P : Λ → R} {f g : Λ → Bool} (h : ∀ l, P l ≠ 0 → f l = g l) :
    bitObs P f = bitObs P g := by
  unfold bitObs pvmObs
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : P l = 0
  · simp [hl]
  · dsimp only
    rw [h l hl]

theorem bitObs_merge {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] (P : Λ → R) (φ : Λ → Λ')
    (f : Λ' → Bool) :
    bitObs (fun b => ∑ a ∈ univ.filter fun a => φ a = b, P a) f = bitObs P (f ∘ φ) :=
  encObs_merge P φ (fun b (_ : Fin 1) => f b) 0

theorem bitObs_extend {Λ' : Type*} [Fintype Λ'] (P : Λ → R) {ι : Λ → Λ'}
    (hι : Function.Injective ι) (f : Λ' → Bool) :
    bitObs (Function.extend ι P 0) f = bitObs P (f ∘ ι) :=
  encObs_extend P hι (fun b (_ : Fin 1) => f b) 0

theorem bitObs_comp_equiv {Λ' : Type*} [Fintype Λ'] (P : Λ → R) (e : Λ' ≃ Λ) (f : Λ → Bool) :
    bitObs (fun b => P (e b)) (f ∘ e) = bitObs P f := by
  unfold bitObs pvmObs
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem bitObs_comp_equiv' {Λ' : Type*} [Fintype Λ'] (P : Λ → R) (e : Λ' ≃ Λ)
    (f : Λ' → Bool) : bitObs (fun b => P (e b)) f = bitObs P (f ∘ e.symm) := by
  rw [← bitObs_comp_equiv P e (f ∘ e.symm)]
  congr 1
  funext b
  simp

variable [StarRing R] {P : Λ → R}

theorem bitObs_const (hP : IsPVMIn P) (c : Bool) : bitObs P (fun _ => c) = bitSign c • 1 :=
  hP.pvmObs_const _

/-- **The observable of an exclusive or is the product.** -/
theorem bitObs_xor (hP : IsPVMIn P) (f g : Λ → Bool) :
    bitObs P (fun l => xor (f l) (g l)) = bitObs P f * bitObs P g := by
  unfold bitObs
  rw [hP.pvmObs_mul]
  congr 1
  funext l
  simp [bitSign_xor]

end General

section Matrix

variable {Ω Ω' : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']
variable {Λ : Type*} [Fintype Λ]

theorem fibSum_eq_merge {Λ' : Type*} [DecidableEq Λ'] (P : Λ → Matrix Ω Ω ℂ) (φ : Λ → Λ') :
    fibSum P φ = fun b => ∑ a ∈ univ.filter fun a => φ a = b, P a := rfl

theorem bitObs_fibSum {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] (P : Λ → Matrix Ω Ω ℂ)
    (φ : Λ → Λ') (f : Λ' → Bool) : bitObs (fibSum P φ) f = bitObs P (f ∘ φ) :=
  bitObs_merge P φ f

theorem bitObs_submatrix (P : Λ → Matrix Ω Ω ℂ) (e : Ω' → Ω) (f : Λ → Bool) :
    bitObs (fun a => (P a).submatrix e e) f = (bitObs P f).submatrix e e :=
  encObs_submatrix P e (fun a (_ : Fin 1) => f a) 0

theorem bitObs_kronecker_one (P : Λ → Matrix Ω Ω ℂ) (f : Λ → Bool) :
    bitObs (fun a => P a ⊗ₖ (1 : Matrix Ω' Ω' ℂ)) f = bitObs P f ⊗ₖ 1 :=
  encObs_kronecker_one P (fun a (_ : Fin 1) => f a) 0

theorem bitObs_zero (f : Λ → Bool) : bitObs (fun _ : Λ => (0 : Matrix Ω Ω ℂ)) f = 0 := by
  simp [bitObs, pvmObs]

theorem bitObs_add_kronecker {A B : Type*} [Fintype A] [Fintype B] (P : A → Matrix Ω Ω ℂ)
    (Q : A → B → Matrix Ω' Ω' ℂ) (f : A × B → Bool) :
    bitObs (fun ab : A × B => P ab.1 ⊗ₖ Q ab.1 ab.2) f =
      ∑ a, P a ⊗ₖ bitObs (Q a) fun b => f (a, b) := by
  unfold bitObs pvmObs
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  ext ⟨u, u'⟩ ⟨v, v'⟩
  simp [Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

/-- **A bit of one factor of a joint measurement**, the other factor summing to one. -/
theorem bitObs_mul_fst {A B : Type*} [Fintype A] [Fintype B] (P : A → Matrix Ω Ω ℂ)
    (Q : B → Matrix Ω Ω ℂ) (hQ : ∑ b, Q b = 1) (f : A → Bool) :
    bitObs (fun ab : A × B => P ab.1 * Q ab.2) (fun ab => f ab.1) = bitObs P f := by
  unfold bitObs pvmObs
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.smul_sum, ← Finset.mul_sum, hQ, mul_one]

theorem bitObs_mul_snd {A B : Type*} [Fintype A] [Fintype B] (P : A → Matrix Ω Ω ℂ)
    (Q : B → Matrix Ω Ω ℂ) (hP : ∑ a, P a = 1) (f : B → Bool) :
    bitObs (fun ab : A × B => P ab.1 * Q ab.2) (fun ab => f ab.2) = bitObs Q f := by
  unfold bitObs pvmObs
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [← Finset.smul_sum, ← Finset.sum_mul, hP, one_mul]

/-- A bit of a classical read-out is a `±1` diagonal. -/
theorem bitObs_readout {K : Type*} [Fintype K] [DecidableEq K] (φ : Ω → K) (f : K → Bool) :
    bitObs (Introspection.readout φ) f = diagonal fun i => bitSign (f (φ i)) := by
  ext i j
  simp only [bitObs, pvmObs, Matrix.sum_apply, Matrix.smul_apply, Introspection.readout,
    diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-! ### The two properties of a bit -/

/-- A readable bit: its observable is a diagonal signed permutation. -/
def IsZBit (P : Λ → Matrix Ω Ω ℂ) (f : Λ → Bool) : Prop :=
  IsSignedPerm (bitObs P f) ∧ (bitObs P f).IsDiag

/-- A linear bit: its observable is a signed permutation. -/
def IsXBit (P : Λ → Matrix Ω Ω ℂ) (f : Λ → Bool) : Prop := IsSignedPerm (bitObs P f)

theorem IsZBit.isXBit {P : Λ → Matrix Ω Ω ℂ} {f : Λ → Bool} (h : IsZBit P f) : IsXBit P f :=
  h.1

theorem isSignedPerm_bitSign_smul_one (c : Bool) :
    IsSignedPerm (bitSign c • (1 : Matrix Ω Ω ℂ)) := by
  cases c
  · simpa [bitSign] using (IsSignedPerm.one : IsSignedPerm (1 : Matrix Ω Ω ℂ))
  · simpa [bitSign] using (IsSignedPerm.neg_one : IsSignedPerm (-1 : Matrix Ω Ω ℂ))

theorem isDiag_bitSign_smul_one (c : Bool) : (bitSign c • (1 : Matrix Ω Ω ℂ)).IsDiag :=
  (isDiag_one).smul _

theorem isZBit_const {P : Λ → Matrix Ω Ω ℂ} (hP : IsPVMIn P) (c : Bool) :
    IsZBit P fun _ => c := by
  unfold IsZBit
  rw [bitObs_const hP]
  exact ⟨isSignedPerm_bitSign_smul_one c, isDiag_bitSign_smul_one c⟩

theorem isZBit_readout {K : Type*} [Fintype K] [DecidableEq K] (φ : Ω → K) (f : K → Bool) :
    IsZBit (Introspection.readout φ) f := by
  unfold IsZBit
  rw [bitObs_readout]
  exact ⟨IsSignedPerm.diagonal _, isDiag_diagonal _⟩

theorem IsZBit.congr {P : Λ → Matrix Ω Ω ℂ} {f g : Λ → Bool} (h : IsZBit P f)
    (hfg : ∀ l, P l ≠ 0 → f l = g l) : IsZBit P g := by
  unfold IsZBit at *
  rwa [← bitObs_congr hfg]

theorem IsXBit.congr {P : Λ → Matrix Ω Ω ℂ} {f g : Λ → Bool} (h : IsXBit P f)
    (hfg : ∀ l, P l ≠ 0 → f l = g l) : IsXBit P g := by
  unfold IsXBit at *
  rwa [← bitObs_congr hfg]

theorem IsXBit.xor {P : Λ → Matrix Ω Ω ℂ} (hP : IsPVMIn P) {f g : Λ → Bool} (hf : IsXBit P f)
    (hg : IsXBit P g) : IsXBit P fun l => Bool.xor (f l) (g l) := by
  unfold IsXBit at *
  rw [bitObs_xor hP]
  exact hf.mul hg

theorem IsZBit.xor {P : Λ → Matrix Ω Ω ℂ} (hP : IsPVMIn P) {f g : Λ → Bool} (hf : IsZBit P f)
    (hg : IsZBit P g) : IsZBit P fun l => Bool.xor (f l) (g l) := by
  unfold IsZBit at *
  rw [bitObs_xor hP]
  exact ⟨hf.1.mul hg.1, isDiag_mul hf.2 hg.2⟩

theorem isZBit_merge_iff {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] (P : Λ → Matrix Ω Ω ℂ)
    (φ : Λ → Λ') (f : Λ' → Bool) :
    IsZBit (fun b => ∑ a ∈ univ.filter fun a => φ a = b, P a) f ↔ IsZBit P (f ∘ φ) := by
  unfold IsZBit
  rw [bitObs_merge]

theorem isXBit_merge_iff {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] (P : Λ → Matrix Ω Ω ℂ)
    (φ : Λ → Λ') (f : Λ' → Bool) :
    IsXBit (fun b => ∑ a ∈ univ.filter fun a => φ a = b, P a) f ↔ IsXBit P (f ∘ φ) := by
  unfold IsXBit
  rw [bitObs_merge]

theorem IsZBit.submatrix_equiv {P : Λ → Matrix Ω Ω ℂ} {f : Λ → Bool} (h : IsZBit P f)
    (e : Ω' ≃ Ω) : IsZBit (fun a => (P a).submatrix e e) f := by
  unfold IsZBit at *
  rw [bitObs_submatrix]
  exact ⟨h.1.submatrix_equiv e, isDiag_submatrix_equiv h.2 e⟩

theorem IsXBit.submatrix_equiv {P : Λ → Matrix Ω Ω ℂ} {f : Λ → Bool} (h : IsXBit P f)
    (e : Ω' ≃ Ω) : IsXBit (fun a => (P a).submatrix e e) f := by
  unfold IsXBit at *
  rw [bitObs_submatrix]
  exact h.submatrix_equiv e

theorem IsZBit.kronecker_one {P : Λ → Matrix Ω Ω ℂ} {f : Λ → Bool} (h : IsZBit P f) :
    IsZBit (fun a => P a ⊗ₖ (1 : Matrix Ω' Ω' ℂ)) f := by
  unfold IsZBit at *
  rw [bitObs_kronecker_one]
  exact ⟨h.1.kronecker_one, isDiag_kronecker_one h.2⟩

theorem IsXBit.kronecker_one {P : Λ → Matrix Ω Ω ℂ} {f : Λ → Bool} (h : IsXBit P f) :
    IsXBit (fun a => P a ⊗ₖ (1 : Matrix Ω' Ω' ℂ)) f := by
  unfold IsXBit at *
  rw [bitObs_kronecker_one]
  exact h.kronecker_one

/-- **A bit controlled by a classical read-out**: if the measurement is `readout φ z ⊗ Q z a`
at `(z, a)`, the bit is a signed permutation when each `Q z`'s is. -/
theorem isXBit_controlled {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A]
    (φ : Ω → K) (Q : K → A → Matrix Ω' Ω' ℂ) (f : K × A → Bool)
    (h : ∀ z, IsXBit (Q z) fun a => f (z, a)) :
    IsXBit (fun za : K × A => Introspection.readout φ za.1 ⊗ₖ Q za.1 za.2) f := by
  unfold IsXBit at *
  rw [bitObs_add_kronecker]
  exact isSignedPerm_controlled φ _ h

theorem isZBit_controlled {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A]
    (φ : Ω → K) (Q : K → A → Matrix Ω' Ω' ℂ) (f : K × A → Bool)
    (h : ∀ z, IsZBit (Q z) fun a => f (z, a)) :
    IsZBit (fun za : K × A => Introspection.readout φ za.1 ⊗ₖ Q za.1 za.2) f := by
  unfold IsZBit at *
  rw [bitObs_add_kronecker]
  exact ⟨isSignedPerm_controlled φ _ fun z => (h z).1,
    isDiag_controlled φ _ fun z => (h z).2⟩

end Matrix

end MIPRE.Tailored

end


