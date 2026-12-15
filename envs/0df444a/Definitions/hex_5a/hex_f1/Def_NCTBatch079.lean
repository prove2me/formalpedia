-- Prove2me | Definitions.hex_5a.hex_f1.Def_NCTBatch079
-- name    : NCTBatch079
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:23:24.80868+00:00
-- url     : https://prove2.me/theorems/5af1cf3a-7028-5c75-a66c-d8acffefceb5
-- title:
--   Extending bipartite states and transferring strategies
-- statement:
--   Appending an inert auxiliary register gives an expanded state with the same original correlations. Restricting the resulting strategy to a new question and answer interface transfers the measurement statistics to another game.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/GameAdapt.lean
--   Companion modules in the same revision include MIPRE.Foundations.Expanded.

import Definitions.hex_c8.hex_33.Def_NCTBatch072
import Definitions.hex_10.hex_c1.Def_NCTBatch071
import Definitions.hex_f3.hex_79.Def_NCTBatch054
import Definitions.hex_f4.hex_19.Def_NCTSof02

/- MIPRE.Foundations.Expanded -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The expanded state, and an inert ancilla

The expansion stage of the Pauli appendix (`sec:expanding`) adjoins a maximally entangled pair of
ancilla registers to each player and then **re-bipartitions**: Alice's party becomes her own
register together with her half of the ancilla, and Bob's becomes his register together with the
*other* half. This file is that construction, for an arbitrary ancilla state.

## The one thing it has to support

Every statement of the expansion stage is a norm on the expanded state, and the operators that
appear are of the form `M (x) N` --- the strategy's own operator on the original register, the
ancilla's on the adjoined one. Two facts carry all of them:

* `mulVec_kron_expVec`: such an operator acts on a product state factor by factor, so the whole
  computation splits;
* `norm_evec_expVec`: the norm of a product state is the product of the norms.

Together they say that an operator with an **inert ancilla**, `M (x) Id`, has the same state-norm
on the expanded state as `M` has on the original one, provided the ancilla state is a unit vector
(`norm_stateVec_expVec_kron_one`). That is what lets a bound proved before the expansion be used
after it, which is how the expansion stage consumes `lem:qld-obs-commutation`.

## In a bipartite model

The construction itself is the ancilla extension `BipartiteModel.expand` of any bipartite model
(`MIPRE/Foundations/AncillaModel.lean`), and the expanded state is its instance at the
tensor-product model: `bornProb_expVec_eq` identifies the Born probabilities of product operators,
after which the norm of the expanded state, the inert ancilla and the factorization of Born
probabilities are the model's (`norm_expand_state`, `stateSqNorm_expand_smulKron_one`,
`bornProb_expand_smulKron`), and the product of projective measurements is `IsPVMIn.smulKron`
read through `kronEquiv`. What stays here is the coordinate computation that a product operator
acts on the product vector factor by factor (`mulVec_kron_kron_expVec`).
-/

noncomputable section

namespace MIPRE

open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## In a model

Two facts of this file are not about the ancilla at all, and are proved once for a bipartite model:
a unitary in front is invisible to the state norm, and a common coarse-graining of both players
can only increase their agreement. -/

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)

/-- **A unitary in front is invisible to the state norm.** -/
theorem stateNorm_mul_of_isometry {W : 𝒜} (h : star W * W = 1) (N : 𝒜) :
    M.stateNorm (W * N) = M.stateNorm N := by
  unfold stateNorm
  rw [map_mul]
  exact M.snorm_mul_of_isometry (by rw [← map_star, ← map_mul, h, map_one]) _

theorem bornProb_sum_sum {ι : Type*} (s t : Finset ι) (a : ι → 𝒜) (b : ι → ℬ) :
    M.bornProb (∑ i ∈ s, a i) (∑ j ∈ t, b j) = ∑ i ∈ s, ∑ j ∈ t, M.bornProb (a i) (b j) := by
  rw [M.bornProb_sum_left]
  exact Finset.sum_congr rfl fun i _ => M.bornProb_sum_right _ _ _

/-- **Coarse-graining both players the same way can only increase agreement**: the terms the
coarse-graining adds are Born probabilities of positive elements. -/
theorem sum_bornProb_le_map [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ]
    [StarOrderedRing ℬ] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : POVMIn ι 𝒜) (Q : POVMIn ι ℬ) (f : ι → κ) :
    ∑ i, M.bornProb (P.op i) (Q.op i) ≤ ∑ k, M.bornProb ((P.map f).op k) ((Q.map f).op k) := by
  have hfib : ∀ k : κ, M.bornProb ((P.map f).op k) ((Q.map f).op k)
      = ∑ i ∈ univ.filter fun i => f i = k, ∑ j ∈ univ.filter fun j => f j = k,
          M.bornProb (P.op i) (Q.op j) := fun k => by
    rw [POVMIn.map_op, POVMIn.map_op, M.bornProb_sum_sum]
  rw [Finset.sum_congr rfl fun k (_ : k ∈ univ) => hfib k]
  have hdiag : ∀ k : κ, ∑ i ∈ univ.filter fun i => f i = k, M.bornProb (P.op i) (Q.op i)
      ≤ ∑ i ∈ univ.filter fun i => f i = k, ∑ j ∈ univ.filter fun j => f j = k,
          M.bornProb (P.op i) (Q.op j) := fun k =>
    Finset.sum_le_sum fun i hi => Finset.single_le_sum
      (fun j _ => M.bornProb_nonneg (P.op_nonneg i) (Q.op_nonneg j)) hi
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k (_ : k ∈ univ) => hdiag k)
  exact (Finset.sum_fiberwise (univ : Finset ι) f fun i => M.bornProb (P.op i) (Q.op i)).symm

end BipartiteModel

variable {dA dB anc anc' : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype anc] [DecidableEq anc] [Fintype anc'] [DecidableEq anc']

set_option linter.unusedSectionVars false

/-- **The expanded state**: the strategy's state on the original registers, tensored with an
ancilla state whose two halves go to the two *different* parties. -/
def expVec (ψ : dA × dB → ℂ) (e : anc × anc' → ℂ) : (dA × anc) × (dB × anc') → ℂ :=
  fun p => ψ (p.1.1, p.2.1) * e (p.1.2, p.2.2)

/-- The reindexing that separates the two systems from the two parties. -/
def expEquiv (dA dB anc anc' : Type*) :
    ((dA × anc) × (dB × anc')) ≃ ((dA × dB) × (anc × anc')) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A product of sums as a sum over the product. -/
theorem sum_prod_mul {X Y M : Type*} [Fintype X] [Fintype Y] [CommRing M] (f : X → M)
    (g : Y → M) : ∑ q : X × Y, f q.1 * g q.2 = (∑ x, f x) * ∑ y, g y := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]

/-! ## Product operators on the expanded state, in coordinates -/

theorem expVec_dotProduct_of_pair (u u' : dA × dB → ℂ) (v v' : anc × anc' → ℂ) :
    star (expVec u v) ⬝ᵥ expVec u' v' = (star u ⬝ᵥ u') * (star v ⬝ᵥ v') := by
  classical
  rw [dotProduct, dotProduct, dotProduct, ← sum_prod_mul]
  refine Fintype.sum_equiv (expEquiv dA dB anc anc') _ _ fun p => ?_
  obtain ⟨⟨a, x⟩, ⟨b, y⟩⟩ := p
  simp only [expEquiv, Equiv.coe_fn_mk, Pi.star_apply, expVec, star_mul']
  ring

/-- **An operator of product form on each party acts factor by factor.** -/
theorem mulVec_kron_kron_expVec (ψ : dA × dB → ℂ) (e : anc × anc' → ℂ) (X : Matrix dA dA ℂ)
    (Y : Matrix anc anc ℂ) (X' : Matrix dB dB ℂ) (Y' : Matrix anc' anc' ℂ) :
    (((X ⊗ₖ Y) ⊗ₖ (X' ⊗ₖ Y')) *ᵥ expVec ψ e)
      = expVec ((X ⊗ₖ X') *ᵥ ψ) ((Y ⊗ₖ Y') *ᵥ e) := by
  classical
  funext p
  obtain ⟨⟨a, x⟩, ⟨b, y⟩⟩ := p
  show ∑ q : (dA × anc) × (dB × anc'),
      ((X ⊗ₖ Y) ⊗ₖ (X' ⊗ₖ Y')) ((a, x), (b, y)) q * expVec ψ e q
    = (∑ q : dA × dB, (X ⊗ₖ X') (a, b) q * ψ q)
      * ∑ q : anc × anc', (Y ⊗ₖ Y') (x, y) q * e q
  rw [← sum_prod_mul]
  refine Fintype.sum_equiv (expEquiv dA dB anc anc') _ _ fun q => ?_
  obtain ⟨⟨a₁, x₁⟩, ⟨b₁, y₁⟩⟩ := q
  simp only [expEquiv, Equiv.coe_fn_mk]
  show (X a a₁ * Y x x₁) * (X' b b₁ * Y' y y₁) * (ψ (a₁, b₁) * e (x₁, y₁))
    = (X a a₁ * X' b b₁) * ψ (a₁, b₁) * ((Y x x₁ * Y' y y₁) * e (x₁, y₁))
  ring

/-- **An operator of product form acts on the expanded state factor by factor.** -/
theorem mulVec_kron_expVec (ψ : dA × dB → ℂ) (e : anc × anc' → ℂ) (M : Matrix dA dA ℂ)
    (N : Matrix anc anc ℂ) :
    (((M ⊗ₖ N) ⊗ₖ (1 : Matrix (dB × anc') (dB × anc') ℂ)) *ᵥ expVec ψ e)
      = expVec ((M ⊗ₖ (1 : Matrix dB dB ℂ)) *ᵥ ψ) ((N ⊗ₖ (1 : Matrix anc' anc' ℂ)) *ᵥ e) := by
  rw [show (1 : Matrix (dB × anc') (dB × anc') ℂ)
      = (1 : Matrix dB dB ℂ) ⊗ₖ (1 : Matrix anc' anc' ℂ) from Matrix.one_kronecker_one.symm]
  exact mulVec_kron_kron_expVec ψ e M N 1 1

/-- **Exchanging the two parties of the expanded state exchanges both factors.** -/
theorem swapVec_expVec (ψ : dA × dB → ℂ) (e : anc × anc' → ℂ) :
    swapVec (expVec ψ e) = expVec (swapVec ψ) (swapVec e) := rfl

/-! ## The expanded state is the ancilla extension of the tensor-product model -/

/-- **The bridge**: a product measurement's Born probability on the expanded state is its Born
probability in the ancilla extension of the tensor-product model. -/
theorem bornProb_expVec_eq (ψ : dA × dB → ℂ) (e : anc × anc' → ℂ) (X : Matrix dA dA ℂ)
    (Y : Matrix anc anc ℂ) (X' : Matrix dB dB ℂ) (Y' : Matrix anc' anc' ℂ) :
    bornProb (expVec ψ e) (X ⊗ₖ Y) (X' ⊗ₖ Y')
      = ((BipartiteModel.tensor ψ).expand e).bornProb (smulKron X Y) (smulKron X' Y') := by
  rw [BipartiteModel.bornProb_expand_smulKron_eq, bornProb, mulVec_kron_kron_expVec,
    expVec_dotProduct_of_pair, mul_comm (star ψ ⬝ᵥ _)]
  congr 2
  show star ψ ⬝ᵥ ((X ⊗ₖ X') *ᵥ ψ) = ((aOp X * bOp X' : Matrix (dA × dB) _ ℂ) *ᵥ ψ) ⬝ᵥ star ψ
  rw [dotProduct_comm, aOp, bOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The norm of a product state is the product of the norms**: `norm_expand_state` at the
tensor-product model. -/
theorem norm_evec_expVec (u : dA × dB → ℂ) (v : anc × anc' → ℂ) :
    ‖evec (expVec u v)‖ = ‖evec u‖ * ‖evec v‖ := by
  have h : ‖evec (expVec u v)‖ ^ 2 = ‖((BipartiteModel.tensor u).expand v).ψ‖ ^ 2 := by
    rw [norm_evec_sq, ← ((BipartiteModel.tensor u).expand v).qform_one_eq_norm_sq,
      show ((BipartiteModel.tensor u).expand v).qform 1
        = ((BipartiteModel.tensor u).expand v).bornProb (smulKron 1 1) (smulKron 1 1) by
        rw [smulKron_one_one, smulKron_one_one, BipartiteModel.bornProb, map_one, map_one,
          mul_one],
      ← bornProb_expVec_eq, bornProb, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
      Matrix.one_kronecker_one, Matrix.one_mulVec]
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h, BipartiteModel.norm_expand_state, mul_comm]
  rfl

/-- The expanded state's norm splits, so it is a unit vector when both factors are. -/
theorem expVec_dotProduct (ψ : dA × dB → ℂ) (e : anc × anc' → ℂ) :
    star (expVec ψ e) ⬝ᵥ expVec ψ e = (star ψ ⬝ᵥ ψ) * (star e ⬝ᵥ e) :=
  expVec_dotProduct_of_pair ψ ψ e e

theorem expVec_unit {ψ : dA × dB → ℂ} {e : anc × anc' → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (he : star e ⬝ᵥ e = 1) : star (expVec ψ e) ⬝ᵥ expVec ψ e = 1 := by
  rw [expVec_dotProduct, hψ, he, mul_one]

/-- **A unitary on the ancilla is invisible to the state-norm.** `D (x) U = (Id (x) U)(D (x) Id)`
and the front factor is unitary on the whole space (`stateNorm_mul_of_isometry`). -/
theorem norm_stateVec_kron_unitary (v : (dA × anc) × (dB × anc') → ℂ) (D : Matrix dA dA ℂ)
    {U : Matrix anc anc ℂ} (hU : Uᴴ * U = 1) :
    ‖stateVec v (D ⊗ₖ U)‖ = ‖stateVec v (D ⊗ₖ (1 : Matrix anc anc ℂ))‖ := by
  have hfac : (D ⊗ₖ U) = ((1 : Matrix dA dA ℂ) ⊗ₖ U) * (D ⊗ₖ (1 : Matrix anc anc ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hiso : star ((1 : Matrix dA dA ℂ) ⊗ₖ U) * ((1 : Matrix dA dA ℂ) ⊗ₖ U) = 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU, Matrix.one_kronecker_one]
  rw [hfac]
  exact (BipartiteModel.tensor v).stateNorm_mul_of_isometry hiso _

/-- The first player's operator with an inert ancilla, on the expanded state, is the ancilla
extension's `M ⊗ 1`. -/
theorem stateSqNorm_expVec_kron_one (ψ : dA × dB → ℂ) (e : anc × anc' → ℂ) (M : Matrix dA dA ℂ) :
    stateSqNorm (expVec ψ e) (M ⊗ₖ (1 : Matrix anc anc ℂ))
      = ((BipartiteModel.tensor ψ).expand e).stateSqNorm (smulKron M 1) := by
  rw [stateSqNorm_eq_tensor, BipartiteModel.stateSqNorm_eq_bornProb_one,
    BipartiteModel.stateSqNorm_eq_bornProb_one, star_smulKron_one, smulKron_mul, one_mul,
    ← smulKron_one_one (R := Matrix dB dB ℂ), ← bornProb_expVec_eq, ← bornProb_eq_tensor]
  congr 1
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rfl
  · exact Matrix.one_kronecker_one.symm

/-- **An inert ancilla changes nothing**: a bound proved before the expansion survives it. This is
`stateSqNorm_expand_smulKron_one` at the tensor-product model. -/
theorem norm_stateVec_expVec_kron_one (ψ : dA × dB → ℂ) {e : anc × anc' → ℂ}
    (he : ‖evec e‖ = 1) (M : Matrix dA dA ℂ) :
    ‖stateVec (expVec ψ e) (M ⊗ₖ (1 : Matrix anc anc ℂ))‖ = ‖stateVec ψ M‖ := by
  have h : stateSqNorm (expVec ψ e) (M ⊗ₖ (1 : Matrix anc anc ℂ)) = stateSqNorm ψ M := by
    rw [stateSqNorm_expVec_kron_one, BipartiteModel.stateSqNorm_expand_smulKron_one, he, one_pow,
      one_mul]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-! ## Born probabilities on the expanded state

The expansion stage's consistency statements are about a measurement of product form, and what
they need is that its Born probabilities *factorize* (`bornProb_expand_smulKron`). -/

/-- **The Born probability of a product measurement on the expanded state factorizes.** Only the
ancilla's two operators need to be positive: that is what makes their quadratic form real, which is
what lets the real part of the product split. -/
theorem bornProb_expVec_kron (ψ : dA × dB → ℂ) (e : anc × anc' → ℂ) {X : Matrix dA dA ℂ}
    {Y : Matrix anc anc ℂ} {X' : Matrix dB dB ℂ} {Y' : Matrix anc' anc' ℂ}
    (hY : Y.PosSemidef) (hY' : Y'.PosSemidef) :
    bornProb (expVec ψ e) (X ⊗ₖ Y) (X' ⊗ₖ Y') = bornProb ψ X X' * bornProb e Y Y' := by
  rw [bornProb_expVec_eq, BipartiteModel.bornProb_expand_smulKron _ _ _ _ hY hY', mul_comm,
    bornProb_eq_tensor ψ X X']

/-! ## Data processing, at the Born level

The state-dependent distance has **no** data-processing inequality --- NW19 states theirs for the
consistency distance and the remark following it gives a counterexample for `approx`. What is true,
and what every coarse-graining in the appendix uses, is that applying the *same* post-processing to
both players can only increase the probability that they agree. That is a statement about Born
probabilities, and it is proved here so that no consumer is tempted by the other form. -/

theorem bornProb_sum_sum {ι : Type*} (ψ : dA × dB → ℂ) (s t : Finset ι)
    (A : ι → Matrix dA dA ℂ) (B : ι → Matrix dB dB ℂ) :
    bornProb ψ (∑ i ∈ s, A i) (∑ j ∈ t, B j)
      = ∑ i ∈ s, ∑ j ∈ t, bornProb ψ (A i) (B j) := by
  simp only [bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).bornProb_sum_sum s t A B

/-- **Coarse-graining both players the same way can only increase agreement.** -/
theorem sum_bornProb_le_map {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (ψ : dA × dB → ℂ) (P : POVM ι dA) (Q : POVM ι dB) (f : ι → κ) :
    ∑ i, bornProb ψ ((P.mats i).val) ((Q.mats i).val)
      ≤ ∑ k, bornProb ψ (((P.map f).mats k).val) (((Q.map f).mats k).val) := by
  simp only [bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).sum_bornProb_le_map P.toIn Q.toIn f

/-! ## The product measurement -/

/-- **The product of two POVMs**, on the two systems of one party: outcomes the pairs, elements the
Kronecker products. -/
def POVM.kron {ι κ : Type*} [Fintype ι] [Fintype κ] (P : POVM ι dA) (Q : POVM κ anc) :
    POVM (ι × κ) (dA × anc) where
  mats p := ⟨((P.mats p.1).val) ⊗ₖ ((Q.mats p.2).val), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, (P.mats p.1).2,
      (Q.mats p.2).2]⟩
  nonneg p := Subtype.coe_le_coe.mp (Matrix.nonneg_iff_posSemidef.mpr
    ((P.posSemidef p.1).kronecker (Q.posSemidef p.2)))
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    show ∑ p : ι × κ, ((P.mats p.1).val) ⊗ₖ ((Q.mats p.2).val) = 1
    rw [Fintype.sum_prod_type]
    rw [show (∑ i : ι, ∑ j : κ, ((P.mats i).val) ⊗ₖ ((Q.mats j).val))
        = ∑ i : ι, ((P.mats i).val) ⊗ₖ (∑ j : κ, ((Q.mats j).val)) from
      Finset.sum_congr rfl fun i _ => (kronecker_sum_right _ _ _).symm]
    rw [show (∑ j : κ, ((Q.mats j).val)) = 1 from by
        rw [← AddSubmonoidClass.coe_finsetSum, Q.normalized]; rfl]
    rw [← sum_kronecker_left, show (∑ i : ι, ((P.mats i).val)) = 1 from by
        rw [← AddSubmonoidClass.coe_finsetSum, P.normalized]; rfl,
      Matrix.one_kronecker_one]

@[simp] theorem POVM.kron_mats {ι κ : Type*} [Fintype ι] [Fintype κ] (P : POVM ι dA)
    (Q : POVM κ anc) (p : ι × κ) :
    (((P.kron Q).mats p).val) = ((P.mats p.1).val) ⊗ₖ ((Q.mats p.2).val) := rfl

/-- **Relabelling the two factors is relabelling the product.** -/
theorem POVM.kron_map {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (P : POVM ι dA) (Q : POVM κ anc) (f : ι → ι') (g : κ → κ') :
    (P.map f).kron (Q.map g) = (P.kron Q).map (fun p => (f p.1, g p.2)) := by
  classical
  refine POVM.ext' fun b => ?_
  have hfil : (Finset.univ.filter fun p : ι × κ => (f p.1, g p.2) = b)
      = (Finset.univ.filter fun i => f i = b.1) ×ˢ (Finset.univ.filter fun j => g j = b.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.ext_iff]
  rw [POVM.kron_mats, POVM.map_mats, POVM.map_mats, POVM.map_mats, hfil, Finset.sum_product,
    sum_kronecker_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [POVM.kron_mats]
  exact kronecker_sum_right _ _ _

/-! ## Projectivity of the constructions

The expansion stage's measurements are products of a strategy measurement with an ancilla
measurement, coarse-grained by adding the two outcomes, and the arguments downstream need them to
be **projective**. Two closures give that: a product of projective measurements is projective, and
so is any coarse-graining of one (`IsPVM.coarse`). -/

/-- The matrices over the first system's matrices, as matrices of the product of the first
system with the register: the identification under which `smulKron X P` is `X ⊗ₖ P`. -/
def kronEquiv : Matrix anc anc (Matrix dA dA ℂ) ≃⋆+* Matrix (dA × anc) (dA × anc) ℂ where
  __ := (Matrix.compRingEquiv anc dA ℂ).trans
    (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm anc dA)).toRingEquiv
  map_star' _ := rfl

theorem kronEquiv_smulKron (X : Matrix dA dA ℂ) (P : Matrix anc anc ℂ) :
    kronEquiv (smulKron X P) = X ⊗ₖ P := by
  ext ⟨i, a⟩ ⟨j, b⟩
  show P a b * X i j = X i j * P a b
  exact mul_comm _ _

/-- **A product of projective measurements is projective**: `IsPVMIn.smulKron`, read through
`kronEquiv`. -/
theorem isPVM_kron {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : ι → Matrix dA dA ℂ} {Q : κ → Matrix anc anc ℂ} (hP : IsPVM P) (hQ : IsPVM Q) :
    IsPVM (fun p : ι × κ => P p.1 ⊗ₖ Q p.2) := by
  have h := (hP.toIn.smulKron hQ.toIn).map (kronEquiv (dA := dA) (anc := anc))
  simp only [kronEquiv_smulKron] at h
  exact h.toIsPVM

/-- **A coarse-graining of a projective POVM is projective**, in the `POVM.map` form the games
use. -/
theorem isPVM_povm_map {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : POVM A dA) (h : IsPVM fun a => ((M.mats a).val)) (f : A → B) :
    IsPVM fun b => (((M.map f).mats b).val) := by
  have hval : ∀ b : B, (((M.map f).mats b).val)
      = ∑ a ∈ Finset.univ.filter fun a => f a = b, ((M.mats a).val) := fun b =>
    AddSubmonoidClass.coe_finsetSum _ _
  simpa only [hval] using h.coarse f

/-- **A product of projective POVMs is projective**, in the `POVM.kron` form the expansion uses. -/
theorem isPVM_povm_kron {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : POVM ι dA) (Q : POVM κ anc) (hP : IsPVM fun i => ((P.mats i).val))
    (hQ : IsPVM fun j => ((Q.mats j).val)) :
    IsPVM fun p => (((P.kron Q).mats p).val) :=
  isPVM_kron hP hQ

end MIPRE

end

end

/- MIPRE.Foundations.GameAdapt -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Playing a strategy for one game as a strategy for another

`MIPRE.Foundations.GameTransport` compares games that share their question alphabets and their
distribution. This file drops both assumptions, which is what a *reduction* between two
genuinely different games needs: given a strategy `S` for `G`, a map `qA` of the target game's
questions into `G`'s and a coarse-graining `rA` of `G`'s answers into the target's, `S.adapt`
plays `S` through them.

## The conditional success probability

Everything is organized around `succAt S x y`, the probability that `S` is accepted *given* the
question pair `(x, y)`, and its complement `failAt`. The value is the `μ`-average of `succAt`
(`value_eq_sum_succAt`), so

`1 - S.value = ∑ x y, μ x y * failAt S x y`  (`one_sub_value_eq_sum_failAt`),

which is the form a reduction compares across two games: an inequality between failure
probabilities, each weighted by its own game's distribution.

## What the adapter costs

`failAt_adapt_le` says the adapted strategy fails no more often at `(x', y')` than `S` does at
`(qA x', qB y')`, provided every tuple `G` accepts is still accepted after coarse-graining
(`hD`). The summed statements ask `hD` only where `G'.μ` is nonzero, and that is not a
convenience: a question pair outside the target's support may well be one the target *rejects*
and the source accepts --- for the seeded CL test, a pair of two line questions, which the
canonical-line test has no subtest for --- so the unrestricted hypothesis would be false. Summing, the price is entirely in the distributions: `one_sub_value_adapt_le` asks that
the push-forward of `G'`'s distribution along `(qA, qB)` be dominated by `C` times `G`'s, and
concludes `1 - (S.adapt …).value ≤ C * (1 - S.value)`.

## Derandomization

A reduction usually cannot choose the question map canonically: the target's question is
typically a *coarser* object than `G`'s — a line rather than a seeded description of a line —
so one has to pick a preimage, and for any fixed choice the push-forward bound is off by the
size of the fibre. `exists_one_sub_value_adapt_le` is the averaged form. It asks only that the
push-forward bound hold on average over a finite family of question maps, and returns one
member of the family achieving the conclusion. That is the "choose the best seed" step, and the
averaging is exactly where the fibre size is paid back.

## In a bipartite model

A strategy in a bipartite model is a POVM family in each player's algebra and its value is
`BipartiteModel.povmValue`; the adapted strategy is `fun x' => (MA (qA x')).map (rA x')`, and every
statement above is proved once for it (`BipartiteModel.condWin_adapt`,
`BipartiteModel.one_sub_povmValue_adapt_le`, ...). A tensor-product strategy is the strategy of its
measurements in its tensor-product model (`TensorProductStrategy.value_eq_tensor_povmValue`), and
its adapted strategy the model's (`TensorProductStrategy.value_adapt`), so the statements about
`TensorProductStrategy.adapt` are instances.
-/

namespace MIPRE

open Matrix Kronecker Finset
open scoped ComplexOrder MatrixOrder

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {X' Y' A' B' : Type*} [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']

/-- A double sum over the fibres of two coarse-grainings is the double sum. -/
theorem sum_sum_fiberwise₂ {M : Type*} [AddCommMonoid M] [DecidableEq A'] [DecidableEq B']
    (rA : A → A') (rB : B → B') (f : A → B → M) :
    ∑ a', ∑ b', ∑ a ∈ Finset.univ.filter (fun a => rA a = a'),
        ∑ b ∈ Finset.univ.filter (fun b => rB b = b'), f a b
      = ∑ a, ∑ b, f a b := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset A) rA (fun a => ∑ b, f a b)]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_fiberwise (Finset.univ : Finset B) rB (fun b => f a b)]

/-! ## Question-dependent merging of outcomes -/

namespace ProjectiveMeasurement

/-- Merge the outcomes of `P` along a coarse-graining that may depend on the question, while
reindexing the questions. `GameTransport`'s `merge` is the case of a coarse-graining that does
not depend on the question; a reduction generally needs the dependence, because how an answer
must be converted can depend on which question was asked --- the reparametrization of a line
answer depends on the line. -/
def mergeAt {X X' A A' : Type*} [Fintype A] [Fintype A'] [DecidableEq A'] {n : Type*}
    [Fintype n] [DecidableEq n] (P : ProjectiveMeasurement X A (Matrix n n ℂ)) (qX : X' → X)
    (r : X' → A → A') : ProjectiveMeasurement X' A' (Matrix n n ℂ) where
  M x' a' := ∑ a ∈ Finset.univ.filter (fun a => r x' a = a'), P.M (qX x') a
  selfAdjoint x' a' := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun a _ => P.selfAdjoint _ a
  projective x' a' := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => P.mul_eq_zero_of_ne _ (Ne.symm hb))
      (fun h => absurd ha h)]
    exact P.projective _ a
  normalized x' := by
    rw [Finset.sum_fiberwise]
    exact P.normalized _

@[simp] theorem mergeAt_M {X X' A A' : Type*} [Fintype A] [Fintype A'] [DecidableEq A']
    {n : Type*} [Fintype n] [DecidableEq n] (P : ProjectiveMeasurement X A (Matrix n n ℂ))
    (qX : X' → X) (r : X' → A → A') (x' : X') (a' : A') :
    (P.mergeAt qX r).M x' a'
      = ∑ a ∈ Finset.univ.filter (fun a => r x' a = a'), P.M (qX x') a := rfl

end ProjectiveMeasurement

/-! ## Playing a strategy through maps, in a bipartite model

A strategy in a bipartite model is a family of POVMs in each player's algebra, and its value is
`BipartiteModel.povmValue` (`TensorProductStrategy.value_eq_povmValue` and
`povmValue_eq_tensor` in the tensor-product model; `CommutingOperatorStrategy.value_eq_povmValue`
in the commuting-operator model). Playing it on another game through a map of questions and a
coarse-graining of answers is `fun x' => (MA (qA x')).map (rA x')`, and everything below is
proved once for it; the statements about `TensorProductStrategy.adapt` further down are its
instances. -/

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)
  [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  {G : Game X Y A B} (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ)

section Adapt

variable [DecidableEq A'] [DecidableEq B']

omit [Fintype X] [Fintype Y] in
/-- **The adapted conditional acceptance**, as a sum over the original answers: the
coarse-graining disappears into the decision predicate. -/
theorem condWin_adapt (G' : Game X' Y' A' B') (qA : X' → X) (qB : Y' → Y)
    (rA : X' → A → A') (rB : Y' → B → B') (x' : X') (y' : Y') :
    M.condWin G' (fun x' => (MA (qA x')).map (rA x')) (fun y' => (MB (qB y')).map (rB y')) x' y'
      = ∑ a, ∑ b, (if G'.D x' y' (rA x' a) (rB y' b) then 1 else 0)
          * M.bornProb ((MA (qA x')).op a) ((MB (qB y')).op b) :=
  M.sum_weight_bornProb_map (MA (qA x')) (MB (qB y')) (rA x') (rB y')
    fun a' b' => if G'.D x' y' a' b' then 1 else 0

/-- **The adapter does not lose acceptance** where every tuple `G` accepts is still accepted
after coarse-graining. -/
theorem condWin_le_condWin_adapt (G' : Game X' Y' A' B') (qA : X' → X) (qB : Y' → Y)
    (rA : X' → A → A') (rB : Y' → B → B') (x' : X') (y' : Y')
    (hD : ∀ a b, G.D (qA x') (qB y') a b = true → G'.D x' y' (rA x' a) (rB y' b) = true) :
    M.condWin G MA MB (qA x') (qB y')
      ≤ M.condWin G' (fun x' => (MA (qA x')).map (rA x'))
          (fun y' => (MB (qB y')).map (rB y')) x' y' := by
  rw [M.condWin_adapt, condWin]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  refine mul_le_mul_of_nonneg_right ?_
    (M.bornProb_nonneg ((MA (qA x')).op_nonneg a) ((MB (qB y')).op_nonneg b))
  by_cases h : G.D (qA x') (qB y') a b = true
  · rw [if_pos h, if_pos (hD a b h)]
  · rw [if_neg h]
    split_ifs <;> norm_num

/-- Equivalently: the adapted strategy fails no more often. -/
theorem condFail_adapt_le (G' : Game X' Y' A' B') (qA : X' → X) (qB : Y' → Y)
    (rA : X' → A → A') (rB : Y' → B → B') (x' : X') (y' : Y')
    (hD : ∀ a b, G.D (qA x') (qB y') a b = true → G'.D x' y' (rA x' a) (rB y' b) = true) :
    M.condFail G' (fun x' => (MA (qA x')).map (rA x'))
        (fun y' => (MB (qB y')).map (rB y')) x' y'
      ≤ M.condFail G MA MB (qA x') (qB y') := by
  simp only [condFail]
  linarith [M.condWin_le_condWin_adapt MA MB G' qA qB rA rB x' y' hD]

/-- **Relabeling a strategy along equivalences keeps its value**: the model form of
`TensorProductStrategy.value_relabel`, and the content of `ValueModel.eq_of_equiv` for a strategy
in a model. -/
theorem povmValue_relabel (G' : Game X' Y' A' B') (eX : X' ≃ X) (eY : Y' ≃ Y) (eA : A' ≃ A)
    (eB : B' ≃ B) (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eY y'))
    (hD : ∀ x' y' a' b', G'.D x' y' a' b' = G.D (eX x') (eY y') (eA a') (eB b')) :
    M.povmValue G' (fun x' => (MA (eX x')).map eA.symm)
        (fun y' => (MB (eY y')).map eB.symm)
      = M.povmValue G MA MB := by
  have hcw : ∀ x' y', M.condWin G' (fun x' => (MA (eX x')).map eA.symm)
      (fun y' => (MB (eY y')).map eB.symm) x' y' = M.condWin G MA MB (eX x') (eY y') := by
    intro x' y'
    rw [M.condWin_adapt MA MB G' eX eY (fun _ => ⇑eA.symm) (fun _ => ⇑eB.symm) x' y', condWin]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hD, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold povmValue
  simp only [hcw, hμ]
  rw [← eX.sum_comp fun x => ∑ y, G.μ x y * M.condWin G MA MB x y]
  exact Finset.sum_congr rfl fun x' _ =>
    eY.sum_comp fun y => G.μ (eX x') y * M.condWin G MA MB (eX x') y

variable [DecidableEq X] [DecidableEq Y]

/-- The failure of the adapted strategy, bounded by `G`'s conditional failures weighted by the
push-forward of `G'`'s distribution. -/
theorem one_sub_povmValue_adapt_le_sum (G' : Game X' Y' A' B') (qA : X' → X)
    (qB : Y' → Y) (rA : X' → A → A') (rB : Y' → B → B')
    (hD : ∀ x' y' a b, G'.μ x' y' ≠ 0 →
      G.D (qA x') (qB y') a b = true → G'.D x' y' (rA x' a) (rB y' b) = true) :
    1 - M.povmValue G' (fun x' => (MA (qA x')).map (rA x'))
        (fun y' => (MB (qB y')).map (rB y'))
      ≤ ∑ x, ∑ y, (∑ x' ∈ Finset.univ.filter (fun x' => qA x' = x),
          ∑ y' ∈ Finset.univ.filter (fun y' => qB y' = y), G'.μ x' y')
            * M.condFail G MA MB x y := by
  rw [M.one_sub_povmValue_eq]
  calc ∑ x', ∑ y', G'.μ x' y' * M.condFail G' (fun x' => (MA (qA x')).map (rA x'))
          (fun y' => (MB (qB y')).map (rB y')) x' y'
      ≤ ∑ x', ∑ y', G'.μ x' y' * M.condFail G MA MB (qA x') (qB y') := by
        refine Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ => ?_
        by_cases hz : G'.μ x' y' = 0
        · rw [hz, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (M.condFail_adapt_le MA MB G' qA qB rA rB x' y' (fun a b => hD x' y' a b hz))
            (G'.μ_nonneg x' y')
    _ = ∑ x, ∑ y, (∑ x' ∈ Finset.univ.filter (fun x' => qA x' = x),
          ∑ y' ∈ Finset.univ.filter (fun y' => qB y' = y), G'.μ x' y')
            * M.condFail G MA MB x y := by
        rw [← sum_sum_fiberwise₂ qA qB
          (fun x' y' => G'.μ x' y' * M.condFail G MA MB (qA x') (qB y'))]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x' hx' => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y' hy' => ?_
        rw [(Finset.mem_filter.1 hx').2, (Finset.mem_filter.1 hy').2]

/-- **The cost of the adapter.** If the push-forward of `G'`'s question distribution along
`(qA, qB)` is dominated by `C` times `G`'s, the adapted strategy's failure is at most `C` times
the original's. -/
theorem one_sub_povmValue_adapt_le (hψ : ‖M.ψ‖ = 1) (G' : Game X' Y' A' B') (qA : X' → X)
    (qB : Y' → Y) (rA : X' → A → A') (rB : Y' → B → B') (C : ℝ)
    (hD : ∀ x' y' a b, G'.μ x' y' ≠ 0 →
      G.D (qA x') (qB y') a b = true → G'.D x' y' (rA x' a) (rB y' b) = true)
    (hμ : ∀ x y, (∑ x' ∈ Finset.univ.filter (fun x' => qA x' = x),
        ∑ y' ∈ Finset.univ.filter (fun y' => qB y' = y), G'.μ x' y') ≤ C * G.μ x y) :
    1 - M.povmValue G' (fun x' => (MA (qA x')).map (rA x'))
        (fun y' => (MB (qB y')).map (rB y'))
      ≤ C * (1 - M.povmValue G MA MB) := by
  refine (M.one_sub_povmValue_adapt_le_sum MA MB G' qA qB rA rB hD).trans ?_
  rw [M.one_sub_povmValue_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hμ x y) (M.condFail_nonneg hψ x y)

/-- **The summed form of `one_sub_povmValue_adapt_le`** over a finite family of question maps,
when the push-forward bound holds on average. -/
theorem sum_one_sub_povmValue_adapt_le {Seed : Type*} [Fintype Seed] (hψ : ‖M.ψ‖ = 1)
    (G' : Game X' Y' A' B') (qA : Seed → X' → X) (qB : Seed → Y' → Y)
    (rA : Seed → X' → A → A') (rB : Seed → Y' → B → B') (C : ℝ)
    (hD : ∀ σ x' y' a b, G'.μ x' y' ≠ 0 →
      G.D (qA σ x') (qB σ y') a b = true → G'.D x' y' (rA σ x' a) (rB σ y' b) = true)
    (hμ : ∀ x y, (∑ σ, ∑ x' ∈ Finset.univ.filter (fun x' => qA σ x' = x),
        ∑ y' ∈ Finset.univ.filter (fun y' => qB σ y' = y), G'.μ x' y')
      ≤ (Fintype.card Seed : ℝ) * (C * G.μ x y)) :
    ∑ σ : Seed, (1 - M.povmValue G' (fun x' => (MA (qA σ x')).map (rA σ x'))
        (fun y' => (MB (qB σ y')).map (rB σ y')))
      ≤ (Fintype.card Seed : ℝ) * (C * (1 - M.povmValue G MA MB)) := by
  calc ∑ σ : Seed, (1 - M.povmValue G' (fun x' => (MA (qA σ x')).map (rA σ x'))
        (fun y' => (MB (qB σ y')).map (rB σ y')))
      ≤ ∑ σ : Seed, ∑ x, ∑ y, (∑ x' ∈ Finset.univ.filter (fun x' => qA σ x' = x),
          ∑ y' ∈ Finset.univ.filter (fun y' => qB σ y' = y), G'.μ x' y')
            * M.condFail G MA MB x y :=
        Finset.sum_le_sum fun σ _ =>
          M.one_sub_povmValue_adapt_le_sum MA MB G' (qA σ) (qB σ) (rA σ) (rB σ) (hD σ)
    _ = ∑ x, ∑ y, (∑ σ : Seed, ∑ x' ∈ Finset.univ.filter (fun x' => qA σ x' = x),
          ∑ y' ∈ Finset.univ.filter (fun y' => qB σ y' = y), G'.μ x' y')
            * M.condFail G MA MB x y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
    _ ≤ ∑ x, ∑ y, ((Fintype.card Seed : ℝ) * (C * G.μ x y)) * M.condFail G MA MB x y := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_right (hμ x y) (M.condFail_nonneg hψ x y)
    _ = (Fintype.card Seed : ℝ) * (C * (1 - M.povmValue G MA MB)) := by
        rw [M.one_sub_povmValue_eq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring

/-- **The averaged form of `one_sub_povmValue_adapt_le`**: some member of a finite family of
question maps achieves the conclusion when the push-forward bound holds on average. -/
theorem exists_one_sub_povmValue_adapt_le {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (hψ : ‖M.ψ‖ = 1) (G' : Game X' Y' A' B') (qA : Seed → X' → X) (qB : Seed → Y' → Y)
    (rA : Seed → X' → A → A') (rB : Seed → Y' → B → B') (C : ℝ)
    (hD : ∀ σ x' y' a b, G'.μ x' y' ≠ 0 →
      G.D (qA σ x') (qB σ y') a b = true → G'.D x' y' (rA σ x' a) (rB σ y' b) = true)
    (hμ : ∀ x y, (∑ σ, ∑ x' ∈ Finset.univ.filter (fun x' => qA σ x' = x),
        ∑ y' ∈ Finset.univ.filter (fun y' => qB σ y' = y), G'.μ x' y')
      ≤ (Fintype.card Seed : ℝ) * (C * G.μ x y)) :
    ∃ σ : Seed, 1 - M.povmValue G' (fun x' => (MA (qA σ x')).map (rA σ x'))
        (fun y' => (MB (qB σ y')).map (rB σ y')) ≤ C * (1 - M.povmValue G MA MB) := by
  have hsum := M.sum_one_sub_povmValue_adapt_le MA MB hψ G' qA qB rA rB C hD hμ
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const] at hsum
  obtain ⟨σ, _, hσ⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Seed)) hsum
  exact ⟨σ, hσ⟩

end Adapt

end BipartiteModel

namespace TensorProductStrategy

variable {G : Game X Y A B}

/-! ## Born-rule probabilities and the conditional success probability -/

/-- The Born-rule probability that `S` answers `(a, b)` to the question pair `(x, y)`. -/
noncomputable def born (S : TensorProductStrategy G) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re

/-- **The Born probability of a strategy is that of its tensor-product model.** -/
theorem born_eq_bornProb (S : TensorProductStrategy G) (x : X) (y : Y) (a : A) (b : B) :
    S.born x y a b = (BipartiteModel.tensor S.ψ).bornProb ((S.PA.toPOVM x).toIn.op a)
      ((S.PB.toPOVM y).toIn.op b) :=
  bornProb_eq_tensor S.ψ (S.PA.M x a) (S.PB.M y b)

theorem sum_born (S : TensorProductStrategy G) (x : X) (y : Y) :
    ∑ a, ∑ b, S.born x y a b = 1 := by
  simpa [born, Complex.re_sum] using congrArg Complex.re (S.sum_dotProduct_kronecker x y)

/-- The probability that `S` is accepted, given the question pair `(x, y)`. -/
noncomputable def succAt (S : TensorProductStrategy G) (x : X) (y : Y) : ℝ :=
  ∑ a, ∑ b, (if G.D x y a b then 1 else 0) * S.born x y a b

/-- The probability that `S` is rejected, given the question pair `(x, y)`. -/
noncomputable def failAt (S : TensorProductStrategy G) (x : X) (y : Y) : ℝ :=
  1 - S.succAt x y

/-- **The conditional success probability is that of the tensor-product model.** -/
theorem succAt_eq_tensor_condWin (S : TensorProductStrategy G) (x : X) (y : Y) :
    S.succAt x y = (BipartiteModel.tensor S.ψ).condWin G (fun x => (S.PA.toPOVM x).toIn)
      (fun y => (S.PB.toPOVM y).toIn) x y := by
  simp only [succAt, BipartiteModel.condWin, born_eq_bornProb]

theorem failAt_eq_tensor_condFail (S : TensorProductStrategy G) (x : X) (y : Y) :
    S.failAt x y = (BipartiteModel.tensor S.ψ).condFail G (fun x => (S.PA.toPOVM x).toIn)
      (fun y => (S.PB.toPOVM y).toIn) x y := by
  rw [failAt, succAt_eq_tensor_condWin, BipartiteModel.condFail]

theorem succAt_le_one (S : TensorProductStrategy G) (x : X) (y : Y) : S.succAt x y ≤ 1 := by
  rw [succAt_eq_tensor_condWin]
  exact (BipartiteModel.tensor S.ψ).condWin_le_one (norm_evec_eq_one S.ψ_unit) x y

theorem failAt_nonneg (S : TensorProductStrategy G) (x : X) (y : Y) : 0 ≤ S.failAt x y :=
  sub_nonneg.mpr (S.succAt_le_one x y)

/-- The value is the `μ`-average of the conditional success probability. -/
theorem value_eq_sum_succAt (S : TensorProductStrategy G) :
    S.value = ∑ x, ∑ y, G.μ x y * S.succAt x y := by
  unfold value succAt
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [born]; ring

/-- **The value of a strategy is the value of its measurements in its tensor-product model.** -/
theorem value_eq_tensor_povmValue (S : TensorProductStrategy G) :
    S.value = (BipartiteModel.tensor S.ψ).povmValue G (fun x => (S.PA.toPOVM x).toIn)
      (fun y => (S.PB.toPOVM y).toIn) := by
  rw [value_eq_sum_succAt]
  simp only [succAt_eq_tensor_condWin]
  rfl

/-- **The failure probability, decomposed by question pair.** -/
theorem one_sub_value_eq_sum_failAt (S : TensorProductStrategy G) :
    1 - S.value = ∑ x, ∑ y, G.μ x y * S.failAt x y := by
  rw [value_eq_tensor_povmValue, (BipartiteModel.tensor S.ψ).one_sub_povmValue_eq]
  simp only [failAt_eq_tensor_condFail]

/-! ## The adapted strategy -/

section Adapt

variable [DecidableEq A'] [DecidableEq B']

/-- **Play `S` on `G'`**, through a map `qA`, `qB` of `G'`'s questions into `G`'s and a
coarse-graining `rA`, `rB` of `G`'s answers into `G'`'s that may depend on the question: the
measurement at a question `x'` of `G'` is the one `S` uses at `qA x'`, with its outcomes merged
along `rA x'`. -/
noncomputable def adapt (S : TensorProductStrategy G) (G' : Game X' Y' A' B')
    (qA : X' → X) (qB : Y' → Y) (rA : X' → A → A') (rB : Y' → B → B') :
    TensorProductStrategy G' :=
  ⟨S.dA, S.dB, S.ψ, S.ψ_unit, S.PA.mergeAt qA rA, S.PB.mergeAt qB rB⟩

omit [Fintype X] [Fintype X'] [DecidableEq A'] in
/-- The merged measurement is the coarse-graining of the original, as a POVM in the matrix
algebra. -/
theorem _root_.MIPRE.ProjectiveMeasurement.mergeAt_toIn {X X' A A' : Type*} [Fintype A]
    [Fintype A'] [DecidableEq A'] {n : Type*} [Fintype n] [DecidableEq n]
    (P : ProjectiveMeasurement X A (Matrix n n ℂ)) (qX : X' → X) (r : X' → A → A') :
    (fun x' => ((P.mergeAt qX r).toPOVM x').toIn) = fun x' => (P.toPOVM (qX x')).toIn.map (r x') :=
  funext fun x' => POVMIn.ext' fun a' => by
    rw [POVMIn.map_op]
    rfl

/-- **The adapted strategy is the model's adapted strategy**: its value is the value, in the
tensor-product model of `S`, of the coarse-grained measurements. -/
theorem value_adapt (S : TensorProductStrategy G) (G' : Game X' Y' A' B') (qA : X' → X)
    (qB : Y' → Y) (rA : X' → A → A') (rB : Y' → B → B') :
    (S.adapt G' qA qB rA rB).value
      = (BipartiteModel.tensor S.ψ).povmValue G'
          (fun x' => (S.PA.toPOVM (qA x')).toIn.map (rA x'))
          (fun y' => (S.PB.toPOVM (qB y')).toIn.map (rB y')) := by
  rw [value_eq_tensor_povmValue]
  show (BipartiteModel.tensor S.ψ).povmValue G' (fun x' => ((S.PA.mergeAt qA rA).toPOVM x').toIn)
    (fun y' => ((S.PB.mergeAt qB rB).toPOVM y').toIn) = _
  rw [ProjectiveMeasurement.mergeAt_toIn, ProjectiveMeasurement.mergeAt_toIn]

theorem succAt_adapt_eq_condWin (S : TensorProductStrategy G) (G' : Game X' Y' A' B')
    (qA : X' → X) (qB : Y' → Y) (rA : X' → A → A') (rB : Y' → B → B') (x' : X') (y' : Y') :
    (S.adapt G' qA qB rA rB).succAt x' y'
      = (BipartiteModel.tensor S.ψ).condWin G'
          (fun x' => (S.PA.toPOVM (qA x')).toIn.map (rA x'))
          (fun y' => (S.PB.toPOVM (qB y')).toIn.map (rB y')) x' y' := by
  rw [succAt_eq_tensor_condWin]
  show (BipartiteModel.tensor S.ψ).condWin G' (fun x' => ((S.PA.mergeAt qA rA).toPOVM x').toIn)
    (fun y' => ((S.PB.mergeAt qB rB).toPOVM y').toIn) x' y' = _
  rw [ProjectiveMeasurement.mergeAt_toIn, ProjectiveMeasurement.mergeAt_toIn]

/-- **The adapter does not lose acceptance.** If every tuple `G` accepts at `(qA x', qB y')` is
still accepted by `G'` at `(x', y')` after coarse-graining, the adapted strategy succeeds at
least as often there. -/
theorem succAt_le_succAt_adapt (S : TensorProductStrategy G) (G' : Game X' Y' A' B')
    (qA : X' → X) (qB : Y' → Y) (rA : X' → A → A') (rB : Y' → B → B') (x' : X') (y' : Y')
    (hD : ∀ a b, G.D (qA x') (qB y') a b = true → G'.D x' y' (rA x' a) (rB y' b) = true) :
    S.succAt (qA x') (qB y') ≤ (S.adapt G' qA qB rA rB).succAt x' y' := by
  rw [succAt_eq_tensor_condWin, succAt_adapt_eq_condWin]
  exact (BipartiteModel.tensor S.ψ).condWin_le_condWin_adapt (fun x => (S.PA.toPOVM x).toIn) (fun y => (S.PB.toPOVM y).toIn) G' qA qB rA rB x'
    y' hD

/-- Equivalently: the adapted strategy fails no more often. -/
theorem failAt_adapt_le (S : TensorProductStrategy G) (G' : Game X' Y' A' B')
    (qA : X' → X) (qB : Y' → Y) (rA : X' → A → A') (rB : Y' → B → B') (x' : X') (y' : Y')
    (hD : ∀ a b, G.D (qA x') (qB y') a b = true → G'.D x' y' (rA x' a) (rB y' b) = true) :
    (S.adapt G' qA qB rA rB).failAt x' y' ≤ S.failAt (qA x') (qB y') := by
  simp only [failAt]
  linarith [succAt_le_succAt_adapt S G' qA qB rA rB x' y' hD]

/-! ## The cost of the adapter is the push-forward of the distribution -/

variable [DecidableEq X] [DecidableEq Y]

/-- **The cost of the adapter.** If the push-forward of `G'`'s question distribution along
`(qA, qB)` is dominated by `C` times `G`'s, the adapted strategy's failure is at most `C` times
`S`'s. -/
theorem one_sub_value_adapt_le (S : TensorProductStrategy G) (G' : Game X' Y' A' B')
    (qA : X' → X) (qB : Y' → Y) (rA : X' → A → A') (rB : Y' → B → B') (C : ℝ)
    (hD : ∀ x' y' a b, G'.μ x' y' ≠ 0 →
      G.D (qA x') (qB y') a b = true → G'.D x' y' (rA x' a) (rB y' b) = true)
    (hμ : ∀ x y, (∑ x' ∈ Finset.univ.filter (fun x' => qA x' = x),
        ∑ y' ∈ Finset.univ.filter (fun y' => qB y' = y), G'.μ x' y') ≤ C * G.μ x y) :
    1 - (S.adapt G' qA qB rA rB).value ≤ C * (1 - S.value) := by
  rw [value_adapt, value_eq_tensor_povmValue]
  exact (BipartiteModel.tensor S.ψ).one_sub_povmValue_adapt_le (fun x => (S.PA.toPOVM x).toIn) (fun y => (S.PB.toPOVM y).toIn)
    (norm_evec_eq_one S.ψ_unit) G' qA qB rA rB C hD hμ

/-! ## Derandomization -/

/-- **The averaged form of `one_sub_value_adapt_le`.** The push-forward bound need only hold on
average over a finite family of question maps; some member of the family then achieves the
conclusion. This is how a reduction that must *choose* a preimage of each target question pays
back the size of the fibre. -/
theorem exists_one_sub_value_adapt_le {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (S : TensorProductStrategy G) (G' : Game X' Y' A' B')
    (qA : Seed → X' → X) (qB : Seed → Y' → Y) (rA : Seed → X' → A → A')
    (rB : Seed → Y' → B → B') (C : ℝ)
    (hD : ∀ σ x' y' a b, G'.μ x' y' ≠ 0 →
      G.D (qA σ x') (qB σ y') a b = true → G'.D x' y' (rA σ x' a) (rB σ y' b) = true)
    (hμ : ∀ x y, (∑ σ, ∑ x' ∈ Finset.univ.filter (fun x' => qA σ x' = x),
        ∑ y' ∈ Finset.univ.filter (fun y' => qB σ y' = y), G'.μ x' y')
      ≤ (Fintype.card Seed : ℝ) * (C * G.μ x y)) :
    ∃ σ : Seed,
      1 - (S.adapt G' (qA σ) (qB σ) (rA σ) (rB σ)).value ≤ C * (1 - S.value) := by
  simp only [value_adapt, value_eq_tensor_povmValue S]
  exact (BipartiteModel.tensor S.ψ).exists_one_sub_povmValue_adapt_le (fun x => (S.PA.toPOVM x).toIn) (fun y => (S.PB.toPOVM y).toIn)
    (norm_evec_eq_one S.ψ_unit) G' qA qB rA rB C hD hμ

end Adapt

end TensorProductStrategy

end MIPRE

end


