-- Prove2me | Definitions.hex_1f.hex_92.Def_NCTBatch161
-- name    : NCTBatch161
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:33:10.064247+00:00
-- url     : https://prove2.me/theorems/1f92ed40-c90f-5abe-b1a2-4443f162bea4
-- title:
--   Conditional distributions in the hiding tests
-- statement:
--   The normalizer relates the original sampling distribution to the distribution conditioned on a prefix. The identities for the auxiliary kernel and the prefix guard allow the hiding argument to proceed by induction.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/HidingInduction.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.ConditionalNormalizer, MIPRE.Foundations.Introspection.AuxiliaryDualKernel, MIPRE.Foundations.Introspection.AmbientMixing, MIPRE.Foundations.Introspection.PrefixGuard, MIPRE.Foundations.Introspection.ConditionalNormalizerExact.

import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_f3.hex_79.Def_NCTBatch054
import Definitions.hex_69.hex_43.Def_NCTBatch096

/- MIPRE.Foundations.Introspection.ConditionalNormalizer -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Replacing a conditional hiding normalizer by its ideal prefix

The coarse outcome map may depend on the retained conditioning label. Positivity
of the ideal commuting prefix/fine-projector products lets us retain the fine
agreement without a factor depending on either outcome alphabet. The resulting
replacement costs three times each of the conditional, prefix, and fine errors.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the fine and conditioning
measurements of the second player are families in its algebra, and `A ⊗ B` is
`πA A * πB B`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Classical

set_option linter.unusedSectionVars false

section Ring

variable {R : Type*} [Ring R] [StarRing R] {I Y Z : Type*} [Fintype I] [DecidableEq I]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Jointly reading two commuting projective measurements gives a projective measurement. -/
theorem isPVMIn_joint {A B : Type*} [Fintype A] [Fintype B] {P : A → R} {Q : B → R}
    (hP : IsPVMIn P) (hQ : IsPVMIn Q) (hc : ∀ a b, Commute (P a) (Q b)) :
    IsPVMIn (fun ab : A × B => P ab.1 * Q ab.2) where
  star_eq ab := by
    rw [star_mul, hP.star_eq, hQ.star_eq]
    exact (hc ab.1 ab.2).eq.symm
  idem ab := by
    rw [mul_assoc, ← mul_assoc (Q ab.2), (hc ab.1 ab.2).eq.symm,
      mul_assoc (P ab.1), hQ.idem, ← mul_assoc, hP.idem]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hQ.sum_eq_one, mul_one]
    exact hP.sum_eq_one
  orthogonal {ab ab'} h := by
    rw [mul_assoc, ← mul_assoc (Q ab.2), ← (hc ab'.1 ab.2).eq, mul_assoc, ← mul_assoc]
    by_cases h1 : ab.1 = ab'.1
    · have h2 : ab.2 ≠ ab'.2 := fun h2 => h (Prod.ext h1 h2)
      rw [hQ.orthogonal h2, mul_zero]
    · rw [hP.orthogonal h1, zero_mul]

/-- The ideal joint outcome: its prefix times the fine family coarsened with
the map selected by that prefix. -/
def conditionalIdeal (P : I → R) (Q : Y → R) (f : Y → I → Z) (p : Y × Z) : R :=
  Q p.1 * fibSumIn P (f p.1) p.2

theorem commute_fibSum_right (P : I → R) (Q : Y → R)
    (hc : ∀ y i, Commute (Q y) (P i)) (f : I → Z) (y : Y) (z : Z) :
    Commute (Q y) (fibSumIn P f z) := by
  apply Commute.sum_right
  intro i _
  exact hc y i

/-- Conditional ideal outcomes form a complete PVM although their coarse maps vary. -/
theorem conditionalIdeal_isPVM (P : I → R) (Q : Y → R) (f : Y → I → Z) (hP : IsPVMIn P)
    (hQ : IsPVMIn Q) (hc : ∀ y i, Commute (Q y) (P i)) : IsPVMIn (conditionalIdeal P Q f) where
  star_eq p :=
    (isPVMIn_joint hQ (isPVMIn_fibSumIn hP (f p.1))
      (commute_fibSum_right P Q hc _)).star_eq p
  idem p :=
    (isPVMIn_joint hQ (isPVMIn_fibSumIn hP (f p.1))
      (commute_fibSum_right P Q hc _)).idem p
  sum_eq_one := by
    simp only [conditionalIdeal, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (isPVMIn_fibSumIn hP _).sum_eq_one, mul_one]
    exact hQ.sum_eq_one
  orthogonal {p p'} h := by
    unfold conditionalIdeal
    rw [mul_assoc, ← mul_assoc (fibSumIn P (f p.1) p.2),
      ← (commute_fibSum_right P Q hc (f p.1) p'.1 p.2).eq, mul_assoc, ← mul_assoc]
    by_cases h1 : p.1 = p'.1
    · have h2 : p.2 ≠ p'.2 := fun h2 => h (Prod.ext h1 h2)
      rw [← h1, (isPVMIn_fibSumIn hP (f p.1)).orthogonal h2, mul_zero]
    · rw [hQ.orthogonal h1, zero_mul]

theorem conditionalIdeal_mul_normalizer (P : I → R) (Q : Y → R)
    (f : Y → I → Z) (hQ : IsPVMIn Q) (hc : ∀ y i, Commute (Q y) (P i)) (p : Y × Z) :
    conditionalIdeal P Q f p * Q p.1 = conditionalIdeal P Q f p := by
  unfold conditionalIdeal
  rw [mul_assoc, ← (commute_fibSum_right P Q hc (f p.1) p.1 p.2).eq,
    ← mul_assoc, hQ.idem]

end Ring

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {I Y Z : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- Keyed coarse agreement dominates fine agreement when the ideal normalizers
commute with the fine ideal PVM. All extra cross terms are positive. -/
theorem conditional_coarse_overlap (M : I → 𝒜) (P : I → ℬ) (Q : Y → ℬ)
    (f : Y → I → Z) (hM : IsPVMIn M) (hP : IsPVMIn P) (hQ : IsPVMIn Q)
    (hc : ∀ y i, Commute (Q y) (P i)) :
    (∑ i, Ψ.bornProb (M i) (P i)) ≤
      ∑ p : Y × Z, Ψ.bornProb (fibSumIn M (f p.1) p.2) (conditionalIdeal P Q f p) := by
  have hjoint := isPVMIn_joint hQ hP hc
  have hfib (y : Y) (z : Z) :
      Ψ.bornProb (fibSumIn M (f y) z) (conditionalIdeal P Q f (y, z)) =
        ∑ i ∈ univ.filter (fun i => f y i = z),
          ∑ j ∈ univ.filter (fun j => f y j = z), Ψ.bornProb (M i) (Q y * P j) := by
    simp only [conditionalIdeal, fibSumIn, Finset.mul_sum]
    rw [Ψ.bornProb_sum_left]
    exact Finset.sum_congr rfl fun i _ => Ψ.bornProb_sum_right _ _ _
  have hdiag (y : Y) (z : Z) :
      (∑ i ∈ univ.filter (fun i => f y i = z), Ψ.bornProb (M i) (Q y * P i)) ≤
        Ψ.bornProb (fibSumIn M (f y) z) (conditionalIdeal P Q f (y, z)) := by
    rw [hfib]
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.single_le_sum
      (fun j _ => Ψ.bornProb_nonneg (hM.nonneg i) (hjoint.nonneg (y, j))) hi
  have hsum (y : Y) :
      (∑ i, Ψ.bornProb (M i) (Q y * P i)) ≤
        ∑ z, Ψ.bornProb (fibSumIn M (f y) z) (conditionalIdeal P Q f (y, z)) := by
    calc
      _ = ∑ z, ∑ i ∈ univ.filter (fun i => f y i = z),
          Ψ.bornProb (M i) (Q y * P i) := (Finset.sum_fiberwise _ _ _).symm
      _ ≤ _ := Finset.sum_le_sum fun z _ => hdiag y z
  have hrecover : (∑ y, ∑ i, Ψ.bornProb (M i) (Q y * P i)) =
      ∑ i, Ψ.bornProb (M i) (P i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Ψ.bornProb_sum_right, ← Finset.sum_mul, hQ.sum_eq_one, one_mul]
  rw [← hrecover, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun y _ => hsum y

/-- With the ideal prefix attached, keyed coarse-graining costs no more than
the fine cross-party squared error. -/
theorem conditional_coarse_ideal_distance (hΨ : ‖Ψ.ψ‖ = 1)
    (M : I → 𝒜) (P : I → ℬ) (Q : Y → ℬ)
    (f : Y → I → Z) (hM : IsPVMIn M) (hP : IsPVMIn P) (hQ : IsPVMIn Q)
    (hc : ∀ y i, Commute (Q y) (P i)) :
    (∑ p : Y × Z, Ψ.snorm
      (Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (Q p.1) - Ψ.πB (conditionalIdeal P Q f p)) ^ 2) ≤
      ∑ i, Ψ.xSqNorm (M i) (P i) := by
  let C (p : Y × Z) := Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (Q p.1)
  have hFib y := isPVMIn_fibSumIn hM (f y)
  have hCsa p : star (C p) = C p := by
    rw [Ψ.star_πA_mul_πB, (hFib p.1).star_eq, hQ.star_eq]
  have hC0 p : 0 ≤ Ψ.π (C p) := by
    rw [map_mul]
    exact ((Ψ.commute _ _).map Ψ.π).mul_nonneg (Ψ.π_πA_nonneg ((hFib p.1).nonneg p.2))
      (Ψ.π_πB_nonneg (hQ.nonneg p.1))
  have hCsum : ∑ p, Ψ.π (C p) ≤ 1 := by
    apply le_of_eq
    rw [← map_sum]
    simp only [C, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul, ← map_sum, (hFib _).sum_eq_one, map_one, one_mul, ← map_sum,
      hQ.sum_eq_one, map_one]
  have hprod p : Ψ.πB (conditionalIdeal P Q f p) * C p =
      Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (conditionalIdeal P Q f p) := by
    simp only [C]
    rw [← mul_assoc, ← (Ψ.commute _ _).eq, mul_assoc, ← map_mul,
      conditionalIdeal_mul_normalizer P Q f hQ hc]
  have hdist := submeasurement_agreement_dist Ψ.toStateModel hΨ
    (fun p => Ψ.πB (conditionalIdeal P Q f p)) C
    ((conditionalIdeal_isPVM P Q f hP hQ hc).map Ψ.πB) hCsa hC0 hCsum
  have heq p : Ψ.qform (Ψ.πB (conditionalIdeal P Q f p) * C p) =
      Ψ.bornProb (fibSumIn M (f p.1) p.2) (conditionalIdeal P Q f p) := by
    rw [hprod]
    rfl
  simp_rw [heq] at hdist
  have hcoarse := conditional_coarse_overlap Ψ M P Q f hM hP hQ hc
  have hfine := Ψ.one_sub_sum_bornProb_eq hΨ hM hP
  have horient : (∑ p : Y × Z, Ψ.snorm
      (Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (Q p.1) - Ψ.πB (conditionalIdeal P Q f p)) ^ 2) =
      ∑ p : Y × Z, Ψ.snorm (Ψ.πB (conditionalIdeal P Q f p) - C p) ^ 2 := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Ψ.snorm_sub_comm]
  rw [horient]
  linarith

omit [PartialOrder ℬ] [StarOrderedRing ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜] in
/-- Summing the complete keyed Alice PVM removes it from the normalizer error. -/
theorem conditional_normalizer_change (M : I → 𝒜) (R Q : Y → ℬ)
    (f : Y → I → Z) (hM : IsPVMIn M) :
    (∑ p : Y × Z, Ψ.snorm
      (Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (R p.1) -
        Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (Q p.1)) ^ 2) ≤
      ∑ y, Ψ.snorm (Ψ.πB (R y - Q y)) ^ 2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro y _
  have h := Ψ.sum_snorm_sq_mul_le (fun z => Ψ.πA (fibSumIn M (f y) z))
    (Ψ.isColContraction_of_isPVMIn ((isPVMIn_fibSumIn hM (f y)).map Ψ.πA)) (Ψ.πB (R y - Q y))
  simpa only [map_sub, mul_sub] using h

omit [PartialOrder ℬ] [StarOrderedRing ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜] in
/-- Replace the actual conditioning marginal by the commuting ideal prefix.
There is no factor depending on the fine, coarse, or conditioning alphabet. -/
theorem conditional_coarse_ideal_replacement [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [PartialOrder ℬ] [StarOrderedRing ℬ] (hΨ : ‖Ψ.ψ‖ = 1)
    (M : I → 𝒜) (P : I → ℬ) (Q : Y → ℬ) (B : Y × Z → ℬ) (f : Y → I → Z)
    (hM : IsPVMIn M) (hP : IsPVMIn P) (hQ : IsPVMIn Q)
    (hc : ∀ y i, Commute (Q y) (P i)) {α η ε : ℝ}
    (hfine : ∑ i, Ψ.xSqNorm (M i) (P i) ≤ ε)
    (hnorm : ∑ y, Ψ.snorm (Ψ.πB ((∑ z, B (y, z)) - Q y)) ^ 2 ≤ η)
    (hconditional : ∑ p : Y × Z, Ψ.snorm
      (Ψ.πB (B p) - Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (∑ z, B (p.1, z))) ^ 2 ≤ α) :
    (∑ p : Y × Z, Ψ.snorm (Ψ.πB (B p) - Ψ.πB (conditionalIdeal P Q f p)) ^ 2) ≤
      3 * α + 3 * η + 3 * ε := by
  have hcoarse := conditional_coarse_ideal_distance Ψ hΨ M P Q f hM hP hQ hc
  have hnorm' := conditional_normalizer_change Ψ M (fun y => ∑ z, B (y, z)) Q f hM
  have htri := Ψ.sum_snorm_sq_triangle3 univ (fun p => Ψ.πB (B p))
    (fun p : Y × Z => Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (∑ z, B (p.1, z)))
    (fun p : Y × Z => Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (Q p.1))
    (fun p => Ψ.πB (conditionalIdeal P Q f p))
  linarith

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.AuxiliaryDualKernel -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Coordinate-independent kernel tests for auxiliary dual answers

The semantic dual uses a chosen local enumeration, but equality of its outputs
is characterized intrinsically by the ambient dot product. The general finite
index API permits coordinate transport without transporting chosen complements.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryDual
open Finset
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {S : Finset ι}

/-- The semantic local dual, inserted back into the ambient register. -/
def registerDual (L : CL.RegLinear F S) : (ι → F) →ₗ[F] (ι → F) :=
  coordinateInsert S ∘ₗ CL.lperp (coordinateLinear L) ∘ₗ coordinateRestrict S

theorem coordinateInsert_injective : Function.Injective (coordinateInsert (F := F) S) := by
  intro x y h
  simpa only [coordinateRestrict_insert] using congrArg (coordinateRestrict S) h

theorem coordinate_dot_sum (x y : ι → F) :
    CL.dotForm F (Fintype.card S) (coordinateRestrict S x) (coordinateRestrict S y) =
      ∑ i, x i * CL.proj S y i := by
  calc
    _ = ∑ i : S, x i * y i := by
      simpa only [CL.dotForm_apply, coordinateRestrict, LinearMap.coe_mk, AddHom.coe_mk] using
        (Fintype.equivFin S).symm.sum_comp (fun i : S => x i * y i)
    _ = ∑ i ∈ S, x i * y i := Finset.sum_coe_sort S (fun i => x i * y i)
    _ = _ := by simp [CL.proj_apply, mul_ite]

theorem coordinateLinear_zero_iff (L : CL.RegLinear F S) (x : ι → F) :
    coordinateLinear L (coordinateRestrict S x) = 0 ↔ L x = 0 := by
  constructor
  · intro h
    have hi := congrArg (coordinateInsert S) h
    simpa only [coordinateInsert_linear, coordinateInsert_restrict,
      CL.RegLinear.apply_proj, map_zero] using hi
  · intro h
    rw [coordinateLinear_restrict, h, map_zero]

theorem registerDual_zero_iff_local (L : CL.RegLinear F S) (x : ι → F) :
    registerDual L x = 0 ↔
      coordinateRestrict S x ∈ CL.perp (coordinateLinear L).ker := by
  change coordinateInsert S (CL.lperp (coordinateLinear L) (coordinateRestrict S x)) = 0 ↔ _
  rw [← map_zero (coordinateInsert (F := F) S), coordinateInsert_injective.eq_iff]
  change coordinateRestrict S x ∈ (CL.lperp (coordinateLinear L)).ker ↔ _
  rw [CL.ker_lperp]

/-- Intrinsic kernel characterization on any finite ambient coordinate type. -/
theorem registerDual_zero_iff_dot (L : CL.RegLinear F S) (x : ι → F) :
    registerDual L x = 0 ↔ ∀ y : ι → F, L y = 0 → ∑ i, y i * CL.proj S x i = 0 := by
  rw [registerDual_zero_iff_local, CL.mem_perp]
  constructor
  · intro h y hy
    have hc := h (coordinateRestrict S y) ((coordinateLinear_zero_iff L y).mpr hy)
    exact (coordinate_dot_sum y x).symm.trans hc
  · intro h y hy
    change coordinateLinear L y = 0 at hy
    have hk : L (coordinateInsert S y) = 0 := by
      rw [← coordinateInsert_linear, hy, map_zero]
    have hc := h (coordinateInsert S y) hk
    rw [← coordinate_dot_sum, coordinateRestrict_insert] at hc
    exact hc

theorem registerDual_eq_iff_dot (L : CL.RegLinear F S) (x y : ι → F) :
    registerDual L x = registerDual L y ↔
      ∀ z : ι → F, L z = 0 → ∑ i, z i * CL.proj S (x - y) i = 0 := by
  rw [← registerDual_zero_iff_dot, map_sub, sub_eq_zero]

theorem registerDual_idempotent (L : CL.RegLinear F S) (x : ι → F) :
    registerDual L (registerDual L x) = registerDual L x := by
  simp only [registerDual, LinearMap.comp_apply, coordinateRestrict_insert]
  congr 1
  apply map_canonLin_of_le_ker
  rw [CL.ker_lperp]

section FiniteCoordinates
variable {n : ℕ} {T : Finset (Fin n)}

/-- The local-coordinate dual kernel can be tested on a projected ambient vector. -/
theorem registerDual_zero_iff (L : CL.RegLinear F T) (x : Fin n → F) :
    registerDual L x = 0 ↔ CL.proj T x ∈ CL.perp L.toLinearMap.ker := by
  simpa only [CL.mem_perp, CL.dotForm_apply, LinearMap.mem_ker,
    CL.RegLinear.toLinearMap_apply] using registerDual_zero_iff_dot L x

/-- Comparing two semantic dual labels is an ambient row-space membership test. -/
theorem registerDual_eq_iff (L : CL.RegLinear F T) (x y : Fin n → F) :
    registerDual L x = registerDual L y ↔
      CL.proj T (x - y) ∈ CL.perp L.toLinearMap.ker := by
  rw [← registerDual_zero_iff, map_sub, sub_eq_zero]

end FiniteCoordinates
end MIPRE.Introspection.AuxiliaryDual
end

end

/- MIPRE.Foundations.Introspection.AmbientMixing -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Pauli mixing for nested registers in one ambient EPR state

This is the ambient-register form of the paper's `lem:mixing`. A measurement
acts on `V` and the original ancilla, and the selected Pauli readout acts on
`U ⊆ V`. Its extracted POVMs act on `V \ U` and that same ancilla. All three
hypotheses and the conclusion use the one ambient EPR state. Restricting to
the local register and returning to the ambient register are exact operations.

In the register model `Ξ.reg (ι → F)` (Phase 4 of `planning/mipco-track.md`): the extension of a
local operator by the identity on the ambient complement is `regExtendHom`, the homomorphism of the
register extension `BipartiteModel.regExtend`, which carries the state exactly.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Weyl Classical

set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]

/-- Extend an operator on `V` and the ancilla by identity on `V`'s ambient complement. -/
def ambientOperator (V : Finset ι) (M : Matrix (V → F) (V → F) 𝒜) :
    Matrix (ι → F) (ι → F) 𝒜 := regExtendHom (ambientSplit V) M

/-- The selected readout, embedded into the original ambient space. -/
def ambientReadout (U V : Finset ι) (hUV : U ⊆ V)
    (w : (Fin (Fintype.card U) → F) →
      Matrix (Fin (Fintype.card U) → F) (Fin (Fintype.card U) → F) ℂ)
    (L : (Fin (Fintype.card U) → F) →ₗ[F] (Fin (Fintype.card U) → F))
    (y : Fin (Fintype.card U) → F) : Matrix (ι → F) (ι → F) 𝒜 :=
  ambientOperator V (registerReadout (coordinateSplit U V hUV) w L y)

/-- A local operator extended to the ambient register has its state error on the local EPR
factor. -/
theorem stateSqNorm_ambientOperator (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (V : Finset ι)
    (M : Matrix (V → F) (V → F) 𝒜) :
    (Ξ.reg (ι → F)).stateSqNorm (regExtendHom (ambientSplit V) M) =
      (Ξ.reg (V → F)).stateSqNorm M := by
  have h := BipartiteModel.LocalIsometry.stateSqNorm_of_W_ψ (Ξ.regExtend_W_ψ (ambientSplit V)) M
  rwa [BipartiteModel.regExtend_ΦA_eq] at h

/-- Ambient consistency of the first outcome with the selected `Z` readout. -/
def ambientMarginalError (U V : Finset ι) (hUV : U ⊆ V)
    (L : CL.RegLinear F U) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (Fin (Fintype.card U) → F) × A → Matrix (V → F) (V → F) 𝒜) : ℝ :=
  ∑ y, (Ξ.reg (ι → F)).stateSqNorm
    ((∑ a, ambientOperator V (M (y, a))) - ambientReadout U V hUV wZ (coordinateLinear L) y)

/-- Ambient commutation with a selected Pauli readout. -/
def ambientCommutatorError (U V : Finset ι) (hUV : U ⊆ V) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (Fin (Fintype.card U) → F) × A → Matrix (V → F) (V → F) 𝒜)
    (w : (Fin (Fintype.card U) → F) →
      Matrix (Fin (Fintype.card U) → F) (Fin (Fintype.card U) → F) ℂ)
    (L : (Fin (Fintype.card U) → F) →ₗ[F] (Fin (Fintype.card U) → F)) : ℝ :=
  ∑ p, ∑ y, (Ξ.reg (ι → F)).stateSqNorm
    (ambientOperator V (M p) * ambientReadout U V hUV w L y -
      ambientReadout U V hUV w L y * ambientOperator V (M p))

/-- Consistency on the ambient state is exactly consistency on the local EPR factor. -/
theorem ambientMarginalError_eq (U V : Finset ι) (hUV : U ⊆ V)
    (L : CL.RegLinear F U) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (Fin (Fintype.card U) → F) × A → Matrix (V → F) (V → F) 𝒜) :
    ambientMarginalError U V hUV L Ξ M =
      registerMarginalError (coordinateSplit U V hUV) (coordinateLinear L) Ξ M := by
  unfold ambientMarginalError registerMarginalError ambientReadout ambientOperator
  simp_rw [← map_sum, ← map_sub, stateSqNorm_ambientOperator]

/-- Commutation on the ambient state is exactly commutation on the local EPR factor. -/
theorem ambientCommutatorError_eq (U V : Finset ι) (hUV : U ⊆ V) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (Fin (Fintype.card U) → F) × A → Matrix (V → F) (V → F) 𝒜)
    (w : (Fin (Fintype.card U) → F) →
      Matrix (Fin (Fintype.card U) → F) (Fin (Fintype.card U) → F) ℂ)
    (L : (Fin (Fintype.card U) → F) →ₗ[F] (Fin (Fintype.card U) → F)) :
    ambientCommutatorError U V hUV Ξ M w L =
      registerCommutatorError (coordinateSplit U V hUV) Ξ M w L := by
  unfold ambientCommutatorError registerCommutatorError ambientReadout ambientOperator
  simp_rw [← map_mul, ← map_sub, stateSqNorm_ambientOperator]

/-- **Ambient Pauli mixing.** The finite-set register inclusions, the CL linear maps,
and the one global EPR state are supplied directly. The output measurements have precisely
the local residual register as support. All answer values, including those outside the
linear map's range, occur in the sums; the error is at most `56 sqrt ε`. -/
theorem exists_ambient_pauli_mixing [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
    {X : Type*} [Fintype X]
    (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1)
    (U V : X → Finset ι) (hUV : ∀ x, U x ⊆ V x)
    (L : (x : X) → CL.RegLinear F (U x))
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (M : (x : X) → POVMIn ((Fin (Fintype.card (U x)) → F) × A) (Matrix (V x → F) (V x → F) 𝒜))
    (hM : ∀ x, IsPVMIn (M x).op)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmarg : ∑ x, D x * ambientMarginalError (U x) (V x) (hUV x) (L x) Ξ (M x).op ≤ ε)
    (hZ : ∑ x, D x * ambientCommutatorError (U x) (V x) (hUV x) Ξ (M x).op wZ
      LinearMap.id ≤ ε)
    (hX : ∑ x, D x * ambientCommutatorError (U x) (V x) (hUV x) Ξ (M x).op wX
      (CL.lperp (coordinateLinear (L x))) ≤ ε) :
    ∃ Q : (x : X) → (Fin (Fintype.card (U x)) → F) →
        POVMIn A (Matrix (↥(V x \ U x) → F) (↥(V x \ U x) → F) 𝒜),
      (∑ x, D x * ∑ p : (Fin (Fintype.card (U x)) → F) × A,
        (Ξ.reg (ι → F)).stateSqNorm
          (ambientOperator (V x) ((M x).op p) -
            ambientOperator (V x) (regSplitHom (coordinateSplit (U x) (V x) (hUV x))
              (smulKron ((Q x p.1).op p.2) (synOf wZ (coordinateLinear (L x)) p.1))))) ≤
        56 * Real.sqrt ε := by
  simp_rw [ambientMarginalError_eq] at hmarg
  simp_rw [ambientCommutatorError_eq] at hZ hX
  obtain ⟨Q, hQ⟩ := exists_register_mixing_sqrt D hD0 hD1
    (fun x => coordinateSplit (U x) (V x) (hUV x))
    (fun x => coordinateLinear (L x)) Ξ hΞ M hM hε0 hε1 hmarg hZ hX
  refine ⟨Q, ?_⟩
  unfold ambientOperator
  simp_rw [← map_sub, stateSqNorm_ambientOperator]
  exact hQ

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.PrefixGuard -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Semantic prefix guards for executable introspection

A Hide answer at level `k` must have an attained `k`-stage prefix. A Read
answer must have an attained penultimate prefix. Constructor validity remains
the responsibility of the existing typed format check.
-/

noncomputable section
namespace MIPRE.Introspection.PrefixGuard
open Classical

variable {F ι A PA P : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The local image condition imposed by the executable prefix scan. -/
def holds (L : Bool → CL.CLFun F ι ℓ) :
    QuestionType P ℓ → ParsedAnswer (ι → F) A PA → Prop
  | .inr (.hide k, w), .hide y _ _ =>
      ∃ x, ((L w).truncate k.val).eval x = (L w).outputPrefix k.val y
  | .inr (.read, w), .read y _ _ =>
      ∃ x, ((L w).truncate (ℓ - 1)).eval x = (L w).outputPrefix (ℓ - 1) y
  | _, _ => True

/-- Boolean presentation of the local guard; executable scans implement this proposition. -/
def check (L : Bool → CL.CLFun F ι ℓ) (t : QuestionType P ℓ)
    (a : ParsedAnswer (ι → F) A PA) : Bool := decide (holds L t a)

@[simp] theorem check_eq_true (L : Bool → CL.CLFun F ι ℓ) (t : QuestionType P ℓ)
    (a : ParsedAnswer (ι → F) A PA) : check L t a = true ↔ holds L t a := by
  simp [check]

end MIPRE.Introspection.PrefixGuard

end
end

/- MIPRE.Foundations.Introspection.ConditionalNormalizerExact -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exact conditional products from rejected-outcome orthogonality

Stated in any `⋆`-ring (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Classical

set_option linter.unusedSectionVars false

variable {R : Type*} [Ring R] [StarRing R] {I O Y Z : Type*}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- A complete family restricted to its only possible coarse outcome acts as
the identity on a compatible projector. -/
theorem fibSum_mul_of_reject (P : I → R) (T : R)
    (hP : ∑ i, P i = 1) (f : I → Z) (z₀ : Z)
    (hzero : ∀ i, f i ≠ z₀ → P i * T = 0) (z : Z) :
    fibSumIn P f z * T = if z = z₀ then T else 0 := by
  rw [fibSumIn, Finset.sum_mul, Finset.sum_filter]
  by_cases hz : z = z₀
  · subst z
    rw [if_pos rfl]
    calc
      _ = ∑ i, P i * T := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : f i = z₀
        · simp [hi]
        · simp [hi, hzero i hi]
      _ = T := by rw [← Finset.sum_mul, hP, one_mul]
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : f i = z
    · simp [hi, hzero i (by simpa only [hi] using hz)]
    · simp [hi]

/-- If a later PVM's prefix is selected by `Q`, and all rejected keyed
comparisons are orthogonal, the conditional ideal product is exactly its
coarse later measurement. -/
theorem conditionalIdeal_eq_coarse_of_reject
    (P : I → R) (N : O → R) (Q : Y → R)
    (f : Y → I → Z) (g : O → Y × Z)
    (hP : IsPVMIn P) (hN : IsPVMIn N)
    (hc : ∀ y i, Commute (Q y) (P i))
    (hprefix : ∀ y o, Q y * N o = if (g o).1 = y then N o else 0)
    (hreject : ∀ i o, f (g o).1 i ≠ (g o).2 → P i * N o = 0)
    (p : Y × Z) : conditionalIdeal P Q f p = fibSumIn N g p := by
  calc
    _ = conditionalIdeal P Q f p * (∑ o, N o) := by rw [hN.sum_eq_one, mul_one]
    _ = ∑ o, if g o = p then N o else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [conditionalIdeal, (commute_fibSum_right P Q hc (f p.1) p.1 p.2).eq,
        mul_assoc, hprefix]
      by_cases hy : (g o).1 = p.1
      · rw [if_pos hy]
        have hf := fibSum_mul_of_reject P (N o) hP.sum_eq_one (f (g o).1) (g o).2
          (fun i hi => hreject i o hi) p.2
        rw [hy] at hf
        rw [hf]
        by_cases hz : p.2 = (g o).2
        · have hg : g o = p := Prod.ext hy hz.symm
          simp [hz, hg]
        · have hg : g o ≠ p := by intro he; exact hz (congrArg Prod.snd he).symm
          simp [hz, hg]
      · have hg : g o ≠ p := by intro he; exact hy (congrArg Prod.fst he)
        simp [hy, hg]
    _ = _ := by rw [fibSumIn, Finset.sum_filter]

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.HidingInduction -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # One product-form induction step from the coarse joint measurements

The two commutators needed by Pauli mixing are derived from the tested
marginals of actual projective measurements on the other party. Coarse-graining
is performed before applying the commutation analysis. The error does not
depend on the size of a coarse-graining fibre.

The final theorem constructs the residual POVMs on `V \ U`, from averaged
cross-party errors on one ambient EPR state. Identifying these measurements
with the prefix-conditioned introspection strategy is a separate obligation.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`). The coarse joint measurement
is a projective measurement in the other player's algebra, and the ambient EPR state is the
register model `Ξ.reg (ι → F)`: a local measurement on `V` is a POVM of `V → F` block matrices over
the first player's algebra of `Ξ`, carried to the ambient register by `ambientOperator`, and the
residual POVMs are `V \ U → F` block matrices over that algebra, placed beside the selected Pauli
readout by `regSplitHom`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Weyl Classical

set_option linter.unusedSectionVars false

section Coarse

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {A C O : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype O]

/-- Consistency with the first marginal of an actual coarse joint measurement. -/
def coarseJointLeftError (M : POVMIn A 𝒜) (B : POVMIn O ℬ) (f : O → A × C) : ℝ :=
  ∑ a, Ψ.xSqNorm (M.op a) (∑ c, (B.map f).op (a, c))

/-- Consistency with the second marginal of the same coarse joint measurement. -/
def coarseJointRightError (N : POVMIn C 𝒜) (B : POVMIn O ℬ) (f : O → A × C) : ℝ :=
  ∑ c, Ψ.xSqNorm (N.op c) (∑ a, (B.map f).op (a, c))

theorem coarseJointLeftError_nonneg (M : POVMIn A 𝒜) (B : POVMIn O ℬ) (f : O → A × C) :
    0 ≤ coarseJointLeftError Ψ M B f :=
  Finset.sum_nonneg fun _ _ => Ψ.xSqNorm_nonneg _ _

theorem coarseJointRightError_nonneg (N : POVMIn C 𝒜) (B : POVMIn O ℬ) (f : O → A × C) :
    0 ≤ coarseJointRightError Ψ N B f :=
  Finset.sum_nonneg fun _ _ => Ψ.xSqNorm_nonneg _ _

/-- The coarse joint measurement is used directly. In particular this theorem
does not coarse-grain an already established commutator estimate. -/
theorem coarse_joint_commutator_bound (M : POVMIn A 𝒜) (N : POVMIn C 𝒜) (B : POVMIn O ℬ)
    (hB : IsPVMIn B.op) (f : O → A × C) :
    (∑ a, ∑ c, Ψ.stateSqNorm (M.op a * N.op c - N.op c * M.op a)) ≤
      16 * (coarseJointLeftError Ψ M B f + coarseJointRightError Ψ N B f) := by
  have hBf : IsPVMIn (B.map f).op := by
    rw [show (B.map f).op = _ from funext (POVMIn.map_op f B)]
    exact hB.coarse f
  have h := Ψ.commutation_analysis (A := M) (Cm := N) hBf
    (δ := coarseJointLeftError Ψ M B f + coarseJointRightError Ψ N B f)
    (le_add_of_nonneg_right (coarseJointRightError_nonneg Ψ N B f))
    (le_add_of_nonneg_left (coarseJointLeftError_nonneg Ψ M B f))
  simpa only [Fintype.sum_prod_type] using h

end Coarse

section Ambient

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]

/-- Embedding in the ambient register preserves the projective measurement. -/
theorem ambientOperator_isPVM (V : Finset ι)
    {M : A → Matrix (V → F) (V → F) 𝒜} (hM : IsPVMIn M) :
    IsPVMIn (fun a => ambientOperator V (M a)) :=
  hM.pushforward (regExtendHom_one (ambientSplit V))

/-- Projectivity of a selected linear Pauli readout in the original register. -/
theorem ambientReadout_isPVM (U V : Finset ι) (hUV : U ⊆ V)
    (w : (Fin (Fintype.card U) → F) →
      Matrix (Fin (Fintype.card U) → F) (Fin (Fintype.card U) → F) ℂ)
    (hw : IsWeylFamily w)
    (L : (Fin (Fintype.card U) → F) →ₗ[F] (Fin (Fintype.card U) → F)) :
    IsPVMIn (ambientReadout (𝒜 := 𝒜) U V hUV w L) := by
  have h : IsPVMIn fun y =>
      smulKron (1 : Matrix (↥(V \ U) → F) (↥(V \ U) → F) 𝒜) (synOf w L y) :=
    (linear_measurement_isPVM w hw L).toIn.smulKron_one
  exact ambientOperator_isPVM V (h.pushforward (regSplitHom_one (coordinateSplit U V hUV)))

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- The actual ambient POVM of a projective local measurement. -/
def ambientProjectivePOVM (V : Finset ι) (M : POVMIn A (Matrix (V → F) (V → F) 𝒜))
    (hM : IsPVMIn M.op) : POVMIn A (Matrix (ι → F) (ι → F) 𝒜) :=
  (ambientOperator_isPVM V hM).toPOVMIn

@[simp] theorem ambientProjectivePOVM_mats (V : Finset ι)
    (M : POVMIn A (Matrix (V → F) (V → F) 𝒜)) (hM : IsPVMIn M.op) (a : A) :
    (ambientProjectivePOVM V M hM).op a = ambientOperator V (M.op a) := rfl

/-- The selected Pauli readout as a normalized positive measurement. -/
def ambientReadoutPOVM (U V : Finset ι) (hUV : U ⊆ V)
    (w : (Fin (Fintype.card U) → F) →
      Matrix (Fin (Fintype.card U) → F) (Fin (Fintype.card U) → F) ℂ)
    (hw : IsWeylFamily w)
    (L : (Fin (Fintype.card U) → F) →ₗ[F] (Fin (Fintype.card U) → F)) :
    POVMIn (Fin (Fintype.card U) → F) (Matrix (ι → F) (ι → F) 𝒜) :=
  (ambientReadout_isPVM U V hUV w hw L).toPOVMIn

@[simp] theorem ambientReadoutPOVM_mats (U V : Finset ι) (hUV : U ⊆ V)
    (w : (Fin (Fintype.card U) → F) →
      Matrix (Fin (Fintype.card U) → F) (Fin (Fintype.card U) → F) ℂ)
    (hw : IsWeylFamily w)
    (L : (Fin (Fintype.card U) → F) →ₗ[F] (Fin (Fintype.card U) → F))
    (y : Fin (Fintype.card U) → F) :
    (ambientReadoutPOVM (𝒜 := 𝒜) U V hUV w hw L).op y = ambientReadout U V hUV w L y := rfl

variable [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]
variable {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The six cross-party errors used in one product-form stage: two sampling
marginal comparisons, and the two marginal comparisons for each coarse joint
measurement. Every summand is evaluated on the same original ambient state. -/
def productStageTestError (U V : Finset ι) (hUV : U ⊆ V)
    (L : CL.RegLinear F U) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : POVMIn ((Fin (Fintype.card U) → F) × A) (Matrix (V → F) (V → F) 𝒜))
    (hM : IsPVMIn M.op)
    (BZ : POVMIn B (Matrix (ι → F) (ι → F) ℬ)) (BX : POVMIn C (Matrix (ι → F) (ι → F) ℬ))
    (fZ : B → ((Fin (Fintype.card U) → F) × A) × (Fin (Fintype.card U) → F))
    (fX : C → ((Fin (Fintype.card U) → F) × A) × (Fin (Fintype.card U) → F))
    (R : POVMIn (Fin (Fintype.card U) → F) (Matrix (ι → F) (ι → F) ℬ)) : ℝ :=
  (∑ y, (Ξ.reg (ι → F)).xSqNorm (∑ a, ambientOperator V (M.op (y, a))) (R.op y)) +
  (∑ y, (Ξ.reg (ι → F)).xSqNorm
    (ambientReadout U V hUV wZ (coordinateLinear L) y) (R.op y)) +
  coarseJointLeftError (Ξ.reg (ι → F)) (ambientProjectivePOVM V M hM) BZ fZ +
  coarseJointRightError (Ξ.reg (ι → F))
    (ambientReadoutPOVM U V hUV wZ isWeylFamily_wZ LinearMap.id) BZ fZ +
  coarseJointLeftError (Ξ.reg (ι → F)) (ambientProjectivePOVM V M hM) BX fX +
  coarseJointRightError (Ξ.reg (ι → F))
    (ambientReadoutPOVM U V hUV wX isWeylFamily_wX (CL.lperp (coordinateLinear L))) BX fX

/-- All three analytic premises of mixing follow from the actual coarse joint
measurements and a common opposite-party sampling marginal. -/
theorem productStage_mixing_premises (U V : Finset ι) (hUV : U ⊆ V)
    (L : CL.RegLinear F U) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : POVMIn ((Fin (Fintype.card U) → F) × A) (Matrix (V → F) (V → F) 𝒜))
    (hM : IsPVMIn M.op)
    (BZ : POVMIn B (Matrix (ι → F) (ι → F) ℬ)) (BX : POVMIn C (Matrix (ι → F) (ι → F) ℬ))
    (hBZ : IsPVMIn BZ.op) (hBX : IsPVMIn BX.op)
    (fZ : B → ((Fin (Fintype.card U) → F) × A) × (Fin (Fintype.card U) → F))
    (fX : C → ((Fin (Fintype.card U) → F) × A) × (Fin (Fintype.card U) → F))
    (R : POVMIn (Fin (Fintype.card U) → F) (Matrix (ι → F) (ι → F) ℬ)) :
    ambientMarginalError U V hUV L Ξ M.op ≤
        16 * productStageTestError U V hUV L Ξ M hM BZ BX fZ fX R ∧
    ambientCommutatorError U V hUV Ξ M.op wZ LinearMap.id ≤
        16 * productStageTestError U V hUV L Ξ M hM BZ BX fZ fX R ∧
    ambientCommutatorError U V hUV Ξ M.op wX (CL.lperp (coordinateLinear L)) ≤
        16 * productStageTestError U V hUV L Ξ M hM BZ BX fZ fX R := by
  let Ψ := Ξ.reg (ι → F)
  let MA := ambientProjectivePOVM V M hM
  let Z := ambientReadoutPOVM (F := F) (𝒜 := 𝒜) U V hUV wZ isWeylFamily_wZ LinearMap.id
  let X := ambientReadoutPOVM (𝒜 := 𝒜) U V hUV wX isWeylFamily_wX
    (CL.lperp (coordinateLinear L))
  have hZ := coarse_joint_commutator_bound Ψ MA Z BZ hBZ fZ
  have hX := coarse_joint_commutator_bound Ψ MA X BX hBX fX
  have hMarg := same_side_via_common_other Ψ
    (fun y => ∑ a, ambientOperator V (M.op (y, a)))
    (ambientReadout U V hUV wZ (coordinateLinear L)) (fun y => R.op y)
  have hm₁ : 0 ≤ ∑ y, Ψ.xSqNorm (∑ a, ambientOperator V (M.op (y, a))) (R.op y) :=
    Finset.sum_nonneg fun _ _ => Ψ.xSqNorm_nonneg _ _
  have hm₂ : 0 ≤ ∑ y, Ψ.xSqNorm (ambientReadout U V hUV wZ (coordinateLinear L) y) (R.op y) :=
    Finset.sum_nonneg fun _ _ => Ψ.xSqNorm_nonneg _ _
  have hz₁ := coarseJointLeftError_nonneg Ψ MA BZ fZ
  have hz₂ := coarseJointRightError_nonneg Ψ Z BZ fZ
  have hx₁ := coarseJointLeftError_nonneg Ψ MA BX fX
  have hx₂ := coarseJointRightError_nonneg Ψ X BX fX
  change ambientMarginalError U V hUV L Ξ M.op ≤ _ at hMarg
  change ambientCommutatorError U V hUV Ξ M.op wZ LinearMap.id ≤ _ at hZ
  change ambientCommutatorError U V hUV Ξ M.op wX (CL.lperp (coordinateLinear L)) ≤ _ at hX
  unfold productStageTestError
  change _ ≤ 16 * ((_ + _) + coarseJointLeftError Ψ MA BZ fZ +
    coarseJointRightError Ψ Z BZ fZ + coarseJointLeftError Ψ MA BX fX +
    coarseJointRightError Ψ X BX fX) ∧ _ ≤ _ ∧ _ ≤ _
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **One product-form extraction stage.** The input consists of the actual
projective local measurement, two opposite-party projective measurements with
explicit coarse outcome maps, and the sampling marginal. Small average test
errors construct the next POVMs on exactly `V \ U` and the original ancilla.
Neither commutation nor the product-form conclusion is assumed. -/
theorem exists_product_stage_of_coarse_tests {J : Type*} [Fintype J]
    (D : J → ℝ) (hD0 : ∀ j, 0 ≤ D j) (hD1 : ∑ j, D j = 1)
    (U V : J → Finset ι) (hUV : ∀ j, U j ⊆ V j)
    (L : (j : J) → CL.RegLinear F (U j))
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (M : (j : J) → POVMIn ((Fin (Fintype.card (U j)) → F) × A)
      (Matrix (V j → F) (V j → F) 𝒜))
    (hM : ∀ j, IsPVMIn (M j).op)
    (BZ : J → POVMIn B (Matrix (ι → F) (ι → F) ℬ))
    (BX : J → POVMIn C (Matrix (ι → F) (ι → F) ℬ))
    (hBZ : ∀ j, IsPVMIn (BZ j).op)
    (hBX : ∀ j, IsPVMIn (BX j).op)
    (fZ : (j : J) → B →
      ((Fin (Fintype.card (U j)) → F) × A) × (Fin (Fintype.card (U j)) → F))
    (fX : (j : J) → C →
      ((Fin (Fintype.card (U j)) → F) × A) × (Fin (Fintype.card (U j)) → F))
    (R : (j : J) → POVMIn (Fin (Fintype.card (U j)) → F) (Matrix (ι → F) (ι → F) ℬ))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : 16 * ε ≤ 1)
    (htests : ∑ j, D j * productStageTestError (U j) (V j) (hUV j)
      (L j) Ξ (M j) (hM j) (BZ j) (BX j) (fZ j) (fX j) (R j) ≤ ε) :
    ∃ Q : (j : J) → (Fin (Fintype.card (U j)) → F) →
        POVMIn A (Matrix (↥(V j \ U j) → F) (↥(V j \ U j) → F) 𝒜),
      (∑ j, D j * ∑ p : (Fin (Fintype.card (U j)) → F) × A,
        (Ξ.reg (ι → F)).stateSqNorm
          (ambientOperator (V j) ((M j).op p) -
            ambientOperator (V j) (regSplitHom (coordinateSplit (U j) (V j) (hUV j))
              (smulKron ((Q j p.1).op p.2) (synOf wZ (coordinateLinear (L j)) p.1))))) ≤
        224 * Real.sqrt ε := by
  have hp j := productStage_mixing_premises (U j) (V j) (hUV j) (L j) Ξ
    (M j) (hM j) (BZ j) (BX j) (hBZ j) (hBX j) (fZ j) (fX j) (R j)
  have hbudget : (∑ j, D j * (16 * productStageTestError (U j) (V j) (hUV j)
      (L j) Ξ (M j) (hM j) (BZ j) (BX j) (fZ j) (fX j) (R j))) ≤ 16 * ε := by
    simpa only [mul_left_comm (b := (16 : ℝ)), ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left htests (by norm_num : (0 : ℝ) ≤ 16)
  obtain ⟨Q, hQ⟩ := exists_ambient_pauli_mixing D hD0 hD1 U V hUV L Ξ hΞ M hM
    (show 0 ≤ 16 * ε by positivity) hε1
    ((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j).1 (hD0 j)).trans hbudget)
    ((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j).2.1 (hD0 j)).trans hbudget)
    ((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j).2.2 (hD0 j)).trans hbudget)
  refine ⟨Q, hQ.trans_eq ?_⟩
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  ring

end Ambient

end MIPRE.Introspection

end

end


