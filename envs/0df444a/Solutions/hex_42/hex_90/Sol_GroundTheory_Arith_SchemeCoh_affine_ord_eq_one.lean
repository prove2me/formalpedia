-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.affine_ord_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:07:40.517146+00:00
-- url     : https://prove2.me/submissions/eceb46ee-9e2a-4501-b8e2-9c329dde40c2

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
import Theorems.hex_87.hex_9d.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_ord_algebraMap_of_maximalIdeal_eq
import Theorems.hex_fc.hex_b8.Thm_GroundTheory_Arith_SchemeCoh_affine_fromSpec_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable {U : X.Opens} (hU : IsAffineOpen U)
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (Z : PrimeDivisor X) (q : Spec Γ(X, U))
    (hq : hU.fromSpec q = Z.point) [Nonempty U] {a : Γ(X, U)} (ha : a ∈ q.asIdeal)
    (hgen : ∀ b ∈ q.asIdeal, ∃ c t : Γ(X, U), t ∉ q.asIdeal ∧ b * t = a * c) :
    Z.ord (X.germToFunctionField U a) = 1 := by
  obtain ⟨z, hz⟩ := Z
  change hU.fromSpec q = z at hq
  subst hq
  have : q.asIdeal.IsPrime := PrimeSpectrum.isPrime q
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec q, affine_fromSpec_mem hU q⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec q)) q.asIdeal :=
    hU.isLocalization_stalk' q (affine_fromSpec_mem hU q)
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X (affine_fromSpec_mem hU q)]
  apply PrimeDivisor.ord_algebraMap_of_maximalIdeal_eq ⟨hU.fromSpec q, hz⟩
  change IsLocalRing.maximalIdeal (X.presheaf.stalk (hU.fromSpec q)) =
    Ideal.span {algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec q)) a}
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q.asIdeal]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    obtain ⟨c, t, ht, hbt⟩ := hgen b hb
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    have hu : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec q)) t) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ q.asIdeal t).mpr ht
    refine ⟨algebraMap _ _ c * ↑hu.unit⁻¹, ?_⟩
    have h2 := congrArg (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec q))) hbt
    rw [map_mul, map_mul] at h2
    rw [← mul_assoc, ← h2, mul_assoc, IsUnit.mul_val_inv, mul_one]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ ha
end GroundTheory.Arith.SchemeCoh
