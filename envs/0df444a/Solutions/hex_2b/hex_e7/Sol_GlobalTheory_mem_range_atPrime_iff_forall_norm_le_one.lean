-- Prove2me | solution 1 for GlobalTheory.mem_range_atPrime_iff_forall_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:36:24.842083+00:00
-- url     : https://prove2.me/submissions/f13281c2-08c9-41d6-a0cd-02e9f670c87f

import Mathlib
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueExtensionOfForallNormLeOne
import Theorems.hex_ae.hex_43.Thm_GlobalTheory_algebraMap_mem_range_atPrime_iff
import Theorems.hex_43.hex_ca.Thm_GlobalTheory_mem_range_atPrime_of_forall_norm_le_one
import Theorems.hex_95.hex_95.Thm_GlobalTheory_norm_le_one_of_mul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [Algebra.FiniteType ℤ A]
variable {a : A} {S : Type*} [CommRing S] [Algebra A S] [IsLocalization.Away a S]
namespace GlobalTheory
theorem _root_.solution (m : Ideal A) [m.IsMaximal] (hp : (p : A) ∈ m)
    (L : Type*) [CommRing L] [Algebra A L] [IsLocalization.AtPrime L m] [IsIntegrallyClosed L]
    (ha : a ≠ 0) (F : Type*) [Field F] [Algebra A F] [FaithfulSMul A F] [Algebra S F]
    [Algebra L F] [IsScalarTower A S F] [IsScalarTower A L F] (φ : S) :
    algebraMap S F φ ∈ (algebraMap L F).range ↔
      ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
        (y : A →+* integralClosure ℤ_[p] K) (hya : y a ≠ 0),
        (maximalIdeal (integralClosure ℤ_[p] K)).comap y = m →
          ‖(IsLocalization.Away.lift a (isUnit_val_comp_of_ne_zero y hya) φ :
            PadicAlgCl p)‖ ≤ 1 := by
  refine ⟨fun h K _ y hya hy => ?_, mem_range_atPrime_of_forall_norm_le_one m hp L ha F⟩
  obtain ⟨s, hs, b, hb⟩ := (algebraMap_mem_range_atPrime_iff a m L F φ).mp h
  exact norm_le_one_of_mul_eq hs hb K y hya hy
end GlobalTheory
