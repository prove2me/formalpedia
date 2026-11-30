-- Prove2me | solution 1 for GlobalTheory.exists_padic_point_one_lt_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:40:34.268564+00:00
-- url     : https://prove2.me/submissions/66eede7e-1068-4f89-aeed-a5ef1f306236

import Mathlib
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueExtensionOfForallNormLeOne
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_exists_padic_point_norm_lt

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
    (ha : a ≠ 0) {f : A} (hf : f ≠ 0) {φ : S}
    (h : ∀ s ∉ m, ∀ b : A, algebraMap A S s * φ ≠ algebraMap A S b) :
    ∃ K₀ : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K₀ ∧
      ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K], K₀ ≤ K →
        ∃ (y : A →+* integralClosure ℤ_[p] K) (hya : y a ≠ 0),
          (maximalIdeal (integralClosure ℤ_[p] K)).comap y = m ∧ y f ≠ 0 ∧
            1 < ‖(IsLocalization.Away.lift a (isUnit_val_comp_of_ne_zero y hya) φ :
              PadicAlgCl p)‖ := by
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj a φ
  obtain ⟨K₀, hK₀, H⟩ := exists_padic_point_norm_lt (b := b) m hp L (pow_ne_zero n ha)
    (mul_ne_zero ha hf) (by
      rintro s hs ⟨d, hd⟩
      refine h s hs d (((IsLocalization.Away.algebraMap_isUnit (S := S) a).pow n).mul_left_cancel ?_)
      rw [← map_pow, ← map_mul, ← hd, map_mul, ← hb, map_pow]
      ring)
  refine ⟨K₀, hK₀, fun K _ hK => ?_⟩
  obtain ⟨y, h1, h2, h3⟩ := H K hK
  rw [map_mul] at h2
  refine ⟨y, left_ne_zero_of_mul h2, h1, right_ne_zero_of_mul h2, ?_⟩
  set v := IsLocalization.Away.lift (S := S) a
    (isUnit_val_comp_of_ne_zero y (left_ne_zero_of_mul h2))
  have e : v φ * (y (a ^ n) : K) = (y b : K) := by
    have := congrArg v hb
    rw [map_mul, ← map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
    exact this
  rw [← e, IntermediateField.coe_mul, norm_mul] at h3
  by_contra hn
  exact absurd h3 (not_lt.mpr (mul_le_of_le_one_left (norm_nonneg _) (not_lt.mp hn)))
end GlobalTheory
