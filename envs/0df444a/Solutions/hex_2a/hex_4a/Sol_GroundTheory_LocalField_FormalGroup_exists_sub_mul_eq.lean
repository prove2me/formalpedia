-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.exists_sub_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:02.117451+00:00
-- url     : https://prove2.me/submissions/56871f87-bf39-498d-8fa7-180fb98adc27

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLimitOfApprox
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Theorems.hex_b0.hex_eb.Thm_GroundTheory_LocalField_FormalGroup_exists_sub_mul_eq_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [Finite (ResidueField A)] [IsAlgClosed (ResidueField B)]
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
variable {π : A} (hπB : Irreducible (algebraMap A B π))
include hσ hπB
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution [IsAdicComplete (maximalIdeal B) B] (v c : B) :
    ∃ x, σ x - v * x = c := by
  obtain ⟨x, hx, -⟩ := exists_sub_mul_eq_of_mem σ hσ hπB v c (m := 0) (x₀ := 0) (by simp)
  exact ⟨x, hx⟩
end GroundTheory.LocalField.FormalGroup
