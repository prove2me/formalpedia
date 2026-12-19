-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.map_normPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:12:17.700859+00:00
-- url     : https://prove2.me/submissions/db0cb13d-8263-44d6-b997-440a3618188e

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_0f.hex_cb.Thm_GroundTheory_PAdicHodge_TeichLift_map_tail
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_92.hex_98.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__tail_mul_vInv_5a59d57feff1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (Ψ : Γ →+* Γ) (g : L → L) (hred : ∀ x, T.red (Ψ x) = g (T.red x))
    (hπ : Ψ T.π = T.π) (hteich : ∀ c, Ψ (T.teich c) = T.teich (g c)) (ΨB : T.B →+* T.B)
    (hB : ∀ x, ΨB (algebraMap Γ T.B x) = algebraMap Γ T.B (Ψ x)) {ξ η : T.int}
    (hξ : T.IsPrimOne ξ) (hη : T.IsPrimOne η) (hξη : (η : Γ) = Ψ ξ) :
    ΨB (T.normPt hξ) = T.normPt hη := by
  have hinv : ΨB (IsLocalization.Away.invSelf T.π) = IsLocalization.Away.invSelf T.π := by
    have e1 := IsLocalization.Away.mul_invSelf (S := T.B) T.π
    have e2 := congrArg ΨB e1
    rw [map_mul, hB, hπ, map_one] at e2
    calc ΨB (IsLocalization.Away.invSelf T.π)
        = ΨB (IsLocalization.Away.invSelf T.π) *
            (algebraMap Γ T.B T.π * IsLocalization.Away.invSelf T.π) := by rw [e1, mul_one]
      _ = IsLocalization.Away.invSelf T.π := by rw [← mul_assoc, mul_comm (ΨB _), e2, one_mul]
  have htail : Ψ (T.ξtail ξ : Γ) = (T.ξtail η : Γ) := by
    show Ψ (T.tail ξ) = T.tail η
    rw [T.map_tail Ψ g hred hπ hteich, hξη]
  have hv : Ψ (T.vInv hξ : Γ) = (T.vInv hη : Γ) := by
    have e1 := congrArg Ψ (T.ξtail_mul_vInv hξ)
    rw [map_mul, map_one, htail] at e1
    have e2 := T.ξtail_mul_vInv hη
    calc Ψ (T.vInv hξ : Γ) = Ψ (T.vInv hξ : Γ) * ((T.ξtail η : Γ) * (T.vInv hη : Γ)) := by
          rw [e2, mul_one]
      _ = (T.vInv hη : Γ) := by rw [← mul_assoc, mul_comm (Ψ _), e1, one_mul]
  have hc : T.coeff (η : Γ) 0 = g (T.coeff (ξ : Γ) 0) := by
    rw [coeff_zero, coeff_zero, hξη, hred]
  rw [normPt, normPt, map_add, map_one, map_mul, hB, hinv, normU, normU, map_mul, hteich, hv, hc]
end GroundTheory.PAdicHodge.TeichLift
