-- Prove2me | solution 1 for GlobalTheory.NormalApprox.exists_noetherian_normal_local_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:20:33.150394+00:00
-- url     : https://prove2.me/submissions/eb62231d-4937-4a0d-8632-949b2a21df58

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Theorems.hex_4f.hex_b3.Thm_GlobalTheory_NormalApprox_norm_isNoetherianRing
import Theorems.hex_75.hex_95.Thm_GlobalTheory_NormalApprox_norm_isIntegrallyClosed
import Theorems.hex_68.hex_aa.Thm_GlobalTheory_NormalApprox_loc_mono
import Theorems.hex_cd.hex_cc.Thm_GlobalTheory_NormalApprox_mem_loc_of_mem
import Theorems.hex_ad.hex_a1.Thm_GlobalTheory_NormalApprox_isUnit_of_isUnit_coe
import Theorems.hex_74.hex_4b.Thm_GlobalTheory_NormalApprox_loc_isLocalRing
import Theorems.hex_fa.hex_be.Thm_GlobalTheory_NormalApprox_unitsIn_le
import Theorems.hex_fe.hex_f0.Thm_GlobalTheory_NormalApprox_loc_isLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
namespace GlobalTheory.NormalApprox
theorem _root_.solution :
    ∀ (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T], IsIntegrallyClosed T →
    ∃ 𝒜 : Finset T → Subring T, Monotone 𝒜 ∧ (∀ (S : Finset T), ∀ x ∈ S, x ∈ 𝒜 S) ∧
      ∀ S, IsNoetherianRing (𝒜 S) ∧ IsIntegrallyClosed (𝒜 S) ∧ IsLocalRing (𝒜 S) ∧
        ∀ x : 𝒜 S, IsUnit (x : T) → IsUnit x := by
  intro T _ _ _ hT
  refine ⟨loc, loc_mono, fun S x hx => mem_loc_of_mem S hx, fun S => ⟨?_, ?_, loc_isLocalRing S,
    isUnit_of_isUnit_coe S⟩⟩
  · haveI := loc_isLocalization S
    exact IsLocalization.isNoetherianRing (unitsIn S) _ (norm_isNoetherianRing S)
  · haveI := loc_isLocalization S
    haveI := norm_isIntegrallyClosed S
    exact isIntegrallyClosed_of_isLocalization (loc S) (unitsIn S) (unitsIn_le S)
end GlobalTheory.NormalApprox
