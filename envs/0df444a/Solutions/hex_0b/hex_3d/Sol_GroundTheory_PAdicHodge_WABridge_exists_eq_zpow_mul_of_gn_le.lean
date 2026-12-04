-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_eq_zpow_mul_of_gn_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:20:31.209995+00:00
-- url     : https://prove2.me/submissions/93b72539-2a57-447c-a996-0114c16e01da

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_52.hex_0a.Thm_GroundTheory_PAdicHodge_WABridge_radA_pos
import Theorems.hex_84.hex_07.Thm_GroundTheory_PAdicHodge_WABridge_radA_lt_one
import Theorems.hex_b7.hex_8c.Thm_GroundTheory_PAdicHodge_WABridge_mem_acrisZero_of_gn_le_one
import Theorems.hex_61.hex_f3.Thm_GroundTheory_PAdicHodge_WABridge_gn_pUnit_zpow
import Theorems.hex_a8.hex_75.Thm_GroundTheory_PAdicHodge_WittTilt_gn_mul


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
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution {z : 𝔸} {M : ℤ} (hz : gn ℂ_[p] p (radA p) z ≤ radA p ^ M) :
    ∃ c ∈ ACrisZero ℂ_[p] p, z = ((pUnit p ^ M : 𝔸ˣ) : 𝔸) * c := by
  refine ⟨((pUnit p ^ (-M) : 𝔸ˣ) : 𝔸) * z, mem_acrisZero_of_gn_le_one ?_, ?_⟩
  · rw [gn_mul (K := ℂ_[p]) (p := p) (radA_pos (p := p)) (radA_lt_one (p := p)), gn_pUnit_zpow, zpow_neg]
    have hpos : 0 < radA p ^ M := zpow_pos (radA_pos (p := p)) M
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hz
  · rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_mul]
end GroundTheory.PAdicHodge.WABridge
