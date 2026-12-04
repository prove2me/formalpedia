-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.exists_rpow_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:11:16.608156+00:00
-- url     : https://prove2.me/submissions/cef77462-ca06-49b1-ab2a-34e71cd927dc

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAEval
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace IsPerfectoidField Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔍" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.WAEval
theorem _root_.solution (τ : Set.Ioo (0 : ℝ) 1) : ∃ N : ℕ, (p : ℝ)⁻¹ < (τ : ℝ) ^ ((p : ℝ)⁻¹ ^ N) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have hL : 0 < -Real.log τ := neg_pos.2 (Real.log_neg τ.2.1 τ.2.2)
  have hlp : 0 < Real.log p := Real.log_pos hp1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hlp hL) (inv_p_lt_one (p := p))
  refine ⟨N, ?_⟩
  have e : (p : ℝ)⁻¹ = Real.exp (-Real.log p) := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
  rw [lt_div_iff₀ hL] at hN
  rw [Real.rpow_def_of_pos τ.2.1]
  calc (p : ℝ)⁻¹ = Real.exp (-Real.log p) := e
    _ < Real.exp (Real.log τ * (p : ℝ)⁻¹ ^ N) := Real.exp_lt_exp.2 (by nlinarith)
end GroundTheory.PAdicHodge.WAEval
