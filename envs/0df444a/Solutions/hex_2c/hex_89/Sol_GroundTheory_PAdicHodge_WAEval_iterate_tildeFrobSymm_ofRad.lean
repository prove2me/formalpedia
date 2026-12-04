-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.iterate_tildeFrobSymm_ofRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:12:03.695478+00:00
-- url     : https://prove2.me/submissions/73ef2be6-8315-4a11-8e66-36c3aaa4993b

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_7a.hex_5b.Thm_GroundTheory_PAdicHodge_WAEval_rootRadius_coe
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_eb.hex_3e.Thm_GroundTheory_PAdicHodge_PhiModule_iterate_succ_apply
import Theorems.hex_a8.hex_35.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_succ
import Theorems.hex_32.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_zero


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
theorem _root_.solution (N : ℕ) : ∀ (τ : Set.Ioo (0 : ℝ) 1) (y : (𝓣).RobbaExt τ),
    ∃ (τ' : Set.Ioo (0 : ℝ) 1) (y' : (𝓣).RobbaExt τ'),
      (frob ℂ_[p] p).tildeFrobSymm^[N] ((𝓣).ofRad τ y) = (𝓣).ofRad τ' y' ∧
        (τ' : ℝ) = (τ : ℝ) ^ ((p : ℝ)⁻¹ ^ N) := by
  induction N with
  | zero => intro τ y; exact ⟨τ, y, rfl, by rw [pow_zero, Real.rpow_one]⟩
  | succ N ih =>
    intro τ y
    obtain ⟨τ', y', h1, h2⟩ := ih _ ((frob ℂ_[p] p).extFrobSymm τ y)
    refine ⟨τ', y', ?_, ?_⟩
    · rw [Function.iterate_succ_apply, TeichLift.TeichFrob.tildeFrobSymm_ofRad, h1]
    · rw [h2, rootRadius_coe, ← Real.rpow_mul τ.2.1.le, pow_succ, mul_comm]
end GroundTheory.PAdicHodge.WAEval
