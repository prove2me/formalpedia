-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.norm_cXi_toUntilt_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:01.945297+00:00
-- url     : https://prove2.me/submissions/66baab8c-e7c1-4145-883d-6f55185cf5b8

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_90.hex_df.Thm_GroundTheory_PAdicHodge_WAEval_cXi_toUntiltField
import Theorems.hex_08.hex_a2.Thm_GroundTheory_PAdicHodge_WittTilt_incl_mem_int
import Theorems.hex_fc.hex_20.Thm_GroundTheory_PAdicHodge_WittTilt_incl_teichmuller
import Theorems.hex_33.hex_69.Thm_GroundTheory_PAdicHodge_WittTilt_teich_eq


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
theorem _root_.solution {z : Cb p} (hz : ‖z‖ ≤ 1) :
    ‖cXi p ((𝓣).toUntiltField isPrimOne_xi ((𝓣).toUntilt (xi p) ((𝓣).teichInt hz)))‖ = ‖z‖ := by
  obtain ⟨z', rfl⟩ := norm_le_one_iff_exists_algebraMap.1 hz
  have e : (𝓣).teichInt hz = ⟨incl ℂ_[p] p (teichmuller p z'), incl_mem_int _⟩ :=
    Subtype.ext (by
      show (𝓣).teich (algebraMap (Ob p) (Cb p) z') = incl ℂ_[p] p (teichmuller p z')
      rw [incl_teichmuller]; exact teich_eq _)
  rw [e, cXi_toUntiltField, fontaineTheta_teichmuller, norm_algebraMap_preTilt, preTilt_norm_def]
end GroundTheory.PAdicHodge.WAEval
