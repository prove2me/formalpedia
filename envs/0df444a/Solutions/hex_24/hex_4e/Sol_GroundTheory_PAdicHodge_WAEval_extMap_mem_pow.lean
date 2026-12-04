-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.extMap_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:32.611858+00:00
-- url     : https://prove2.me/submissions/74eec97b-bcf4-4170-a0da-a3487bf63bee

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_b5.hex_30.Thm_P2M_GroundTheory_PAdicHodge_WAEval_extMap__Ext_mem_893cff6b99a9
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow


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
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.WAEval
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) {m : ℕ} {x : (𝓣).RobbaExt ρ}
    (hx : x ∈ Ideal.span {(𝓣).ξExt (xi p) ρ} ^ m) :
    (galIso σ).extMap ρ x ∈ Ideal.span {(𝓣).ξExt (xi p) ρ} ^ m := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (extMap_ξExt_mem σ) m)
end GroundTheory.PAdicHodge.WAEval
