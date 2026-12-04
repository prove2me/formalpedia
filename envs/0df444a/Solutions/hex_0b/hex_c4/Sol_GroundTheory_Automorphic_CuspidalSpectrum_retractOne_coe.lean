-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.retractOne_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:23:56.37124+00:00
-- url     : https://prove2.me/submissions/69529ee0-05e0-477c-a2fc-878ac4dbb558

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Theorems.hex_08.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_retractOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (x : normOneGL K n) : retractOne (x : AdelicGLn.AdelicGL K n) = x := by
  ext1
  rw [coe_retractOne, (mem_normOneGL_iff_detModule).1 x.2, map_one, inv_one, mul_one]
end GroundTheory.Automorphic.CuspidalSpectrum
