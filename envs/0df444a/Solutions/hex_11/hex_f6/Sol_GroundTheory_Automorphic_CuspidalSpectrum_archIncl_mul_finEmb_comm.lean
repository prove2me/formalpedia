-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archIncl_mul_finEmb_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:33:53.657799+00:00
-- url     : https://prove2.me/submissions/1e72f0b3-d73f-4cc5-8df9-85d89b149221

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Theorems.hex_19.hex_cb.Thm_GroundTheory_Automorphic_AutomorphicForm_infEmb_mul_finEmb_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (A : ArchUnits K n) (u : AdelicGLn.FiniteAdelicGL K n) :
    archIncl K n A * finEmb K n u = finEmb K n u * archIncl K n A :=
  infEmb_mul_finEmb_comm _ u
end GroundTheory.Automorphic.CuspidalSpectrum
