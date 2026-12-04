-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.detModule_finEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:52:02.493605+00:00
-- url     : https://prove2.me/submissions/0d08bfe8-0ef0-4df5-82e9-220e22e14553

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {h : AdelicGLn.FiniteAdelicGL K n} (hh : h ∈ AdelicGLn.integralFiniteGL K n) :
    detModule K n (finEmb K n h) = 1 :=
  (mem_normOneGL_iff_detModule).1 (finOne K n ⟨h, hh⟩).2
end GroundTheory.Automorphic.CuspidalSpectrum
