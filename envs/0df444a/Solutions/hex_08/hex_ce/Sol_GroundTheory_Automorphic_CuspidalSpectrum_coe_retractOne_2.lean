-- Prove2me | solution 2 for GroundTheory.Automorphic.CuspidalSpectrum.coe_retractOne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:06:19.122483+00:00
-- url     : https://prove2.me/submissions/7ce82cdf-aa88-44bd-bb67-7ffed4d48658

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
theorem solution (g : AdelicGLn.AdelicGL K n) :
    (retractOne g : AdelicGLn.AdelicGL K n) = g * (centralSection K n (detModule K n g))⁻¹ := by 
  rfl
