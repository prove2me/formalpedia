-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.T_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:33:52.033545+00:00
-- url     : https://prove2.me/submissions/0790310d-64ec-46c5-99d6-3853140ff917

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_6b.hex_9a.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_toOne_one
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum RightCosetSpace
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution (v : cuspidalL2 μ) : cuspRep μ (toOne (1 : AdelicGLn.AdelicGL K n)) v = v :=
  (congrArg (fun t => cuspRep μ t v) toOne_one).trans (UnitaryRep.map_one_apply _ _)
end GroundTheory.Automorphic.GJStandardLCuspidal
