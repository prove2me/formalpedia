-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.detA_infPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:12:21.948831+00:00
-- url     : https://prove2.me/submissions/8495167e-8f36-4af1-9fb7-66ecf5b47e49

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_2d.hex_b8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_detModule_finEmb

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
variable (U : Subgroup (AdelicGLn.integralFiniteGL K n))
  (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {x : normOneGL K n} (hx : finPart K n x ∈ AdelicGLn.integralFiniteGL K n) :
    detA K n (infPart K n x) = 1 := by
  have h1 := (mem_normOneGL_iff_detModule).1 x.2
  rw [← infEmb_infPart_mul_finEmb_finPart (x : AdelicGLn.AdelicGL K n), map_mul,
    detModule_finEmb hx, mul_one] at h1
  exact h1
end GroundTheory.Automorphic.CuspidalSpectrum
