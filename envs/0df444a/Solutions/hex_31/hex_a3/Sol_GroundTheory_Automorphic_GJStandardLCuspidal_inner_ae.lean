-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.inner_ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:30:57.694661+00:00
-- url     : https://prove2.me/submissions/aed2056b-a442-47f5-814d-59e6c48f7c9f

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen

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
theorem _root_.solution {α : Type*} [MeasurableSpace α] {m : Measure α} (a b : Lp ℂ 2 m) (A B' : α → ℂ)
    (ha : a =ᵐ[m] A) (hb : b =ᵐ[m] B') :
    ∫ q, inner ℂ (a q) (b q) ∂m = ∫ q, starRingEnd ℂ (A q) * B' q ∂m := by
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with q h1 h2
  rw [h1, h2, RCLike.inner_apply']
end GroundTheory.Automorphic.GJStandardLCuspidal
