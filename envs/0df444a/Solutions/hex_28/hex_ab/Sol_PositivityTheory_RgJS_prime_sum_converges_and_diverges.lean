-- Prove2me | solution 1 for PositivityTheory.RgJS.prime_sum_converges_and_diverges
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T05:26:53.817638+00:00
-- url     : https://prove2.me/submissions/19515a2b-2812-4cfb-9399-e5dc73c0777d

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_96.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_PrimeNonSummability_PrimeSumConvergesAndDiverges
import Theorems.hex_4f.hex_b9.Thm_PositivityTheory_RgJS_PrimeSumConvergence_two_le
import Theorems.hex_54.hex_fa.Thm_PositivityTheory_RgJS_PrimeSumConvergence_conv
import Theorems.hex_35.hex_f6.Thm_PositivityTheory_RgJS_PrimeSumConvergence_div
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open PositivityTheory PositivityTheory.RgJS
theorem solution : PrimeOff := by
    exact fun _ _ _ S => ⟨PrimeSumConvergence.two_le S, PrimeSumConvergence.conv S, PrimeSumConvergence.div S⟩
