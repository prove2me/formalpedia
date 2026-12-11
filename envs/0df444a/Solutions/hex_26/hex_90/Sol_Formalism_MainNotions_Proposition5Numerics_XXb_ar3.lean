-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.XXb.ar3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:50:08.006373+00:00
-- url     : https://prove2.me/submissions/3916f7f9-8229-4a9e-8426-029f4e6d5689

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.Proposition5Numerics.XXb
namespace Formalism.MainNotions.Proposition5Numerics.XXb
theorem _root_.solution (T B s c : ℝ) (h1 : B / 2 ≤ T) (h2 : 128 * c ≤ s) (hc : 0 ≤ c) : B / 2 - s ≤ T - s / 2 - 60 * c := by
  linarith
end Formalism.MainNotions.Proposition5Numerics.XXb
