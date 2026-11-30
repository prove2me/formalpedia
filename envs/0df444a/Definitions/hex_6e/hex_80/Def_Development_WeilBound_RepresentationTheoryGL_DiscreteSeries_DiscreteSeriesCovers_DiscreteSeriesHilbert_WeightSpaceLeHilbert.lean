-- Prove2me | Definitions.hex_6e.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_WeightSpaceLeHilbert
-- name    : Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_WeightSpaceLeHilbert
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T16:43:23.294837+00:00
-- url     : https://prove2.me/theorems/6e808203-07b7-5306-ae75-863b3041b760
-- title:
--   Weight Space Le Hilbert
-- statement:
--   Definitions and structural lemmas for Weight Space Le Hilbert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/DiscreteSeriesHilbert/WeightSpaceLeHilbert.lean

import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace PositivityTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS
end PositivityTheory.RgDs.Hilb


