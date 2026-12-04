-- Prove2me | Definitions.hex_9f.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_ExistsMeasureLeProd
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_ExistsMeasureLeProd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T14:05:04.685742+00:00
-- url     : https://prove2.me/theorems/9f3d239f-8023-5103-9a38-ae536fb26604
-- title:
--   Exists Measure Le Prod
-- statement:
--   Definitions and structural lemmas for Exists Measure Le Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/BoxVolumes/ExistsMeasureLeProd.lean

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_fa.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_MeasureBoxRingEquivLe
import Definitions.hex_79.hex_1e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_SumRangeSuccMulSubPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Set Matrix
open scoped NNReal ENNReal Pointwise
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
noncomputable section
namespace PositivityTheory.Rg.Rs.boxvol
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end PositivityTheory.Rg.Rs.boxvol
namespace PositivityTheory.Rg.Rs
end PositivityTheory.Rg.Rs
end


