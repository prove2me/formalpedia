-- Prove2me | Definitions.hex_2e.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_ApplyNeZero
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_ApplyNeZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:12:40.009553+00:00
-- url     : https://prove2.me/theorems/2e08b88a-e958-58fb-b000-7f96c92fe294
-- title:
--   Apply Ne Zero
-- statement:
--   Definitions and structural lemmas for Apply Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/ApplyNeZero.lean

import Definitions.hex_d8.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_OfIntegralHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
namespace PositivityTheory.RgHe.LowestKTypeUnitIntegral
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.MainNotions.BridgeCSchur
variable {n : ℕ}
end PositivityTheory.RgHe.LowestKTypeUnitIntegral


