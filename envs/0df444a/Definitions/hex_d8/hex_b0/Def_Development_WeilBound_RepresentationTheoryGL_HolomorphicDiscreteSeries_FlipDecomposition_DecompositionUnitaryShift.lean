-- Prove2me | Definitions.hex_d8.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_DecompositionUnitaryShift
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_DecompositionUnitaryShift
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T17:38:55.23868+00:00
-- url     : https://prove2.me/theorems/d8b0d569-7731-5513-9fd6-dcd0e3171930
-- title:
--   Decomposition Unitary Shift
-- statement:
--   Definitions and structural lemmas for Decomposition Unitary Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/DecompositionUnitaryShift.lean

import Definitions.hex_71.hex_7b.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_UnitaryDecompositionExists
import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace Classical
noncomputable section
namespace PositivityTheory.RgHe.Dec.DL
open CompanionTheory.Zuck PositivityTheory.UnitaryDecomposition.DecA PositivityTheory.UnitaryDecomposition.DecB PositivityTheory.UnitaryDecomposition BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam IsCayleyU)
open Formalism.REAL (Jm UJ)
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
end PositivityTheory.RgHe.Dec.DL
namespace PositivityTheory.RgHe.Dec
open Finset
end PositivityTheory.RgHe.Dec


