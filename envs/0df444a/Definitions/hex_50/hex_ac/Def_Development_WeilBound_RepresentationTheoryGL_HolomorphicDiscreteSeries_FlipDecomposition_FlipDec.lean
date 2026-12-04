-- Prove2me | Definitions.hex_50.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDec
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDec
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T11:52:50.777225+00:00
-- url     : https://prove2.me/theorems/50ac6616-6cd5-5188-92fe-9b8f0cb5d237
-- title:
--   Flip Dec
-- statement:
--   Definitions and structural lemmas for Flip Dec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/FlipDec.lean

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_33.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlipUSymmCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
namespace PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
section Flip
variable {m : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Flip
end PositivityTheory.RgHe.Dec


