-- Prove2me | Definitions.hex_a1.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_NonVanishing
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_NonVanishing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:50:08.49547+00:00
-- url     : https://prove2.me/theorems/a11fdc74-959e-5a48-a9c8-56d52feb6dd6
-- title:
--   Non Vanishing
-- statement:
--   Definitions and structural lemmas for Non Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/NonVanishing.lean

import Definitions.hex_69.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ExistsDs
import Definitions.hex_ce.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_QminorInt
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
namespace PositivityTheory.RgHe.SM.WordSpanNonVanishing
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC PositivityTheory.UnitaryDecomposition.Com
end PositivityTheory.RgHe.SM.WordSpanNonVanishing


