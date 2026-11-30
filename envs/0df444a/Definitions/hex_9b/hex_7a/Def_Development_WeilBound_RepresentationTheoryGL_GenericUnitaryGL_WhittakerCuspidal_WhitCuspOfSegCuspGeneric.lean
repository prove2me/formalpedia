-- Prove2me | Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:04:58.159569+00:00
-- url     : https://prove2.me/theorems/9b7af50d-bf7e-55e1-a869-8b11a2a2cacf
-- title:
--   Whit Cusp Of Seg Cusp Generic
-- statement:
--   Definitions and structural lemmas for Whit Cusp Of Seg Cusp Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/WhittakerCuspidal/WhitCuspOfSegCuspGeneric.lean

import Mathlib
import Definitions.hex_48.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitLeOneOfDict
import Definitions.hex_0d.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_UnipBEqUnipotent
import Definitions.hex_9a.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_RankDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
namespace PositivityTheory.rg.gu.whit
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.rg.gu.whit


