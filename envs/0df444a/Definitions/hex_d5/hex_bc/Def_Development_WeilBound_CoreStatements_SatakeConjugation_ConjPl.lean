-- Prove2me | Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
-- name    : Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:52:41.503464+00:00
-- url     : https://prove2.me/theorems/d5bcb3cc-8e50-53aa-8859-f035a8dcc45b
-- title:
--   Conj Pl
-- statement:
--   Definitions and structural lemmas for Conj Pl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/ConjPl.lean

import Definitions.hex_0e.hex_4b.Def_Development_WeilBound_CoreStatements_SatakeConjugation_SatFlipLoc
import Definitions.hex_70.hex_78.Def_Formalism_LocalToGlobal_PlaceMapInjectivity_MapPlInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace PositivityTheory.NCmp
open GlobalTheory.CuspRep
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
end PositivityTheory.NCmp


