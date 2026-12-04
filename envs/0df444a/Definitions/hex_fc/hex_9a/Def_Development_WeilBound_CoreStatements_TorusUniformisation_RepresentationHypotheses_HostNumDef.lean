-- Prove2me | Definitions.hex_fc.hex_9a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_RepresentationHypotheses_HostNumDef
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_RepresentationHypotheses_HostNumDef
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:45:15.728181+00:00
-- url     : https://prove2.me/theorems/fc9ad302-7a32-50e2-b793-fa309350d599
-- title:
--   Host Num Def
-- statement:
--   Definitions and structural lemmas for Host Num Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/RepresentationHypotheses/HostNumDef.lean

import Mathlib
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.HostN
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult NumberField
abbrev HostNum (D : D7) : Prop := HostHyp D
end PositivityTheory.HostN


