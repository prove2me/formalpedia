-- Prove2me | Definitions.hex_4c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestTer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestTer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:56:12.418194+00:00
-- url     : https://prove2.me/theorems/4ca273f6-bf3d-4d53-9614-b498b542a4d8
-- title:
--   Imports Rest Ter
-- statement:
--   Definitions and structural lemmas for Imports Rest Ter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsRestTer.lean

import Mathlib
import Definitions.hex_3d.hex_f7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrFin
import Definitions.hex_19.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLocalHomValuationExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsLocalRing Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
namespace GlobalTheory.UpperBoundDescent
end GlobalTheory.UpperBoundDescent


