-- Prove2me | Definitions.hex_19.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoSpreadGenericNoetherianDomainStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoSpreadGenericNoetherianDomainStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:42:38.100017+00:00
-- url     : https://prove2.me/theorems/19298b11-c880-527b-8bd9-0c861e639b07
-- title:
--   Tate Iso Spread Generic Noetherian Domain Statement
-- statement:
--   Definitions and structural lemmas for Tate Iso Spread Generic Noetherian Domain Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateIsoSpreadGenericNoetherianDomainStatement.lean

import Mathlib
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoSpreadGenericNoetherianDomain
import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


