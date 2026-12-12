-- Prove2me | Definitions.hex_7c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedGeneratorUniqueGlobalFunctionsBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedGeneratorUniqueGlobalFunctionsBaseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:01:29.300715+00:00
-- url     : https://prove2.me/theorems/7ccc22e0-c30a-5134-8bc3-e4a991964e00
-- title:
--   Transported Generator Unique Global Functions Base Statement
-- statement:
--   Definitions and structural lemmas for Transported Generator Unique Global Functions Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedGeneratorUniqueGlobalFunctionsBaseStatement.lean

import Mathlib
import Definitions.hex_6e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedGeneratorUniqueGlobalFunctionsBase
import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


