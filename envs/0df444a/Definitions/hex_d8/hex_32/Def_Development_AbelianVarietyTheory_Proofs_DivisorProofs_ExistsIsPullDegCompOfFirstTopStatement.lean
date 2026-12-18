-- Prove2me | Definitions.hex_d8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompOfFirstTopStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompOfFirstTopStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:26:05.100285+00:00
-- url     : https://prove2.me/theorems/d8328e3e-fba9-5dec-97a3-00582a4a75d7
-- title:
--   Exists Is Pull Deg Comp Of First Top Statement
-- statement:
--   Definitions and structural lemmas for Exists Is Pull Deg Comp Of First Top Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullDegCompOfFirstTopStatement.lean

import Mathlib
import Definitions.hex_d1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompOfFirstTop
import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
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


