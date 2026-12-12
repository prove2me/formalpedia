-- Prove2me | Definitions.hex_2b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedSpaceOfFinGenSubfieldBaseChangesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedSpaceOfFinGenSubfieldBaseChangesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:41:43.647488+00:00
-- url     : https://prove2.me/theorems/2b7a1879-bb03-5be0-8b86-aa60a5693c9e
-- title:
--   Preconnected Space Of Fin Gen Subfield Base Changes Statement
-- statement:
--   Definitions and structural lemmas for Preconnected Space Of Fin Gen Subfield Base Changes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreconnectedSpaceOfFinGenSubfieldBaseChangesStatement.lean

import Mathlib
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedSpaceOfFinGenSubfieldBaseChanges
import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomain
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


