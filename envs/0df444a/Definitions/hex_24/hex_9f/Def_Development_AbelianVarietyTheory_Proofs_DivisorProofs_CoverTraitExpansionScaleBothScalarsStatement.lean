-- Prove2me | Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverTraitExpansionScaleBothScalarsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverTraitExpansionScaleBothScalarsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:25:12.047138+00:00
-- url     : https://prove2.me/theorems/249f7918-8281-5c0b-b222-f4f515f95964
-- title:
--   Cover Trait Expansion Scale Both Scalars Statement
-- statement:
--   Definitions and structural lemmas for Cover Trait Expansion Scale Both Scalars Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverTraitExpansionScaleBothScalarsStatement.lean

import Mathlib
import Definitions.hex_50.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverTraitExpansionScaleBothScalars
import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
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


