-- Prove2me | Definitions.hex_c4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExpansionScalarsRescaleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExpansionScalarsRescaleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:25:24.717912+00:00
-- url     : https://prove2.me/theorems/c45aa7e7-d70e-551a-a649-a3ce2d073de0
-- title:
--   Trait Expansion Scalars Rescale Statement
-- statement:
--   Definitions and structural lemmas for Trait Expansion Scalars Rescale Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitExpansionScalarsRescaleStatement.lean

import Mathlib
import Definitions.hex_68.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExpansionScalarsRescale
import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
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


