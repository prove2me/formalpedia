-- Prove2me | Definitions.hex_35.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumNullFamilyCompleteLocalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumNullFamilyCompleteLocalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:22:36.175392+00:00
-- url     : https://prove2.me/theorems/3543f8f1-31d9-5784-97a2-6f3003ca2c82
-- title:
--   Exists Adic Sum Null Family Complete Local Statement
-- statement:
--   Definitions and structural lemmas for Exists Adic Sum Null Family Complete Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdicSumNullFamilyCompleteLocalStatement.lean

import Mathlib
import Definitions.hex_42.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumNullFamilyCompleteLocal
import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_4b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkOfInjective
import Definitions.hex_21.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrigVal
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


