-- Prove2me | Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTraitScalarGenericFibreNonfieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTraitScalarGenericFibreNonfieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:42:35.545874+00:00
-- url     : https://prove2.me/theorems/a47e5210-b0fe-5f0d-8ba3-e5e6b554beef
-- title:
--   Is Unit Trait Scalar Generic Fibre Nonfield Statement
-- statement:
--   Definitions and structural lemmas for Is Unit Trait Scalar Generic Fibre Nonfield Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitTraitScalarGenericFibreNonfieldStatement.lean

import Mathlib
import Definitions.hex_94.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTraitScalarGenericFibreNonfield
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


