-- Prove2me | Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOriginNormalisationUnitAtTraits
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOriginNormalisationUnitAtTraits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:53:24.236242+00:00
-- url     : https://prove2.me/theorems/8e5dd1ae-ce6c-5b47-87db-e9b2d4bddc85
-- title:
--   Exists Origin Normalisation Unit At Traits
-- statement:
--   Definitions and structural lemmas for Exists Origin Normalisation Unit At Traits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOriginNormalisationUnitAtTraits.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_82.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralThetaFamilyPrescribedLeadingTermStatement
import Definitions.hex_fa.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightZeroSectionNonzeroAtOriginStatement
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaNormalisationConstantOriginStatement
import Definitions.hex_c4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExpansionScalarsRescaleStatement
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
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


