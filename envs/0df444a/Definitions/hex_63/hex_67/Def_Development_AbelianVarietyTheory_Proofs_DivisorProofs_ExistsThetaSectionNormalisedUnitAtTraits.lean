-- Prove2me | Definitions.hex_63.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSectionNormalisedUnitAtTraits
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSectionNormalisedUnitAtTraits
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:10:41.949633+00:00
-- url     : https://prove2.me/theorems/6367c9b1-4406-5991-a2c2-5fd49df9ef3f
-- title:
--   Exists Theta Section Normalised Unit At Traits
-- statement:
--   Definitions and structural lemmas for Exists Theta Section Normalised Unit At Traits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSectionNormalisedUnitAtTraits.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisationSectionRatioIntegralThetaFamilStatement
import Definitions.hex_82.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaExpansionScalarsRatioOddMulStatement
import Definitions.hex_6e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExpansionScalarRescaleDegreeOneStatement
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


