-- Prove2me | Definitions.hex_6e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitSectionIntegralExpansionMemRangeInverseExpa
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitSectionIntegralExpansionMemRangeInverseExpa
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:27:28.501589+00:00
-- url     : https://prove2.me/theorems/6e5ad844-8bc3-5dd8-a6d2-20ccadf33c9f
-- title:
--   Trait Section Integral Expansion Mem Range Inverse Expa
-- statement:
--   Definitions and structural lemmas for Trait Section Integral Expansion Mem Range Inverse Expa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitSectionIntegralExpansionMemRangeInverseExpa.lean

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_7a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VGeIffExtended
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
open GlobalTheory.FieldBaseChange ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.Mum.TraitValue
end GlobalTheory.Mum.TraitValue


