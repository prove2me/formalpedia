-- Prove2me | Definitions.hex_e6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapThetaExpansionAllTraits
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapThetaExpansionAllTraits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:51:18.781736+00:00
-- url     : https://prove2.me/theorems/e676875f-9e72-5082-a667-5f0825dc92a3
-- title:
--   Exists Map Theta Expansion All Traits
-- statement:
--   Definitions and structural lemmas for Exists Map Theta Expansion All Traits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMapThetaExpansionAllTraits.lean

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_08.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitInverseExpansionEquivariantLabelsStatement
import Definitions.hex_b9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqvDown
import Definitions.hex_f5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabExtOfTrait
import Definitions.hex_ec.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqvRational
import Definitions.hex_3e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowSectionTransportPullbackIsoStatement
import Definitions.hex_c6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSectionExpandingThetaFamilyStatement
import Definitions.hex_40.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFamilyExpansionEqConstMulAlgClosureStatement
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExpansionDescendsFromAlgClosedFieldStatement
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
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


