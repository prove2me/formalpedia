-- Prove2me | Definitions.hex_f5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabExtOfTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabExtOfTrait
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:08:01.462298+00:00
-- url     : https://prove2.me/theorems/f5b37fb2-3d97-5ebc-92a6-8528337e3eff
-- title:
--   Lab Ext Of Trait
-- statement:
--   Definitions and structural lemmas for Lab Ext Of Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabExtOfTrait.lean

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_f4.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsFinExt
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorFieldPointThroughGenericPoint
import Definitions.hex_77.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionClause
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
open GlobalTheory.LabTrans GlobalTheory.ArcPull
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
end GlobalTheory.Mum
namespace GlobalTheory.Mum
open GlobalTheory.LabTrans GlobalTheory.ArcPull
end GlobalTheory.Mum


