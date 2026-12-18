-- Prove2me | Definitions.hex_1a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCrystalReductionSquareZeroArtinian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCrystalReductionSquareZeroArtinian
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:42:28.699486+00:00
-- url     : https://prove2.me/theorems/1a4058fa-3204-5d3a-a77c-83a7a9b57677
-- title:
--   Exists Crystal Reduction Square Zero Artinian
-- statement:
--   Definitions and structural lemmas for Exists Crystal Reduction Square Zero Artinian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCrystalReductionSquareZeroArtinian.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_27.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDualCrystal
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckDeformationOfLifting
import Definitions.hex_50.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeLiftWithPrincipalLineBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
open GlobalTheory.ZM GlobalTheory.SiegelTor
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory.AbDual GlobalTheory.AbLaw GlobalTheory.CechPic
namespace GlobalTheory.CrysRed
end GlobalTheory.CrysRed


