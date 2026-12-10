-- Prove2me | Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyReductionLiftsLineBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyReductionLiftsLineBundle
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T06:27:37.126211+00:00
-- url     : https://prove2.me/theorems/8941dbbd-449a-52d0-aee2-abe1b73fc8b8
-- title:
--   Additive Family Reduction Lifts Line Bundle
-- statement:
--   Definitions and structural lemmas for Additive Family Reduction Lifts Line Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFamilyReductionLiftsLineBundle.lean

import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeBaseChangeAndSquareStatement
import Definitions.hex_e7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdealThickeningImmersionOfIsPullbackSquareZeroStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Obs GlobalTheory.LBLift
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AddFamLift
abbrev Ov {R C : Type} [CommRing R] [CommRing C] (σ : R →+* C) : Over (Sp R) := Over.mk (spMap σ)
end GlobalTheory.AddFamLift


