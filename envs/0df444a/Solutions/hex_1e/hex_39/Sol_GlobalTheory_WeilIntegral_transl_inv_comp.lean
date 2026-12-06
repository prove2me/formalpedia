-- Prove2me | solution 1 for GlobalTheory.WeilIntegral.transl_inv_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:31.01891+00:00
-- url     : https://prove2.me/submissions/e1b74c68-ceed-4397-a3fd-a37ffceb71e8

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatesIntoHolds
import Theorems.hex_5d.hex_6b.Thm_GlobalTheory_WeilIntegral_comp_transl
import Theorems.hex_17.hex_a2.Thm_GlobalTheory_GoodPoint_comp_transl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral
variable {O : Type} [CommRing O]
namespace GlobalTheory.WeilIntegral
theorem _root_.solution {G : Over (Sp O)} [GrpObj G] (a : specO O O ⟶ G) :
    transl a⁻¹ ≫ transl a = 𝟙 G := by
  rw [comp_transl, transl, _root_.mul_assoc, ← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one,
    _root_.mul_one]
end GlobalTheory.WeilIntegral
