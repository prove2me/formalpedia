-- Prove2me | Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatesIntoHolds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatesIntoHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:56:47.063821+00:00
-- url     : https://prove2.me/theorems/a5ff82f4-fc5c-5ef2-94db-3dc8be200d63
-- title:
--   Translates Into Holds
-- statement:
--   Definitions and structural lemmas for Translates Into Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslatesIntoHolds.lean

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
namespace GlobalTheory.WeilIntegral
section Translation
variable {O : Type} [CommRing O]
theorem specO_self_hom : (specO O O).hom = 𝟙 (Sp O) := Spec.map_id _
def toBase (G : Over (Sp O)) : G ⟶ specO O O :=
  Over.homMk G.hom ((congrArg (G.hom ≫ ·) specO_self_hom).trans (Category.comp_id _))
def transl {G : Over (Sp O)} [GrpObj G] (a : specO O O ⟶ G) : G ⟶ G := 𝟙 G * (toBase G ≫ a)
end Translation
end GlobalTheory.WeilIntegral


