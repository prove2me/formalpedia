-- Prove2me | Definitions.hex_77.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassBilinear
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassBilinear
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:44:28.455503+00:00
-- url     : https://prove2.me/theorems/777ec85e-90e5-5a7d-a843-4128084f3565
-- title:
--   Abelian Variety Mumford Class Bilinear
-- statement:
--   Definitions and structural lemmas for Abelian Variety Mumford Class Bilinear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyMumfordClassBilinear.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassMulLeft
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_08.hex_2d.Thm_GlobalTheory_AV_AbVar_lam_mul_left_of_cube

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AV.AbVar
noncomputable section
def lamLeftMonoidHom {K : Type} [Field K] (A : AbVar K) (c : Pic A.X.left) {Y : Over (Sp K)} (y : Y ⟶ A.X) :
    (Y ⟶ A.X) →* Multiplicative (Pic Y.left) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (AbVar.lam c x y)) (fun x x' => by
    rw [← ofAdd_add, lam_mul_left_of_cube])
end
end GlobalTheory.AV.AbVar


