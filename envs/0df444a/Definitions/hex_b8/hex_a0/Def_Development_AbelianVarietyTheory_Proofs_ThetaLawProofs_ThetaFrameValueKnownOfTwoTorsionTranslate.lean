-- Prove2me | Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:57:52.501057+00:00
-- url     : https://prove2.me/theorems/b8a024bb-c0fe-5270-bd5a-589fbba6030e
-- title:
--   Theta Frame Value Known Of Two Torsion Translate
-- statement:
--   Definitions and structural lemmas for Theta Frame Value Known Of Two Torsion Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaFrameValueKnownOfTwoTorsionTranslate.lean

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_a1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyNormalFormDetRatioTwoTorsionTranslateStatement
import Definitions.hex_66.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfPolarizedPullbackStatement
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedIsoPullbackMulByM
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOrigin
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
namespace GlobalTheory.KnownTwist
open GlobalTheory.KeyEq (trl IsTrl)
section Calc
variable {X X' Y Y' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {K : Type} [Fintype K]
end Calc
def IsTranslate {K : Type} [CommRing K] (y' y : KeyIn K) (t : 𝟙_ (Over (Sp K)) ⟶ y.P.A) (ν : Kˣ) : Prop :=
  ∃ (e : y'.P.A ≅ y.P.A) (hg : y'.P.g = y.P.g) (w : LB.Iso y'.P.L (y.P.L.pull (e.hom ≫ trl y.P.A t).left))
    (mu : LB.Gen (LB.LinComb y.P.L (K := Fin 2) ![((𝟙 y.P.A) ^ 2).left, 𝟙 y.P.A.left] ![1, -4]))
    (rp : LB.Gen (y.P.L.pull t.left)),
    t ^ 2 = 1 ∧ IsMonHom e.hom ∧ PGen w ∧ mu.IsGen ∧ rp.IsGen ∧
    (∀ i, y'.v i ≫ e.hom = y.v (i.cast hg)) ∧
    (∀ (Z : Scheme.{0}) (r : Z ⟶ y'.P.A.left) (z : Z) j k, (e.hom ≫ trl y.P.A t).left (r z) ∈ y.P.L.U j →
      r z ∈ y'.P.L.U k → gs (r ≫ (e.hom ≫ trl y.P.A t).left) z _ (y.th.f j) =
        (gw w r z j k).val * gs r z _ (y'.th.f k)) ∧
    PMaps w (K := PUnit) (fun _ => eSec y'.P.A) (fun _ => t.left) (fun _ => 1) y'.rig rp (𝟙 _) ∧
    (∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over (Sp K))).left) (z : Z) J, Good y.P.L z J →
      val mu (r ≫ eSec y.P.A) z J = val y.rig r z J ^ (-3 : ℤ)) ∧
    ∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over (Sp K))).left) (z : Z) J, Good y.P.L z J →
      val mu (r ≫ t.left) z J =
        gm r z ⊤ (show Γ((𝟙_ (Over (Sp K))).left, ⊤)ˣ from unitOn ν) * val y.rig r z J * val rp r z J ^ (-4 : ℤ)
section Grp
variable {S : Scheme.{0}} {A B : Over S} [GrpObj A] [GrpObj B]
end Grp
section Pull
variable {S S' : Scheme.{0}} {A : Over S} {B : Over S'} [GrpObj A] [GrpObj B] {f : S' ⟶ S} {φ : B.left ⟶ A.left}
end Pull
def baseMap {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') :
    (𝟙_ (Over (Sp R'))).left ⟶ (𝟙_ (Over (Sp R))).left := spMap f
end GlobalTheory.KnownTwist
end


