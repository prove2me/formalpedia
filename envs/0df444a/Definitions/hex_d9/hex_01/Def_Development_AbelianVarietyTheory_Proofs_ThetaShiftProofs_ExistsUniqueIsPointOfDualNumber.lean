-- Prove2me | Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T07:06:26.239899+00:00
-- url     : https://prove2.me/theorems/d9018876-3f16-5ca1-a660-911762e799d7
-- title:
--   Exists Unique Is Point Of Dual Number
-- statement:
--   Definitions and structural lemmas for Exists Unique Is Point Of Dual Number, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueIsPointOfDualNumber.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
section Ratio
variable {X Y : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
  {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
end Ratio
section Level
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable (c : GtCoord I D e G)
section
variable {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
end
end Level
section Main
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {T : Over (Spec (CommRingCat.of R))}
def HasCoords (e : ℕ) (g : GtPt D.toPre T) {Z : Scheme.{0}} (r : Z ⟶ T.left)
    (y : Z ⟶ (thickObj R I e G).left) : Prop :=
  y ≫ (U.gt e).pG.left = r ≫ g.b.left ∧ ∀ χ, LB.Gen.Corr D.toPre.P.L _ _ _ _
    (LB.pullGen D.toPre.P.L _ _ ((U.gt e).t χ) y) (LB.pullGen D.toPre.P.L _ _ (g.s χ) r)
def IsPointOf (g : GtPt D.toPre T) (x : T ⟶ G) : Prop :=
  ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ T.left) (y : Z ⟶ (thickObj R I e G).left),
    y ≫ (fstG I e G).left = r ≫ x.left → HasCoords U e g r y
def IsSmulPt {D : DegPre R} {O : Type} [Ring O] [StarRing O] [Module O D.X] (oa : D.OAct O) (a : O)
    (g g' : GtPt D T) : Prop :=
  g'.b = g.b ≫ oa.onB.act a ∧
    ∀ u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A (oa.onB.act (star a)) (oa.onB.act a)) rosatiε), u.IsGen →
      LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (zero2 D.P.A)) (LB.oneGen D.P.L) →
      ∀ χ, LB.Gen.Corr D.P.L _ _ _ _
        (LB.mulGen D.P.L _ _ _ _ (g.s (star a • χ))
          (LB.pullGen D.P.L _ _ u (lift (DegPre.cT D T χ) g.b).left)) (g'.s χ)
omit [IsDomain R] [GrpObj G] [IsCommMonObj G] in
instance mono_fstG (e : ℕ) : Mono (fstG I e G).left :=
  inferInstanceAs (Mono (pullback.fst G.hom (thick R I e)))
variable {U}
end Main
section Complete
variable {R : Type} [CommRing R] (I : Ideal R) {S : Type} [CommRing S] (φ : R →+* S)
def levelMap (e : ℕ) :
    Spec (CommRingCat.of (S ⧸ I.map φ ^ (e + 1))) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1))) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I.map φ ^ (e + 1)) φ
    (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map)))
theorem levelMap_thick (e : ℕ) :
    levelMap I φ e ≫ thick R I e = adicLevelι (I.map φ) (e + 1) ≫ spMap φ := by
  rw [levelMap, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  rfl
variable {φ} {G : Over (Spec (CommRingCat.of R))}
def reduction (x : Over.mk (spMap φ) ⟶ G) (e : ℕ) :
    Spec (CommRingCat.of (S ⧸ I.map φ ^ (e + 1))) ⟶ (thickObj R I e G).left :=
  pullback.lift (adicLevelι (I.map φ) (e + 1) ≫ x.left) (levelMap I φ e)
    ((Category.assoc _ _ _).trans ((congrArg _ (Over.w x)).trans (levelMap_thick I φ e).symm))
variable {I} [IsDomain R] {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable [IsLocalRing S]
end Complete
end GlobalTheory.FormalPoint


