-- Prove2me | Definitions.hex_b7.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Weilreg
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_Weilreg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:04.516533+00:00
-- url     : https://prove2.me/theorems/b72b310e-a6be-5fbf-bfd2-ca13ae9f8b7a
-- title:
--   Weilreg
-- statement:
--   Definitions and structural lemmas for Weilreg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Weilreg.lean

import Definitions.hex_dc.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Weilfun
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_fc.hex_40.Thm_PositivityTheory_HtPt_Weilfun_weil_fun
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT


set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace PositivityTheory.HtPt.Weilreg
theorem valAt_top {B : Type} [CommRing B] {X : Scheme.{0}} (x : Spec (CommRingCat.of B) ⟶ X) (s : Γ(X, ⊤)) :
    GlobalTheory.CompanionTheory.Ar.BT.valAt x ⊤ le_top s = (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom (x.appTop.hom s) := by
  rfl
theorem val_unitOn {R : Type} [CommRing R] (u : Rˣ) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((unitOn u : Γ(Sp R, ⊤)ˣ) : Γ(Sp R, ⊤)) = (u : R) := by
  simp [unitOn]
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] {Γ : QFGroup R T} {S : Scheme.{0}}
  {G : Over S} [GrpObj G] {y : Spec (CommRingCat.of R) ⟶ S} {N : ℕ} {i : Γ.G.left ⟶ G.left}
def toAmb (h : Γ.IsTorsionAlong G y N i) {Y : Over (Spec (CommRingCat.of R))} (x : Y ⟶ Γ.G) :
    Over.mk (Y.hom ≫ y) ⟶ G :=
  Over.homMk (x.left ≫ i) (by
    change (x.left ≫ i) ≫ G.hom = Y.hom ≫ y
    rw [Category.assoc, h.isOver, ← Category.assoc, Over.w x])
theorem toAmb_pow (h : Γ.IsTorsionAlong G y N i) {Y : Over (Spec (CommRingCat.of R))} (x : Y ⟶ Γ.G) :
    toAmb h x ^ N = 1 :=
  (h.kernel Y _).2 ⟨x, rfl⟩
def overMap (y : Spec (CommRingCat.of R) ⟶ S) {Y Y' : Over (Spec (CommRingCat.of R))} (f : Y' ⟶ Y) :
    Over.mk (Y'.hom ≫ y) ⟶ Over.mk (Y.hom ≫ y) :=
  Over.homMk f.left (by
    change f.left ≫ Y.hom ≫ y = Y'.hom ≫ y
    rw [← Category.assoc, Over.w f])
theorem overMap_toAmb (h : Γ.IsTorsionAlong G y N i) {Y Y' : Over (Spec (CommRingCat.of R))} (f : Y' ⟶ Y)
    (x : Y ⟶ Γ.G) : overMap y f ≫ toAmb h x = toAmb h (f ≫ x) := by
  ext1
  simp [overMap, toAmb]
theorem weil_regular_of_fun (hW : type_of% @PositivityTheory.HtPt.Weilfun.weil_fun) : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) [IsLocallyNoetherian S] (t : SAB H S) (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsAlgClosed (FractionRing O)] (y : Sp O ⟶ S) (La : Type) [AddCommGroup La] (X : TorsTower p t.G y La) (B : La →ₗ[ℤ] La →ₗ[ℤ] ℤ) (ζ : ℕ → Oˣ), IsProper (Limits.pullback.snd t.G.hom ((BT.genPt O).hom ≫ y)) → (∀ n (a b : La) (ga gb : Over.mk ((BT.genPt O).hom ≫ y) ⟶ t.G), ga.left = ((X.Γ n).pt (lev p n a)).left ≫ X.i n → gb.left = ((X.Γ n).pt (lev p n b)).left ≫ X.i n → Out.WeilIs t.G t.PP.L ((p ^ n : ℕ) : ℤ) ga gb (unitOn (Units.map (algebraMap O (FractionRing O) : O →* FractionRing O) (ζ n ^ B a b)))) → X.PairingRegular B ζ := by
  intro E _ _ _ H S _ t p _ O _ _ _ y La _ X B ζ hP hWe n
  have hpos : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  obtain ⟨w, hnat, hval⟩ := hW E H S t (p ^ n) hpos
  let Y : Over (Spec (CommRingCat.of O)) := (X.Γ n).G ⊗ (X.Γ n).G
  let a0 : Over.mk (Y.hom ≫ y) ⟶ t.G := toAmb (X.tors n) (fst (X.Γ n).G (X.Γ n).G)
  let b0 : Over.mk (Y.hom ≫ y) ⟶ t.G := toAmb (X.tors n) (snd (X.Γ n).G (X.Γ n).G)
  refine ⟨(w (Over.mk (Y.hom ≫ y)) a0 b0 (toAmb_pow _ _) (toAmb_pow _ _)).val, ?_⟩
  intro a b
  let q : BT.genPt O ⟶ Y := lift ((X.Γ n).pt (lev p n a)) ((X.Γ n).pt (lev p n b))
  have ha : overMap y q ≫ a0 = toAmb (X.tors n) ((X.Γ n).pt (lev p n a)) := by
    simp only [a0, overMap_toAmb, q, lift_fst]
  have hb : overMap y q ≫ b0 = toAmb (X.tors n) ((X.Γ n).pt (lev p n b)) := by
    simp only [b0, overMap_toAmb, q, lift_snd]
  have key := hnat _ _ (overMap y q) a0 b0 (toAmb_pow _ _) (toAmb_pow _ _)
    (by rw [ha]; exact toAmb_pow _ _) (by rw [hb]; exact toAmb_pow _ _)
  have hw := hval (FractionRing O) ((BT.genPt O).hom ≫ y) hP
    (toAmb (X.tors n) ((X.Γ n).pt (lev p n a))) (toAmb (X.tors n) ((X.Γ n).pt (lev p n b)))
    (toAmb_pow _ _) (toAmb_pow _ _) _ (hWe n a b _ _ rfl rfl)
  rw [valAt_top]
  change (Scheme.ΓSpecIso (CommRingCat.of (FractionRing O))).hom.hom
      ((overMap y q).left.appTop.hom (w (Over.mk (Y.hom ≫ y)) a0 b0 _ _).val) = _
  rw [← key]
  have e : w _ (overMap y q ≫ a0) (overMap y q ≫ b0)
      (by rw [ha]; exact toAmb_pow _ _) (by rw [hb]; exact toAmb_pow _ _) =
      w _ (toAmb (X.tors n) ((X.Γ n).pt (lev p n a))) (toAmb (X.tors n) ((X.Γ n).pt (lev p n b)))
      (toAmb_pow _ _) (toAmb_pow _ _) := by
    congr 1
  rw [e, hw, val_unitOn]
  rfl
end PositivityTheory.HtPt.Weilreg


