-- Prove2me | Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:08:13.702029+00:00
-- url     : https://prove2.me/theorems/6846cd58-188f-511b-a599-17e50d1fc854
-- title:
--   Exists Nsmul And Neg
-- statement:
--   Definitions and structural lemmas for Exists Nsmul And Neg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsNsmulAndNeg.lean

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_62.hex_1e.Thm_GlobalTheory_TorusCoord_im_mul
import Theorems.hex_a2.hex_74.Thm_GlobalTheory_TorusCoord_val_congr
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_TorusCoord_val_t_mul_points
import Theorems.hex_e8.hex_d8.Thm_GlobalTheory_TorusCoord_val_unit
import Theorems.hex_79.hex_2d.Thm_GlobalTheory_splitTorusPointsEquiv_val
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
namespace GlobalTheory.IntEnd
variable {R : Type} [CommRing R] [IsDomain R]
theorem cPoint_zsmul (D : DegPre R) (T : Over (Spec (CommRingCat.of R))) (n : ℤ) (χ : D.X) :
    cP D T (n • χ) = cP D T χ ^ n :=
  map_zpow (MonoidHom.mk' (fun x : Multiplicative D.X => cP D T x.toAdd) fun a b => cPoint_add D T a.toAdd b.toAdd)
    (Multiplicative.ofAdd χ) n
theorem prod_end (D : DegPre R) (n : ℤ) (χ : D.X) {U : Type} [CommGroup U] (h : (D.P.A.left ⟶ D.P.A.left) → U) :
    ∏ k, h (Sum.elim (D.Oφ (𝟙 _) (n • χ)) (D.Oφ (𝟙 D.P.A ^ n) χ) k) ^ Sum.elim Oε Oinvε k =
      h (cP D _ χ ^ n * 𝟙 D.P.A).left * (h (cP D _ χ ^ n).left)⁻¹ * (h (𝟙 D.P.A : D.P.A ⟶ D.P.A).left)⁻¹ *
        (h (cP D _ χ * 𝟙 D.P.A ^ n).left)⁻¹ * h (cP D _ χ).left * h (𝟙 D.P.A ^ n : D.P.A ⟶ D.P.A).left := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_four, Fin.prod_univ_four, ← cPoint_zsmul, mul_comm (cP D _ (n • χ)),
    mul_comm (cP D _ χ)]
  change h (𝟙 D.P.A * cP D _ (n • χ)).left ^ (1 : ℤ) * h (cP D _ (n • χ)).left ^ (-1 : ℤ) *
      h (𝟙 D.P.A : D.P.A ⟶ D.P.A).left ^ (-1 : ℤ) * h (1 : D.P.A ⟶ D.P.A).left ^ (1 : ℤ) *
      (h (𝟙 D.P.A ^ n * cP D _ χ).left ^ (-1 : ℤ) * h (cP D _ χ).left ^ (1 : ℤ) *
      h (𝟙 D.P.A ^ n : D.P.A ⟶ D.P.A).left ^ (1 : ℤ) * h (1 : D.P.A ⟶ D.P.A).left ^ (-1 : ℤ)) = _
  apply Additive.ofMul.injective
  simp only [zpow_neg, zpow_one, ofMul_mul, ofMul_inv]
  abel
def IsCmp (D : DegPre R) (n : ℤ) (χ : D.X)
    (u : LB.Gen (LB.LinComb D.P.L (Sum.elim (D.Oφ (𝟙 _) (n • χ)) (D.Oφ (𝟙 D.P.A ^ n) χ)) (Sum.elim Oε Oinvε))) : Prop :=
  u.IsGen ∧ ∀ (T : Over (Spec (CommRingCat.of R))) (p : T ⟶ D.P.A) (z : T.left) (J), Good D.P.L z J →
    ∀ (a b : ℤ → (T.left.presheaf.stalk z)ˣ) (s : (T.left.presheaf.stalk z)ˣ), a 0 = 1 → b 0 = 1 →
      (∀ k, a (k + 1) * th D z J (cP D T χ ^ k) (cP D T χ) p = a k * s) →
      (∀ k, b (k + 1) * th D z J (cP D T χ) (p ^ k) p = b k * s) → b n = a n * val u p.left z J
theorem exists_step (D : DegPre R) (n : ℤ) (χ : D.X) :
    ∃ (K : Type) (_ : Fintype K) (φ : K → (D.P.A.left ⟶ D.P.A.left)) (ε : K → ℤ) (v : LB.Gen (LB.LinComb D.P.L φ ε)),
      v.IsGen ∧ (∀ (U : Type) [CommGroup U] (h : (D.P.A.left ⟶ D.P.A.left) → U),
        (∏ k, h (Sum.elim (D.Oφ (𝟙 _) (n • χ)) (D.Oφ (𝟙 D.P.A ^ n) χ) k) ^ Sum.elim Oε Oinvε k) * ∏ k, h (φ k) ^ ε k =
        ∏ k, h (Sum.elim (D.Oφ (𝟙 _) ((n + 1) • χ)) (D.Oφ (𝟙 D.P.A ^ (n + 1)) χ) k) ^ Sum.elim Oε Oinvε k) ∧
      ∀ (T : Over (Spec (CommRingCat.of R))) (p : T ⟶ D.P.A) (z : T.left) (J), Good D.P.L z J →
        val v p.left z J = th D z J (cP D T χ ^ n) (cP D T χ) p * (th D z J (cP D T χ) (p ^ n) p)⁻¹ := by
  refine ⟨_, _, _, _, LB.mulGen D.P.L _ _ _ _
    (LB.pullGen D.P.L (thφ D.P.A (x3 D.P.A)) thε D.cub.t (lift (cP D _ χ ^ n) (lift (cP D _ χ) (𝟙 D.P.A))).left)
    (LB.invGen D.P.L _ _ (LB.pullGen D.P.L (thφ D.P.A (x3 D.P.A)) thε D.cub.t
      (lift (cP D _ χ) (lift (𝟙 D.P.A ^ n) (𝟙 D.P.A))).left)),
    mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ D.cub.isGen _)
      (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ D.cub.isGen _)), fun U _ h => ?_, fun T p z J hJ => ?_⟩
  · refine (congrArg₂ (· * ·) (prod_end D n χ h) (prod_sum₂ (K := thK) (K' := thK) (U := U) _
      (prod_cub (cP D _ χ ^ n) (cP D _ χ) (𝟙 D.P.A) h)
      (prod_neg _ _ (prod_cub (cP D _ χ) (𝟙 D.P.A ^ n) (𝟙 D.P.A) h)))).trans (Eq.trans ?_ (prod_end D (n + 1) χ h).symm)
    rw [zpow_add_one, zpow_add_one, _root_.mul_assoc (cP D _ χ) (𝟙 D.P.A ^ n)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · refine ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (val_cub D.cub p hJ _ _ _)
      ((val_inv _ _).trans (congrArg (·⁻¹) (val_cub D.cub p hJ _ _ _))))).trans ?_
    rw [GrpObj.comp_zpow, GrpObj.comp_zpow, comp_cP, Category.comp_id]
theorem exists_isCmp (D : DegPre R) (n : ℤ) (χ : D.X) : ∃ u, IsCmp D n χ u := by
  induction n using Int.induction_on with
  | zero =>
    obtain ⟨t, ht, hv⟩ := exists_gen D.P.isLB
      (φ' := Sum.elim (D.Oφ (𝟙 _) ((0 : ℤ) • χ)) (D.Oφ (𝟙 D.P.A ^ (0 : ℤ)) χ)) (ε' := Sum.elim Oε Oinvε)
      (fun U _ h => by
        rw [prod_end, Fintype.prod_empty, zpow_zero, zpow_zero, _root_.one_mul, _root_.mul_one]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_one]
        abel) (LB.oneGen D.P.L (Y := D.P.A.left))
      (fun i j => (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm)
    exact ⟨t, ht, fun T p z J hJ a b s a₀ b₀ _ _ => by rw [hv _ _ z J hJ, val_one, a₀, b₀, _root_.mul_one]⟩
  | succ n ih =>
    obtain ⟨u, hu, vu⟩ := ih
    obtain ⟨K, _, φ, ε, v, hv, fv, vv⟩ := exists_step D n χ
    obtain ⟨t, ht, vt⟩ := exists_gen D.P.isLB
      (φ' := Sum.elim (D.Oφ (𝟙 _) ((n + 1 : ℤ) • χ)) (D.Oφ (𝟙 D.P.A ^ (n + 1 : ℤ)) χ)) (ε' := Sum.elim Oε Oinvε)
      (fun U _ h => (Fintype.prod_sum_type _).trans (fv U h)) (LB.mulGen D.P.L _ _ _ _ u v)
      (mulGen_isGen _ _ _ _ _ _ _ hu hv)
    refine ⟨t, ht, fun T p z J hJ a b s a₀ b₀ ha hb => ?_⟩
    have e₁ := congrArg Additive.ofMul (vu T p z J hJ a b s a₀ b₀ ha hb)
    have e₂ := congrArg Additive.ofMul (ha n)
    have e₃ := congrArg Additive.ofMul (hb n)
    rw [vt _ _ z J hJ, val_mul hJ, vv T p z J hJ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv] at e₁ e₂ e₃ ⊢
    linear_combination (norm := abel) e₁ - e₂ + e₃
  | pred n ih =>
    obtain ⟨K, _, φ, ε, v, hv, fv, vv⟩ := exists_step D (-n - 1) χ
    generalize hm : (-(n : ℤ) - 1) = m at *
    obtain e : -(n : ℤ) = m + 1 := by omega
    rw [e] at ih
    obtain ⟨u, hu, vu⟩ := ih
    obtain ⟨t, ht, vt⟩ := exists_gen D.P.isLB
      (φ' := Sum.elim (D.Oφ (𝟙 _) (m • χ)) (D.Oφ (𝟙 D.P.A ^ m) χ)) (ε' := Sum.elim Oε Oinvε)
      (fun U _ h => (prod_sum₂ (K := Fin 4 ⊕ Fin 4) (K' := K) (U := U) _ (fv U h).symm (prod_neg _ _ rfl)).trans
        (mul_inv_cancel_right _ _)) (LB.mulGen D.P.L _ _ _ _ u (LB.invGen D.P.L _ _ v))
      (mulGen_isGen _ _ _ _ _ _ _ hu (invGen_isGen _ _ _ _ hv))
    refine ⟨t, ht, fun T p z J hJ a b s a₀ b₀ ha hb => ?_⟩
    have e₁ := congrArg Additive.ofMul (vu T p z J hJ a b s a₀ b₀ ha hb)
    have e₂ := congrArg Additive.ofMul (ha m)
    have e₃ := congrArg Additive.ofMul (hb m)
    rw [vt _ _ z J hJ, val_mul hJ, val_inv, vv T p z J hJ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv] at e₁ e₂ e₃ ⊢
    linear_combination (norm := abel) e₁ + e₂ - e₃
theorem IsCmp.normd {D : DegPre R} {n : ℤ} {χ : D.X} {u} (hu : IsCmp D n χ u) : Normd u := by
  refine ⟨hu.1, corr_of_val D.P.isLB fun y J hJ => ?_⟩
  have C : IsCub (th D (T := 𝟙_ (Over (Spec (CommRingCat.of R)))) y J) := isCub_cubV D.cub hJ
  have e := hu.2 (𝟙_ _) 1 y J hJ (fun _ => 1) (fun _ => 1) 1 rfl rfl (fun k => by rw [C.face₃]) (fun k => by rw [C.face₃])
  have o : (1 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ D.P.A) = η[D.P.A] := by simp [Hom.one_def]
  rw [_root_.one_mul, o] at e
  rw [val_pull hJ, val_one, Category.id_comp]
  exact e.symm
theorem map_id_zpow {S S' : Scheme.{0}} (f : S' ⟶ S) (H : Over S) [GrpObj H] (n : ℤ) :
    (Over.pullback f).map (𝟙 H ^ n) = 𝟙 ((Over.pullback f).obj H) ^ n :=
  (map_zpow ((Over.pullback f).homMonoidHom (X := H) (M := H)) (𝟙 H) n).trans
    (congrArg (· ^ n) ((Over.pullback f).map_id H))
theorem id_zpow_comm {S : Scheme.{0}} {H H' : Over S} [GrpObj H] [GrpObj H'] (q : H ⟶ H') [IsMonHom q] (n : ℤ) :
    (𝟙 H ^ n) ≫ q = q ≫ 𝟙 H' ^ n := by
  rw [GrpObj.zpow_comp, GrpObj.comp_zpow, Category.id_comp, Category.comp_id]
theorem torusEndOf_zpow (S : Scheme.{0}) (X : Type) [AddCommGroup X] (n : ℤ) :
    TorusEndOf X (fun χ => n • χ) (𝟙 (splitTorus S X) ^ n) := by
  intro χ
  apply Units.ext
  have key : ∀ (t : splitTorus S X ⟶ splitTorus S X) (h : (⊤ : (splitTorus S X).left.Opens) ≤ t.left ⁻¹ᵁ ⊤),
      (res h (pullU t.left ⊤ (charUnit S X χ))).val = t.left.appTop.hom (charUnit S X χ).val := fun t h => by
    have : (res h (pullU t.left ⊤ (charUnit S X χ))).val = (t.left.appLE ⊤ ⊤ h).hom (charUnit S X χ).val := rfl
    rw [this]
    exact congrArg (fun φ => φ.hom (charUnit S X χ).val) (Scheme.Hom.appLE_eq_app t.left (U := ⊤))
  refine (key _ _).trans ?_
  rw [← splitTorusPointsEquiv_val, map_zpow, MonoidHom.zpow_apply, ← map_zpow, ← ofAdd_zsmul,
    splitTorusPointsEquiv_val]
  simp
section Coord
open GlobalTheory.TorusCoord
variable {I : Ideal R} {D : DegPre R} {e : ℕ} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  (g : GtCoord I D e G)
theorem im_zpow {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (x : T ⟶ thickObj R I e G) (k : ℤ) :
    im g (x ^ k) = im g x ^ k :=
  map_zpow (MonoidHom.mk' (fun y : T ⟶ thickObj R I e G => im g y) (im_mul g)) x k
theorem val_t_add {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (x : T ⟶ thickObj R I e G) (χ χ' : D.X)
    {z : T.left} {J} (hJ : Good D.P.L z J) :
    val (g.t (χ + χ')) x.left z J * @id (T.left.presheaf.stalk z)ˣ (th D (T := (Over.map (thick R I e)).obj T) z J
      (cP D _ χ) (cP D _ χ') (im g x)) = val (g.t χ) x.left z J * val (g.t χ') x.left z J := by
  have h := (val_mul hJ _ _ _).symm.trans ((val_corr hJ (g.t_mul χ χ') x.left).trans (val_mul hJ _ _ _))
  refine Eq.trans (congrArg (_ * ·) ?_) h
  refine Eq.trans ?_ (val_cub D.cub ((Over.map (thick R I e)).map x) hJ _ _ _).symm
  rw [← comp_cP D ((Over.map (thick R I e)).map x) χ, ← comp_cP D ((Over.map (thick R I e)).map x) χ']
  rfl
theorem val_t_zpow (hG : GlobalFnsSt) {n : ℤ} {χ : D.X} {u} (hu : IsCmp D n χ u)
    {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (x : T ⟶ thickObj R I e G) {z : T.left} {J}
    (hJ : Good D.P.L z J) :
    val (g.t χ) (x ^ n).left z J = val (g.t (n • χ)) x.left z J * val u (x.left ≫ g.pG.left) z J := by
  have C : IsCub (th D (T := (Over.map (thick R I e)).obj T) z J) := isCub_cubV D.cub hJ
  refine hu.2 ((Over.map (thick R I e)).obj T) (im g x) z J hJ (fun k => val (g.t (k • χ)) x.left z J)
    (fun k => val (g.t χ) (x ^ k).left z J) (val (g.t χ) x.left z J) ?_ ?_ (fun k => ?_) (fun k => ?_)
  · have h := val_t_add g x 0 0 hJ
    rw [add_zero, cPoint_zero, id, C.face] at h
    have h' : val (g.t 0) x.left z J = 1 := left_eq_mul.1 ((_root_.mul_one _).symm.trans h)
    exact (congrArg (fun w => val (g.t w) x.left z J) (zero_zsmul χ)).trans h'
  · exact (val_congr g χ (zpow_zero x) z J).trans (val_unit g χ hJ)
  · have h := val_t_add g x (k • χ) χ hJ
    rw [cPoint_zsmul, ← add_one_zsmul] at h
    exact h
  · have h := val_t_mul_points g hG χ (x ^ k) x z J hJ
    rw [← zpow_add_one, cubeVal, im_zpow] at h
    exact h
end Coord
section Points
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
def intEnd (hG : GlobalFnsSt) (U : UnifPre I D A G) (n : ℤ) : EndU U where
  aG := 𝟙 G ^ n
  aA := 𝟙 A.A ^ n
  aB := 𝟙 D.toPre.P.A ^ n
  homG := GlobalTheory.Serre.isMonHom_zpow _ n
  homA := GlobalTheory.Serre.isMonHom_zpow _ n
  homB := GlobalTheory.Serre.isMonHom_zpow _ n
  h := AddMonoidHom.mk' (fun χ => n • χ) (zsmul_add · · n)
  ext := by
    have := U.gen_hom
    rw [map_id_zpow, id_zpow_comm]
  q_lin e := by
    have := (U.gt e).q_hom
    rw [map_id_zpow, map_id_zpow, id_zpow_comm]
  i_lin e := ⟨_, torusEndOf_zpow _ _ n, by
    have := (U.gt e).i_hom
    rw [map_id_zpow, id_zpow_comm]⟩
  u χ := (exists_isCmp D.toPre n χ).choose
  u_norm χ := (exists_isCmp D.toPre n χ).choose_spec.normd
  t_lin e χ Z x z J hJ := by
    let x' : Over.mk (x ≫ (thickObj R I e G).hom) ⟶ thickObj R I e G := Over.homMk x rfl
    have h := val_t_zpow (U.gt e) hG (exists_isCmp D.toPre n χ).choose_spec x' hJ
    have e' : x' ^ n = x' ≫ (Over.pullback (thick R I e)).map (𝟙 G ^ n) := by
      rw [map_id_zpow, GrpObj.comp_zpow, Category.comp_id]
    rw [e'] at h
    exact h
end Points
end GlobalTheory.IntEnd


