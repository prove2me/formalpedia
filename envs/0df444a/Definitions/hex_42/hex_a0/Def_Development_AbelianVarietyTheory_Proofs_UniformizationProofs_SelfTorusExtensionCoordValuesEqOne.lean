-- Prove2me | Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:08:36.620983+00:00
-- url     : https://prove2.me/theorems/42a059c3-b6bb-5be2-8f65-0a23694b1f51
-- title:
--   Self Torus Extension Coord Values Eq One
-- statement:
--   Definitions and structural lemmas for Self Torus Extension Coord Values Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/SelfTorusExtensionCoordValuesEqOne.lean

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_fd.hex_cc.Thm_GlobalTheory_EvenPull_even_stalk
import Theorems.hex_7d.hex_d3.Thm_GlobalTheory_EvenPull_inv_fst
import Theorems.hex_4d.hex_78.Thm_GlobalTheory_IndivisibleSection_c_zero_eq_one
import Theorems.hex_d7.hex_13.Thm_GlobalTheory_UnifPullRig_eSec_fstG
import Theorems.hex_73.hex_8d.Thm_GlobalTheory_UnifPullRig_gm_res_pull
import Theorems.hex_94.hex_67.Thm_GlobalTheory_UnifPullRig_thickMap_fstG
import Theorems.hex_d2.hex_17.Thm_GlobalTheory_WCub_clause_iff
import Theorems.hex_d9.hex_37.Thm_P2M_GlobalTheory_WCub_tri_th__d2b9dc26ad83
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_87.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_isGen
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.SelfUnif
theorem torus_hom_ext {S : Scheme.{0}} {X : Type} [AddCommGroup X] [Subsingleton X] {Z : Over S}
    (a b : Z ⟶ splitTorus S X) : a = b :=
  (splitTorusPointsEquiv S X Z).injective (MonoidHom.ext fun x => by
    rw [Subsingleton.elim x 1, map_one, map_one])
theorem charUnit_zero (S : Scheme.{0}) (X : Type) [AddCommGroup X] : charUnit S X 0 = 1 := by
  have e : toUnits (Multiplicative.ofAdd (0 : X)) = 1 := map_one _
  rw [charUnit, e, map_one, map_one]
  exact (congrArg _ (map_one _)).trans (map_one _)
theorem isPullback_trivial {S : Scheme.{0}} {X : Type} [AddCommGroup X] [Subsingleton X] (G : Over S) [GrpObj G] :
    IsPullback (toUnit (splitTorus S X) ≫ η[G]) (toUnit _) (𝟙 G) η[G] := by
  refine ⟨⟨Category.comp_id _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => 1) (fun s => ?_) (fun s => toUnit_unique _ _)
    (fun s m _ _ => torus_hom_ext _ _)⟩⟩
  have := s.condition
  rw [Category.comp_id] at this
  rw [this, ← Category.assoc]
  exact congrArg (· ≫ η[G]) (toUnit_unique _ _)
variable {X X' : Scheme.{0}} {L : LB X}
end GlobalTheory.SelfUnif
namespace GlobalTheory.SelfUnif
section Ident
variable {X E : Scheme.{0}} {L : LB X} {f p : E ⟶ X}
def IsIdent (w : LB.Iso (L.pull f) (L.pull p)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ E) (z : Z) (i j : L.ι), (r ≫ f) z ∈ L.U i → (r ≫ f) z ∈ L.U j →
    gw w r z i (fun _ => j) = gm (r ≫ f) z _ (L.g i j)
theorem exists_isIdent (hL : L.IsLB) (h : p = f) : ∃ w : LB.Iso (L.pull f) (L.pull p), w.IsGen ∧ IsIdent w := by
  subst h
  exact ⟨idIso (L.pull p), idIso_isGen (pull_isLB hL p), fun Z r z i j hi hj =>
    gm_pull_g L p r z (fun _ => i) (fun _ => j) (mem_pull.2 hi) (mem_pull.2 hj)⟩
theorem IsIdent.trans_gen {w : LB.Iso (L.pull f) (L.pull p)} (hw : IsIdent w) {Y T : Scheme.{0}} {K : Type} [Fintype K]
    {φ : K → (Y ⟶ X)} {ε : K → ℤ} {t : LB.Gen (LB.LinComb L φ ε)} (ht : t.IsGen) (m m' : T ⟶ Y) (hm : m' = m)
    (q : K → (T ⟶ E)) (hq : ∀ k, m ≫ φ k = q k ≫ f) (y : T) (i j : K → L.ι) (hi : m' y ∈ LB.wchart L φ i)
    (hj : m y ∈ LB.wchart L φ j) :
    gm m' y (LB.wchart L φ i) (t.s i) =
      (∏ k, gw w (q k) y (i k) (fun _ => j k) ^ ε k) * gm m y (LB.wchart L φ j) (t.s j) := by
  subst hm
  refine (gen_trans ht m' y hi hj).trans (congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_))
  rw [hw _ (q k) y (i k) (j k) (hq k ▸ Set.mem_iInter.1 hi k) (hq k ▸ Set.mem_iInter.1 hj k), hq k]
end Ident
section Pre
variable {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (D : DegPre R) [Subsingleton D.X]
theorem c_one (T : Over (Spec (CommRingCat.of R))) (χ : D.X) : toUnit T ≫ D.c χ = 1 := by
  rw [Subsingleton.elim χ 0, IndivisibleSection.c_zero_eq_one, comp_one]
theorem oneGen_isGen {X Y : Scheme.{0}} (L : LB X) : (LB.oneGen L (Y := Y)).IsGen := fun _ _ =>
  (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm
theorem exists_coord {T : Over (Spec (CommRingCat.of R))} (p : T ⟶ D.P.A) (χ : D.X) :
    ∃ t : LB.Gen (LB.LinComb D.P.L (D.Oφ p χ) Oinvε), t.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) J, Good D.P.L z J → val t r z J = 1 := by
  obtain ⟨t, ht, hv⟩ := exists_gen D.P.isLB (φ' := D.Oφ p χ) (ε' := Oinvε) (fun U _ h => by
      have h2 : toUnit T ≫ η[D.P.A] = 1 := rfl
      have h3 : padd D.P.A p (1 : T ⟶ D.P.A) = p := _root_.mul_one p
      rw [Fin.prod_univ_four]
      simp only [DegPre.Oφ, Oinvε, c_one D T χ, h2, h3]
      simp) (LB.oneGen D.P.L) (oneGen_isGen _)
  exact ⟨t, ht, fun Z r z J hJ => (hv Z r z J hJ).trans (val_one _)⟩
theorem exists_gtCoord (e : ℕ) : ∃ g : GtCoord I D e D.P.A, g.q = 𝟙 _ ∧
    ∀ χ (Z : Scheme.{0}) (r : Z ⟶ _) (z : Z) J, Good D.P.L z J → val (g.t χ) r z J = 1 := by
  choose t ht hv using exists_coord D ((Over.map (thick R I e)).map (𝟙 (thickObj R I e D.P.A)) ≫ D.prBe I e)
  refine ⟨{
    q := 𝟙 _
    q_hom := inferInstance
    q_flat := inferInstanceAs (Flat (𝟙 _))
    q_surj := inferInstanceAs (Surjective (𝟙 _))
    q_affine := inferInstanceAs (IsAffineHom (𝟙 _))
    i := toUnit _ ≫ η[thickObj R I e D.P.A]
    i_hom := inferInstance
    isKernel := isPullback_trivial _
    t := t
    t_gen := ht
    t_mul := fun χ χ' => corr_of_val D.P.isLB fun y J hJ => ?_
    t_unit := fun χ => corr_of_val D.P.isLB fun y J hJ => ?_
    t_weight := fun χ => corr_of_val D.P.isLB fun y J hJ => ?_ }, rfl, hv⟩
  · refine (val_mul hJ _ _ _).trans (Eq.trans ?_ (val_mul hJ _ _ _).symm)
    refine (congrArg₂ (· * ·) (hv _ _ _ y J hJ) (val_cub D.cub (𝟙 _) hJ _ _ _)).trans
      (Eq.trans ?_ (congrArg₂ (· * ·) (hv _ _ _ y J hJ) (hv _ _ _ y J hJ)).symm)
    rw [Category.id_comp, c_one, (isCub_cubV D.cub hJ).face]
  · exact (val_pull hJ _ _ _).trans ((hv _ _ _ y J hJ).trans (val_one _).symm)
  · refine (val_pull hJ _ _ _).trans ((hv _ _ _ y J hJ).trans (Eq.trans ?_ (val_mul hJ _ _ _).symm))
    refine Eq.symm ((congrArg₂ (· * ·) ?_ ((val_pull hJ _ _ _).trans (hv _ _ _ y J hJ))).trans (_root_.mul_one 1))
    obtain rfl : χ = 0 := Subsingleton.elim _ _
    refine (congrArg (gm _ y _) ?_).trans (map_one _)
    refine (congrArg (fun u => res _ (pullU _ ⊤ u)) (charUnit_zero _ _)).trans ?_
    exact (congrArg _ (map_one _)).trans (map_one _)
def selfGt (e : ℕ) : GtCoord I D e D.P.A := (exists_gtCoord I D e).choose
theorem selfGt_pG (e : ℕ) : (selfGt I D e).pG = fstG I e D.P.A := by
  refine Over.OverMorphism.ext ?_
  show (selfGt I D e).q.left ≫ _ = _
  rw [show (selfGt I D e).q = 𝟙 _ from (exists_gtCoord I D e).choose_spec.1]
  exact Category.id_comp _
theorem selfGt_pG_left (e : ℕ) : (selfGt I D e).pG.left = (fstG I e D.P.A).left :=
  congrArg CommaMorphism.left (selfGt_pG I D e)
theorem selfTorusExtensionCoord_values_eq_one (e : ℕ) (χ : D.X) {Z : Scheme.{0}} (r : Z ⟶ _) (z : Z) {J} (hJ : Good D.P.L z J) :
    val ((selfGt I D e).t χ) r z J = 1 := (exists_gtCoord I D e).choose_spec.2 χ Z r z J hJ
def selfW (e : ℕ) : LB.Iso (D.P.L.pull (fstG I e D.P.A).left) (D.P.L.pull (selfGt I D e).pG.left) :=
  (exists_isIdent D.P.isLB (selfGt_pG_left I D e)).choose
theorem selfW_gen (e : ℕ) : (selfW I D e).IsGen := (exists_isIdent D.P.isLB (selfGt_pG_left I D e)).choose_spec.1
theorem selfW_ident (e : ℕ) : IsIdent (selfW I D e) := (exists_isIdent D.P.isLB (selfGt_pG_left I D e)).choose_spec.2
end Pre
open UnifPullRig in

def selfPre {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (D : DegData R I) [Subsingleton D.toPre.X]
    (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (eA : (Over.pullback (jK R)).obj D.toPre.P.A ≅ A.A)
    (hA : IsMonHom eA.hom)
    (hw : ∃ w : LB.Iso (A.L.pull eA.hom.left) (D.toPre.P.L.pull (pullback.fst D.toPre.P.A.hom (jK R))), w.IsGen) :
    UnifPre I D A D.toPre.P.A where
  smooth := D.toPre.P.isAb.smooth
  separated := by have := D.toPre.P.isAb.proper; infer_instance
  gen := eA
  gen_hom := hA
  LG := ⟨D.toPre.P.L, D.toPre.rig, D.toPre.P.isLB, D.toPre.rig_gen⟩
  cubG := D.toPre.cub
  symG := D.toPre.sym
  symG_gen := D.toPre.sym_gen
  symG_rig := D.toPre.sym_rig
  ext := hw
  gt := selfGt I D.toPre
  gt_q e := by rw [selfGt_pG_left, selfGt_pG_left, thickMap_fstG]
  gt_t e χ := corr_of_val D.toPre.P.isLB fun y J hJ =>
    (val_pull hJ _ _ _).trans ((selfTorusExtensionCoord_values_eq_one I _ _ χ _ y hJ).trans (selfTorusExtensionCoord_values_eq_one I _ _ χ _ y hJ).symm)
  w := selfW I D.toPre
  w_gen := selfW_gen I D.toPre
  w_rig e := by
    rintro ⟨qM, qL⟩ V h₁ h₂ h₃
    refine unit_ext fun y hy => ?_
    have E := (selfW_ident I D.toPre e).trans_gen (K := PUnit) D.toPre.rig_gen (thick R I e) _ rfl
      (fun _ => eSec (thickObj R I e D.toPre.P.A)) (fun _ => (eSec_fstG I e _).symm) y qM qL (h₃ hy) (h₂ hy)
    rw [Fintype.prod_unique, zpow_one] at E
    refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) (gm_res_pull _ _ y h₁ hy _)
      (gm_res_pull _ _ y h₂ hy _)).trans (Eq.trans ?_ (gm_res_pull _ _ y h₃ hy _).symm))
    rw [Category.id_comp, Category.id_comp]
    exact E.symm
  w_even e jS jT _ _ V h₁ h₂ h₃ h₄ := by
    refine unit_ext fun y hy => ?_
    obtain ⟨k₁, k₂⟩ := EvenPull.even_stalk (selfW I D.toPre e) D.toPre.sym D.toPre.sym jS jT V h₁ h₂ h₃ h₄ (𝟙 _) y hy
    refine k₁.trans (Eq.trans ?_ k₂.symm)
    have E := (selfW_ident I D.toPre e).trans_gen D.toPre.sym_gen _ _ (selfGt_pG_left I D.toPre e)
      ![(ι[thickObj R I e D.toPre.P.A]).left, 𝟙 _] (Fin.forall_fin_two.2 ⟨(EvenPull.inv_fst _ _).symm,
        (Category.comp_id _).trans (Category.id_comp _).symm⟩) y jT jS (h₁ hy) (h₄ hy)
    rw [Fin.prod_univ_two] at E
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg] at E
    rw [Category.id_comp, Category.id_comp, Category.id_comp]
    refine (congrArg (· * _) E).trans ?_
    rw [mul_right_comm]
    exact congrArg (· * _) (inv_mul_cancel_right _ _)
  w_cub e T x jL jM _ _ := by
    refine (WCub.clause_iff (WCub.tri (thick R I e) (selfGt I D.toPre e).pG x)
      (WCub.tri (thick R I e) (fstG I e D.toPre.P.A) x)
      (fun k : thK => (psum (thickObj R I e D.toPre.P.A) x k.down).left) _ _ _ (D.toPre.cub.t.s jM)
      (D.toPre.cub.t.s jL) (fun k => (selfW I D.toPre e).s (fun _ => jM k, fun _ => jL k)) thε).2 fun y hB hL _ => ?_
    exact (selfW_ident I D.toPre e).trans_gen (φ := thφ D.toPre.P.A (x3 D.toPre.P.A)) (ε := thε) D.toPre.cub.isGen _ _
      (congrArg (fun q => WCub.tri (thick R I e) q x) (selfGt_pG I D.toPre e)) _
      (WCub.tri_thφ (thick R I e) (fstG I e D.toPre.P.A) x (𝟙 _) (Category.id_comp _).symm) y jM jL hB hL
  w_compat e := by
    rintro ⟨qM, qL⟩ V h₁ h₂
    refine unit_ext fun y hy => ?_
    have hM : (fstG I e D.toPre.P.A).left y ∈ D.toPre.P.L.U (qM PUnit.unit) :=
      (congrArg (fun q => q y ∈ _) (selfGt_pG_left I D.toPre e)).mp (mem_pull.1 (h₂ hy).1)
    have hL : (fstG I e D.toPre.P.A).left y ∈ D.toPre.P.L.U (qL PUnit.unit) := mem_pull.1 (h₂ hy).2
    have t := thickMap_fstG I e D.toPre.P.A
    have a := selfW_ident I D.toPre e _ (𝟙 _) y _ _ hM hL
    have b := selfW_ident I D.toPre (e + 1) _ (thickMap R I e _) y _ _
      ((congrArg (fun q => q y ∈ _) t).mpr hM) ((congrArg (fun q => q y ∈ _) t).mpr hL)
    rw [t] at b
    rw [Category.id_comp] at a
    refine (gm_res_pull _ _ y h₁ hy _).trans (Eq.trans ?_ (gm_res _ y h₂ hy _).symm)
    rw [Category.id_comp]
    exact b.trans a.symm
end GlobalTheory.SelfUnif
namespace GlobalTheory.SelfUnif
section Fam
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (D : DegData R I) [Subsingleton D.toPre.X]
variable (F : Type) [Field F] [Algebra (FractionRing R) F]
end Fam
section Exp
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (D : DegData R I) [Subsingleton D.toPre.X]
  (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (eA : (Over.pullback (jK R)).obj D.toPre.P.A ≅ A.A)
  (hA : IsMonHom eA.hom)
  (hw : ∃ w : LB.Iso (A.L.pull eA.hom.left) (D.toPre.P.L.pull (pullback.fst D.toPre.P.A.hom (jK R))), w.IsGen)
end Exp
end GlobalTheory.SelfUnif
namespace GlobalTheory
end GlobalTheory


