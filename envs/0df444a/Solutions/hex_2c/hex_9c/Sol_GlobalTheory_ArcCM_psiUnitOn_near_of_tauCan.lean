-- Prove2me | solution 1 for GlobalTheory.ArcCM.psiUnitOn_near_of_tauCan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:09:49.286528+00:00
-- url     : https://prove2.me/submissions/af86ba99-eb1a-4a80-b0ab-0a5090a8d393

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnAbelianLocusUniformisation
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PsiUnitOnNearOfTauCan
import Theorems.hex_b5.hex_03.Thm_GlobalTheory_ArcCM_mem_range_units_of_pow
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fd.hex_5b.Thm_GlobalTheory_TauPull_val_tau
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_83.hex_4c.Thm_GlobalTheory_TauTwist_unitAt_kappa
import Theorems.hex_dc.hex_25.Thm_GlobalTheory_TauTwist_val_tau_pow
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_UnramTorsion_exists_good_ext
import Theorems.hex_8b.hex_9d.Thm_GlobalTheory_UnramTorsion_psiUnitOn_near
import Theorems.hex_4d.hex_49.Thm_GlobalTheory_UnramTorsion_val_integral
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcCM
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.UnramTorsion GlobalTheory.BXOf GlobalTheory.TauTwist
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.ArcCM
theorem _root_.solution [IsIntegrallyClosed R] (D : DegPre R) {n : ℕ} (hn : 0 < n) (hE : D.PsiEven)
    (hB : D.TauBimult) (hT : TauCan D n) (y : D.X) (P : PrimeSpectrum R) :
    ∃ V : (Sp R).Opens, P ∈ V ∧ PsiUnitOn D y V := by
  obtain ⟨hc, hκ⟩ := hT
  choose J₀ h₀ using fun x : D.P.A.left => exists_chart D.P.isLB x
  let W := Localization.AtPrime P.asIdeal
  have : IsFractionRing W (FractionRing R) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.asIdeal.primeCompl _ _
  have : IsIntegrallyClosed W :=
    isIntegrallyClosed_of_isLocalization W P.asIdeal.primeCompl P.asIdeal.primeCompl_le_nonZeroDivisors
  let i : W →+* FractionRing R := algebraMap W (FractionRing R)
  let φ : R →+* W := algebraMap R W
  have sq : spMap i ≫ spMap φ = jK R := by
    rw [← spMap_comp]
    exact congrArg spMap (IsScalarTower.algebraMap_eq R W (FractionRing R)).symm
  have := D.P.isAb.proper
  have : D.P.A.left.IsSeparated := ⟨by rw [← terminal.comp_from D.P.A.hom]; infer_instance⟩
  obtain ⟨J, hJ, eJ⟩ := exists_good_ext D.P.isLB i (IsFractionRing.injective W (FractionRing R)) J₀ h₀
  let z : (TK R).left := closedPoint (FractionRing R)
  have hJ : Good D.P.L z J := hJ
  let H : Subgroup (FractionRing R)ˣ := (Units.map (algebraMap W (FractionRing R)).toMonoidHom).range
  obtain ⟨w, hw⟩ : ∃ w : ((TK R).left.presheaf.stalk z)ˣ →* (FractionRing R)ˣ ⧸ H,
      ∀ u, w u = 1 ↔ sig (FractionRing R) u ∈ H :=
    ⟨(QuotientGroup.mk' H).comp (sig (FractionRing R)), fun _ => QuotientGroup.eq_one_iff _⟩
  have tf : ∀ (m : ℕ) u, 0 < m → w u ^ m = 1 → w u = 1 := fun m u hm e => by
    rw [← map_pow, hw] at e
    exact (hw u).2 (mem_range_units_of_pow hm ((map_pow (sig (FractionRing R)) u m) ▸ e))
  have hint : ∀ (Y : Scheme.{0}) (K : Type) [Fintype K] (ψ : K → (Y ⟶ D.P.A.left)) (ε : K → ℤ)
      (t : LB.Gen (LB.LinComb D.P.L ψ ε)) (r : Sp R ⟶ Y) (q : (TK R).left ⟶ Y), q = jK R ≫ r → w (val t q z J) = 1 := by
    intro Y K _ ψ ε t r q hq
    obtain ⟨u, hu⟩ := val_integral i h₀ eJ t (spMap φ ≫ r)
    have : q = spMap i ≫ spMap φ ≫ r := by rw [hq, ← Category.assoc, sq]
    subst this
    exact (hw _).2 ⟨u, Units.ext hu.symm⟩
  let p : D.X → (FractionRing R)ˣ ⧸ H := fun a => w (val (D.psi a) (𝟙 (TK R).left) z J)
  have hadd : ∀ a b, p (a + b) = p a * p b := fun a b => by
    have e₁ : val (D.tau a b) (𝟙 (TK R).left) z J ^ n ^ 2 =
        val (D.tau (n • a) (n • b)) (𝟙 (TK R).left) z J * val (canK hc a b) (𝟙 (TK R).left) z J :=
      val_tau_pow hc hB a b (𝟙 (TK R)) hJ
    rw [← unitAt_kappa hc a b hJ, hκ, map_one, _root_.one_mul] at e₁
    have e₂ : w (val (canK hc a b) (𝟙 (TK R).left) z J) = 1 :=
      (congrArg w (val_pull hJ _ _ _)).trans (hint _ _ _ _ _ (𝟙 _) _ ((Category.id_comp _).trans (Category.comp_id _).symm))
    have e₃ : w (val D.rigK (𝟙 (TK R).left) z J) = 1 :=
      (congrArg w (val_pull hJ _ _ _)).trans (hint _ _ _ _ _ (𝟙 _) _ ((Category.id_comp _).trans (Category.comp_id _).symm))
    have e₄ := tf _ _ (pow_pos hn 2) ((map_pow w _ _).symm.trans ((congrArg w e₁).trans e₂))
    rw [val_tau D a b _ hJ, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, e₃, inv_one, _root_.mul_one,
      mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_comm] at e₄
    exact e₄
  have heven : p (-y) = p y := by
    have e := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl (val_pull hJ _ _ _))).symm.trans
      (val_corr hJ (hE y) (𝟙 (TK R).left))
    have r := hint _ _ _ _ D.sym (D.c y).left (𝟙 (TK R).left ≫ D.xK y) (Category.id_comp _)
    exact ((congrArg w e).symm.trans ((map_mul _ _ _).trans ((congrArg (_ * ·) r).trans (_root_.mul_one _)))).symm
  have p0 : p 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact mul_eq_left.1 this.symm
  have py : p y = 1 := tf 2 _ two_pos (by
    have := hadd y (-y)
    rw [add_neg_cancel, p0, heven] at this
    exact (pow_two _).trans this.symm)
  have hcp : spMap φ (closedPoint W) = P := PrimeSpectrum.ext (Localization.AtPrime.comap_maximalIdeal (I := P.asIdeal))
  have hj : J (𝟙 (TK R).left ≫ D.xK y) = J₀ ((D.c y).left P) := by
    have h : 𝟙 (TK R).left ≫ D.xK y = spMap i ≫ spMap φ ≫ (show Sp R ⟶ D.P.A.left from (D.c y).left) := by
      rw [← Category.assoc, sq]; exact Category.id_comp _
    exact (congrArg J h).trans ((eJ _).trans (congrArg (fun q => J₀ ((D.c y).left q)) hcp))
  obtain ⟨u, hu⟩ := (hw _).1 py
  rw [val_of (D.psi y) _ z J (fun _ => J₀ ((D.c y).left P)) fun _ => hj] at hu
  have e : (psiLoc D y (J₀ ((D.c y).left P)) : FractionRing R) = algebraMap W (FractionRing R) u :=
    (congrArg Units.val hu).symm
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj P.asIdeal.primeCompl (u : W)
  refine psiUnitOn_near y P _ (h₀ _) r s ?_ s.2 ?_
  · exact (IsLocalization.AtPrime.isUnit_to_map_iff W P.asIdeal r).1 (hrs ▸ u.isUnit.mul (IsLocalization.map_units _ s))
  · rw [e, IsScalarTower.algebraMap_apply R W (FractionRing R),
      IsScalarTower.algebraMap_apply R W (FractionRing R) r, ← map_mul]
    exact congrArg _ hrs
end GlobalTheory.ArcCM
