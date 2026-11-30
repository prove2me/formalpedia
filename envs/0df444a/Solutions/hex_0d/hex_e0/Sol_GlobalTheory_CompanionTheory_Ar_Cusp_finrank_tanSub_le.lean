-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.finrank_tanSub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:15:41.863006+00:00
-- url     : https://prove2.me/submissions/667cdbd1-be17-432b-94dd-bf8e51ea3109

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_91.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolution
import Definitions.hex_2c.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_InverseDerivativeContinuity
import Definitions.hex_b6.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChart
import Theorems.hex_17.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_eval_pderiv_scale
import Theorems.hex_28.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_sum_pderiv_torus
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_2d.hex_70.Thm_ReciprocityTheory_AnForm_R_eval_eq_zero_of_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open MvPolynomial
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution {I : Ideal (MvPolynomial (Σ k, J k) ℂ)}
    (hI : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal I) (p : (k : K) → J k) {z : (Σ k, J k) → ℂ}
    (hz : ∀ k, z ⟨k, p k⟩ ≠ 0) (hzI : ∀ f ∈ I, eval z f = 0) (e : ℕ)
    (hcard : Fintype.card (Σ k, J k) ≤
      Module.finrank ℂ (ReciprocityTheory.AnForm.R.jacSpanAt (ReciprocityTheory.AnForm.R.chartIdeal I p)
        (ReciprocityTheory.AnForm.R.affCoord p z)) + e) :
    Module.finrank ℂ (tanSub I z) ≤ e + Fintype.card K := by
  classical
  obtain ⟨lam, hlam⟩ : ∃ lam : K → ℂ, lam = fun k => z ⟨k, p k⟩ := ⟨_, rfl⟩
  have hl : ∀ k, lam k ≠ 0 := fun k => by rw [hlam]; exact hz k
  obtain ⟨w, hw⟩ : ∃ w, w = ReciprocityTheory.AnForm.R.affCoord p z := ⟨_, rfl⟩
  rw [← hw] at hcard
  have hwq : ∀ q, w q = z q / lam q.1 := fun q => by rw [hw, hlam]; rfl
  have hzw : z = fun q => lam q.1 * w q := by
    funext q
    rw [hwq, mul_div_cancel₀ _ (hl q.1)]
  have hw1 : ∀ k, w ⟨k, p k⟩ = 1 := fun k => by
    have h : lam k = z ⟨k, p k⟩ := by rw [hlam]
    rw [hwq]
    show z ⟨k, p k⟩ / lam k = 1
    rw [← h]
    exact div_self (hl k)
  have hwI : ∀ f ∈ I, eval w f = 0 := by
    have h := ReciprocityTheory.AnForm.R.eval_eq_zero_of_smul hI (fun k => (lam k)⁻¹) z hzI
    have hwe : w = fun q => (lam q.1)⁻¹ * z q := by
      funext q
      rw [hwq, div_eq_inv_mul]
    rwa [← hwe] at h
  let V := ReciprocityTheory.AnForm.R.jacSpanAt (ReciprocityTheory.AnForm.R.chartIdeal I p) w
  let E := dotProductEquiv ℂ (Σ k, J k)
  let Vp : Submodule ℂ ((Σ k, J k) → ℂ) := V.dualAnnihilator.map (E.symm : _ →ₗ[ℂ] _)
  have hVp : Module.finrank ℂ V + Module.finrank ℂ Vp = Fintype.card (Σ k, J k) := by
    have h1 : Module.finrank ℂ Vp = Module.finrank ℂ V.dualAnnihilator :=
      LinearEquiv.finrank_map_eq E.symm _
    rw [h1, Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_fintype_fun_eq_card]
  let Φ₁ : ((Σ k, J k) → ℂ) →ₗ[ℂ] ((Σ k, J k) → ℂ) :=
    { toFun := fun v q => v q / lam q.1 - v ⟨q.1, p q.1⟩ / lam q.1 * w q
      map_add' := fun v v' => by funext q; simp only [Pi.add_apply]; ring
      map_smul' := fun c v => by funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Φ₂ : ((Σ k, J k) → ℂ) →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun v k => v ⟨k, p k⟩ / lam k
      map_add' := fun v v' => by funext q; simp only [Pi.add_apply]; ring
      map_smul' := fun c v => by funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hΦ₁ : ∀ v q, Φ₁ v q = v q / lam q.1 - v ⟨q.1, p q.1⟩ / lam q.1 * w q := fun _ _ => rfl
  have hΦ₂ : ∀ v k, Φ₂ v k = v ⟨k, p k⟩ / lam k := fun _ _ => rfl
  have hmem : ∀ v ∈ tanSub I z, Φ₁ v ∈ Vp := by
    intro v hv
    have hchart : ReciprocityTheory.AnForm.R.chartIdeal I p ≤ tanIdeal w (Φ₁ v) := by
      refine sup_le ?_ ?_
      · have hI' := hI
        obtain ⟨S, hS, hIS⟩ := hI'
        have hle : Ideal.span S ≤ tanIdeal w (Φ₁ v) := by
          rw [Ideal.span_le]
          intro s hs
          obtain ⟨a, ha⟩ := hS s hs
          have hsI : s ∈ I := hIS ▸ Ideal.subset_span hs
          have h0 := hwI s hsI
          refine ⟨h0, ?_⟩
          have htor := sum_pderiv_torus ha (fun k => v ⟨k, p k⟩ / lam k) w h0
          have hgrad := hv s hsI
          have hsc : ∀ q, eval z (pderiv q s) * v q =
              (∏ k, lam k ^ a k) * (eval w (pderiv q s) * (v q / lam q.1)) := by
            intro q
            have h1 := eval_pderiv_scale ha lam w q
            rw [← hzw] at h1
            field_simp [hl q.1]
            linear_combination (v q) * h1
          have hsum : (∏ k, lam k ^ a k) * ∑ q, eval w (pderiv q s) * (v q / lam q.1) = 0 := by
            rw [Finset.mul_sum, ← hgrad]
            exact Finset.sum_congr rfl fun q _ => (hsc q).symm
          have hsum' : ∑ q, eval w (pderiv q s) * (v q / lam q.1) = 0 :=
            (mul_eq_zero.mp hsum).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hl k))
          calc ∑ i, eval w (pderiv i s) * Φ₁ v i
              = ∑ q, eval w (pderiv q s) * (v q / lam q.1) -
                  ∑ q, eval w (pderiv q s) * (v ⟨q.1, p q.1⟩ / lam q.1 * w q) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun q _ => by rw [hΦ₁]; ring
            _ = 0 := by rw [hsum', htor, sub_zero]
        rwa [← hIS] at hle
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        refine ⟨by simp [hw1], ?_⟩
        have hx : Φ₁ v ⟨k, p k⟩ = 0 := by
          rw [hΦ₁]
          simp only [hw1, _root_.mul_one, sub_self]
        rw [Finset.sum_eq_single ⟨k, p k⟩]
        · rw [hx, mul_zero]
        · intro q _ hq
          simp [pderiv_X_of_ne (Ne.symm hq)]
        · simp
    have hann : E (Φ₁ v) ∈ V.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      have hVle : V ≤ LinearMap.ker (E (Φ₁ v)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨h, hh, rfl⟩
        have h2 := (hchart hh).2
        show (E (Φ₁ v)) _ = 0
        simp only [E, dotProductEquiv_apply_apply, dotProduct]
        rw [← h2]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      exact fun g hg => hVle hg
    exact ⟨_, hann, E.symm_apply_apply _⟩
  let Φ : tanSub I z →ₗ[ℂ] Vp × (K → ℂ) :=
    LinearMap.prod ((Φ₁.comp (tanSub I z).subtype).codRestrict Vp fun v => hmem v v.2)
      (Φ₂.comp (tanSub I z).subtype)
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : Φ₁ v = 0 := congrArg Subtype.val (congrArg Prod.fst hv)
    have h2 : Φ₂ v = 0 := congrArg Prod.snd hv
    refine Subtype.ext ?_
    funext q
    have h3 : Φ₁ v q = 0 := congrFun h1 q
    have h4 : Φ₂ v q.1 = 0 := congrFun h2 q.1
    rw [hΦ₁] at h3
    rw [hΦ₂] at h4
    rw [h4, zero_mul, sub_zero] at h3
    exact (div_eq_zero_iff.mp h3).resolve_right (hl q.1)
  have h5 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at h5
  have hcard' : Fintype.card (Σ k, J k) ≤ Module.finrank ℂ V + e := hcard
  omega
end GlobalTheory.CompanionTheory.Ar.Cusp
