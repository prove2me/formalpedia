-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_boundary.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:49.221772+00:00
-- url     : https://prove2.me/submissions/78db35c6-a72d-48e0-b850-380d41706ce5

import Mathlib
import Definitions.hex_61.hex_00.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnPot
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_f5.hex_22.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_HoloOnLocMono
import Theorems.hex_61.hex_73.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_locMono_ne
import Theorems.hex_87.hex_74.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holoOn_locMono
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_e3.hex_96.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_continuous_nd
import Theorems.hex_08.hex_00.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_eqOn_of_coords_ne
import Theorems.hex_b7.hex_9d.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_eval_map_conj
import Theorems.hex_0e.hex_8b.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_eval_smul_homog
import Theorems.hex_47.hex_0d.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holoOn_const
import Theorems.hex_b8.hex_9c.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holoOn_div
import Theorems.hex_5f.hex_06.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holoOn_mono
import Theorems.hex_68.hex_7b.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holoOn_mul
import Theorems.hex_62.hex_a3.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holoOn_pow
import Theorems.hex_5a.hex_82.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holoOn_prod
import Theorems.hex_c8.hex_57.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holo_continuousOn
import Theorems.hex_e2.hex_74.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_isMultiHomog_map_conj
import Theorems.hex_1c.hex_cd.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_nd_conj
import Theorems.hex_c3.hex_2e.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_nd_pos
import Theorems.hex_3d.hex_2d.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_smoothOn_pot
import Theorems.hex_d8.hex_5f.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_term_smul
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_28.hex_35.Thm_ReciprocityTheory_AnForm_M_holoOn_const
import Theorems.hex_70.hex_09.Thm_ReciprocityTheory_AnForm_M_holoOn_mono
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_53.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_smul_homog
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
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
namespace PositivityTheory.Xgp.c_bm_exists_boundary
open Filter Topology
private theorem lift_map_comp {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : IsCompatChart A ψ) (V : Set X) (hV : IsOpen V) :
    IsCompatChart A (ψ.restrOpen V hV) := by
  intro j
  refine ⟨(hψ j).1.mono ?_, (hψ j).2.mono ?_⟩
  · rintro u ⟨hu1, hu2⟩
    exact ⟨hu1, hu2.1⟩
  · rintro u ⟨hu1, hu2⟩
    exact ⟨hu1.1, hu2⟩
private theorem eq_zero_of_mem_all_maximalIdeal_pow {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {W : Set X} (hW : IsOpen W) {r : X → ℂ} (hr : A.HoloOn W r) (hr0 : ∀ z ∈ W, r z ≠ 0)
    {y : X} (hy : y ∈ W) :
    ∃ W' : Set X, IsOpen W' ∧ y ∈ W' ∧ W' ⊆ W ∧ ∃ F : X → ℂ, A.HoloOn W' F ∧
      ∀ z ∈ W', (F z).re = Real.log ‖r z‖ := by
  have hcont : ContinuousOn (fun z => r z / r y) W := (holo_continuousOn A hr).div_const _
  refine ⟨W ∩ (fun z => r z / r y) ⁻¹' Complex.slitPlane,
    hcont.isOpen_inter_preimage hW Complex.isOpen_slitPlane, ⟨hy, ?_⟩, Set.inter_subset_left,
    fun z => Complex.log (r z / r y) + ((Real.log ‖r y‖ : ℝ) : ℂ), ?_, ?_⟩
  · show r y / r y ∈ Complex.slitPlane
    rw [div_self (hr0 y hy)]
    exact Complex.one_mem_slitPlane
  · intro j u hu
    have hu' : u ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' W := ⟨hu.1, hu.2.1⟩
    have h1 : AnalyticAt ℂ (fun u => r ((A.chart j).symm u) / r y) u := (hr j u hu').div_const
    have h2 : AnalyticAt ℂ Complex.log (r ((A.chart j).symm u) / r y) := analyticAt_clog hu.2.2
    have h3 : AnalyticAt ℂ (fun u => Complex.log (r ((A.chart j).symm u) / r y)) u :=
      AnalyticAt.comp (g := Complex.log) (f := fun u => r ((A.chart j).symm u) / r y) h2 h1
    exact h3.add analyticAt_const
  · rintro z ⟨hz, -⟩
    simp only [Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.2 (hr0 z hz)) (norm_ne_zero_iff.2 (hr0 y hy))]
    ring
end PositivityTheory.Xgp.c_bm_exists_boundary
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open Filter Topology
namespace PositivityTheory.Xgp.c_bm_exists_boundary
theorem _root_.solution {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)} {n : ℕ}
    (Rb : AnLogRes P ⊤ n) (Bc : Set ((Σ k, J k) → ℂ))
    (htor : ∀ z ∈ Bc, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → (fun p : Σ k, J k => c p.1 * z p) ∈ Bc)
    (hconj : ∀ z ∈ Bc, (fun p => starRingEnd ℂ (z p)) ∈ Bc) (nb : ℕ) (W : Fin nb → Set Rb.X)
    (hloc : ∀ x₀ : Rb.X, ∃ (ψ : OpenPartialHomeomorph Rb.X (Fin n → ℂ)) (σ : Fin nb → Option (Fin n)),
      IsCompatChart Rb.A ψ ∧ x₀ ∈ ψ.source ∧ ψ.source ⊆ Rb.U x₀ ∧
      (∀ k k' i, σ k = some i → σ k' = some i → k = k') ∧
      (∀ k, W k ∩ ψ.source = {y ∈ ψ.source | ∃ i, σ k = some i ∧ ψ y i = 0}) ∧
      (∀ y ∈ ψ.source, Rb.lift x₀ y ∈ Bc ↔ locMono ψ σ y = 0) ∧
      (∀ (G : MvPolynomial (Σ k, J k) ℂ) (a : K → ℕ), ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog G a →
        (∀ z ∈ Bc, MvPolynomial.eval z G = 0) →
        ∃ v : Rb.X → ℂ, Rb.A.HoloOn ψ.source v ∧ ∀ y ∈ ψ.source,
          MvPolynomial.eval (Rb.lift x₀ y) G = v y * locMono ψ σ y) ∧
      ∃ (G : MvPolynomial (Σ k, J k) ℂ) (a : K → ℕ) (v : Rb.X → ℂ), ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog G a ∧
        (∀ z ∈ Bc, MvPolynomial.eval z G = 0) ∧ Rb.A.HoloOn ψ.source v ∧ v x₀ ≠ 0 ∧
        ∀ y ∈ ψ.source, MvPolynomial.eval (Rb.lift x₀ y) G = v y * locMono ψ σ y) :
    ∃ (L : LocPot Rb.X) (s : Rb.X → Rb.X → ℂ), IsPotential Rb.A L ∧ IsSection Rb.A L s ∧
      IsSNC Rb.A L s (fun _ => 1) W ∧ (∀ p, logNormSec L s p ≤ 0) ∧ (∀ p, p ∈ bdry s ↔ Rb.lift p p ∈ Bc) ∧
      ∀ p p', SameOrbit (Rb.lift p' p') (fun q => starRingEnd ℂ (Rb.lift p p q)) → rW L s p' = rW L s p := by
  classical
  choose ψ σ hψc hx₀ hsrc hinj hW hBc hdiv hG using hloc
  choose G a v hGh hGz hvh hv0 hGe using hG
  set V : Rb.X → Set Rb.X := fun b => (ψ b).source ∩ v b ⁻¹' {0}ᶜ with hVdef
  have hVo : ∀ b, IsOpen (V b) := fun b =>
    (holo_continuousOn _ (hvh b)).isOpen_inter_preimage (ψ b).open_source isOpen_compl_singleton
  have hVs : ∀ b, V b ⊆ (ψ b).source := fun b => Set.inter_subset_left
  have hVU : ∀ b, V b ⊆ Rb.U b := fun b => (hVs b).trans (hsrc b)
  have hVv : ∀ b, ∀ y ∈ V b, v b y ≠ 0 := fun b y hy => hy.2
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun x _ => Set.mem_iUnion.2 ⟨x, hx₀ x, hv0 x⟩)
  have hcov : ∀ x, ∃ b ∈ t, x ∈ V b := by
    intro x
    have := ht (Set.mem_univ x)
    simpa using this
  choose jb hjt hjV using hcov
  let GG : t × Bool → MvPolynomial (Σ k, J k) ℂ := fun q =>
    if q.2 then MvPolynomial.map (starRingEnd ℂ) (G q.1) else G q.1
  let aa : t × Bool → K → ℕ := fun q => a q.1
  have hGGh : ∀ q, IsMultiHomog (GG q) (aa q) := by
    rintro ⟨j, _ | _⟩
    · exact hGh j
    · exact isMultiHomog_map_conj (hGh j)
  have hGGz : ∀ q, ∀ z ∈ Bc, MvPolynomial.eval z (GG q) = 0 := by
    rintro ⟨j, _ | _⟩ z hz
    · exact hGz j z hz
    · show MvPolynomial.eval z (MvPolynomial.map (starRingEnd ℂ) (G j)) = 0
      rw [eval_map_conj, hGz j _ (hconj z hz), map_zero]
  have hwex : ∀ b q, ∃ w : Rb.X → ℂ, Rb.A.HoloOn (ψ b).source w ∧ ∀ y ∈ (ψ b).source,
      MvPolynomial.eval (Rb.lift b y) (GG q) = w y * locMono (ψ b) (σ b) y :=
    fun b q => hdiv b (GG q) (aa q) (hGGh q) (hGGz q)
  choose w hwh hwe using hwex
  let Qf : ((Σ k, J k) → ℂ) → ℝ := fun z => ∑ q, ‖MvPolynomial.eval z (GG q)‖ ^ 2 / nd (aa q) z
  have hQt : ∀ z (c : K → ℂ), (∀ k, c k ≠ 0) → Qf (fun p => c p.1 * z p) = Qf z := by
    intro z c hc
    exact Finset.sum_congr rfl fun q _ => term_smul (hGGh q) hc z
  have hQsame : ∀ z z', SameOrbit z z' → Qf z = Qf z' := by
    rintro z z' ⟨c, hc, rfl⟩
    exact hQt z' c hc
  have hQconj : ∀ z, Qf (fun p => starRingEnd ℂ (z p)) = Qf z := by
    intro z
    simp only [Qf, Fintype.sum_prod_type, Fintype.sum_bool, GG, aa, if_true, if_false,
      Bool.false_eq_true, nd_conj]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : MvPolynomial.eval (fun p => starRingEnd ℂ (z p)) (MvPolynomial.map (starRingEnd ℂ) (G j)) =
        starRingEnd ℂ (MvPolynomial.eval z (G j)) := by
      rw [eval_map_conj]
      simp only [starRingEnd_self_apply]
    have e2 : ‖MvPolynomial.eval (fun p => starRingEnd ℂ (z p)) (G j)‖ =
        ‖MvPolynomial.eval z (MvPolynomial.map (starRingEnd ℂ) (G j))‖ := by
      rw [eval_map_conj, RCLike.norm_conj]
    rw [e1, e2, RCLike.norm_conj]
    ring
  let S : Rb.X → Rb.X → ℝ := fun b y => ∑ q, ‖w b q y‖ ^ 2 / nd (aa q) (Rb.lift b y)
  have hQS : ∀ b, ∀ y ∈ (ψ b).source,
      Qf (Rb.lift b y) = ‖locMono (ψ b) (σ b) y‖ ^ 2 * S b y := by
    intro b y hy
    simp only [Qf, S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hwe b q y hy, norm_mul, mul_pow]
    ring
  have hnd : ∀ b, ∀ y ∈ Rb.U b, ∀ q, 0 < nd (aa q) (Rb.lift b y) :=
    fun b y hy q => nd_pos _ (Rb.mem b y hy).1
  have hliftc : ∀ b, ContinuousOn (Rb.lift b) (Rb.U b) :=
    fun b => continuousOn_pi.2 fun p => holo_continuousOn _ (Rb.holo b p)
  have hwv : ∀ b (hb : b ∈ t), ∀ y ∈ (ψ b).source, w b (⟨b, hb⟩, false) y = v b y := by
    intro b hb
    refine eqOn_of_coords_ne (ψ b) (ψ b).open_source subset_rfl (holo_continuousOn _ (hwh b _))
      (holo_continuousOn _ (hvh b)) ?_
    intro y hy hne
    have h1 := hwe b (⟨b, hb⟩, false) y hy
    have h2 := hGe b y hy
    have hl := locMono_ne (ψ b) (σ b) hne
    have : GG (⟨b, hb⟩, false) = G b := rfl
    rw [this] at h1
    exact mul_right_cancel₀ hl (h1.symm.trans h2)
  have hSpos : ∀ b (hb : b ∈ t), ∀ y ∈ V b, 0 < S b y := by
    intro b hb y hy
    refine Finset.sum_pos' (fun q _ => div_nonneg (sq_nonneg _) (hnd b y (hVU b hy) q).le)
      ⟨(⟨b, hb⟩, false), Finset.mem_univ _, ?_⟩
    rw [hwv b hb y (hVs b hy)]
    exact div_pos (pow_pos (norm_pos_iff.2 (hVv b y hy)) 2) (hnd b y (hVU b hy) _)
  have hQc : ∀ b, ContinuousOn (fun y => Qf (Rb.lift b y)) (Rb.U b) := by
    intro b
    refine continuousOn_finset_sum _ fun q _ => ?_
    exact ContinuousOn.div
      (((continuous_norm.comp (MvPolynomial.continuous_eval (GG q))).comp_continuousOn (hliftc b)).pow 2)
      ((continuous_nd (aa q)).comp_continuousOn (hliftc b)) fun y hy => (hnd b y hy q).ne'
  have hSc : ∀ b, ContinuousOn (S b) (ψ b).source := by
    intro b
    refine continuousOn_finset_sum _ fun q _ => ?_
    exact ContinuousOn.div ((continuous_norm.comp_continuousOn (holo_continuousOn _ (hwh b q))).pow 2)
      ((continuous_nd (aa q)).comp_continuousOn ((hliftc b).mono (hsrc b)))
      fun y hy => (hnd b y (hsrc b hy) q).ne'
  let Nf : Rb.X → ℝ := fun p => Qf (Rb.lift (jb p) p)
  have hNf : ∀ p b, p ∈ Rb.U b → Nf p = Qf (Rb.lift b p) := fun p b hb =>
    hQsame _ _ (Rb.compat (jb p) b p ⟨hVU _ (hjV p), hb⟩)
  have hNc : Continuous Nf := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hev : (fun y => Qf (Rb.lift (jb p) y)) =ᶠ[𝓝 p] Nf :=
      Filter.eventually_of_mem ((hVo (jb p)).mem_nhds (hjV p)) fun y hy => (hNf y (jb p) (hVU _ hy)).symm
    exact (((hQc (jb p)).mono (hVU _)).continuousAt ((hVo _).mem_nhds (hjV p))).congr hev
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hNc.continuousOn
  have hNnn : ∀ p, 0 ≤ Nf p := fun p =>
    Finset.sum_nonneg fun q _ => div_nonneg (sq_nonneg _) (nd_pos _ (Rb.mem _ _ (hVU _ (hjV p))).1).le
  set c0 : ℝ := Real.log (Real.sqrt M + 1) with hc0
  have hover : ∀ b b', b ∈ t → b' ∈ t → ∀ y ∈ V b ∩ V b', ∃ O : Set Rb.X, IsOpen O ∧ y ∈ O ∧
      O ⊆ V b ∩ V b' ∧ ∃ r : Rb.X → ℂ, Rb.A.HoloOn O r ∧ (∀ z ∈ O, r z ≠ 0) ∧
      ∀ z ∈ O, S b' z = ‖r z‖ ^ 2 * S b z := by
    intro b b' hb hb' y hy
    obtain ⟨hmem, -⟩ := Rb.mem b' y (hVU b' hy.2)
    choose ik hik using hmem
    set O : Set Rb.X := (V b ∩ V b') ∩
      ⋂ k, ((V b ∩ V b') ∩ (fun z => Rb.lift b' z ⟨k, ik k⟩) ⁻¹' {0}ᶜ) with hOdef
    have hOo : IsOpen O := ((hVo b).inter (hVo b')).inter (isOpen_iInter_of_finite fun k =>
      ContinuousOn.isOpen_inter_preimage
        ((holo_continuousOn _ (Rb.holo b' ⟨k, ik k⟩)).mono (Set.inter_subset_right.trans (hVU b')))
        ((hVo b).inter (hVo b')) isOpen_compl_singleton)
    have hyO : y ∈ O := ⟨hy, Set.mem_iInter.2 fun k => ⟨hy, hik k⟩⟩
    have hOsub : O ⊆ V b ∩ V b' := Set.inter_subset_left
    have hOb : O ⊆ (ψ b).source := fun z hz => hVs b (hOsub hz).1
    have hOb' : O ⊆ (ψ b').source := fun z hz => hVs b' (hOsub hz).2
    have hOnz : ∀ z ∈ O, ∀ k, Rb.lift b' z ⟨k, ik k⟩ ≠ 0 := fun z hz k => (Set.mem_iInter.1 hz.2 k).2
    let c : K → Rb.X → ℂ := fun k z => Rb.lift b z ⟨k, ik k⟩ / Rb.lift b' z ⟨k, ik k⟩
    have hcorb : ∀ z ∈ O, (∀ k, c k z ≠ 0) ∧ Rb.lift b z = fun p => c p.1 z * Rb.lift b' z p := by
      intro z hz
      obtain ⟨c', hc', he⟩ := Rb.compat b b' z ⟨hVU b (hOsub hz).1, hVU b' (hOsub hz).2⟩
      have hcc : ∀ k, c k z = c' k := by
        intro k
        show Rb.lift b z ⟨k, ik k⟩ / Rb.lift b' z ⟨k, ik k⟩ = c' k
        rw [he]
        exact mul_div_cancel_right₀ _ (hOnz z hz k)
      refine ⟨fun k => by rw [hcc]; exact hc' k, ?_⟩
      funext p
      rw [hcc p.1]
      conv_lhs => rw [he]
    have hch : ∀ k, Rb.A.HoloOn O (c k) := fun k =>
      holoOn_div _ (holoOn_mono _ (Rb.holo b _) (fun z hz => hVU b (hOsub hz).1))
        (holoOn_mono _ (Rb.holo b' _) (fun z hz => hVU b' (hOsub hz).2)) (hOnz · · k)
    have hch' : ∀ k, Rb.A.HoloOn O (fun z => 1 / c k z) := fun k =>
      holoOn_div _ (holoOn_const _ _ 1) (hch k) (fun z hz => (hcorb z hz).1 k)
    let r : Rb.X → ℂ := fun z => (∏ k, c k z ^ a b k) * w b' (⟨b, hb⟩, false) z / v b z
    let r' : Rb.X → ℂ := fun z => (∏ k, (1 / c k z) ^ a b' k) * w b (⟨b', hb'⟩, false) z / v b' z
    have hrh : Rb.A.HoloOn O r :=
      holoOn_div _ (holoOn_mul _ (holoOn_prod _ Finset.univ fun k _ => holoOn_pow _ (hch k) _)
        (holoOn_mono _ (hwh b' _) hOb')) (holoOn_mono _ (hvh b) hOb) (fun z hz => hVv b z (hOsub hz).1)
    have hrh' : Rb.A.HoloOn O r' :=
      holoOn_div _ (holoOn_mul _ (holoOn_prod _ Finset.univ fun k _ => holoOn_pow _ (hch' k) _)
        (holoOn_mono _ (hwh b _) hOb)) (holoOn_mono _ (hvh b') hOb') (fun z hz => hVv b' z (hOsub hz).2)
    have hlm1 : ∀ z ∈ O, locMono (ψ b) (σ b) z = r z * locMono (ψ b') (σ b') z := by
      intro z hz
      have e1 := hGe b z (hOb hz)
      have e2 := hwe b' (⟨b, hb⟩, false) z (hOb' hz)
      have e3 := eval_smul_homog (hGh b) (fun k => c k z) (Rb.lift b' z)
      have hGb : GG (⟨b, hb⟩, false) = G b := rfl
      rw [hGb] at e2
      rw [(hcorb z hz).2, e3] at e1
      have hv := hVv b z (hOsub hz).1
      simp only [r]
      rw [div_mul_eq_mul_div, eq_div_iff hv]
      linear_combination (-1 : ℂ) * e1 + (∏ k, c k z ^ a b k) * e2
    have hlm2 : ∀ z ∈ O, locMono (ψ b') (σ b') z = r' z * locMono (ψ b) (σ b) z := by
      intro z hz
      have hl' : Rb.lift b' z = fun p => (1 / c p.1 z) * Rb.lift b z p := by
        funext p
        rw [(hcorb z hz).2]
        field_simp [(hcorb z hz).1 p.1]
      have e1 := hGe b' z (hOb' hz)
      have e2 := hwe b (⟨b', hb'⟩, false) z (hOb hz)
      have e3 := eval_smul_homog (hGh b') (fun k => 1 / c k z) (Rb.lift b z)
      have hGb : GG (⟨b', hb'⟩, false) = G b' := rfl
      rw [hGb] at e2
      rw [hl', e3] at e1
      have hv := hVv b' z (hOsub hz).2
      simp only [r']
      rw [div_mul_eq_mul_div, eq_div_iff hv]
      linear_combination (-1 : ℂ) * e1 + (∏ k, (1 / c k z) ^ a b' k) * e2
    have hrr : ∀ z ∈ O, r z * r' z = 1 := by
      refine eqOn_of_coords_ne (ψ b) hOo hOb ((holo_continuousOn _ hrh).mul (holo_continuousOn _ hrh'))
        continuousOn_const ?_
      intro z hz hne
      have hl := locMono_ne (ψ b) (σ b) hne
      refine mul_right_cancel₀ hl ?_
      rw [one_mul, mul_assoc, ← hlm2 z hz, ← hlm1 z hz]
    have hr0 : ∀ z ∈ O, r z ≠ 0 := fun z hz => left_ne_zero_of_mul_eq_one (hrr z hz)
    refine ⟨O, hOo, hyO, hOsub, r, hrh, hr0, ?_⟩
    refine eqOn_of_coords_ne (ψ b') hOo hOb' ((hSc b').mono hOb')
      (((continuous_norm.comp_continuousOn (holo_continuousOn _ hrh)).pow 2).mul ((hSc b).mono hOb)) ?_
    intro z hz hne
    have hl := locMono_ne (ψ b') (σ b') hne
    have hq := hQsame _ _ (Rb.compat b b' z ⟨hVU b (hOsub hz).1, hVU b' (hOsub hz).2⟩)
    rw [hQS b z (hOb hz), hQS b' z (hOb' hz), hlm1 z hz, norm_mul, mul_pow] at hq
    have hl2 : ‖locMono (ψ b') (σ b') z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl)
    refine mul_left_cancel₀ hl2 ?_
    rw [← hq]
    ring
  let L : LocPot Rb.X :=
    { U := fun x => V (jb x), isOpen_U := fun x => hVo _, mem_U := hjV,
      φ := fun x y => c0 - 1 / 2 * Real.log (S (jb x) y) }
  let s : Rb.X → Rb.X → ℂ := fun x y => locMono (ψ (jb x)) (σ (jb x)) y
  have hnorm : ∀ x, ∀ y ∈ V (jb x),
      ‖s x y‖ * Real.exp (-L.φ x y) = Real.exp (-c0) * Real.sqrt (Qf (Rb.lift (jb x) y)) := by
    intro x y hy
    have hS := hSpos (jb x) (hjt x) y hy
    rw [hQS _ y (hVs _ hy), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have he : Real.exp (1 / 2 * Real.log (S (jb x) y)) = Real.sqrt (S (jb x) y) := by
      rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add,
        show 1 / 2 * Real.log (S (jb x) y) + 1 / 2 * Real.log (S (jb x) y) = Real.log (S (jb x) y) by ring,
        Real.exp_log hS]
    show ‖s x y‖ * Real.exp (-(c0 - 1 / 2 * Real.log (S (jb x) y))) = _
    rw [show -(c0 - 1 / 2 * Real.log (S (jb x) y)) = 1 / 2 * Real.log (S (jb x) y) + -c0 by ring,
      Real.exp_add, he]
    ring
  refine ⟨L, s, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    exact smoothOn_pot Rb.A (fun q => w (jb x) q) (fun q => holoOn_mono _ (hwh _ q) (hVs _))
      (Rb.lift (jb x)) (fun p => holoOn_mono _ (Rb.holo _ p) (hVU _)) aa
      (fun y hy q => hnd _ y (hVU _ hy) q) (fun y hy => hSpos _ (hjt x) y hy) c0
  · intro x x' y hy
    obtain ⟨O, hOo, hyO, hOsub, r, hrh, hr0, hSS⟩ := hover (jb x) (jb x') (hjt x) (hjt x') y hy
    obtain ⟨W', hW'o, hyW', hW'O, F, hF, hFre⟩ := eq_zero_of_mem_all_maximalIdeal_pow Rb.A hOo hrh hr0 hyO
    refine ⟨W', hW'o, hyW', F, hF, ?_⟩
    rintro z ⟨⟨hzW, -⟩, -⟩
    have hzO := hW'O hzW
    show (c0 - 1 / 2 * Real.log (S (jb x) z)) - (c0 - 1 / 2 * Real.log (S (jb x') z)) = (F z).re
    rw [hFre z hzW, hSS z hzO, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 (hr0 z hzO)))
      (hSpos _ (hjt x) z (hOsub hzO).1).ne', Real.log_pow]
    push_cast
    ring
  · intro x
    exact holoOn_mono _ (holoOn_locMono Rb.A (hψc _) (σ _)) (hVs _)
  · rintro x x' y ⟨hy, hy'⟩
    rw [hnorm x y hy, hnorm x' y hy',
      hQsame _ _ (Rb.compat (jb x) (jb x') y ⟨hVU _ hy, hVU _ hy'⟩)]
  · intro x
    refine ⟨(ψ (jb x)).restrOpen (V (jb x)) (hVo _), lift_map_comp _ (hψc _) _ _, ?_, ?_, σ (jb x),
      hinj _, ?_, fun _ => 1, holoOn_const _ _ 1, fun _ _ => one_ne_zero, ?_⟩
    · rw [OpenPartialHomeomorph.restrOpen_source]
      exact ⟨hVs _ (hjV x), hjV x⟩
    · rw [OpenPartialHomeomorph.restrOpen_source]
      exact Set.inter_subset_right
    · intro k
      rw [OpenPartialHomeomorph.restrOpen_source]
      ext y
      constructor
      · rintro ⟨hyW, hys, hyV⟩
        have h1 : y ∈ W k ∩ (ψ (jb x)).source := ⟨hyW, hys⟩
        rw [hW (jb x) k] at h1
        exact ⟨⟨hys, hyV⟩, h1.2⟩
      · rintro ⟨⟨hys, hyV⟩, hex⟩
        have h1 : y ∈ {y | y ∈ (ψ (jb x)).source ∧ ∃ i, σ (jb x) k = some i ∧ ψ (jb x) y i = 0} :=
          ⟨hys, hex⟩
        rw [← hW (jb x) k] at h1
        exact ⟨h1.1, hys, hyV⟩
    · intro y hy
      rw [one_mul]
      show locMono (ψ (jb x)) (σ (jb x)) y = _
      unfold locMono
      refine Finset.prod_congr rfl fun k _ => ?_
      cases σ (jb x) k with
      | none => rfl
      | some i =>
        simp only [pow_one]
        rfl
  · intro p
    unfold logNormSec
    rw [hnorm p p (hjV p)]
    have hN := hM p (Set.mem_univ p)
    rw [Real.norm_of_nonneg (hNnn p)] at hN
    have hsq : Real.sqrt (Nf p) ≤ Real.sqrt M := Real.sqrt_le_sqrt hN
    have hpos : 0 < Real.sqrt M + 1 := by positivity
    apply Real.log_nonpos (by positivity)
    rw [hc0, Real.exp_neg, Real.exp_log hpos, inv_mul_le_iff₀ hpos]
    show Real.sqrt (Nf p) ≤ _
    linarith
  · intro p
    show locMono (ψ (jb p)) (σ (jb p)) p = 0 ↔ Rb.lift p p ∈ Bc
    rw [← hBc (jb p) p (hVs _ (hjV p))]
    obtain ⟨c, hc, he⟩ := Rb.compat (jb p) p p ⟨hVU _ (hjV p), Rb.mem_U p⟩
    rw [he]
    constructor
    · intro h
      have := htor _ h (fun k => (c k)⁻¹) (fun k => inv_ne_zero (hc k))
      simpa [inv_mul_cancel_left₀ (hc _)] using this
    · intro h
      exact htor _ h c hc
  · intro p p' horb
    have hq : Qf (Rb.lift (jb p') p') = Qf (Rb.lift (jb p) p) := by
      rw [show Qf (Rb.lift (jb p') p') = Qf (Rb.lift p' p') from hNf p' p' (Rb.mem_U p'),
        hQsame _ _ horb, hQconj, ← show Qf (Rb.lift (jb p) p) = Qf (Rb.lift p p) from hNf p p (Rb.mem_U p)]
    simp only [rW, logNormSec]
    rw [hnorm p' p' (hjV p'), hnorm p p (hjV p), hq]
end PositivityTheory.Xgp.c_bm_exists_boundary
