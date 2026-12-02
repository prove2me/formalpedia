-- Prove2me | Definitions.hex_01.hex_eb.Def_Development_WeilBound_CoreStatements_CentralCharts_ExistsPermFirst
-- name    : Development_WeilBound_CoreStatements_CentralCharts_ExistsPermFirst
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T18:19:14.444365+00:00
-- url     : https://prove2.me/theorems/01eb00c2-70f3-58e0-a0ee-85ec51663ab0
-- title:
--   Exists Perm First
-- statement:
--   Definitions and structural lemmas for Exists Perm First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ExistsPermFirst.lean

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_73.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSncAdaptedChartAtPointStatement
import Definitions.hex_f7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedChartSectionFormStatement
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_bb.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_trans
import Theorems.hex_61.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_PB_PosFs_fderiv_affCoord_torus
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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


set_option autoImplicit false
noncomputable section
namespace AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.PB
variable {n : ℕ} {X : Type} [TopologicalSpace X]
theorem holoAt_compat {A : FinHolAtlas n X} {ψ : OpenPartialHomeomorph X (Fin n → ℂ)} (hψ : IsCompatChart A ψ)
    {U : Set X} {g : X → ℂ} (hg : A.HoloOn U g) {t : Fin n → ℂ} (ht : t ∈ ψ.target) (hU : ψ.symm t ∈ U) :
    AnalyticAt ℂ (fun t' => g (ψ.symm t')) t := by
  obtain ⟨j, hj⟩ := A.cover (ψ.symm t)
  have h1 : AnalyticAt ℂ (A.chart j ∘ ψ.symm) t := (hψ j).2 t ⟨ht, hj⟩
  have h2 : AnalyticAt ℂ (g ∘ (A.chart j).symm) ((A.chart j ∘ ψ.symm) t) := by
    refine hg j _ ⟨(A.chart j).map_source hj, ?_⟩
    simp only [Function.comp, Set.mem_preimage, (A.chart j).left_inv hj]
    exact hU
  refine (h2.comp h1).congr ?_
  filter_upwards [(ψ.continuousAt_symm ht).preimage_mem_nhds ((A.chart j).open_source.mem_nhds hj)] with t' ht'
  have h3 : ψ.symm t' ∈ (A.chart j).source := ht'
  simp only [Function.comp, (A.chart j).left_inv h3]
def NChart (A : FinHolAtlas n X) (U : Set X) (L : LocPot X) (s : X → X → ℂ) (x₀ : X)
    (ψ : OpenPartialHomeomorph X (Fin n → ℂ)) (a : ℕ) (M : ℝ) : Prop :=
  IsCompatChart A ψ ∧ x₀ ∈ ψ.source ∧ ψ x₀ = 0 ∧ a ≤ n ∧ ∀ t ∈ ball (0 : Fin n → ℂ) 1, t ∈ ψ.target ∧ ψ.symm t ∈ U ∧
    (ψ.symm t ∈ bdry s ↔ ∃ i : Fin n, (i : ℕ) < a ∧ t i = 0) ∧
    (ψ.symm t ∉ bdry s → logR a t ≤ rW L s (ψ.symm t) + M)
def scalePerm (δ : ℝ) (hδ : 0 < δ) (σ : Equiv.Perm (Fin n)) : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun t i => (δ : ℂ) * t (σ i)
      invFun := fun y i => (δ : ℂ)⁻¹ * y (σ.symm i)
      map_add' := fun t t' => by funext i; simp [mul_add]
      map_smul' := fun c t => by funext i; simp; ring
      left_inv := fun t => by
        have h : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
        funext i; simp [h]
      right_inv := fun t => by
        have h : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
        funext i; simp [h] }
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
theorem not_mem_top (z : (Σ k, J k) → ℂ) : z ∉ mcPts (⊤ : Ideal (MRing J)) := by
  intro h
  have := h.2 1 trivial
  simp at this
theorem analyticAt_lift {P Q : Ideal (MRing J)} (R : AnLogRes P Q n) {ψ : OpenPartialHomeomorph R.X (Fin n → ℂ)}
    (hψ : IsCompatChart R.A ψ) (x₀ : R.X) {t : Fin n → ℂ} (ht : t ∈ ψ.target) (hU : ψ.symm t ∈ R.U x₀) :
    AnalyticAt ℂ (fun t' => R.lift x₀ (ψ.symm t')) t :=
  analyticAt_pi_iff.2 fun q => holoAt_compat hψ (R.holo x₀ q) ht hU
def NChart.snc {P : Ideal (MRing J)} (R : AnLogRes P ⊤ n) {L : LocPot R.X} {s : R.X → R.X → ℂ} {x₀ : R.X}
    {ψ : OpenPartialHomeomorph R.X (Fin n → ℂ)} {a : ℕ} {M : ℝ} (h : NChart R.A (R.U x₀) L s x₀ ψ a M)
    (Bd : Set ((Σ k, J k) → ℂ)) (hBd : ∀ x ∈ R.U x₀, R.lift x₀ x ∈ Bd ↔ x ∈ bdry s) : SncChart P n Bd where
  γ t := R.lift x₀ (ψ.symm t)
  a := a
  a_le := h.2.2.2.1
  analytic t ht := analyticAt_lift R h.1 x₀ (h.2.2.2.2 t ht).1 (h.2.2.2.2 t ht).2.1
  mem t ht := R.mem _ _ (h.2.2.2.2 t ht).2.1
  immersion t ht v := by
    rintro ⟨c, hc⟩
    obtain ⟨htt, hxU, -⟩ := h.2.2.2.2 t ht
    have hγ := analyticAt_lift R h.1 x₀ htt hxU
    obtain ⟨j, hj⟩ := R.A.cover (ψ.symm t)
    choose p hp using (R.mem _ _ (R.mem_U (ψ.symm t))).1
    have himm := R.immersion _ (not_mem_top _) p hp j hj
    have hpγ : ∀ k, R.lift x₀ (ψ.symm t) ⟨k, p k⟩ ≠ 0 := by
      intro k
      obtain ⟨c', hc', h'⟩ := R.compat _ x₀ _ ⟨R.mem_U _, hxU⟩
      have := hp k
      rw [h'] at this
      exact right_ne_zero_of_mul this
    have hk := PosFs.fderiv_affCoord_torus p hγ.differentiableAt hpγ hc
    have hτ : AnalyticAt ℂ (R.A.chart j ∘ ψ.symm) t := (h.1 j).2 t ⟨htt, hj⟩
    have hF : DifferentiableAt ℂ (fun y => affCoord p (R.lift (ψ.symm t) ((R.A.chart j).symm y)))
        ((R.A.chart j ∘ ψ.symm) t) := by
      refine differentiableAt_pi.2 fun q => ?_
      have hmem : (R.A.chart j) (ψ.symm t) ∈ (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' R.U (ψ.symm t) :=
        ⟨(R.A.chart j).map_source hj, by
          simp only [Set.mem_preimage, (R.A.chart j).left_inv hj]; exact R.mem_U _⟩
      have hd := (R.holo _ q j _ hmem).div (R.holo _ ⟨q.1, p q.1⟩ j _ hmem) (by
        simp only [Function.comp, (R.A.chart j).left_inv hj]
        exact hp q.1)
      exact hd.differentiableAt
    have hev : (fun t' => affCoord p (R.lift x₀ (ψ.symm t'))) =ᶠ[𝓝 t]
        (fun y => affCoord p (R.lift (ψ.symm t) ((R.A.chart j).symm y))) ∘ (R.A.chart j ∘ ψ.symm) := by
      filter_upwards [(ψ.continuousAt_symm htt).preimage_mem_nhds
        ((((R.isOpen_U x₀).inter (R.isOpen_U (ψ.symm t))).inter (R.A.chart j).open_source).mem_nhds
          ⟨⟨hxU, R.mem_U _⟩, hj⟩)] with t' ht'
      obtain ⟨c', hc', h'⟩ := R.compat x₀ (ψ.symm t) _ ht'.1
      have h3 : ψ.symm t' ∈ (R.A.chart j).source := ht'.2
      funext q
      simp only [affCoord, Function.comp, (R.A.chart j).left_inv h3]
      rw [h']
      exact mul_div_mul_left _ _ (hc' q.1)
    rw [hev.fderiv_eq, fderiv_comp t hF hτ.differentiableAt] at hk
    have hmem : fderiv ℂ (R.A.chart j ∘ ψ.symm) t v ∈
        (fderiv ℂ (fun y => affCoord p (R.lift (ψ.symm t) ((R.A.chart j).symm y))) (R.A.chart j (ψ.symm t))).ker := hk
    rw [himm] at hmem
    have h0 : fderiv ℂ (R.A.chart j ∘ ψ.symm) t v = 0 := (Submodule.mem_bot _).1 hmem
    have hσ : AnalyticAt ℂ (ψ ∘ (R.A.chart j).symm) ((R.A.chart j ∘ ψ.symm) t) :=
      (h.1 j).1 _ ⟨(R.A.chart j).map_source hj, by
        simp only [Set.mem_preimage, Function.comp, (R.A.chart j).left_inv hj]; exact ψ.map_target htt⟩
    have hid : (ψ ∘ (R.A.chart j).symm) ∘ (R.A.chart j ∘ ψ.symm) =ᶠ[𝓝 t] id := by
      filter_upwards [(ψ.continuousAt_symm htt).preimage_mem_nhds ((R.A.chart j).open_source.mem_nhds hj),
        ψ.open_target.mem_nhds htt] with t' h1 h2
      have h3 : ψ.symm t' ∈ (R.A.chart j).source := h1
      simp only [Function.comp, (R.A.chart j).left_inv h3, ψ.right_inv h2, id]
    have hcc := fderiv_comp t hσ.differentiableAt hτ.differentiableAt
    rw [hid.fderiv_eq, fderiv_id] at hcc
    have := congrArg (fun f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) => f v) hcc
    simpa [h0] using this
  injective t ht t' ht' c hc he := by
    obtain ⟨h1, h2, -⟩ := h.2.2.2.2 t ht
    obtain ⟨h1', h2', -⟩ := h.2.2.2.2 t' ht'
    have o : SameOrbit (R.lift x₀ (ψ.symm t)) (R.lift x₀ (ψ.symm t')) := ⟨c, hc, he⟩
    have := R.inj (ψ.symm t) (ψ.symm t') (not_mem_top _)
      (Cj.sameOrbit_trans (R.compat _ x₀ _ ⟨R.mem_U _, h2⟩) (Cj.sameOrbit_trans o (R.compat x₀ _ _ ⟨h2', R.mem_U _⟩)))
    rw [← ψ.right_inv h1, this, ψ.right_inv h1']
  boundary t ht := (hBd _ (h.2.2.2.2 t ht).2.1).trans (h.2.2.2.2 t ht).2.2.1
end AnalyticReference.An


