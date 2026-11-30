-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.lintegral_db_test_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:26:47.774526+00:00
-- url     : https://prove2.me/submissions/4061e913-eb32-4af8-a20e-bef766469332

import Definitions.hex_2e.hex_87.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedSt
import Definitions.hex_c3.hex_7b.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ExistsLintegralCompactLe
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
private theorem chart_symm_eventuallyEq_of_mem_sources (n : ℕ) {M : Type*} [TopologicalSpace M] (z : M → V n)
    {e e' : OpenPartialHomeomorph M (V n)} (he : IsChart n z e) (he' : IsChart n z e') {x : M}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) : e.symm =ᶠ[𝓝 (z x)] e'.symm := by
  have h1 : e'.target ∈ 𝓝 (z x) := by
    rw [he' hx']
    exact e'.open_target.mem_nhds (e'.map_source hx')
  have h2 : ∀ᶠ w in 𝓝 (z x), e'.symm w ∈ e.source := by
    have hc := e'.continuousAt_symm (e'.map_source hx')
    rw [← he' hx'] at hc
    have hs : e.source ∈ 𝓝 (e'.symm (z x)) := by
      rw [he' hx', e'.left_inv hx']
      exact e.open_source.mem_nhds hx
    exact hc hs
  filter_upwards [h1, h2] with w hw1 hw2
  have h3 : e (e'.symm w) = w := by
    rw [← he hw2, he' (e'.map_target hw1), e'.right_inv hw1]
  calc e.symm w = e.symm (e (e'.symm w)) := by rw [h3]
    _ = e'.symm w := e.left_inv hw2
private theorem db_eq_wdb_of_mem_chart_source (n : ℕ) {M : Type*} [TopologicalSpace M] (z : M → V n)
    {e : OpenPartialHomeomorph M (V n)} (he : IsChart n z e) (j : Fin n) (f : M → ℂ) {x : M}
    (hx : x ∈ e.source) : db n z j f x = wdb n j (f ∘ e.symm) (z x) := by
  have hex : ∃ e : OpenPartialHomeomorph M (V n), IsChart n z e ∧ x ∈ e.source := ⟨e, he, hx⟩
  unfold db
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have heq : (f ∘ (Classical.choose hex).symm) =ᶠ[𝓝 (z x)] (f ∘ e.symm) :=
    (chart_symm_eventuallyEq_of_mem_sources n z hspec.1 he hspec.2 hx).fun_comp f
  unfold wdb
  rw [heq.fderiv_eq]
private theorem continuous_db_of_smooth (n : ℕ) {M : Type*} [TopologicalSpace M] (z : M → V n)
    (hz : IsLocalHomeomorph z) (j : Fin n) (φ : M → ℂ) (hφ : Smooth n z φ) :
    Continuous (db n z j φ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨e, hxe, he⟩ := hz x
  have hc : IsChart n z e := fun y _ => by rw [he]
  have hsm := hφ e hc
  have hfd : ContinuousOn (fun w => fderiv ℝ (φ ∘ e.symm) w) e.target :=
    hsm.continuousOn_fderiv_of_isOpen e.open_target (by simp)
  have hw : ContinuousOn (wdb n j (φ ∘ e.symm)) e.target := by
    unfold wdb
    exact ((hfd.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hfd.clm_apply continuousOn_const))).div_const 2
  have hat : ContinuousAt (fun y => wdb n j (φ ∘ e.symm) (e y)) x :=
    (hw.continuousAt (e.open_target.mem_nhds (e.map_source hxe))).comp (e.continuousAt hxe)
  refine hat.congr ?_
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  rw [db_eq_wdb_of_mem_chart_source n z hc j φ hy, hc hy]
private theorem db_eq_zero_of_not_mem_tsupport (n : ℕ) {M : Type*} [TopologicalSpace M] (z : M → V n)
    (hz : IsLocalHomeomorph z) (j : Fin n) (φ : M → ℂ) {x : M} (hx : x ∉ tsupport φ) :
    db n z j φ x = 0 := by
  obtain ⟨e, hxe, he⟩ := hz x
  have hc : IsChart n z e := fun y _ => by rw [he]
  rw [db_eq_wdb_of_mem_chart_source n z hc j φ hxe]
  have h0 : (φ ∘ e.symm) =ᶠ[𝓝 (z x)] fun _ => (0 : ℂ) := by
    have h1 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hcont : Filter.Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have h2 := e.continuousAt_symm (e.map_source hxe)
      rwa [ContinuousAt, e.left_inv hxe] at h2
    rw [hc hxe]
    exact hcont.eventually h1
  unfold wdb
  rw [h0.fderiv_eq]
  simp
private theorem vol_lt_infty_of_isCompact (n : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (z : M → V n) (hz : IsLocalHomeomorph z)
    (K : Set M) (hK : IsCompact K) : vol n z K < ⊤ := by
  classical
  unfold vol
  split_ifs with hadd
  · rw [Measure.ofMeasurable_apply _ hK.measurableSet]
    show volFun n z K < ⊤
    choose e hxe he using fun x => hz x
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => (e x).source) (fun x => (e x).open_source)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, hxe x⟩)
    have hbound : ∀ y, (((K ∩ z ⁻¹' {y}).encard : ℕ∞) : ℝ≥0∞) ≤
        (z '' K).indicator (fun _ => (t.card : ℝ≥0∞)) y := by
      intro y
      by_cases hy : y ∈ z '' K
      · rw [Set.indicator_of_mem hy]
        have hcov : ∀ p, ∃ x, p ∈ K → x ∈ t ∧ p ∈ (e x).source := fun p => by
          by_cases hp : p ∈ K
          · obtain ⟨x, hx⟩ : ∃ x ∈ t, p ∈ (e x).source := by simpa using ht hp
            exact ⟨x, fun _ => hx⟩
          · exact ⟨p, fun h => absurd h hp⟩
        choose g hg using hcov
        have key : (K ∩ z ⁻¹' {y}).encard ≤ (t : Set M).encard := by
          refine Set.encard_le_encard_of_injOn (f := g) ?_ ?_
          · intro p hp
            exact (hg p hp.1).1
          · intro p hp p' hp' hpp'
            have h1 := (hg p hp.1).2
            have h2 := (hg p' hp'.1).2
            rw [hpp'] at h1
            have e1 : z p = y := hp.2
            have e2 : z p' = y := hp'.2
            have hzp : z p = z p' := e1.trans e2.symm
            rw [he (g p')] at hzp
            exact (e (g p')).injOn h1 h2 hzp
        rw [Set.encard_coe_eq_coe_finsetCard] at key
        exact_mod_cast key
      · have hem : K ∩ z ⁻¹' {y} = ∅ := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hp, hpy⟩
          exact hy ⟨p, hp, hpy⟩
        rw [hem]
        simp
    have hKc : IsCompact (z '' K) := hK.image hz.continuous
    calc volFun n z K = ∫⁻ y, (((K ∩ z ⁻¹' {y}).encard : ℕ∞) : ℝ≥0∞) := rfl
      _ ≤ ∫⁻ y, (z '' K).indicator (fun _ => (t.card : ℝ≥0∞)) y := lintegral_mono hbound
      _ = t.card * volume (z '' K) := lintegral_indicator_const hKc.measurableSet _
      _ < ⊤ := ENNReal.mul_lt_top (by simp) hKc.measure_lt_top
  · simp
end
end ReciprocityTheory.L2DbarEstimates.F
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution (n : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (z : M → V n)
    (hz : IsLocalHomeomorph z) (ψ : M → ℝ) (hψ : Continuous ψ) (φ : M → ℂ)
    (hφ : IsTest n z φ) (j : Fin n) :
    ∫⁻ x, ENNReal.ofReal (‖db n z j φ x‖ ^ 2 * Real.exp (ψ x)) ∂vol n z < ⊤ := by
  have hdb := continuous_db_of_smooth n z hz j φ hφ.1
  have hK : IsCompact (tsupport φ) := hφ.2
  have hfc : ContinuousOn (fun x => ‖db n z j φ x‖ ^ 2 * Real.exp (ψ x)) (tsupport φ) :=
    ((hdb.norm.pow 2).mul (Real.continuous_exp.comp hψ)).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfc
  have hle : ∀ x, ENNReal.ofReal (‖db n z j φ x‖ ^ 2 * Real.exp (ψ x)) ≤
      (tsupport φ).indicator (fun _ => ENNReal.ofReal C) x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [Set.indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      have h := hC x hx
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    · rw [db_eq_zero_of_not_mem_tsupport n z hz j φ hx]
      simp
  calc ∫⁻ x, ENNReal.ofReal (‖db n z j φ x‖ ^ 2 * Real.exp (ψ x)) ∂vol n z
      ≤ ∫⁻ x, (tsupport φ).indicator (fun _ => ENNReal.ofReal C) x ∂vol n z := lintegral_mono hle
    _ = ENNReal.ofReal C * vol n z (tsupport φ) := lintegral_indicator_const hK.measurableSet _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (vol_lt_infty_of_isCompact n z hz _ hK)
end ReciprocityTheory.L2DbarEstimates.F
