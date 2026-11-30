-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.polyMaxOff_charts_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:49.179217+00:00
-- url     : https://prove2.me/submissions/99fdb9ff-2b19-45de-99ec-a51d29c50b23

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_75.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlas
import Theorems.hex_8f.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_overlap_pair
import Theorems.hex_e2.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_le_log_div
import Theorems.hex_5f.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_epsT_mono
import Theorems.hex_67.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_epsT_add
import Theorems.hex_b3.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_chart_data
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7a.hex_65.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_closedBall_sub_of
import Theorems.hex_62.hex_43.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_le_pmo
import Theorems.hex_c4.hex_4e.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_oscGen
import Theorems.hex_24.hex_52.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_pmo_le
import Theorems.hex_dc.hex_4c.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_pmo_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open ReciprocityTheory.AnForm.P.RegularChartScaling
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A B : FinHolAtlas e X) (L th : LocPot X) (s : X → X → ℂ) (ph : X → ℝ) (C₅ M : ℝ) (x : Fin B.n → X) (S : Fin B.n → Finset (Fin e)) (m : Fin B.n → Fin e → ℕ) (hAB : A.Compatible B) (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target) (hU : ∀ j, (B.chart j).source ⊆ th.U (x j)) (hle : ∀ y, logNormSec L s y ≤ 0) (hcl : IsClosed (bdry s)) (hS : ∀ j, ∀ y ∈ (B.chart j).target, ((B.chart j).symm y ∈ bdry s ↔ ∃ i ∈ S j, y i = 0)) (hM : ∀ j, ∀ y ∈ closedBall (0 : Fin e → ℂ) 2, (B.chart j).symm y ∉ bdry s → |rW L s ((B.chart j).symm y) - rLoc (S j) (m j) y| ≤ M) (hW : IsSingWeight A L s th ph C₅) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ → ∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |(polyMaxOff (S j) (fun z => th.φ (x j) ((B.chart j).symm z) + ph ((B.chart j).symm z)) (B.chart j y) t - th.φ (x j) y) - (polyMaxOff (S k) (fun z => th.φ (x k) ((B.chart k).symm z) + ph ((B.chart k).symm z)) (B.chart k y) t - th.φ (x k) y)| ≤ epsT C t := by
  classical

  have hBth : ∀ i, B.SmoothOn (th.U (x i)) (th.φ (x i)) := fun i =>
    smoothOn_of_compatible hAB (th.isOpen_U (x i)) (hW.1.1 (x i))
  have hg : ∀ p : Fin B.n × Fin B.n,
      ContDiffOn ℝ 1 ((fun y => th.φ (x p.1) y - th.φ (x p.2) y) ∘ (B.chart p.1).symm)
        ((B.chart p.1).target ∩ (B.chart p.1).symm ⁻¹' (B.chart p.2).source) := by
    intro p
    have h1 : ContDiffOn ℝ ∞ (fun z => th.φ (x p.1) ((B.chart p.1).symm z) -
        th.φ (x p.2) ((B.chart p.1).symm z))
        ((B.chart p.1).target ∩ (B.chart p.1).symm ⁻¹' (B.chart p.2).source) := by
      refine ContDiffOn.sub ((hBth p.1 p.1).mono fun z hz => ⟨hz.1, hU p.1 ((B.chart p.1).map_target hz.1)⟩) ?_
      intro z hz

      exact ((smoothOn_of_compatible hAB (th.isOpen_U (x p.2)) (hW.1.1 (x p.2)) p.1).mono
        fun z hz => ⟨hz.1, hU p.2 hz.2⟩) z hz
    exact h1.of_le (by norm_cast)
  have hpair := fun p : Fin B.n × Fin B.n =>
    Compare.overlap_pair B p.1 p.2 h2 _ (hg p)
  choose r Lc hr hLc hov using hpair
  obtain ⟨Rinv, hRinv⟩ := Finite.exists_le (fun p => (r p)⁻¹)
  obtain ⟨L₀, hL₀⟩ := Finite.exists_le Lc
  set r₀ : ℝ := (max Rinv 1)⁻¹ with hr₀
  have hr₀0 : 0 < r₀ := inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hr₀le : ∀ p, r₀ ≤ r p := fun p => by
    rw [hr₀]
    exact inv_le_of_inv_le₀ (hr p) ((hRinv p).trans (le_max_left _ _))
  set C₁ : ℝ := max L₀ 1 with hC₁def
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  have hLC : ∀ p, Lc p ≤ C₁ := fun p => (hL₀ p).trans (le_max_left _ _)

  have hdata := fun i => Compare.chart_data A B L th s ph C₅ M i (x i) (S i) (m i) hAB (h2 i)
    (hU i) hle hcl (hS i) (hM i) hW
  choose hcont hpsh Cb hCb using hdata
  have hosc := fun i => oscGen (m i) (R := 2) (C₅ := Cb i) le_rfl (by norm_num) (hcont i) (hpsh i)
    (hCb i) hC₁
  choose Co ℓo hCo hosc using hosc
  obtain ⟨Cm, hCm⟩ := Finite.exists_le Co
  obtain ⟨ℓm, hℓm⟩ := Finite.exists_le ℓo
  refine ⟨C₁ + Cm, min (Real.exp (-ℓm)) r₀, lt_min (Real.exp_pos _) hr₀0, fun t ht htle => ?_⟩
  have hℓ : ℓm ≤ Real.log (1 / t) := by
    have h1 : Real.log t ≤ -ℓm := by
      have := Real.log_le_log ht (htle.trans (min_le_left _ _))
      rwa [Real.log_exp] at this
    rw [one_div, Real.log_inv]; linarith
  have hone : ∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4),
      polyMaxOff (S j) (fun z => th.φ (x j) ((B.chart j).symm z) + ph ((B.chart j).symm z))
          (B.chart j y) t - th.φ (x j) y -
        (polyMaxOff (S k) (fun z => th.φ (x k) ((B.chart k).symm z) + ph ((B.chart k).symm z))
          (B.chart k y) t - th.φ (x k) y) ≤ epsT (C₁ + Cm) t := by
    intro j k y hy
    obtain ⟨he, hCt, hz⟩ := hosc k t ht ((hℓm k).trans hℓ)
    obtain ⟨-, hoscz⟩ := hz (B.chart k y) hy.2.2
    set uk : (Fin e → ℂ) → ℝ := fun z => th.φ (x k) ((B.chart k).symm z) + ph ((B.chart k).symm z)
      with huk
    set uj : (Fin e → ℂ) → ℝ := fun z => th.φ (x j) ((B.chart j).symm z) + ph ((B.chart j).symm z)
      with huj
    set z' := B.chart k y with hz'
    set z := B.chart j y with hzdef
    have hub : ∀ w ∈ ball (0 : Fin e → ℂ) 2 \ ReciprocityTheory.AnForm.A.coordDiv (S k), uk w ≤ Cb k :=
      fun w hw => (hCb k w hw).2
    have hz'b : z' ∈ ball (0 : Fin e → ℂ) (5 / 4) := hy.2.2
    have hsub : ∀ σ, σ ≤ (2 - 5 / 4 : ℝ) → closedBall z' σ ⊆ ball 0 2 := fun σ hσ =>
      closedBall_sub_of hz'b (by linarith)
    have ht1 : t ≤ C₁ * t := le_mul_of_one_le_left ht.le hC₁
    have hCt' : C₁ * t ≤ (2 - 5 / 4 : ℝ) := by linarith [mul_pos (lt_of_lt_of_le one_pos hC₁) ht]
    have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
    have hsmall : t / (4 * C₁) ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hmono : pmoff (S k) uk z' (t / (4 * C₁)) ≤ pmoff (S k) uk z' t :=
      pmo_mono hub (by positivity) hsmall (hsub t (by linarith))

    have hkey : pmoff (S j) uj z t ≤
        pmoff (S k) uk z' (C₁ * t) + (th.φ (x j) y - th.φ (x k) y) + C₁ * t := by
      refine pmo_le z ht fun w hw => ?_
      have hwr : w ∈ closedBall z (r (j, k)) :=
        closedBall_subset_closedBall ((htle.trans (min_le_right _ _)).trans (hr₀le _)) hw.1
      obtain ⟨hwt, hws, hw1, hw2⟩ := hov (j, k) y hy w hwr
      have hnorm : ‖w - z‖ ≤ t := by simpa [dist_eq_norm] using hw.1
      have hLc0 := hLc (j, k)
      have hbound : Lc (j, k) * ‖w - z‖ ≤ C₁ * t :=
        mul_le_mul (hLC _) hnorm (norm_nonneg _) hC₁0.le
      set p := (B.chart j).symm w with hp
      have hpb : p ∉ bdry s := fun hb => hw.2 ((hS j w hwt).1 hb)
      set w' := B.chart k p with hw'
      have hw't : w' ∈ (B.chart k).target := (B.chart k).map_source hws
      have hpw' : (B.chart k).symm w' = p := (B.chart k).left_inv hws
      have hw'off : w' ∉ ReciprocityTheory.AnForm.A.coordDiv (S k) := fun hc =>
        hpb (hpw' ▸ (hS k w' hw't).2 hc)
      have hw'ball : w' ∈ closedBall z' (C₁ * t) := by
        rw [mem_closedBall, dist_eq_norm]
        exact hw1.trans hbound
      have hle1 : uk w' ≤ pmoff (S k) uk z' (C₁ * t) :=
        le_pmo hub (hsub _ hCt') ⟨hw'ball, hw'off⟩
      have huk' : uk w' = th.φ (x k) p + ph p := by simp only [huk, hpw']
      have hg1 := (abs_le.1 (hw2.trans hbound)).2
      show th.φ (x j) p + ph p ≤ _
      simp only at hg1
      linarith
    have hL : C₁ * t ≤ epsT C₁ t := by
      have := Compare.le_log_div ht he
      have h3 := mul_le_mul_of_nonneg_left this hC₁0.le
      unfold epsT
      rwa [mul_div_assoc]
    have hCk : epsT (Co k) t ≤ epsT Cm t := Compare.epsT_mono (hCm k) he
    have hsum := Compare.epsT_add C₁ Cm t
    show pmoff (S j) uj z t - _ - (pmoff (S k) uk z' t - _) ≤ _
    linarith
  intro j k y hy
  rw [abs_le]
  constructor
  · have := hone k j y ⟨hy.2, hy.1⟩
    linarith
  · exact hone j k y hy
end GlobalTheory.CompanionTheory.Ar.Giv
