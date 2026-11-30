-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_exists_subseq_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T20:09:16.143314+00:00
-- url     : https://prove2.me/submissions/9e496682-101d-4c4d-a9cf-65fcbb03e6f9

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_27.hex_02.Thm_FiniteEnergyPlane_disk_riemannHilbert_estimate
import Theorems.hex_3c.hex_3c.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_closedBall
import Theorems.hex_10.hex_1c.Thm_FiniteEnergyPlane_disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn



/-! `disk_riemannHilbert_exists_subseq_tendsto`: Prop 16 bounds the derivatives, the extraction lemma
gives a uniformly convergent subsequence, the regularity lemma makes the limit a smooth solution. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem rhr_eLpNorm_lt_top {w : ℂ → ℂ} (hw : ContinuousOn w (closedBall 0 1)) (p : ℝ≥0∞) :
    eLpNorm w p (volume.restrict (ball 0 1)) < ⊤ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hw
  refine (eLpNorm_le_of_ae_bound (C := B) ((ae_restrict_iff' measurableSet_ball).2
    (Eventually.of_forall fun x hx => hB x (ball_subset_closedBall hx)))).trans_lt ?_
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne

theorem rhr_continuousOn_dbar {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w (closedBall 0 1)) :
    ContinuousOn (fun ζ => ds w ζ + Complex.I * dt w ζ) (ball 0 1) := by
  have hD : ContinuousOn (fderiv ℝ w) (ball 0 1) :=
    (hw.mono ball_subset_closedBall).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have h1 : ContinuousOn (fun ζ => fderiv ℝ w ζ 1) (ball 0 1) := hD.clm_apply continuousOn_const
  have hI : ContinuousOn (fun ζ => fderiv ℝ w ζ Complex.I) (ball 0 1) :=
    hD.clm_apply continuousOn_const
  exact h1.add (continuousOn_const.mul hI)

theorem rhr_aesm {g : ℂ → ℂ} (hg : ContinuousOn g (ball 0 1)) :
    AEStronglyMeasurable g (volume.restrict (ball 0 1)) :=
  hg.aestronglyMeasurable measurableSet_ball

theorem rhr_mem_closedBall (t : ℝ) : ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  simp [ccwLoop, Complex.norm_exp]

/-- Uniform convergence on the closed disk gives `L^p` convergence on the open disk. -/
theorem rhr_tendsto_eLpNorm {F : ℕ → ℂ → ℂ} {v : ℂ → ℂ}
    (hv : TendstoUniformlyOn F v atTop (closedBall 0 1)) (p : ℝ≥0∞) :
    Tendsto (fun i => eLpNorm (fun ζ => F i ζ - v ζ) p (volume.restrict (ball 0 1))) atTop
      (𝓝 0) := by
  set c : ℝ≥0∞ := (volume.restrict (ball (0 : ℂ) 1)) Set.univ ^ p.toReal⁻¹ with hc
  have hc_top : c ≠ ⊤ := by
    rw [hc, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne).ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hlim : Tendsto (fun δ : ℝ => c * ENNReal.ofReal δ) (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := c) (ENNReal.continuous_ofReal.tendsto 0) (Or.inr hc_top)
    simpa using this
  obtain ⟨δ, hδ, hδpos⟩ := ((hlim.eventually (gt_mem_nhds hε)).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))).exists
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hv) δ hδpos] with i hi
  refine (eLpNorm_le_of_ae_bound (C := δ) ((ae_restrict_iff' measurableSet_ball).2
    (Eventually.of_forall fun x hx => ?_))).trans hδ.le
  have := hi x (ball_subset_closedBall hx)
  rw [dist_eq_norm, norm_sub_rev] at this
  exact this.le

theorem rhr_main (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℤ)
    (hk : HasLoopWind φ k) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hB : ∃ B : ℝ≥0, ∀ n, eLpNorm (w n) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ B)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
      TendstoUniformlyOn (fun i => w (ψ i)) v atTop (closedBall 0 1) ∧
      Tendsto (fun i => eLpNorm (fun ζ => w (ψ i) ζ - v ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hB
  set μ := volume.restrict (ball (0 : ℂ) 1) with hμ
  set q := ENNReal.ofReal p with hq
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨C, hC⟩ := disk_riemannHilbert_estimate p (by linarith) φ hφ k hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hres.eventually (ge_mem_nhds (by norm_num :
    (0 : ℝ≥0∞) < 1)))
  have hf_top : eLpNorm f q μ < ⊤ := rhr_eLpNorm_lt_top hf.continuousOn q
  set K : ℝ≥0∞ := (C : ℝ≥0∞) * (1 + (M.toNNReal : ℝ≥0∞) * B + eLpNorm f q μ + B) with hK
  have hK_top : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top⟩, hf_top.ne⟩, ENNReal.coe_ne_top⟩
  -- derivative bound for the tail
  have hDer : ∀ n, N ≤ n → eLpNorm (fun z => fderiv ℝ (w n) z) q μ ≤ K := by
    intro n hn
    have hw1 : ContDiffOn ℝ 1 (w n) (closedBall 0 1) := (hw n).of_le (by norm_num)
    refine (hC (w n) hw1 (hbd n)).trans ?_
    refine mul_le_mul' le_rfl (add_le_add ?_ (hB n))
    have hcont_d := rhr_continuousOn_dbar (hw n)
    have hcont_Aw : ContinuousOn (fun ζ => A ζ (w n ζ)) (ball 0 1) :=
      (hA.continuousOn.mono ball_subset_closedBall).clm_apply
        ((hw n).continuousOn.mono ball_subset_closedBall)
    have hcont_f : ContinuousOn f (ball 0 1) := hf.continuousOn.mono ball_subset_closedBall
    have hsplit : (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ) =
        fun ζ => ((ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) +
          (-(A ζ (w n ζ)))) + f ζ := by
      funext ζ; ring
    rw [hsplit]
    refine (eLpNorm_add_le (rhr_aesm (((hcont_d.add hcont_Aw).sub hcont_f).add hcont_Aw.neg))
      (rhr_aesm hcont_f) hq1).trans ?_
    refine add_le_add ?_ le_rfl
    refine (eLpNorm_add_le (rhr_aesm ((hcont_d.add hcont_Aw).sub hcont_f))
      (rhr_aesm hcont_Aw.neg) hq1).trans ?_
    refine add_le_add (hN n hn) ?_
    rw [eLpNorm_neg]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := M.toNNReal) (g := w n)
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun ζ hζ => ?_)) q).trans ?_
    · have h1 := (A ζ).le_opNorm (w n ζ)
      have h2 := hM ζ (ball_subset_closedBall hζ)
      rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_mul, coe_nnnorm,
        Real.coe_toNNReal _ ((norm_nonneg _).trans h2)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    · rw [ENNReal.smul_def, smul_eq_mul]
      exact mul_le_mul' le_rfl (hB n)
  set B' : ℝ≥0 := (max (B : ℝ≥0∞) K).toNNReal with hB'
  have hB'c : (B' : ℝ≥0∞) = max (B : ℝ≥0∞) K :=
    ENNReal.coe_toNNReal (max_ne_top ENNReal.coe_ne_top hK_top)
  obtain ⟨ψ, hψ, v, hv⟩ := exists_subseq_tendstoUniformlyOn_closedBall p hp
    (fun n => w (n + N)) (fun n => (hw (n + N)).of_le (by norm_num)) B'
    (fun n => (hB (n + N)).trans (hB'c ▸ le_max_left _ _))
    (fun n => (hDer (n + N) (Nat.le_add_left N n)).trans (hB'c ▸ le_max_right _ _))
  set ψ' : ℕ → ℕ := fun i => ψ i + N with hψ'
  have hψ'm : StrictMono ψ' := fun a b h => Nat.add_lt_add_right (hψ h) N
  have hv' : TendstoUniformlyOn (fun i => w (ψ' i)) v atTop (closedBall 0 1) := hv
  obtain ⟨hvs, hveq⟩ := disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn A hA φ hφ k hk p hp
    f hf (fun i => w (ψ' i)) (fun i => hw _) (fun i => hbd _) (hres.comp hψ'm.tendsto_atTop)
    v hv'
  refine ⟨ψ', hψ'm, v, hvs, hveq, fun t => ?_, hv', rhr_tendsto_eLpNorm hv' q⟩
  have hS : IsClosed ((Submodule.span ℝ {φ t} : Submodule ℝ ℂ) : Set ℂ) :=
    Submodule.closed_of_finiteDimensional _
  have hmem : v (ccwLoop 1 t) ∈ (Submodule.span ℝ {φ t} : Submodule ℝ ℂ) := by
    refine hS.mem_of_tendsto (hv'.tendsto_at (rhr_mem_closedBall t))
      (Eventually.of_forall fun i => ?_)
    obtain ⟨s, hs⟩ := hbd (ψ' i) t
    exact Submodule.mem_span_singleton.2 ⟨s, hs.symm⟩
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hmem
  exact ⟨s, hs.symm⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℤ)
    (hk : HasLoopWind φ k) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hB : ∃ B : ℝ≥0, ∀ n, eLpNorm (w n) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ B)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
      TendstoUniformlyOn (fun i => w (ψ i)) v atTop (closedBall 0 1) ∧
      Tendsto (fun i => eLpNorm (fun ζ => w (ψ i) ζ - v ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0) :=
  rhr_main A hA φ hφ k hk p hp f hf w hw hbd hB hres
