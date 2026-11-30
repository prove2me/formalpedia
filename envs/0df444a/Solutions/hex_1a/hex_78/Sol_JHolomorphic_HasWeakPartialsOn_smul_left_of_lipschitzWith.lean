-- Prove2me | solution 1 for JHolomorphic.HasWeakPartialsOn.smul_left_of_lipschitzWith
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T10:29:34.428618+00:00
-- url     : https://prove2.me/submissions/46017218-d435-4ba0-be42-0f60f8d33f84

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_e3.hex_98.Thm_JHolomorphic_hasWeakPartialsOn_univ_of_lipschitzWith
import Theorems.hex_91.hex_77.Thm_JHolomorphic_HasWeakPartialsOn_smul_left
import Theorems.hex_d4.hex_db.Thm_JHolomorphic_fderiv_normed_convolution_eq_of_hasWeakPartialsOn
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Rademacher



namespace JHolomorphic

open MeasureTheory Metric Filter Topology ContinuousLinearMap
open scoped NNReal ContDiff Convolution

/-- Product rule for weak partial derivatives with a real globally Lipschitz factor: if `w` has
weak partials `wₛ`, `wₜ` on the open set `U`, all integrable on compact subsets of `U`, and
`β : ℂ → ℝ` is Lipschitz, then `β • w` has weak partials `(∂ₛβ) w + β wₛ` and `(∂ₜβ) w + β wₜ`
on `U`, where `∂ₛβ z = fderiv ℝ β z 1` and `∂ₜβ z = fderiv ℝ β z i`. -/
theorem HasWeakPartialsOn.smul_left_of_lipschitzWith_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {β : ℂ → ℝ}
    {K : ℝ≥0} (hβ : LipschitzWith K β) {w ws wt : ℂ → E} (hw : HasWeakPartialsOn U w ws wt)
    (hint : ∀ K ⊆ U, IsCompact K →
      IntegrableOn w K ∧ IntegrableOn ws K ∧ IntegrableOn wt K) :
    HasWeakPartialsOn U (fun z => β z • w z) (fun z => fderiv ℝ β z 1 • w z + β z • ws z)
      (fun z => fderiv ℝ β z Complex.I • w z + β z • wt z) := by
  intro φ hφ hφc hφU
  -- bumps shrinking to `0`
  let ρ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (n + 2), 2 / (n + 2), by positivity, by
      have : (0 : ℝ) < n + 2 := by positivity
      exact div_lt_div_of_pos_right (by norm_num) this⟩
  have hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := by
    show Tendsto (fun n : ℕ => (2 : ℝ) / (n + 2)) atTop (𝓝 0)
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    simpa using this.const_div_atTop (2 : ℝ)
  have hρ1 : ∀ n, (ρ n).rOut ≤ 1 := by
    intro n
    show (2 : ℝ) / (n + 2) ≤ 1
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hρ2 : ∀ᶠ n in atTop, (ρ n).rOut ≤ 2 * (ρ n).rIn := Eventually.of_forall fun n => by
    show (2 : ℝ) / (n + 2) ≤ 2 * (1 / (n + 2))
    rw [mul_one_div]
  have hβc : Continuous β := hβ.continuous
  let βn : ℕ → ℂ → ℝ := fun n => (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] β
  have hβs : ∀ n, ContDiff ℝ ∞ (βn n) := fun n =>
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (n := ⊤)
      (ρ n).contDiff_normed hβc.locallyIntegrable
  have hβs1 : ∀ n, ContDiff ℝ 1 (βn n) := fun n => (hβs n).of_le (by simp)
  have hL1 := hasWeakPartialsOn_univ_of_lipschitzWith hβ
  have hD : ∀ n z, fderiv ℝ (βn n) z 1 =
        ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] fun x => fderiv ℝ β x 1) z ∧
      fderiv ℝ (βn n) z Complex.I =
        ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] fun x => fderiv ℝ β x Complex.I) z :=
    fun n z => fderiv_normed_convolution_eq_of_hasWeakPartialsOn (ρ n) hL1
      hβc.locallyIntegrable z
  -- convolution with a bounded function stays bounded
  have hcb : ∀ (ρ' : ContDiffBump (0 : ℂ)) (h : ℂ → ℝ) (C : ℝ), (∀ x, ‖h x‖ ≤ C) → ∀ z,
      ‖(ρ'.normed volume ⋆[lsmul ℝ ℝ, volume] h) z‖ ≤ C := by
    intro ρ' h C hC z
    rw [convolution_def]
    calc ‖∫ t, (lsmul ℝ ℝ) (ρ'.normed volume t) (h (z - t))‖
        ≤ ∫ t, ρ'.normed volume t * C :=
          norm_integral_le_of_norm_le (ρ'.integrable_normed.mul_const C)
            (Eventually.of_forall fun t => by
              simp only [lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
                abs_of_nonneg (ρ'.nonneg_normed t)]
              exact mul_le_mul_of_nonneg_left (by simpa using hC (z - t)) (ρ'.nonneg_normed t))
      _ = C := by rw [integral_mul_const, ρ'.integral_normed, one_mul]
  have hfb : ∀ v : ℂ, ∀ x, ‖fderiv ℝ β x v‖ ≤ K * ‖v‖ := fun v x =>
    (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hβ)
      (norm_nonneg _))
  have hDb : ∀ n z, ‖fderiv ℝ (βn n) z 1‖ ≤ K * ‖(1 : ℂ)‖ ∧
      ‖fderiv ℝ (βn n) z Complex.I‖ ≤ K * ‖Complex.I‖ := fun n z => by
    rw [(hD n z).1, (hD n z).2]
    exact ⟨hcb _ _ _ (hfb 1) z, hcb _ _ _ (hfb Complex.I) z⟩
  have hDlim : ∀ᵐ z ∂volume, Tendsto (fun n => fderiv ℝ (βn n) z 1) atTop
      (𝓝 (fderiv ℝ β z 1)) ∧
      Tendsto (fun n => fderiv ℝ (βn n) z Complex.I) atTop (𝓝 (fderiv ℝ β z Complex.I)) := by
    have hli : ∀ v : ℂ, LocallyIntegrable (fun x => fderiv ℝ β x v) volume := fun v =>
      (memLp_top_of_bound (measurable_fderiv_apply_const ℝ β v).aestronglyMeasurable _
        (Eventually.of_forall (hfb v))).locallyIntegrable le_top
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hρ hρ2 (hli 1),
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hρ hρ2 (hli Complex.I)]
      with z h1 h2
    exact ⟨h1.congr fun n => ((hD n z).1).symm, h2.congr fun n => ((hD n z).2).symm⟩
  have hβlim : ∀ z, Tendsto (fun n => βn n z) atTop (𝓝 (β z)) := fun z =>
    ContDiffBump.convolution_tendsto_right_of_continuous hρ hβc z
  -- the compact support of `φ`
  set S := tsupport φ
  have hS : IsCompact S := hφc.isCompact
  obtain ⟨hwS, hwsS, hwtS⟩ := hint S hφU hS
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hβc.continuousOn
  have hβnb : ∀ n, ∀ z ∈ S, ‖βn n z‖ ≤ B + K := by
    intro n z hz
    have hd : dist (βn n z) (β z) ≤ K * (ρ n).rOut := by
      refine ContDiffBump.dist_normed_convolution_le hβc.aestronglyMeasurable fun x hx => ?_
      have := hβ.dist_le_mul x z
      exact this.trans (mul_le_mul_of_nonneg_left (mem_ball.1 hx).le K.2)
    have h1 : ‖βn n z‖ ≤ ‖β z‖ + dist (βn n z) (β z) := by
      rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _ |>.trans (by rw [add_comm])
    have : (K : ℝ) * (ρ n).rOut ≤ K := mul_le_of_le_one_right K.2 (hρ1 n)
    linarith [hB z hz]
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφ0 : ∀ z ∉ S, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hdφ0 : ∀ v : ℂ, ∀ z ∉ S, fderiv ℝ φ z v = 0 := fun v z hz => by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]; simp
  have hdφc : ∀ v : ℂ, Continuous fun z => fderiv ℝ φ z v := fun v =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφb : ∀ v : ℂ, ∃ C, ∀ z, ‖fderiv ℝ φ z v‖ ≤ C := fun v =>
    (hdφc v).bounded_above_of_compact_support
      ((hφc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by simp [h0]))
  -- dominated convergence on `S`
  have hDC : ∀ (F : ℕ → ℂ → E) (f : ℂ → E) (bound : ℂ → ℝ), IntegrableOn bound S →
      (∀ n, AEStronglyMeasurable (F n) (volume.restrict S)) → (∀ n, ∀ z ∉ S, F n z = 0) →
      (∀ n, ∀ z ∈ S, ‖F n z‖ ≤ bound z) → (∀ z ∉ S, f z = 0) →
      (∀ᵐ z ∂volume, Tendsto (fun n => F n z) atTop (𝓝 (f z))) →
      Tendsto (fun n => ∫ z, F n z) atTop (𝓝 (∫ z, f z)) := by
    intro F f bound hb hFm hF0 hFb hf0 hlim
    have e1 : ∀ n, ∫ z in S, F n z = ∫ z, F n z := fun n =>
      setIntegral_eq_integral_of_forall_compl_eq_zero (hF0 n)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
    simp_rw [← e1]
    exact tendsto_integral_of_dominated_convergence bound hFm hb
      (fun n => (ae_restrict_mem hS.measurableSet).mono fun z hz => hFb n z hz)
      (ae_restrict_of_ae hlim)
  -- the identity for each approximation
  have hsm : ∀ n, HasWeakPartialsOn U (fun z => βn n z • w z)
      (fun z => fderiv ℝ (βn n) z 1 • w z + βn n z • ws z)
      (fun z => fderiv ℝ (βn n) z Complex.I • w z + βn n z • wt z) := fun n =>
    HasWeakPartialsOn.smul_left hU (hβs1 n) hw hint
  -- passing to the limit
  have hLHS : ∀ v : ℂ, Tendsto (fun n => ∫ z, fderiv ℝ φ z v • (βn n z • w z)) atTop
      (𝓝 (∫ z, fderiv ℝ φ z v • (β z • w z))) := by
    intro v
    obtain ⟨C, hC⟩ := hdφb v
    refine hDC _ _ (fun z => C * ((B + K) * ‖w z‖)) ((hwS.norm.const_mul _).const_mul _)
      (fun n => (hdφc v).aestronglyMeasurable.smul
        ((hβs n).continuous.aestronglyMeasurable.smul hwS.aestronglyMeasurable))
      (fun n z hz => by simp [hdφ0 v z hz]) (fun n z hz => ?_) (fun z hz => by simp [hdφ0 v z hz])
      (Eventually.of_forall fun z => tendsto_const_nhds.smul ((hβlim z).smul tendsto_const_nhds))
    rw [norm_smul, norm_smul]
    exact mul_le_mul (hC z) (mul_le_mul_of_nonneg_right (hβnb n z hz) (norm_nonneg _))
      (by positivity) ((norm_nonneg _).trans (hC z))
  have hRHS : ∀ (v : ℂ) (wv : ℂ → E), IntegrableOn wv S →
      (∀ n z, ‖fderiv ℝ (βn n) z v‖ ≤ K * ‖v‖) →
      (∀ᵐ z ∂volume, Tendsto (fun n => fderiv ℝ (βn n) z v) atTop (𝓝 (fderiv ℝ β z v))) →
      Tendsto (fun n => ∫ z, φ z • (fderiv ℝ (βn n) z v • w z + βn n z • wv z)) atTop
        (𝓝 (∫ z, φ z • (fderiv ℝ β z v • w z + β z • wv z))) := by
    intro v wv hwv hb hl
    refine hDC _ _ (fun z => Mφ * (K * ‖v‖ * ‖w z‖ + (B + K) * ‖wv z‖))
      (((hwS.norm.const_mul _).add (hwv.norm.const_mul _)).const_mul _)
      (fun n => hφ.continuous.aestronglyMeasurable.smul
        ((((hβs n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.smul
          hwS.aestronglyMeasurable |>.add
          ((hβs n).continuous.aestronglyMeasurable.smul hwv.aestronglyMeasurable)))
      (fun n z hz => by simp [hφ0 z hz]) (fun n z hz => ?_) (fun z hz => by simp [hφ0 z hz])
      (hl.mono fun z hz => tendsto_const_nhds.smul
        ((hz.smul tendsto_const_nhds).add ((hβlim z).smul tendsto_const_nhds)))
    rw [norm_smul]
    refine mul_le_mul (hMφ z) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
      ((norm_nonneg _).trans (hMφ z))
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hb n z) (norm_nonneg _)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hβnb n z hz) (norm_nonneg _)
  refine ⟨tendsto_nhds_unique (hLHS 1) ?_, tendsto_nhds_unique (hLHS Complex.I) ?_⟩
  · refine ((hRHS 1 ws hwsS (fun n z => (hDb n z).1) (hDlim.mono fun z hz => hz.1)).neg).congr
      fun n => ?_
    exact ((hsm n φ hφ hφc hφU).1).symm
  · refine ((hRHS Complex.I wt hwtS (fun n z => (hDb n z).2)
      (hDlim.mono fun z hz => hz.2)).neg).congr fun n => ?_
    exact ((hsm n φ hφ hφc hφU).2).symm

end JHolomorphic

open JHolomorphic JHolomorphic.HasWeakPartialsOn

open MeasureTheory Metric
open scoped NNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {β : ℂ → ℝ}
    {K : ℝ≥0} (hβ : LipschitzWith K β) {w ws wt : ℂ → E} (hw : HasWeakPartialsOn U w ws wt)
    (hint : ∀ K ⊆ U, IsCompact K →
      IntegrableOn w K ∧ IntegrableOn ws K ∧ IntegrableOn wt K) :
    HasWeakPartialsOn U (fun z => β z • w z) (fun z => fderiv ℝ β z 1 • w z + β z • ws z)
      (fun z => fderiv ℝ β z Complex.I • w z + β z • wt z) :=
  JHolomorphic.HasWeakPartialsOn.smul_left_of_lipschitzWith_aux hU hβ hw hint
