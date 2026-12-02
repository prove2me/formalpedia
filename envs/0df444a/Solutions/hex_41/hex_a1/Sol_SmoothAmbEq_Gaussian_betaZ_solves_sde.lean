-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.betaZ_solves_sde
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:53:07.703117+00:00
-- url     : https://prove2.me/submissions/82a9215b-f3ce-437b-abab-580e3f029e9b

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Theorems.hex_7e.hex_b3.Thm_SmoothAmbEq_Gaussian_ito_integral_affine

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace BSDE
open SmoothAmbEq.Gaussian

lemma zeta_hasDeriv (M : Model) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt M.ζ (-(M.ζ u) ^ 2 / M.σ ^ 2) u := by
  have hσ := M.hσ; have hσ₀ := M.hσ₀
  have hD : M.σ ^ 2 + u * M.σ₀ ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x => M.σ ^ 2 + x * M.σ₀ ^ 2) (M.σ₀ ^ 2) u := by
    simpa using ((hasDerivAt_id u).mul_const (M.σ₀ ^ 2)).const_add (M.σ ^ 2)
  have h2 := (h1.inv hD).const_mul (M.σ ^ 2 * M.σ₀ ^ 2)
  have e : M.ζ = fun x => M.σ ^ 2 * M.σ₀ ^ 2 * (M.σ ^ 2 + x * M.σ₀ ^ 2)⁻¹ := by
    funext x; unfold Model.ζ; ring
  rw [e]
  refine h2.congr_deriv ?_
  field_simp

lemma zeta_contOn (M : Model) : ContinuousOn M.ζ (Ici 0) :=
  fun u hu => (zeta_hasDeriv M hu).continuousAt.continuousWithinAt

lemma toNNReal_split {t u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) :
    t.toNNReal + (u - t).toNNReal = u.toNNReal := by
  rw [← Real.toNNReal_add ht (sub_nonneg.2 hu)]; congr 1; ring

theorem solution_aux (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z t β : ℝ)
    (ht : t ∈ Icc 0 M.T) :
    ∃ I : ℝ≥0 → Ω → ℝ,
      EthierKurtz.HasBrownianItoIntegral P (shiftFiltration W t) (shiftBM W t)
        (fun v _ => if (v : ℝ) ≤ M.T - t then M.ζ (t + v) / M.σ else 0) I ∧
      ∀ᵐ ω ∂P, ∀ s ∈ Icc t M.T,
        betaZ M W z t β s ω = β + (∫ u in t..s, M.ζ u / M.σ ^ 2 * (z - betaZ M W z t β u ω))
          + I (s - t).toNNReal ω := by
  obtain ⟨ht0, htT⟩ := ht
  have hσ := M.hσ; have hσ₀ := M.hσ₀
  have hζpos : ∀ u, 0 ≤ u → 0 < M.ζ u := by
    intro u hu; unfold Model.ζ; positivity
  have hζc : Continuous (fun x : ℝ => M.ζ (t + max x 0)) := by
    unfold Model.ζ
    apply Continuous.div continuous_const (by fun_prop)
    intro x; have : 0 ≤ t + max x 0 := by positivity
    positivity
  set p' : ℝ → ℝ := fun u => -(M.ζ (t + max u 0)) ^ 2 / M.σ ^ 2 / M.σ with hp'
  have hp'c : Continuous p' := ((hζc.pow 2).neg.div_const (M.σ ^ 2)).div_const M.σ
  set p : ℝ → ℝ := fun u => M.ζ t / M.σ + ∫ x in (0 : ℝ)..u, p' x with hp
  have hpd : ∀ u, HasDerivAt p (p' u) u := fun u =>
    ((hp'c.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add _
  have hpeq : ∀ u, 0 ≤ u → p u = M.ζ (t + u) / M.σ := by
    intro u hu
    have hd : ∀ x ∈ uIcc 0 u, HasDerivAt (fun x => M.ζ (t + x) / M.σ) (p' x) x := by
      intro x hx
      rw [uIcc_of_le hu] at hx
      have h0 : 0 ≤ t + x := by linarith [hx.1]
      have := ((zeta_hasDeriv M h0).comp_const_add t x).div_const M.σ
      simp only [hp', max_eq_left hx.1]
      exact this
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hp'c.intervalIntegrable 0 u)
    simp only [hp, this, add_zero]
    ring
  set τ := M.T - t with hτ
  set H : ℝ≥0 → Ω → ℝ := fun v _ => if (v : ℝ) ≤ M.T - t then M.ζ (t + v) / M.σ else 0 with hH
  have hHrw : ∀ (u : ℝ) ω, H u.toNNReal ω =
      if max u 0 ≤ M.T - t then M.ζ (t + max u 0) / M.σ else 0 := by
    intro u ω; simp only [hH, Real.coe_toNNReal']; rfl
  have hH1 : ∀ (t' : ℝ≥0) ω, IntervalIntegrable (fun u : ℝ => H u.toNNReal ω ^ 2) volume 0 t'.val := by
    intro t' ω
    simp only [hHrw]
    have hg : Continuous (fun u : ℝ => M.ζ (t + max u 0) / M.σ) := hζc.div_const _
    refine (hg.pow 2).intervalIntegrable 0 _ |>.mono_fun ?_ ?_
    · exact ((Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hg.measurable
        measurable_const).pow_const 2).aestronglyMeasurable
    · refine Eventually.of_forall (fun u => ?_)
      by_cases h : max u 0 ≤ M.T - t <;> simp [h] <;> positivity
  have hHe : ∀ᵐ ω ∂P, ∀ w : ℝ≥0, H w ω =
      if (w : ℝ) ≤ τ then p w + (fun _ => (0 : ℝ)) w * shiftBM W t w ω else 0 := by
    refine Eventually.of_forall (fun ω w => ?_)
    simp only [hH, hτ]
    split_ifs
    · rw [hpeq w w.2]; ring
    · rfl
  obtain hI := SmoothAmbEq.Gaussian.ito_integral_affine P W hW t τ (by rw [hτ]; linarith) p p'
    (fun _ => 0) (fun _ => 0) hpd (fun u => hasDerivAt_const u 0) hp'c continuous_const H hH1 hHe
  refine ⟨_, hI, ?_⟩
  filter_upwards [hW.cont] with ω hω s hs
  have hts : t ≤ s := hs.1
  have hv : min (((s - t).toNNReal : ℝ)) τ = s - t := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hts), hτ]; exact min_eq_left (by linarith [hs.2])
  simp only [hv, zero_mul, mul_zero, intervalIntegral.integral_zero, add_zero, sub_zero]
  rw [hpeq (s - t) (sub_nonneg.2 hts), show t + (s - t) = s by ring]
  have hB : ∀ u, t ≤ u → shiftBM W t (u - t).toNNReal ω = W u.toNNReal ω - W t.toNNReal ω := by
    intro u hu; simp only [shiftBM, Real.coe_toNNReal _ (sub_nonneg.2 hu), toNNReal_split ht0 hu]
  rw [hB s hts]
  -- change of variables in the Itô correction integral
  have hchg : ∫ u in (0 : ℝ)..(s - t), p' u * shiftBM W t u.toNNReal ω =
      ∫ u in t..s, p' (u - t) * shiftBM W t (u - t).toNNReal ω := by
    rw [intervalIntegral.integral_comp_sub_right (fun u => p' u * shiftBM W t u.toNNReal ω) t]
    simp
  rw [hchg]
  -- continuity facts
  have hWc : Continuous (fun u : ℝ => W u.toNNReal ω) := hω.comp continuous_real_toNNReal
  have hζon : ContinuousOn M.ζ (Icc t s) := (zeta_contOn M).mono (fun u hu => le_trans ht0 hu.1)
  have hf1 : ContinuousOn (fun u => M.ζ u / M.σ ^ 2 * (z - betaZ M W z t β u ω)) (Icc t s) := by
    unfold betaZ
    apply ContinuousOn.mul (hζon.div_const _)
    apply continuousOn_const.sub
    apply hζon.mul
    exact ((continuousOn_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).div_const
      _).continuousOn).add ((hWc.sub continuous_const).div_const _).continuousOn)
  have hf2 : Continuous (fun u => p' (u - t) * shiftBM W t (u - t).toNNReal ω) := by
    apply (hp'c.comp (continuous_id.sub continuous_const)).mul
    simp only [shiftBM]
    exact (hω.comp (continuous_const.add (continuous_real_toNNReal.comp
      (continuous_id.sub continuous_const)))).sub continuous_const
  have hint1 : IntervalIntegrable (fun u => M.ζ u / M.σ ^ 2 * (z - betaZ M W z t β u ω)) volume t s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hts]; exact hf1
  have hint2 : IntervalIntegrable (fun u => p' (u - t) * shiftBM W t (u - t).toNNReal ω) volume t s :=
    hf2.intervalIntegrable t s
  set g : ℝ → ℝ := fun u => M.ζ u * (β / M.ζ t + z * (u - t) / M.σ ^ 2) with hg
  set g' : ℝ → ℝ := fun u => -(M.ζ u) ^ 2 / M.σ ^ 2 * (β / M.ζ t + z * (u - t) / M.σ ^ 2)
    + M.ζ u * (z / M.σ ^ 2) with hg'
  have hcongr : EqOn (fun u => M.ζ u / M.σ ^ 2 * (z - betaZ M W z t β u ω)
      - p' (u - t) * shiftBM W t (u - t).toNNReal ω) g' (uIcc t s) := by
    intro u hu
    rw [uIcc_of_le hts] at hu
    have hu0 : 0 ≤ u - t := sub_nonneg.2 hu.1
    simp only [hp', hg', betaZ, max_eq_left hu0, show t + (u - t) = u by ring, hB u hu.1]
    have : M.ζ t ≠ 0 := (hζpos t ht0).ne'
    field_simp
    ring
  have hg'c : ContinuousOn g' (Icc t s) := by
    simp only [hg']
    exact ((((hζon.pow 2).neg.div_const _).mul (continuousOn_const.add
      ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _).continuousOn)).add
      (hζon.mul continuousOn_const))
  have hgd : ∀ u ∈ uIcc t s, HasDerivAt g (g' u) u := by
    intro u hu
    rw [uIcc_of_le hts] at hu
    have h0 : 0 ≤ u := le_trans ht0 hu.1
    have h1 : HasDerivAt (fun u => β / M.ζ t + z * (u - t) / M.σ ^ 2) (z / M.σ ^ 2) u := by
      have := ((((hasDerivAt_id u).sub_const t).const_mul z).div_const (M.σ ^ 2)).const_add
        (β / M.ζ t)
      simpa using this
    exact (zeta_hasDeriv M h0).mul h1
  have hg'i : IntervalIntegrable g' volume t s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hts]; exact hg'c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgd hg'i
  have key : (∫ u in t..s, M.ζ u / M.σ ^ 2 * (z - betaZ M W z t β u ω))
      - (∫ u in t..s, p' (u - t) * shiftBM W t (u - t).toNNReal ω) = g s - β := by
    rw [← intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_congr hcongr, hftc]
    have : M.ζ t ≠ 0 := (hζpos t ht0).ne'
    simp only [hg]
    field_simp
    ring
  have hbs : betaZ M W z t β s ω = M.ζ s * (β / M.ζ t + z * (s - t) / M.σ ^ 2
      + (W s.toNNReal ω - W t.toNNReal ω) / M.σ) := rfl
  rw [hbs]
  simp only [hg] at key
  linear_combination (-1 : ℝ) * key

end BSDE

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z t β : ℝ)
    (ht : t ∈ Icc 0 M.T) :
    ∃ I : ℝ≥0 → Ω → ℝ,
      EthierKurtz.HasBrownianItoIntegral P (shiftFiltration W t) (shiftBM W t)
        (fun v _ => if (v : ℝ) ≤ M.T - t then M.ζ (t + v) / M.σ else 0) I ∧
      ∀ᵐ ω ∂P, ∀ s ∈ Icc t M.T,
        betaZ M W z t β s ω = β + (∫ u in t..s, M.ζ u / M.σ ^ 2 * (z - betaZ M W z t β u ω))
          + I (s - t).toNNReal ω :=
  BSDE.solution_aux M P W hW z t β ht
