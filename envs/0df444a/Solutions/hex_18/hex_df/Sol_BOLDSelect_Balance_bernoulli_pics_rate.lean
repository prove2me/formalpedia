-- Prove2me | solution 1 for BOLDSelect.Balance.bernoulli_pics_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:57:23.906025+00:00
-- url     : https://prove2.me/submissions/605e7ac2-1eab-447a-86a7-1e72449ce173

import Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

/-- The Bernoulli law `(1-p) δ₀ + p δ₁`. -/
noncomputable abbrev bxB (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ)

lemma bx_int (p : ℝ) (l : ℝ) : Integrable (fun w => Real.exp (l * id w)) (bxB p) := by
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma bx_cgf (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    cgf id (bxB p) = fun l => Real.log (1 - p + p * Real.exp l) := by
  funext l
  simp only [cgf, mgf]
  rw [integral_add_measure (by simpa using ((bx_int p l).left_of_add_measure))
    (by simpa using ((bx_int p l).right_of_add_measure)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [id, mul_zero, Real.exp_zero, mul_one, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith [hp.2]), ENNReal.toReal_ofReal hp.1]

lemma bx_deriv (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (l : ℝ) :
    deriv (cgf id (bxB p)) l = p * Real.exp l / (1 - p + p * Real.exp l) := by
  rw [bx_cgf p hp]
  have hZ : 0 < 1 - p + p * Real.exp l := by
    rcases lt_or_eq_of_le hp.2 with h | h
    · have := Real.exp_pos l; nlinarith
    · subst h; simp [Real.exp_pos]
  have h := (((Real.hasDerivAt_exp l).const_mul p).const_add (1 - p)).log hZ.ne'
  rw [h.deriv]

lemma bx_nd (p : ℝ) (hp : 0 < p ∧ p < 1) (c : ℝ) : bxB p {c}ᶜ ≠ 0 := by
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, ne_eq, add_eq_zero, not_and_or]
  by_cases hc : c = 0
  · right
    subst hc
    rw [Measure.dirac_apply_of_mem (by simp)]
    simp [hp.1]
  · left
    rw [Measure.dirac_apply_of_mem (by simpa [eq_comm] using hc)]
    simp; linarith [hp.2]

lemma bx_interior (p : ℝ) : interior (integrableExpSet id (bxB p)) = Set.univ := by
  have : integrableExpSet id (bxB p) = Set.univ := by
    ext l; simp only [Set.mem_univ, iff_true]; exact bx_int p l
  rw [this, interior_univ]

lemma bx_tilt (p u : ℝ) (hp : 0 < p ∧ p < 1) (hu : 0 < u ∧ u < 1) :
    deriv (cgf id (bxB p)) (Real.log (u / (1 - u)) - Real.log (p / (1 - p))) = u := by
  rw [bx_deriv p ⟨hp.1.le, hp.2.le⟩]
  have h1 : 0 < u / (1 - u) := div_pos hu.1 (by linarith [hu.2])
  have h2 : 0 < p / (1 - p) := div_pos hp.1 (by linarith [hp.2])
  rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
  have hu1 : (1 - u) ≠ 0 := by linarith [hu.2]
  have hp1 : (1 - p) ≠ 0 := by linarith [hp.2]
  have hp0 : p ≠ 0 := hp.1.ne'
  field_simp
  ring

lemma bx_legendre (p u : ℝ) (hp : 0 < p ∧ p < 1) (hu : 0 < u ∧ u < 1) :
    (BellWilliams2001.ThresholdPolicy.legendre
      (BellWilliams2001.ThresholdPolicy.logMGF (bxB p) id) u).toReal =
      u * Real.log (u / p) + (1 - u) * Real.log ((1 - u) / (1 - p)) := by
  let Fam : Fin 1 → ℝ → Measure ℝ := fun _ θ =>
    ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ)
  have h := rateI_bernoulli Fam (fun _ _ => rfl) 0 u p hu hp
  have hc : max 0 (min 1 p) = p := by
    rw [min_eq_right hp.2.le, max_eq_right hp.1.le]
  have hF : Fam 0 p = bxB p := by simp only [Fam, hc]
  unfold rateI at h
  rw [hF] at h
  rw [h, EReal.toReal_coe]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1)
    (hF : ∀ x, F x = ENNReal.ofReal (1 - p x) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (p x) • Measure.dirac (1 : ℝ))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hbest : ∀ x, x ≠ xstar → p x ≤ p xstar)
    (N : Fin M → ℕ → ℕ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x)))
    (u : Fin M → ℝ) (hu : ∀ x, 0 < u x ∧ u x < 1)
    (hroot : ∀ x, x ≠ xstar → (α xstar + α x) * Real.log (u x / (1 - u x)) =
      α xstar * Real.log (p xstar / (1 - p xstar)) + α x * Real.log (p x / (1 - p x))) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n ≤
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (α xstar * (u x * Real.log (u x / p xstar) +
            (1 - u x) * Real.log ((1 - u x) / (1 - p xstar))) +
          α x * (u x * Real.log (u x / p x) + (1 - u x) * Real.log ((1 - u x) / (1 - p x)))))) := by
  set lg : ℝ → ℝ := fun t => Real.log (t / (1 - t)) with hlg
  have hlogit : ∀ x, x ≠ xstar → lg (p x) ≤ lg (p xstar) := by
    intro x hx
    simp only [hlg]
    apply Real.log_le_log (div_pos (hp x).1 (by linarith [(hp x).2]))
    rw [div_le_div_iff₀ (by linarith [(hp x).2]) (by linarith [(hp xstar).2])]
    nlinarith [hbest x hx]
  have hl0 : ∀ x, x ≠ xstar → 0 ≤ lg (u x) - lg (p x) := by
    intro x hx
    rw [sub_nonneg]
    have h := hroot x hx
    have hl := hlogit x hx
    have : (α xstar + α x) * lg (p x) ≤ (α xstar + α x) * lg (u x) := by
      simp only [hlg] at hl ⊢
      rw [h]; nlinarith [hα xstar]
    exact le_of_mul_le_mul_left this (by linarith [hα xstar, hα x])
  have h := pics_rate_general P F W hW xstar hne
    (fun x => by rw [hF x]; exact bx_nd (p x) (hp x)) N α hα hN
    (fun x => lg (u x) - lg (p xstar)) (fun x => lg (u x) - lg (p x)) u
    (fun x _ => by rw [hF xstar, bx_interior]; trivial)
    (fun x _ => by rw [hF x, bx_interior]; trivial)
    (fun x _ => by rw [hF xstar]; exact bx_tilt (p xstar) (u x) (hp xstar) (hu x))
    (fun x _ => by rw [hF x]; exact bx_tilt (p x) (u x) (hp x) (hu x))
    (fun x hx => by simp only [hlg]; linarith [hroot x hx]) hl0
  convert h using 3
  funext x
  rw [hF xstar, hF x, bx_legendre (p xstar) (u x) (hp xstar) (hu x),
    bx_legendre (p x) (u x) (hp x) (hu x)]


