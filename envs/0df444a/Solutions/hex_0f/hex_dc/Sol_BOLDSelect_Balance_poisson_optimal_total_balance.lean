-- Prove2me | solution 1 for BOLDSelect.Balance.poisson_optimal_total_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:48:39.598165+00:00
-- url     : https://prove2.me/submissions/47e40af3-9466-49cc-ac9b-c80d4ebb3bf3

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Theorems.hex_32.hex_a0.Thm_BOLDSelect_Balance_optimal_total_balance_of_hasFDerivAt

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma p8_psi_nonneg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 ≤ x * Real.log (x / y) - x + y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have e : Real.log (x / y) = - Real.log (y / x) := by
    rw [← Real.log_inv, inv_div]
  rw [e]
  have : x * Real.log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h hx.le
  have e2 : x * (y / x - 1) = y - x := by field_simp
  linarith

lemma p8_psi_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    0 < x * Real.log (x / y) - x + y := by
  have hne : y / x ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hx.ne']; exact fun h => hxy h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx) hne
  have e : Real.log (x / y) = - Real.log (y / x) := by
    rw [← Real.log_inv, inv_div]
  rw [e]
  have : x * Real.log (y / x) < x * (y / x - 1) := mul_lt_mul_of_pos_left h hx
  have e2 : x * (y / x - 1) = y - x := by field_simp
  linarith

lemma p8_min (A B p q v : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) :
    A * (Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) *
        Real.log (Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) / p) -
        Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) + p) +
      B * (Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) *
        Real.log (Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) / q) -
        Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) + q) ≤
    A * (v * Real.log (v / p) - v + p) + B * (v * Real.log (v / q) - v + q) := by
  set v0 := Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) with hv0
  have hv00 : 0 < v0 := Real.exp_pos _
  have hAB : 0 < A + B := by linarith
  have hl0 : (A + B) * Real.log v0 = A * Real.log p + B * Real.log q := by
    rw [hv0, Real.log_exp]; field_simp
  have h1 : Real.log (v0 / p) = Real.log v0 - Real.log p := Real.log_div hv00.ne' hp.ne'
  have h2 : Real.log (v0 / q) = Real.log v0 - Real.log q := Real.log_div hv00.ne' hq.ne'
  have h3 : Real.log (v / p) = Real.log v - Real.log p := Real.log_div hv.ne' hp.ne'
  have h4 : Real.log (v / q) = Real.log v - Real.log q := Real.log_div hv.ne' hq.ne'
  have h5 : Real.log (v / v0) = Real.log v - Real.log v0 := Real.log_div hv.ne' hv00.ne'
  have h6 := p8_psi_nonneg v v0 hv hv00
  rw [h5] at h6
  rw [h1, h2, h3, h4]
  have e : A * (v * (Real.log v - Real.log p) - v + p) + B * (v * (Real.log v - Real.log q) - v + q) -
      (A * (v0 * (Real.log v0 - Real.log p) - v0 + p) + B * (v0 * (Real.log v0 - Real.log q) - v0 + q))
      = (A + B) * (v * (Real.log v - Real.log v0) - v + v0) := by
    linear_combination (v - v0) * hl0
  nlinarith [mul_nonneg hAB.le h6]

lemma p8_between (A B p q : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) (hqp : q < p) :
    q < Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) ∧
      Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) < p := by
  have hl : Real.log q < Real.log p := Real.log_lt_log hq hqp
  have hAB : 0 < A + B := by linarith
  constructor
  · have h : Real.log q < (A * Real.log p + B * Real.log q) / (A + B) := by
      rw [lt_div_iff₀ hAB]; nlinarith
    have := Real.exp_lt_exp.2 h; rwa [Real.exp_log hq] at this
  · have h : (A * Real.log p + B * Real.log q) / (A + B) < Real.log p := by
      rw [div_lt_iff₀ hAB]; nlinarith
    have := Real.exp_lt_exp.2 h; rwa [Real.exp_log hp] at this

lemma p12_fderiv {M : ℕ} (xstar x : Fin M) (hx : x ≠ xstar) (m1 m2 : ℝ)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (α : Fin M → ℝ) (ha : 0 < α xstar) (ht : 0 < α x) :
    HasFDerivAt (fun γ : Fin M → ℝ =>
      γ xstar * (Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) *
          Real.log (Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) / m1) -
          Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) + m1) +
      γ x * (Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) *
          Real.log (Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) / m2) -
          Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) + m2))
      (((Real.exp ((α xstar * Real.log m1 + α x * Real.log m2) / (α xstar + α x)) *
          Real.log (Real.exp ((α xstar * Real.log m1 + α x * Real.log m2) / (α xstar + α x)) / m1) -
          Real.exp ((α xstar * Real.log m1 + α x * Real.log m2) / (α xstar + α x)) + m1)) •
        ContinuousLinearMap.proj xstar +
       ((Real.exp ((α xstar * Real.log m1 + α x * Real.log m2) / (α xstar + α x)) *
          Real.log (Real.exp ((α xstar * Real.log m1 + α x * Real.log m2) / (α xstar + α x)) / m2) -
          Real.exp ((α xstar * Real.log m1 + α x * Real.log m2) / (α xstar + α x)) + m2)) •
        ContinuousLinearMap.proj x : (Fin M → ℝ) →L[ℝ] ℝ) α := by
  set LS : (Fin M → ℝ) →L[ℝ] ℝ := (1 : ℝ) • ContinuousLinearMap.proj xstar + (1 : ℝ) • ContinuousLinearMap.proj x
    with hLS
  set LA : (Fin M → ℝ) →L[ℝ] ℝ :=
    Real.log m1 • ContinuousLinearMap.proj xstar + Real.log m2 • ContinuousLinearMap.proj x with hLA
  set LC : (Fin M → ℝ) →L[ℝ] ℝ := m1 • ContinuousLinearMap.proj xstar + m2 • ContinuousLinearMap.proj x
    with hLC
  have eS : ∀ γ : Fin M → ℝ, LS γ = γ xstar + γ x := fun γ => by simp [hLS]
  have eA : ∀ γ : Fin M → ℝ, LA γ = γ xstar * Real.log m1 + γ x * Real.log m2 := fun γ => by
    simp [hLA]; ring
  have eC : ∀ γ : Fin M → ℝ, LC γ = γ xstar * m1 + γ x * m2 := fun γ => by simp [hLC]; ring
  have hS0 : 0 < LS α := by rw [eS]; positivity
  have hev : (fun γ : Fin M → ℝ =>
      γ xstar * (Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) *
          Real.log (Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) / m1) -
          Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) + m1) +
      γ x * (Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) *
          Real.log (Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) / m2) -
          Real.exp ((γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)) + m2)) =ᶠ[𝓝 α]
      fun γ => LC γ - LS γ * Real.exp (LA γ * (LS γ)⁻¹) := by
    have h1 : ∀ᶠ γ in 𝓝 α, 0 < LS γ := LS.continuous.continuousAt.eventually (lt_mem_nhds hS0)
    filter_upwards [h1] with γ g1
    rw [eS] at g1
    rw [eC, eS, eA, ← div_eq_mul_inv]
    set c := (γ xstar * Real.log m1 + γ x * Real.log m2) / (γ xstar + γ x)
    have hc : (γ xstar + γ x) * c = γ xstar * Real.log m1 + γ x * Real.log m2 := by
      simp only [c]; field_simp
    rw [Real.log_div (Real.exp_pos _).ne' hm1.ne', Real.log_div (Real.exp_pos _).ne' hm2.ne',
      Real.log_exp]
    linear_combination Real.exp c * hc
  have hI : HasFDerivAt (fun γ : Fin M → ℝ => (LS γ)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((LS α) ^ 2)⁻¹)).comp LS) α :=
    (hasFDerivAt_inv hS0.ne').comp α LS.hasFDerivAt
  have hA : HasFDerivAt (fun γ : Fin M → ℝ => LA γ) LA α := LA.hasFDerivAt
  have hS : HasFDerivAt (fun γ : Fin M → ℝ => LS γ) LS α := LS.hasFDerivAt
  have hd := LC.hasFDerivAt.sub (hS.mul ((hA.mul hI).exp))
  refine (hd.congr_fderiv ?_).congr_of_eventuallyEq hev
  ext δ
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, Pi.mul_apply]
  rw [eS δ, eA δ, eC δ]
  rw [eS α] at hS0 ⊢; rw [eA α]
  set c := (α xstar * Real.log m1 + α x * Real.log m2) / (α xstar + α x) with hcdef
  have e : Real.exp ((α xstar * Real.log m1 + α x * Real.log m2) * (α xstar + α x)⁻¹) =
      Real.exp c := by rw [hcdef, div_eq_mul_inv]
  rw [e]
  have hS0' : α xstar + α x ≠ 0 := hS0.ne'
  rw [Real.log_div (Real.exp_pos _).ne' hm1.ne', Real.log_div (Real.exp_pos _).ne' hm2.ne',
    Real.log_exp]
  rw [hcdef]
  field_simp
  ring

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1) (hne : ∃ x, x ≠ xstar)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) :
    ∃ u : Fin M → ℝ, (∀ x, x ≠ xstar → u x ∈ Icc (μ x) (μ xstar)) ∧
      (∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar),
        ENNReal.ofReal (α xstar) * rateE Fam xstar (u x) (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x (u x) (μ x) ≤
        ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) ∧
      ∑ x ∈ univ.erase xstar, rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = 1 := by
  -- the explicit objective and minimiser
  set F : Fin M → ℝ → ℝ → ℝ → ℝ := fun w a t v =>
    a * (v * Real.log (v / μ xstar) - v + μ xstar) + t * (v * Real.log (v / μ w) - v + μ w) with hF
  set V : Fin M → ℝ → ℝ → ℝ := fun w a t =>
    Real.exp ((a * Real.log (μ xstar) + t * Real.log (μ w)) / (a + t)) with hV
  set G : (Fin M → ℝ) → Fin M → ℝ := fun γ w => F w (γ xstar) (γ w) (V w (γ xstar) (γ w)) with hG
  have hrate : ∀ x v θ, 0 < θ → 0 < v →
      rateE Fam x v θ = ENNReal.ofReal (v * Real.log (v / θ) - v + θ) := by
    intro x v θ hθ hv
    unfold rateE
    rw [rateI_poisson Fam hFam x v θ hθ, if_pos hv]
    exact EReal.real_coe_toENNReal _
  have hmin : ∀ w a t v, 0 < a → 0 < t → 0 < v → F w a t (V w a t) ≤ F w a t v := by
    intro w a t v ha ht hv
    have := p8_min a t (μ xstar) (μ w) v ha ht (hμpos _) (hμpos _) hv
    simpa only [hF, hV] using this
  have hVbt : ∀ w, w ≠ xstar → ∀ a t, 0 < a → 0 < t → μ w < V w a t ∧ V w a t < μ xstar :=
    fun w hw a t ha ht => p8_between a t (μ xstar) (μ w) ha ht (hμpos _) (hμpos _) (hxstar w hw)
  have hFnn : ∀ w a t v, 0 ≤ a → 0 ≤ t → 0 < v → 0 ≤ F w a t v := by
    intro w a t v ha ht hv
    have h1 := p8_psi_nonneg v _ hv (hμpos xstar)
    have h2 := p8_psi_nonneg v _ hv (hμpos w)
    simp only [hF]; positivity
  have hval : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar → ∀ v ∈ Icc (μ w) (μ xstar),
      ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (F w (γ xstar) (γ w) v) := by
    intro γ hγ w hw v hv
    have hv0 : 0 < v := lt_of_lt_of_le (hμpos w) hv.1
    have h1 := p8_psi_nonneg v _ hv0 (hμpos xstar)
    have h2 := p8_psi_nonneg v _ hv0 (hμpos w)
    have := hγ xstar; have := hγ w
    rw [hrate xstar v _ (hμpos _) hv0, hrate w v _ (hμpos _) hv0,
      ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hinf : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar →
      (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w)) = ENNReal.ofReal (G γ w) := by
    intro γ hγ w hw
    have hval : ∀ v ∈ Icc (μ w) (μ xstar),
        ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (F w (γ xstar) (γ w) v) := by
      intro v hv
      have hv0 : 0 < v := lt_of_lt_of_le (hμpos w) hv.1
      have h1 := p8_psi_nonneg v _ hv0 (hμpos xstar)
      have h2 := p8_psi_nonneg v _ hv0 (hμpos w)
      have := hγ xstar; have := hγ w
      rw [hrate xstar v _ (hμpos _) hv0, hrate w v _ (hμpos _) hv0,
        ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    obtain ⟨b1, b2⟩ := hVbt w hw (γ xstar) (γ w) (hγ _) (hγ _)
    apply le_antisymm
    · refine le_trans (iInf₂_le (V w (γ xstar) (γ w)) ⟨b1.le, b2.le⟩) ?_
      rw [hval _ ⟨b1.le, b2.le⟩]
    · refine le_iInf₂ fun v hv => ?_
      rw [hval v hv]
      exact ENNReal.ofReal_le_ofReal (hmin w _ _ v (hγ _) (hγ _) (lt_of_lt_of_le (hμpos w) hv.1))
  obtain ⟨x1, hx1⟩ := hne
  have hopt' : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧
      ∀ x, x ≠ xstar → G β y ≤ G α x := by
    intro β hβ hβ1
    have hS : (univ.erase xstar).Nonempty := ⟨x1, mem_erase.2 ⟨hx1, mem_univ x1⟩⟩
    obtain ⟨x0, hx0S, hx0⟩ := exists_min_image (univ.erase xstar) (G α) hS
    have hx0n := ne_of_mem_erase hx0S
    obtain ⟨y, hy, hle⟩ := hopt β hβ hβ1 x0 hx0n
    refine ⟨y, hy, fun x hx => ?_⟩
    rw [hinf β hβ y hy, hinf α hα x0 hx0n] at hle
    have hG0 : 0 ≤ G α x0 := hFnn _ _ _ _ (hα _).le (hα _).le
      ((hμpos x0).trans (hVbt x0 hx0n _ _ (hα _) (hα _)).1)
    exact ((ENNReal.ofReal_le_ofReal_iff hG0).1 hle).trans (hx0 x (mem_erase.2 ⟨hx, mem_univ x⟩))
  set u : Fin M → ℝ := fun x => V x (α xstar) (α x) with hu
  set Pp : Fin M → ℝ := fun x => u x * Real.log (u x / μ xstar) - u x + μ xstar with hPp
  set Qq : Fin M → ℝ := fun x => u x * Real.log (u x / μ x) - u x + μ x with hQq
  have hQ : ∀ x, x ≠ xstar → 0 < Qq x := by
    intro x hx
    obtain ⟨b1, _⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    exact p8_psi_pos _ _ ((hμpos x).trans b1) (hμpos x) b1.ne'
  have hP : ∀ x, x ≠ xstar → 0 ≤ Pp x := by
    intro x hx
    obtain ⟨b1, _⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    exact p8_psi_nonneg _ _ ((hμpos x).trans b1) (hμpos xstar)
  have hD : ∀ x, x ≠ xstar → HasFDerivAt (fun γ => G γ x)
      (Pp x • ContinuousLinearMap.proj xstar + Qq x • ContinuousLinearMap.proj x :
        (Fin M → ℝ) →L[ℝ] ℝ) α := fun x hx =>
    p12_fderiv xstar x hx (μ xstar) (μ x) (hμpos _) (hμpos _) α (hα _) (hα _)
  have hsum := optimal_total_balance_of_hasFDerivAt G xstar α hα hα1 Pp Qq hQ hD hopt'
  refine ⟨u, fun x hx => ?_, fun x hx v hv => ?_, ?_⟩
  · obtain ⟨b1, b2⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    exact ⟨b1.le, b2.le⟩
  · obtain ⟨b1, b2⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    rw [hval α hα x hx _ ⟨b1.le, b2.le⟩, hval α hα x hx v hv]
    exact ENNReal.ofReal_le_ofReal (hmin x _ _ v (hα _) (hα _) (lt_of_lt_of_le (hμpos x) hv.1))
  · have hterm : ∀ x ∈ univ.erase xstar,
        rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = ENNReal.ofReal (Pp x / Qq x) := by
      intro x hx
      have hx' := ne_of_mem_erase hx
      obtain ⟨b1, _⟩ := hVbt x hx' (α xstar) (α x) (hα _) (hα _)
      have hv' : 0 < u x := (hμpos x).trans b1
      rw [hrate xstar _ _ (hμpos _) hv', hrate x _ _ (hμpos _) hv',
        ENNReal.ofReal_div_of_pos (hQ x hx')]
    rw [sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
      (fun x hx => div_nonneg (hP x (ne_of_mem_erase hx)) (hQ x (ne_of_mem_erase hx)).le), hsum,
      ENNReal.ofReal_one]


