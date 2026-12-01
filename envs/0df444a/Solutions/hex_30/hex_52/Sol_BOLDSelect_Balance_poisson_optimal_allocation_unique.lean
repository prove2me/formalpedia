-- Prove2me | solution 1 for BOLDSelect.Balance.poisson_optimal_allocation_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:03:21.335357+00:00
-- url     : https://prove2.me/submissions/67a66c15-6315-4bb6-ac19-ac499a6b42fd

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Theorems.hex_9e.hex_d3.Thm_BOLDSelect_Balance_optimal_allocation_unique_of_concave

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

lemma p16_min_strict (A B p q v : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q)
    (hv : 0 < v) (hne : v ≠ Real.exp ((A * Real.log p + B * Real.log q) / (A + B))) :
    A * (Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) *
        Real.log (Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) / p) -
        Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) + p) +
      B * (Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) *
        Real.log (Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) / q) -
        Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) + q) <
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
  have h6 := p8_psi_pos v v0 hv hv00 hne
  rw [h5] at h6
  rw [h1, h2, h3, h4]
  have e : A * (v * (Real.log v - Real.log p) - v + p) + B * (v * (Real.log v - Real.log q) - v + q) -
      (A * (v0 * (Real.log v0 - Real.log p) - v0 + p) + B * (v0 * (Real.log v0 - Real.log q) - v0 + q))
      = (A + B) * (v * (Real.log v - Real.log v0) - v + v0) := by
    linear_combination (v - v0) * hl0
  nlinarith [mul_pos hAB h6]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (α β : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1) (hne : ∃ x, x ≠ xstar)
    (hoptα : ∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (δ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (δ y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)))
    (hoptβ : ∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (δ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (δ y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β x) * rateE Fam x v (μ x))) :
    α = β := by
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
  -- the three structural properties
  have hloc : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → γ' w = γ w →
      G γ' w = G γ w := by
    intro γ γ' w _ h1 h2; simp only [hG, h1, h2]
  have hmono : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → 0 < γ xstar →
      0 < γ w → γ w < γ' w → G γ w < G γ' w := by
    intro γ γ' w hw h0 ha ht htt
    simp only [hG, h0]
    set a := γ xstar; set t := γ w; set t' := γ' w
    have ht' : 0 < t' := ht.trans htt
    obtain ⟨b1, b2⟩ := hVbt w hw a t' ha ht'
    have hv' : 0 < V w a t' := (hμpos w).trans b1
    refine lt_of_le_of_lt (hmin w a t _ ha ht hv') ?_
    have hs := p8_psi_pos (V w a t') (μ w) hv' (hμpos w) b1.ne'
    simp only [hF]
    nlinarith [mul_pos (sub_pos.2 htt) hs]
  have hcont : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar →
      ContinuousAt (fun t => G (Function.update γ w t) w) (γ w) := by
    intro γ hγ w hw
    have hfun : (fun t => G (Function.update γ w t) w) =
        fun t => F w (γ xstar) t (V w (γ xstar) t) := by
      funext t; simp only [hG, Function.update_self, Function.update_of_ne (Ne.symm hw)]
    rw [hfun]
    have hd : γ xstar + γ w ≠ 0 := by have := hγ xstar; have := hγ w; positivity
    have hVc : ContinuousAt (fun t => V w (γ xstar) t) (γ w) := by
      simp only [hV]
      exact (ContinuousAt.div (by fun_prop) (by fun_prop) hd).rexp
    obtain ⟨b1, b2⟩ := hVbt w hw (γ xstar) (γ w) (hγ _) (hγ _)
    have hv0 : 0 < V w (γ xstar) (γ w) := (hμpos w).trans b1
    have l1 : ContinuousAt (fun t => Real.log (V w (γ xstar) t / μ xstar)) (γ w) :=
      (hVc.div_const _).log (div_pos hv0 (hμpos _)).ne'
    have l2 : ContinuousAt (fun t => Real.log (V w (γ xstar) t / μ w)) (γ w) :=
      (hVc.div_const _).log (div_pos hv0 (hμpos _)).ne'
    simp only [hF]
    exact (continuousAt_const.mul (((hVc.mul l1).sub hVc).add continuousAt_const)).add
      (continuousAt_id.mul (((hVc.mul l2).sub hVc).add continuousAt_const))
  obtain ⟨x1, hx1⟩ := hne
  have transfer : ∀ α0 : Fin M → ℝ, (∀ x, 0 < α0 x) →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → ∀ x, x ≠ xstar →
        ∃ y, y ≠ xstar ∧
          (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (δ xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (δ y) * rateE Fam y v (μ y)) ≤
          (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α0 xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α0 x) * rateE Fam x v (μ x))) →
      ∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → ∃ y, y ≠ xstar ∧
        ∀ x, x ≠ xstar → G δ y ≤ G α0 x := by
    intro α0 hα0 hopt δ hδ hδ1
    have hS : (univ.erase xstar).Nonempty := ⟨x1, mem_erase.2 ⟨hx1, mem_univ x1⟩⟩
    obtain ⟨x0, hx0S, hx0⟩ := exists_min_image (univ.erase xstar) (G α0) hS
    have hx0n := ne_of_mem_erase hx0S
    obtain ⟨y, hy, hle⟩ := hopt δ hδ hδ1 x0 hx0n
    refine ⟨y, hy, fun x hx => ?_⟩
    rw [hinf δ hδ y hy, hinf α0 hα0 x0 hx0n] at hle
    have hG0 : 0 ≤ G α0 x0 := hFnn _ _ _ _ (hα0 _).le (hα0 _).le
      ((hμpos x0).trans (hVbt x0 hx0n _ _ (hα0 _) (hα0 _)).1)
    exact ((ENNReal.ofReal_le_ofReal_iff hG0).1 hle).trans (hx0 x (mem_erase.2 ⟨hx, mem_univ x⟩))
  have hminS : ∀ w a t v, 0 < a → 0 < t → 0 < v → v ≠ V w a t → F w a t (V w a t) < F w a t v := by
    intro w a t v ha ht hv hne
    have := p16_min_strict a t (μ xstar) (μ w) v ha ht (hμpos _) (hμpos _) hv hne
    simpa only [hF, hV] using this
  have hratio : ∀ w, w ≠ xstar → ∀ a1 t1 a2 t2 : ℝ, 0 < a1 → 0 < t1 → 0 < a2 → 0 < t2 →
      V w a1 t1 = V w a2 t2 → t1 * a2 = t2 * a1 := by
    intro w hw a1 t1 a2 t2 ha1 ht1 ha2 ht2 h
    simp only [hV] at h
    have h2 := Real.exp_injective h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    have hl : Real.log (μ w) < Real.log (μ xstar) := Real.log_lt_log (hμpos w) (hxstar w hw)
    have h0 : (Real.log (μ xstar) - Real.log (μ w)) * (a1 * t2 - a2 * t1) = 0 := by
      linear_combination h2
    have := (mul_eq_zero.1 h0).resolve_left (by linarith)
    linarith
  have hmid : ∀ α0 β0 : Fin M → ℝ, (∀ z, 0 < α0 z) → (∀ z, 0 < β0 z) → ∀ w, w ≠ xstar →
      (G α0 w + G β0 w) / 2 ≤ G (fun z => (α0 z + β0 z) / 2) w ∧
      ((G α0 w + G β0 w) / 2 = G (fun z => (α0 z + β0 z) / 2) w →
        α0 w * β0 xstar = β0 w * α0 xstar) := by
    intro α0 β0 hα0 hβ0 w hw
    have ha1 := hα0 xstar; have ht1 := hα0 w; have ha2 := hβ0 xstar; have ht2 := hβ0 w
    have ham : 0 < (α0 xstar + β0 xstar) / 2 := by linarith
    have htm : 0 < (α0 w + β0 w) / 2 := by linarith
    set Vm := V w ((α0 xstar + β0 xstar) / 2) ((α0 w + β0 w) / 2) with hVm
    have hVm0 : 0 < Vm := (hμpos w).trans (hVbt w hw _ _ ham htm).1
    have hGm : G (fun z => (α0 z + β0 z) / 2) w =
        (F w (α0 xstar) (α0 w) Vm + F w (β0 xstar) (β0 w) Vm) / 2 := by
      simp only [hG, hF]; ring
    have hGa : G α0 w = F w (α0 xstar) (α0 w) (V w (α0 xstar) (α0 w)) := rfl
    have hGb : G β0 w = F w (β0 xstar) (β0 w) (V w (β0 xstar) (β0 w)) := rfl
    have m1 := hmin w _ _ Vm ha1 ht1 hVm0
    have m2 := hmin w _ _ Vm ha2 ht2 hVm0
    refine ⟨by rw [hGm, hGa, hGb]; linarith, fun heq => ?_⟩
    rw [hGm, hGa, hGb] at heq
    have e1 : Vm = V w (α0 xstar) (α0 w) := by
      by_contra hne
      have := hminS w _ _ Vm ha1 ht1 hVm0 hne
      linarith
    have e2 : Vm = V w (β0 xstar) (β0 w) := by
      by_contra hne
      have := hminS w _ _ Vm ha2 ht2 hVm0 hne
      linarith
    exact hratio w hw _ _ _ _ ha1 ht1 ha2 ht2 (e1.symm.trans e2)
  exact optimal_allocation_unique_of_concave G xstar hloc hmono hcont hmid α β hα hα1 hβ hβ1
    (transfer α hα hoptα) (transfer β hβ hoptβ)


