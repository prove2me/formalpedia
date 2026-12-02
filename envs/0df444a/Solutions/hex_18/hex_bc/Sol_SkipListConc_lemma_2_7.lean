-- Prove2me | solution 1 for SkipListConc.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:30:25.350155+00:00
-- url     : https://prove2.me/submissions/fce8a6a9-14e7-489a-af93-e0510361c671

import Mathlib
import Definitions.hex_b1.hex_c8.Def_SennottDP_ResidualLife_Distributions

section
open MeasureTheory

namespace SkipListConc.Dev.L27

lemma one_div_le_exp (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/2) : 1 ≤ (1 - t) * Real.exp (2*t) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 2*t) (by linarith)
  have : 0 ≤ t * (1 - 2*t^2) := mul_nonneg h0 (by nlinarith)
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) (sub_nonneg.2 h)]


lemma geom_sum (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑' k : ℕ, ENNReal.ofReal (q * (1 - q) ^ k) = 1 := by
  have hs : Summable (fun k : ℕ => q * (1 - q) ^ k) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left q
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one (by linarith) (by linarith)]
  have : q * (1 - (1 - q))⁻¹ = 1 := by rw [sub_sub_cancel]; exact mul_inv_cancel₀ hq0.ne'
  rw [this]; simp

lemma real_bound (q lam : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (h0 : 0 ≤ lam) (h1 : lam ≤ q / 2) :
    ∃ S : ℝ, HasSum (fun k : ℕ => q * (1 - q) ^ k * Real.exp (lam * ((k+1 : ℕ) : ℝ))) S ∧
      S ≤ Real.exp (2 * lam / q) := by
  set E := Real.exp lam with hE
  have hEp : 0 < E := Real.exp_pos _
  have hexp : (1 - lam) * E ≤ 1 := by
    have := Real.add_one_le_exp (-lam)
    rw [Real.exp_neg] at this
    have h2 : 1 - lam ≤ E⁻¹ := by linarith
    calc (1 - lam) * E ≤ E⁻¹ * E := by gcongr
      _ = 1 := inv_mul_cancel₀ hEp.ne'
  have ha : (1 - q) * E < 1 := by nlinarith
  have ha0 : 0 ≤ (1 - q) * E := mul_nonneg (by linarith) hEp.le
  have hg := (hasSum_geometric_of_lt_one ha0 ha).mul_left (q * E)
  refine ⟨q * E * (1 - (1 - q) * E)⁻¹, ?_, ?_⟩
  · have hfun : (fun k : ℕ => q * (1 - q) ^ k * Real.exp (lam * ((k+1 : ℕ) : ℝ))) =
        fun k : ℕ => q * E * ((1 - q) * E) ^ k := by
      funext k
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, ← hE]
      have : Real.exp (lam * (k:ℝ)) = E ^ k := by
        rw [hE, ← Real.exp_nat_mul]; ring_nf
      rw [this, mul_pow]; ring
    rw [hfun]; exact hg
  · set t := lam / q with ht
    have ht0 : 0 ≤ t := div_nonneg h0 hq0.le
    have ht1 : t ≤ 1/2 := by rw [ht, div_le_iff₀ hq0]; linarith
    have hden : E * (q - lam) ≤ 1 - (1 - q) * E := by nlinarith
    have hpos : 0 < E * (q - lam) := mul_pos hEp (by linarith)
    have h2 : q * E * (1 - (1 - q) * E)⁻¹ ≤ q * E * (E * (q - lam))⁻¹ := by
      gcongr
    have h3 : q * E * (E * (q - lam))⁻¹ = (1 - t)⁻¹ := by
      rw [ht]; field_simp
    have h4 := one_div_le_exp t ht0 ht1
    have h5 : 2 * lam / q = 2 * t := by rw [ht]; ring
    rw [h5]
    refine h2.trans (h3.le.trans ?_)
    have : 0 < 1 - t := by linarith
    rw [inv_le_iff_one_le_mul₀ this]
    linarith

end SkipListConc.Dev.L27

namespace SkipListConc

theorem chk_lemma_2_7 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (G : Ω → ℕ) (hG : Measurable G)
    (hlaw : ∀ m : ℕ, 1 ≤ m → P {ω | G ω = m} = SennottDP.ResidualLife.geomTrials q m)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ q / 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (G ω : ℝ))) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * lam / q)) := by
  set Q : Measure ℕ := P.map G with hQ
  have hQs : ∀ m : ℕ, Q {m} = P {ω | G ω = m} := by
    intro m
    rw [hQ, Measure.map_apply hG (measurableSet_singleton m)]; rfl
  have hQk : ∀ k : ℕ, Q {k+1} = ENNReal.ofReal (q * (1 - q) ^ k) := by
    intro k
    rw [hQs, hlaw (k+1) (by omega)]
    simp [SennottDP.ResidualLife.geomTrials]
  have hQprob : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hG.aemeasurable
  clear_value Q
  have htot : ∑' m : ℕ, Q {m} = 1 := by
    have := lintegral_countable' (μ := Q) (fun _ => (1 : ENNReal))
    simpa using this.symm
  have h0 : Q {0} = 0 := by
    rw [tsum_eq_zero_add' ENNReal.summable] at htot
    simp only [hQk] at htot
    rw [Dev.L27.geom_sum q hq0 hq1] at htot
    have : Q {0} + 1 = 1 := by simpa using htot
    simpa using this
  rw [← lintegral_map (f := fun g : ℕ => ENNReal.ofReal (Real.exp (lam * (g : ℝ))))
    (by fun_prop) hG, ← hQ, lintegral_countable',
    tsum_eq_zero_add' ENNReal.summable, h0]
  simp only [hQk, mul_zero, zero_add]
  obtain ⟨S, hS, hSle⟩ := Dev.L27.real_bound q lam hq0 hq1 hlam0 hlam1
  have hnn : ∀ k : ℕ, 0 ≤ q * (1 - q) ^ k * Real.exp (lam * ((k+1 : ℕ) : ℝ)) :=
    fun k => by
      have : 0 ≤ 1 - q := by linarith
      positivity
  calc ∑' k : ℕ, ENNReal.ofReal (Real.exp (lam * ((k+1 : ℕ) : ℝ))) *
        ENNReal.ofReal (q * (1 - q) ^ k)
      = ∑' k : ℕ, ENNReal.ofReal (q * (1 - q) ^ k * Real.exp (lam * ((k+1 : ℕ) : ℝ))) := by
        congr 1; funext k
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    _ = ENNReal.ofReal S := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hS.summable, hS.tsum_eq]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hSle

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_2_7 := @SkipListConc.chk_lemma_2_7
