-- Prove2me | solution 1 for YangMills.SpectralAudit.noLowMass_of_seq_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:50:44.574405+00:00
-- url     : https://prove2.me/submissions/edefd417-8cfb-4bf6-86e1-ab7c8e41d82e

import Definitions.hex_26.hex_ac.Def_SpectralLaplaceCore_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit

namespace YangMills.SpectralAudit

namespace YangMills.SpectralAudit

/-- A positive lower exponential envelope is incompatible with a uniform
sequential upper bound at a strictly faster rate. Only eventual lower bounds
are needed, so finitely many negative initial observation times are harmless. -/
theorem not_eventually_lower_envelope_of_seq_bound
    {c : ℝ → ℝ} {m b A C : ℝ} {s : ℕ → ℝ}
    (hbm : b < m) (hA : 0 < A) (hs : Tendsto s atTop atTop)
    (hlower : ∀ᶠ k in atTop, A * Real.exp (-b * s k) ≤ c (s k))
    (hupper : ∀ k, c (s k) ≤ C * Real.exp (-m * s k)) : False := by
  have hbound : ∀ᶠ k in atTop, A ≤ C * Real.exp ((b - m) * s k) := by
    filter_upwards [hlower] with k hk
    refine le_of_mul_le_mul_right (a := Real.exp (-b * s k)) ?_ (Real.exp_pos _)
    calc
      A * Real.exp (-b * s k) ≤ c (s k) := hk
      _ ≤ C * Real.exp (-m * s k) := hupper k
      _ = (C * Real.exp ((b - m) * s k)) * Real.exp (-b * s k) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have harg : Tendsto (fun k => (b - m) * s k) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (sub_neg.mpr hbm)).mpr hs
  have hlim : Tendsto (fun k => C * Real.exp ((b - m) * s k)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
  have : A ≤ 0 := ge_of_tendsto hlim hbound
  linarith
end YangMills.SpectralAudit

namespace YangMills.SpectralAudit

/-- Positive mass on a closed interval strictly below `m` contradicts one
constant and one unbounded sequence of exponential diagonal bounds. -/
theorem measure_Icc_eq_zero_of_seq_bound {ν : Measure ℝ} [IsFiniteMeasure ν]
    {m b C : ℝ} {s : ℕ → ℝ} (hν : ν (Iio 0) = 0)
    (hbm : b < m) (hs : Tendsto s atTop atTop)
    (hupper : ∀ k, diagonalLaplace ν (s k) ≤ C * Real.exp (-m * s k))
    (a : ℝ) : ν (Icc a b) = 0 := by
  by_contra hmass
  have hA : 0 < (ν (Icc a b)).toReal :=
    ENNReal.toReal_pos hmass (measure_ne_top _ _)
  have hst : ∀ᶠ k in atTop, 0 ≤ s k := hs.eventually_ge_atTop 0
  have hlower : ∀ᶠ k in atTop,
      (ν (Icc a b)).toReal * Real.exp (-b * s k) ≤ diagonalLaplace ν (s k) := by
    filter_upwards [hst] with k hk
    simpa only [neg_mul, mul_comm b (s k)] using
      (diagonalLaplace_Icc_lower (ν := ν) (t := s k) (b := b) hk hν a)
  exact not_eventually_lower_envelope_of_seq_bound hbm hA hs hlower hupper
end YangMills.SpectralAudit

namespace YangMills.SpectralAudit

/-- The symmetric compact-interval exhaustion of `(0,m)` used below. -/
theorem iUnion_Icc_div_sub (m : ℝ) (hm : 0 < m) :
    (⋃ n : ℕ, Icc (m / ((n : ℝ) + 2)) (m - m / ((n : ℝ) + 2))) = Ioo 0 m := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hax, hxb⟩ := mem_iUnion.mp hx
    have hden : 0 < (n : ℝ) + 2 := by positivity
    have ha : 0 < m / ((n : ℝ) + 2) := div_pos hm hden
    exact mem_Ioo.mpr ⟨ha.trans_le hax, hxb.trans_lt (sub_lt_self m ha)⟩
  · intro hx
    have hxm : 0 < x / m := div_pos hx.1 hm
    have hmxm : 0 < (m - x) / m := div_pos (sub_pos.mpr hx.2) hm
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hxm hmxm)
    have hrecip : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by norm_num)
    have hn' : 1 / ((n : ℝ) + 2) < min (x / m) ((m - x) / m) :=
      hrecip.trans_lt hn
    have hnx : 1 / ((n : ℝ) + 2) < x / m := (lt_min_iff.mp hn').1
    have hnm : 1 / ((n : ℝ) + 2) < (m - x) / m := (lt_min_iff.mp hn').2
    have hdivx : m / ((n : ℝ) + 2) < x := by
      calc
        m / ((n : ℝ) + 2) = m * (1 / ((n : ℝ) + 2)) := by ring
        _ < m * (x / m) := mul_lt_mul_of_pos_left hnx hm
        _ = x := by field_simp
    have hdivm : m / ((n : ℝ) + 2) < m - x := by
      calc
        m / ((n : ℝ) + 2) = m * (1 / ((n : ℝ) + 2)) := by ring
        _ < m * ((m - x) / m) := mul_lt_mul_of_pos_left hnm hm
        _ = m - x := by field_simp
    exact mem_iUnion.mpr ⟨n, hdivx.le, by linarith⟩
end YangMills.SpectralAudit

end YangMills.SpectralAudit

open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit

theorem solution (ν : Measure ℝ) [IsFiniteMeasure ν]
    (m : ℝ) (hm : 0 < m) (hν : ν (Iio 0) = 0)
    (hbound : ∃ C : ℝ, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      ∀ k, diagonalLaplace ν (s k) ≤ C * Real.exp (-m * s k)) :
    ν (Ioo 0 m) = 0 := by
  obtain ⟨C, s, hs, hupper⟩ := hbound
  rw [← iUnion_Icc_div_sub m hm]
  apply measure_iUnion_null
  intro n
  exact measure_Icc_eq_zero_of_seq_bound hν
    (sub_lt_self m (div_pos hm (by positivity))) hs hupper _
