-- Prove2me | solution 1 for Loeffen2008.Bridges.compactVerificationCutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:57:02.675121+00:00
-- url     : https://prove2.me/submissions/a6c3f134-7ae0-4d55-a5f3-efa021222073

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (v : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (n : ℕ∞) (hv : ContDiffOn ℝ n v (Ioi 0)) (hnonneg : ∀ t : ℝ, 0 ≤ v t) :
    ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧
      (∀ t, 0 ≤ f t ∧ f t ≤ v t) ∧
      (∀ t ≤ a/4, f t = 0) ∧ (∀ t ≥ b+2, f t = 0) ∧
      (∀ t ∈ Icc a b, f =ᶠ[𝓝 t] v) := by
  let L : ℝ → ℝ := fun t => Real.smoothTransition ((t-a/4)/(a/4))
  let R : ℝ → ℝ := fun t => Real.smoothTransition (b+2-t)
  let f : ℝ → ℝ := fun t => L t * R t * v t
  have hn : 0 < a/4 := by positivity
  have hL : ContDiff ℝ n L := by
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hR : ContDiff ℝ n R := by
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hF0 (t : ℝ) (ht : t ≤ a/4) : f t = 0 := by
    have H : L t = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) hn.le)
    simp [f,H]
  refine ⟨f,contDiff_iff_contDiffAt.mpr ?_,?_,hF0,?_,?_⟩
  · intro t
    by_cases h : 0 < t
    · exact (hL.contDiffAt.mul hR.contDiffAt).mul (hv.contDiffAt (Ioi_mem_nhds h))
    · have hloc : f =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
        filter_upwards [Iio_mem_nhds (show t < a/4 from (le_of_not_gt h).trans_lt hn)] with z hz
        exact hF0 z hz.le
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq hloc
  · intro t
    have L0 : 0 ≤ L t := Real.smoothTransition.nonneg _
    have L1 : L t ≤ 1 := Real.smoothTransition.le_one _
    have R0 : 0 ≤ R t := Real.smoothTransition.nonneg _
    have R1 : R t ≤ 1 := Real.smoothTransition.le_one _
    refine ⟨mul_nonneg (mul_nonneg L0 R0) (hnonneg t),?_⟩
    exact mul_le_of_le_one_left (hnonneg t) (mul_le_one₀ L1 R0 R1)
  · intro t ht
    have H : R t = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
    simp [f,H]
  · intro t ht
    filter_upwards [Ioo_mem_nhds (show a/2 < t from (half_lt_self ha).trans_le ht.1)
        (lt_of_le_of_lt ht.2 (lt_add_one b))] with z hz
    have HL : L z = 1 := Real.smoothTransition.one_of_one_le ((le_div_iff₀ hn).2 (by linarith [hz.1]))
    have HR : R z = 1 := Real.smoothTransition.one_of_one_le (by linarith [hz.2])
    simp [f,HL,HR]
