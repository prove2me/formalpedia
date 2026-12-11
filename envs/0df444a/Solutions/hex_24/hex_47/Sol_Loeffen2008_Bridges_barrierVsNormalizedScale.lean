-- Prove2me | solution 1 for Loeffen2008.Bridges.barrierVsNormalizedScale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:28:12.024422+00:00
-- url     : https://prove2.me/submissions/ddb73bd7-d2e0-478a-9d19-acf90413a482

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (a x : ℝ)
    (ha0 : 0 ≤ a) (hax : a < x)
    (hWzero : ∀ z < 0, W z = 0)
    (hWcont : ContinuousOn W (Ici 0)) (hWmono : MonotoneOn W (Ici 0))
    (hWdiff : DifferentiableOn ℝ W (Ioi 0))
    (hdx : 0 < deriv W x)
    (hda : 0 < a → 0 < deriv W a ∧ deriv W a ≤ deriv W x)
    (hd : ∀ z ∈ Ioo a x, deriv W z ≤ deriv W x)
    (hzero : W 0 / deriv W x ≤ divE (W 0) (scaleDeriv W a)) :
    let H : ℝ → ℝ := fun z => barrierValue W a z - W z / deriv W x
    0 ≤ H x ∧ ∀ z ≤ x, H z ≤ H x := by
  dsimp only
  let d := deriv W x
  let H : ℝ → ℝ := fun z => barrierValue W a z - W z / d
  let K : ℝ → ℝ := fun z => z - a + divE (W a) (scaleDeriv W a) - W z / d
  have E (z : ℝ) (hz : z ∈ Icc a x) : H z = K z := by
    rcases eq_or_lt_of_le hz.1 with h | h
    · subst z
      simp [H,K,barrierValue,not_lt_of_ge ha0]
    · simp [H,K,barrierValue,not_lt_of_ge (ha0.trans h.le),not_le_of_gt h]
  have hKd (z : ℝ) (hz : z ∈ Ioo a x) : HasDerivAt K (1-deriv W z/d) z := by
    have hz0 : 0 < z := ha0.trans_lt hz.1
    have hWz := (hWdiff z hz0).differentiableAt (Ioi_mem_nhds hz0)
    have hForm : K = ((fun t : ℝ => id t - a + divE (W a) (scaleDeriv W a)) -
        (fun t => W t / d)) := rfl
    rw [hForm]
    exact (((hasDerivAt_id z).sub_const a).add_const (divE (W a) (scaleDeriv W a))).sub
      (hWz.hasDerivAt.div_const d)
  have hK : MonotoneOn K (Icc a x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a x)
    · exact ((continuousOn_id.sub continuousOn_const).add continuousOn_const).sub
        ((hWcont.mono (fun _ hz => ha0.trans hz.1)).div_const _)
    · intro z hz
      rw [interior_Icc] at hz
      exact (hKd z hz).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hKd z hz).deriv, sub_nonneg]
      exact (div_le_iff₀ hdx).mpr (by simpa [d] using hd z hz)
  have hUpper : MonotoneOn H (Icc a x) := fun z hz z' hz' h =>
    (E z hz).trans_le ((hK hz hz' h).trans_eq (E z' hz').symm)
  have hLower : MonotoneOn H (Icc 0 a) := by
    intro u hu v hv huv
    rcases eq_or_lt_of_le ha0 with h | h
    · have he : u = v := by
        have h1 := hu.1
        have h2 := hv.2
        linarith
      rw [he]
    · obtain ⟨hp, hle⟩ := hda h
      have hh (z : ℝ) (hz : z ∈ Icc 0 a) :
          H z = (1/deriv W a - 1/d) * W z := by
        simp [H,barrierValue,not_lt_of_ge hz.1,hz.2,divE,scaleDeriv,h.ne']
        ring
      rw [hh u hu, hh v hv]
      exact mul_le_mul_of_nonneg_left (hWmono hu.1 hv.1 huv)
        (sub_nonneg.mpr (one_div_le_one_div_of_le hp hle))
  have haI : a ∈ Icc a x := ⟨le_rfl,hax.le⟩
  have hxI : x ∈ Icc a x := ⟨hax.le,le_rfl⟩
  have hHa : H a ≤ H x := hUpper haI hxI hax.le
  have h0 : 0 ≤ H 0 := by
    simpa [H,barrierValue,ha0,sub_nonneg] using hzero
  have hHx : 0 ≤ H x :=
    h0.trans ((hLower ⟨le_rfl,ha0⟩ ⟨ha0,le_rfl⟩ ha0).trans hHa)
  refine ⟨hHx,?_⟩
  intro z hz
  change H z ≤ H x
  by_cases hn : z < 0
  · have hh : H z = 0 := by simp [H,barrierValue,hn,hWzero z hn]
    rw [hh]
    exact hHx
  · by_cases hza : z ≤ a
    · exact (hLower ⟨le_of_not_gt hn,hza⟩ ⟨ha0,le_rfl⟩ hza).trans hHa
    · exact hUpper ⟨le_of_not_ge hza,hz⟩ hxI hz
