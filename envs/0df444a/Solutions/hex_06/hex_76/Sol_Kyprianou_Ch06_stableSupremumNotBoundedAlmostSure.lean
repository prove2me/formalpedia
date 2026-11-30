-- Prove2me | solution 1 for Kyprianou.Ch06.stableSupremumNotBoundedAlmostSure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:20:52.031467+00:00
-- url     : https://prove2.me/submissions/ca94687b-7008-4e70-8685-475f4899b66c

import Theorems.hex_eb.hex_9a.Thm_Kyprianou_Ch06_stablePositiveLaplaceMarginalScaling
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Stable scaling rules out an almost surely bounded all-time supremum. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha)) :
    P {w | BddAbove (range (fun t : NNReal => X t w))} ≠ 1 := by
  let A := {w : Omega | 1 < X 1 w}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (hX.1 1)
  have hA : P A ≠ 0 := by
    intro hz
    have hneg : ∀ᵐ w ∂P, X 1 w ≤ 1 := by
      rw [ae_iff]
      simpa only [not_le] using hz
    have hmgf := hStable 1 2 (by norm_num)
    simp only [NNReal.coe_one,one_mul] at hmgf
    have hi : Integrable (fun w => Real.exp (2 * X 1 w)) P :=
      Integrable.of_integral_ne_zero (by rw [hmgf]; exact Real.exp_ne_zero _)
    have hm := integral_mono_ae hi (integrable_const (Real.exp 2))
      (hneg.mono fun w hw => Real.exp_le_exp.mpr (by linarith))
    rw [hmgf] at hm
    simp at hm
    have hpow : (2 : ℝ) < 2^alpha := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) hAlpha.1
    exact (not_lt_of_ge hm) hpow
  have halpha : 0 < alpha := by linarith [hAlpha.1]
  let B (n : ℕ) := {w : Omega | ∀ t : NNReal, X t w ≤ (n : ℝ)}
  have hmono : Monotone B := by
    intro n m hnm w hw t
    exact (hw t).trans (Nat.cast_le.mpr hnm)
  have heq : {w : Omega | BddAbove (range (fun t : NNReal => X t w))} = ⋃ n, B n := by
    ext w
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨n,hn⟩ := exists_nat_ge a
      exact mem_iUnion.mpr ⟨n,fun t => (ha (mem_range_self t)).trans hn⟩
    · intro hw
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw
      exact ⟨n,by rintro _ ⟨t,rfl⟩;exact hn t⟩
  have hbound (n : ℕ) : P (B n) ≤ 1 - P A := by
    let c : ℝ := (n : ℝ)+1
    have hc : 0 < c := by positivity
    let t : NNReal := Real.toNNReal (c^alpha)
    have ht : 0 < t := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hc _)
    have htc : (t:ℝ) ^ (1/alpha) = c := by
      rw [show (t : ℝ) = c^alpha from Real.coe_toNNReal _ (Real.rpow_nonneg hc.le _),
        ← Real.rpow_mul hc.le,
        show alpha*(1/alpha)=1 by field_simp,Real.rpow_one]
    have hmap := stablePositiveLaplaceMarginalScaling P X alpha hAlpha hX hStable t ht
    have hBtail : P {w | (n:ℝ) < X t w} ≥ P A := by
      have hm : Measurable (fun w => ((t:ℝ)^(1/alpha))*X 1 w) :=
        measurable_const.mul (hX.1 1)
      have he := congrArg (fun Q : Measure ℝ => Q (Ioi (n:ℝ))) hmap
      rw [Measure.map_apply (hX.1 t) measurableSet_Ioi,
        Measure.map_apply hm measurableSet_Ioi] at he
      change P {w | (n:ℝ) < X t w} =
        P {w | (n:ℝ) < ((t:ℝ)^(1/alpha))*X 1 w} at he
      rw [he]
      apply measure_mono
      intro w hw
      change 1 < X 1 w at hw
      change (n:ℝ) < ((t:ℝ)^(1/alpha))*X 1 w
      rw [htc]
      calc
        (n:ℝ) < c := by dsimp [c];linarith
        _ = c*1 := by ring
        _ < c*X 1 w := mul_lt_mul_of_pos_left hw hc
    let E := {w | (n:ℝ) < X t w}
    have hEm : MeasurableSet E := measurableSet_lt measurable_const (hX.1 t)
    calc
      P (B n) ≤ P Eᶜ := by
        apply measure_mono
        intro w hw
        exact not_lt_of_ge (hw t)
      _ = 1 - P E := by rw [measure_compl hEm (measure_ne_top P _),measure_univ]
      _ ≤ 1 - P A := tsub_le_tsub_left hBtail _
  have hlt : 1 - P A < 1 := by
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hA
  rw [heq,hmono.measure_iUnion]
  exact ne_of_lt ((iSup_le hbound).trans_lt hlt)
