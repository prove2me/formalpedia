-- Prove2me | solution 1 for Noba2021.Bridges.rightGridDiscountedCashBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:39:57.675489+00:00
-- url     : https://prove2.me/submissions/a526ff69-eddd-4ff9-88de-179a98a8de0d

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q δ : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    (hmesh : ∀ n, (t (n+1):ℝ) ≤ (t n:ℝ)+δ) (N : ℕ) :
    let V := ∫⁻ s in Icc (0:ℝ) (t N:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure A)
    let G := ENNReal.ofReal (A 0) +
      ∑ n ∈ Finset.range N, ENNReal.ofReal (Real.exp (-q*(t (n+1):ℝ))) *
        ENNReal.ofReal (A (t (n+1))-A (t n))
    ENNReal.ofReal (Real.exp (-q*δ))*V ≤ G ∧ G ≤ V := by
  dsimp only
  obtain ⟨B,hB0,hBA,hμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm h0 hr
  let f (s : ℝ) := ENNReal.ofReal (Real.exp (-q*s))
  let C := ENNReal.ofReal (Real.exp (-q*δ))
  let V (n : ℕ) := ∫⁻ s in Icc (0:ℝ) (t n:ℝ), f s ∂(pathMeasure A)
  let κ (n : ℕ) := f (t (n+1):ℝ) * ENNReal.ofReal (A (t (n+1))-A (t n))
  let G (n : ℕ) := ENNReal.ofReal (A 0) + ∑ j ∈ Finset.range n, κ j
  change C * V N ≤ G N ∧ G N ≤ V N
  have hc : C ≤ 1 := by
    have hh := ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hq) hδ))
    simpa [C] using hh
  have hbase : V 0 = ENNReal.ofReal (A 0) := by
    have ha := Noba2021.Bridges.initialRegulatorAtom A hm h0 hr
    dsimp [V]
    rw [ht0,NNReal.coe_zero,Icc_self,lintegral_singleton]
    simp only [f,mul_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul,ha]
  have hsplit (n : ℕ) : V (n+1) = V n +
      ∫⁻ s in Ioc (t n:ℝ) (t (n+1):ℝ), f s ∂(pathMeasure A) := by
    have h := (ht (Nat.le_succ n) : t n ≤ t (n+1))
    have hie : Icc (0:ℝ) (t n:ℝ) ∪ Ioc (t n:ℝ) (t (n+1):ℝ) = Icc 0 (t (n+1):ℝ) :=
      Icc_union_Ioc_eq_Icc (t n).coe_nonneg (by exact_mod_cast h)
    unfold V
    rw [← hie]
    exact lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_gt h₂.1)
  have hIoc (n : ℕ) : pathMeasure A (Ioc (t n:ℝ) (t (n+1):ℝ)) =
      ENNReal.ofReal (A (t (n+1))-A (t n)) := by
    rw [← hμ,B.measure_Ioc,hBA,hBA]
  have hStep (n : ℕ) :
      C*(∫⁻ s in Ioc (t n:ℝ) (t (n+1):ℝ), f s ∂(pathMeasure A)) ≤ κ n ∧
      κ n ≤ ∫⁻ s in Ioc (t n:ℝ) (t (n+1):ℝ), f s ∂(pathMeasure A) := by
    let V₀ := (pathMeasure A).restrict (Ioc (t n:ℝ) (t (n+1):ℝ))
    have H : κ n = ∫⁻ _ : ℝ, f (t (n+1):ℝ) ∂V₀ := by
      rw [lintegral_const, Measure.restrict_apply_univ,hIoc]
    constructor
    · rw [H,← lintegral_const_mul C (by
        unfold f; exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id)))]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=pathMeasure A) measurableSet_Ioc] with s hs
      change C*f s ≤ f (t (n+1):ℝ)
      unfold C f
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hh : (t (n+1):ℝ) ≤ s+δ := (hmesh n).trans (add_le_add hs.1.le le_rfl)
      nlinarith [mul_nonneg hq (sub_nonneg.mpr hh)]
    · rw [H]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=pathMeasure A) measurableSet_Ioc] with s hs
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hs.2 (neg_nonpos.mpr hq)))
  induction N with
  | zero =>
    rw [hbase,show G 0 = ENNReal.ofReal (A 0) by simp [G]]
    exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (show (0:ℝ≥0∞) ≤ _ from bot_le),le_rfl⟩
  | succ n ih =>
    rw [hsplit,show G (n+1) = G n+κ n by unfold G; rw [Finset.sum_range_succ,add_assoc],mul_add]
    exact ⟨add_le_add ih.1 (hStep n).1,add_le_add ih.2 (hStep n).2⟩
