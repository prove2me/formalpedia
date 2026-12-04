-- Prove2me | solution 1 for unitCramerExponentialMomentAtAllLevyTimesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:14:42.602663+00:00
-- url     : https://prove2.me/submissions/8471fe46-e925-49ca-9d77-1f21f585b2a2

import Mathlib
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_93.hex_0d.Thm_Kyprianou_Ch03_stableLevyExtendedMomentMulV1
import Theorems.hex_b0.hex_86.Thm_Kyprianou_Ch03_stableLevyLogMomentTimeScalingV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (ν : ℝ) (hOne : (∫ w, Real.exp (ν * X 1 w) ∂P) = 1) :
    ∀ t : NNReal, Integrable (fun w => Real.exp (ν * X t w)) P ∧
      (∫ w, Real.exp (ν * X t w) ∂P) = 1 := by
  obtain ⟨Y,hY,hYm,hEq⟩ := Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 P X hX
  let f (t : NNReal) (w : Ω) := Real.exp (ν * Y t w)
  let m (t : NNReal) := ∫⁻ w, ENNReal.ofReal (f t w) ∂P
  have hE (t : NNReal) : f t =ᵐ[P] (fun w => Real.exp (ν * X t w)) :=
    hEq.mono fun w hw => by simp only [f,hw t]
  have hOneY : (∫ w, f 1 w ∂P) = 1 := (integral_congr_ae (hE 1)).trans hOne
  have hi1 : Integrable (f 1) P := by
    by_contra h
    rw [integral_undef h] at hOneY
    exact zero_ne_one hOneY
  have hnn (t : NNReal) : 0 ≤ᵐ[P] f t := Eventually.of_forall fun w => Real.exp_nonneg _
  have hm1 : m 1 = 1 := by
    unfold m
    rw [← ofReal_integral_eq_lintegral_ofReal hi1 (hnn 1),hOneY,ENNReal.ofReal_one]
  have hmul (s t : NNReal) : m (s+t) = m s * m t :=
    Kyprianou.Ch03.stableLevyExtendedMomentMulV1 Y hY ν s t
  have hnat : ∀ n : ℕ, m (n : NNReal) = 1 := by
    intro n
    induction n with
    | zero => have h := hmul 0 1; simpa [hm1] using h.symm
    | succ n ih => rw [Nat.cast_succ,hmul,ih,hm1,one_mul]
  have hb (t : NNReal) : m t ≠ 0 ∧ m t ≠ ⊤ := by
    obtain ⟨n,hn⟩ := exists_nat_ge t
    have hp : m t * m ((n:NNReal)-t) = 1 := by
      rw [← hmul,add_tsub_cancel_of_le hn,hnat]
    have hx : m ((n:NNReal)-t) ≠ 0 := fun hx => by simp [hx] at hp
    exact ⟨fun hz => by simp [hz] at hp, fun hz => by simp [hz,hx] at hp⟩
  have hi (t : NNReal) : Integrable (f t) P :=
    ⟨((measurable_const.mul (hYm t)).exp).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hnn t)).mpr (lt_top_iff_ne_top.mpr (hb t).2)⟩
  intro t
  have hPos : 0 < ∫ w, f t w ∂P := by
    apply ENNReal.ofReal_pos.mp
    rw [ofReal_integral_eq_lintegral_ofReal (hi t) (hnn t)]
    exact (hb t).1.bot_lt
  have hl : Real.log (∫ w, f t w ∂P) = (t:ℝ)*Real.log (∫ w, f 1 w ∂P) :=
    Kyprianou.Ch03.stableLevyLogMomentTimeScalingV1 P Y hY ν hi t
  simp only [hOneY,Real.log_one,mul_zero] at hl
  have hr : (∫ w, f t w ∂P) = 1 := by
    rw [← Real.exp_log hPos,hl,Real.exp_zero]
  exact ⟨(hi t).congr (hE t), (integral_congr_ae (hE t)).symm.trans hr⟩
