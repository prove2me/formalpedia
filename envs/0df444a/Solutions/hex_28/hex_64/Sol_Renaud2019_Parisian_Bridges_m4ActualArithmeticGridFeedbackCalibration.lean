-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ActualArithmeticGridFeedbackCalibration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:54:52.707853+00:00
-- url     : https://prove2.me/submissions/a7eee4b7-3964-4b8e-b9cc-c86d098c7d1b

import Theorems.hex_c7.hex_40.Thm_Renaud2019_Parisian_Bridges_m4ArbitraryHistoryBellmanEpsilonLower
import Theorems.hex_55.hex_ea.Thm_Renaud2019_Parisian_Bridges_m4RightContinuousStoppedSampling
import Theorems.hex_10.hex_ec.Thm_Renaud2019_Parisian_Bridges_m4ActualPolicyProgressiveDiscount
import Theorems.hex_05.hex_f7.Thm_Renaud2019_Parisian_Bridges_m4SingleStepKillingKernel
import Theorems.hex_87.hex_56.Thm_Renaud2019_Parisian_Bridges_m4ArithmeticGridReserveLocal
import Theorems.hex_14.hex_e7.Thm_Renaud2019_Parisian_Bridges_m4NoDividendGridIntervalDiscount
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.Arithmetic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators Classical
noncomputable section
set_option autoImplicit false

/-- Exact lower calibration for a finite feedback strategy taking
ε-maximising actions in the true Parisian one-interval Bellman kernel. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x p q : ℝ) (hp : 0 ≤ p) (h : ℝ≥0) (hh : 0 < h)
    (n : ℕ) (s : Ω → ℝ≥0) (E : Set Ω)
    (hS : ∀ i : ℕ, IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)))
    (hE : ∀ i, MeasurableSet[(hS i).measurableSpace] E)
    (d : Fin n → Ω → ℝ) (hd : ∀ i : Fin n, Measurable[(hS i).measurableSpace] (d i))
    (V : ℕ → ℝ → ℝ≥0∞) (hV : ∀ i, Measurable (V i) ∧ Monotone (V i))
    (hq : 0 ≤ q) (ε : ℝ≥0∞) (hTerm : ∀ z, V n z = 0)
    (hBell : ∀ i : Fin n, ∀ ω, V i (x+L.X (s ω+(i:ℝ≥0)*h) ω-
      (∑ j : Fin n, if (j:ℕ) < (i:ℕ) then d j ω else 0)) ≤
      ENNReal.ofReal (d i ω) + (∫⁻ ξ, ENNReal.ofReal (Real.exp
        (-q*(h:ℝ)-p*(negativeOccupation (fun t η => x+L.X (s ω+(i:ℝ≥0)*h) ω-
          (∑ j : Fin n, if (j:ℕ) < (i:ℕ) then d j ω else 0)-d i ω+L.X t η) h ξ).toReal)) *
          V ((i:ℕ)+1) (x+L.X (s ω+(i:ℝ≥0)*h) ω-
            (∑ j : Fin n, if (j:ℕ) < (i:ℕ) then d j ω else 0)-d i ω+L.X h ξ) ∂P) + ε) :
    let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
    let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin n, if g j ω < t then d j ω else 0
    let U := riskProcess L x D
    let W (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
    IsParisianPolicy L x D →
    (∫⁻ ω, (if ω ∈ E then W (s ω) ω else 0) * V 0 (x+L.X (s ω) ω) ∂P) ≤
      (∫⁻ ω, ∑ i : Fin n, (E.indicator (W (g i ω)) ω)*ENNReal.ofReal (d i ω) ∂P) + (n:ℝ≥0∞)*ε := by
  dsimp only
  intro hD
  let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
  let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin n, if g j ω < t then d j ω else 0
  let U := riskProcess L x D
  let W (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
    (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
  let X (i : ℕ) (ω : Ω) := U (g i ω) ω
  let w (i : ℕ) (ω : Ω) := if ω ∈ E then W (g i ω) ω else 0
  let a (i : ℕ) (ω : Ω) := if hi : i < n then d ⟨i,hi⟩ ω else 0
  have hg (ω : Ω) : StrictMono (fun i => g i ω) := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hh) _
  have hHist {i j : ℕ} (hij : i ≤ j) :
      (hS i).measurableSpace ≤ (hS j).measurableSpace :=
    (hS i).measurableSpace_mono (hS j) (fun ω => WithTop.coe_le_coe.mpr ((hg ω).monotone hij))
  have ha (i : ℕ) : Measurable[(hS i).measurableSpace] (a i) := by
    by_cases hi : i < n
    · simpa only [a,dif_pos hi] using hd ⟨i,hi⟩
    · simp [a,hi]
  have hXm (i : ℕ) : Measurable[(hS i).measurableSpace] (X i) := by
    have H := Bridges.m4RightContinuousStoppedSampling L.X L.adapted L.rightCont (g i) (hS i)
    have hD' : Measurable[(hS i).measurableSpace] (fun ω => D (g i ω) ω) := by
      have he : (fun ω => D (g i ω) ω) = (fun ω => ∑ j : Fin n, if (j:ℕ) < i then d j ω else 0) := by
        funext ω
        simp only [D,(hg ω).lt_iff_lt]
      rw [he]
      apply Finset.measurable_sum
      intro j _
      by_cases hj : (j:ℕ) < i
      · simpa only [if_pos hj] using (hd j).mono (hHist hj.le) le_rfl
      · simp [hj]
    exact (measurable_const.add H).sub hD'
  have hw (i : ℕ) : Measurable[(hS i).measurableSpace] (w i) := by
    have hp' : IsStronglyProgressive 𝓕 W :=
      Bridges.m4ActualPolicyProgressiveDiscount L hL x p q D hD.1
    have hW := measurable_stoppedValue hp' (hS i)
    have hEq : stoppedValue W (fun ω => (g i ω : WithTop ℝ≥0)) = (fun ω => W (g i ω) ω) := by
      funext ω
      rfl
    rw [hEq] at hW
    change Measurable[(hS i).measurableSpace] (fun ω => if ω ∈ E then W (g i ω) ω else (0:ℝ≥0∞))
    exact Measurable.ite (hE i) hW measurable_const
  choose G hG hGmon hGE using fun i : ℕ => Bridges.m4SingleStepKillingKernel h p q hp
    (V (i+1)) (hV (i+1)).2 (hV (i+1)).1
  have hNext (i : ℕ) (ω : Ω) : g (i+1) ω = g i ω+h := by
    unfold g
    push_cast
    rw [add_mul,one_mul,add_assoc]
  have hLocal (i : ℕ) (hi : i < n) (ω : Ω) (u : ℝ≥0) (hu : 0 < u) (huh : u ≤ h) :
      U (g i ω+u) ω = X i ω-a i ω+(L.X (g i ω+u) ω-L.X (g i ω) ω) := by
    simpa only [a,dif_pos hi,X,U,riskProcess,D,g] using
      Bridges.m4ArithmeticGridReserveLocal (fun t => L.X t ω) x (s ω) h hh n
        (fun j => d j ω) ⟨i,hi⟩ u hu huh
  have hY (i : ℕ) (ω : Ω) (u : ℝ≥0) :
      ContinuousWithinAt (fun t => L.X (g i ω+t) ω-L.X (g i ω) ω) (Ici u) u := by
    have H : Continuous (fun t : ℝ≥0 => g i ω+t) := continuous_const.add continuous_id
    exact ((L.rightCont ω (g i ω+u)).comp H.continuousWithinAt
      (fun z hz => add_le_add_right (show u ≤ z from hz) _)).sub continuousWithinAt_const
  have hStep (i : ℕ) (hi : i < n) (ω : Ω) : w (i+1) ω*V (i+1) (X (i+1) ω) =
      w i ω * G i (X i ω-a i ω, fun u => L.X (g i ω+u) ω-L.X (g i ω) ω) := by
    by_cases he : ω ∈ E
    swap
    · simp [w,he]
    have hUm : Measurable (fun t => U t ω) :=
      (measurable_const.add ((chat04_levy_joint_time_state_measurable L).comp
        (measurable_id.prodMk measurable_const))).sub
        (hD.2.1.comp (measurable_id.prodMk measurable_const))
    simp only [w,if_pos he,hGE i _ (hY i ω),hNext i ω]
    rw [show X (i+1) ω = _ from (congrArg (fun t => U t ω) (hNext i ω)).trans
      (hLocal i hi ω h hh le_rfl)]
    rw [show W (g i ω+h) ω = _ from Bridges.m4NoDividendGridIntervalDiscount
      (fun t => U t ω) (fun t => L.X (g i ω+t) ω-L.X (g i ω) ω) hUm
      (g i ω) h (X i ω-a i ω) p q (hLocal i hi ω)]
    rw [mul_assoc] <;> rfl
  have hw1 (i : ℕ) (ω : Ω) : w i ω ≤ 1 := by
    by_cases h : ω ∈ E
    · simp only [w,if_pos h,W]
      rw [←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr _)
      exact sub_nonpos_of_le ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (g i ω).2).trans
        (mul_nonneg hp ENNReal.toReal_nonneg))
    · simp [w,h]
  have hB (i : ℕ) (hi : i < n) (ω : Ω) :
      V i (X i ω) ≤ ENNReal.ofReal (a i ω) +
        (∫⁻ ξ, G i (X i ω-a i ω,fun u => L.X u ξ) ∂P) + ε := by
    have hX_eq : X i ω = x+L.X (g i ω) ω-(∑ j : Fin n, if (j:ℕ) < i then d j ω else 0) := by
      simp only [X,U,riskProcess,D,(hg ω).lt_iff_lt]
    have hEq : (∫⁻ ξ, G i (X i ω-a i ω,fun u => L.X u ξ) ∂P) =
        ∫⁻ ξ, ENNReal.ofReal (Real.exp (-q*(h:ℝ)-p*(negativeOccupation
          (fun t η => X i ω-a i ω+L.X t η) h ξ).toReal))*V (i+1) (X i ω-a i ω+L.X h ξ) ∂P := by
      apply lintegral_congr
      intro ξ
      rw [hGE i _ (L.rightCont ξ)]
      rfl
    rw [hEq,hX_eq]
    simpa only [a,dif_pos hi,g] using hBell ⟨i,hi⟩ ω
  have H := Bridges.m4ArbitraryHistoryBellmanEpsilonLower L n ε g hS w hw hw1 X hXm a ha V hTerm G hG hStep hB
  have hX0 (ω : Ω) : X 0 ω = x+L.X (s ω) ω := by
    have hsum (i : Fin n) : ¬g i ω < g 0 ω := fun hbad => Nat.not_lt_zero _ ((hg ω).lt_iff_lt.mp hbad)
    simp [X,U,riskProcess,D,hsum,g]
  have hCash : (∫⁻ ω, ∑ i : Fin n, (E.indicator (W (g i ω)) ω)*ENNReal.ofReal (d i ω) ∂P) =
      ∫⁻ ω, ∑ i ∈ Finset.range n, w i ω*ENNReal.ofReal (a i ω) ∂P := by
    apply lintegral_congr
    intro ω
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => w i ω * ENNReal.ofReal (a i ω))]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : ω ∈ E <;> simp [a,w,Set.indicator,he,i.isLt] <;> rfl
  rw [hCash]
  simpa only [w,g, Nat.cast_zero,zero_mul,add_zero,hX0] using H
