-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ActualArithmeticGridBellmanUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:05:28.158094+00:00
-- url     : https://prove2.me/submissions/5c7faa9a-a813-4928-92bb-d289dec52b48

import Theorems.hex_f2.hex_b9.Thm_Renaud2019_Parisian_Bridges_m4ArbitraryHistoryBellmanUpper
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

/-- Apply finite-grid Bellman upper bounds to the exact reserves and
occupation discounts of a finite Parisian strategy. The grid start and
all current actions may depend on the stopped history. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x p q : ℝ) (hp : 0 ≤ p) (h : ℝ≥0) (hh : 0 < h)
    (n : ℕ) (s : Ω → ℝ≥0) (E : Set Ω)
    (hS : ∀ i : ℕ, IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)))
    (hE : ∀ i, MeasurableSet[(hS i).measurableSpace] E)
    (d : Fin n → Ω → ℝ) (hd : ∀ i : Fin n, Measurable[(hS i).measurableSpace] (d i))
    (hf : ∀ i ω, 0 ≤ d i ω)
    (V : ℕ → ℝ → ℝ≥0∞) (hV : ∀ i, Measurable (V i) ∧ Monotone (V i))
    (hBell : ∀ i < n, ∀ z a : ℝ, 0 ≤ a → a ≤ max 0 z →
      ENNReal.ofReal a + (∫⁻ ω, ENNReal.ofReal (Real.exp
        (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z-a+L.X t ξ) h ω).toReal)) *
          V (i+1) (z-a+L.X h ω) ∂P) ≤ V i z) :
    let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
    let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin n, if g j ω < t then d j ω else 0
    let U := riskProcess L x D
    let W (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
    IsParisianPolicy L x D →
    (∀ i : Fin n, ∀ ω, d i ω ≤ max 0 (U (g i ω) ω)) →
    (∫⁻ ω, ∑ i : Fin n, (E.indicator (W (g i ω)) ω)*ENNReal.ofReal (d i ω) ∂P) ≤
      ∫⁻ ω, (if ω ∈ E then W (s ω) ω else 0) * V 0 (x+L.X (s ω) ω) ∂P := by
  dsimp only
  intro hD hFund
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
  have hB (i : ℕ) (hi : i < n) (ω : Ω) :
      ENNReal.ofReal (a i ω) + (∫⁻ ξ, G i (X i ω-a i ω,fun u => L.X u ξ) ∂P) ≤ V i (X i ω) := by
    have hq' := hBell i hi (X i ω) (a i ω) (by simpa only [a,dif_pos hi] using hf ⟨i,hi⟩ ω)
      (by simpa only [a,dif_pos hi,X] using hFund ⟨i,hi⟩ ω)
    have hEq : (∫⁻ ξ, G i (X i ω-a i ω,fun u => L.X u ξ) ∂P) =
        ∫⁻ ξ, ENNReal.ofReal (Real.exp (-q*(h:ℝ)-p*(negativeOccupation
          (fun t η => X i ω-a i ω+L.X t η) h ξ).toReal))*V (i+1) (X i ω-a i ω+L.X h ξ) ∂P := by
      apply lintegral_congr
      intro ξ
      rw [hGE i _ (L.rightCont ξ)]
      rfl
    rwa [hEq]
  have H := Bridges.m4ArbitraryHistoryBellmanUpper L n g hS w hw X hXm a ha V G hG hStep hB
  have hX0 (ω : Ω) : X 0 ω = x+L.X (s ω) ω := by
    have hsum (i : Fin n) : ¬g i ω < g 0 ω := fun hbad => Nat.not_lt_zero _ ((hg ω).lt_iff_lt.mp hbad)
    simp [X,U,riskProcess,D,hsum,g]
  have hHead (ω : Ω) : w 0 ω * V 0 (X 0 ω) =
      (if ω ∈ E then W (s ω) ω else 0)*V 0 (x+L.X (s ω) ω) := by
    rw [hX0]
    simp [w,g]
  rw [← lintegral_congr hHead]
  refine le_trans (le_of_eq ?_) H
  apply lintegral_congr
  intro ω
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => w i ω * ENNReal.ofReal (a i ω))]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : ω ∈ E <;> simp [a,w,W,U,D,g,Set.indicator,he,i.isLt,neg_mul]
