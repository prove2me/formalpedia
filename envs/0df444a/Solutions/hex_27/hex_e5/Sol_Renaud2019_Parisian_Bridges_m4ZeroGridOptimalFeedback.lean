-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ZeroGridOptimalFeedback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:03:01.07451+00:00
-- url     : https://prove2.me/submissions/806c44df-b470-4e07-9c01-d9123b747c57

import Theorems.hex_19.hex_e9.Thm_Renaud2019_Parisian_Bridges_m4FeedbackRulesForHorizon
import Theorems.hex_28.hex_64.Thm_Renaud2019_Parisian_Bridges_m4ActualArithmeticGridFeedbackCalibration
import Theorems.hex_b2.hex_c8.Thm_Renaud2019_Parisian_Bridges_m4TransportFeedbackGridPolicy
import Theorems.hex_2e.hex_2b.Thm_Renaud2019_Parisian_Bridges_m4OrderedFiniteGridSums
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- At reserve zero, some funded path-measurable feedback grid strategy
achieves the finite grid Bellman value up to n*ε. Its precise chosen
path functional can subsequently be delayed to recovery. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (h : ℝ≥0) (hh : 0 < h) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ)
    (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤)
    (V : ℕ → ℝ → ℝ≥0∞)
    (hV : ∀ i, Measurable (V i) ∧ Monotone (V i) ∧ ∀ x, V i x ≠ ⊤) (hTerm : ∀ z, V n z = 0) :
    let C (i : ℕ) (z : ℝ) := ∫⁻ ω, ENNReal.ofReal (Real.exp
      (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal)) * V (i+1) (z+L.X h ω) ∂P
    (∀ i < n, ∀ x, V i x = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C i (x-d)) →
    ∃ a : ℕ → ℝ → ℝ, (∀ i, Measurable (a i)) ∧ (∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) ∧
      let g (i : ℕ) := (i:ℝ≥0)*h
      let B (f : ℝ≥0 → ℝ) : ℕ → ℝ := Nat.rec 0 (fun i b => b+a i (f (g i)-b))
      let d (i : ℕ) (f : ℝ≥0 → ℝ) := a i (f (g i)-B f i)
      let D (t : ℝ≥0) (f : ℝ≥0 → ℝ) := ∑ i : Fin n, if g i < t then d i f else 0
      let v (f : ℝ≥0 → ℝ) := ∑ i : Fin n, ENNReal.ofReal (d i f)*ENNReal.ofReal (Real.exp
        (-q*(g i:ℝ)-p*(negativeOccupation (fun t (_ : Unit) => f t-D t f) (g i) ()).toReal))
      V 0 0 ≤ (∫⁻ ω, v (fun t => L.X t ω) ∂P)+(n:ℝ≥0∞)*ε := by
  letI : IsProbabilityMeasure P := L.isProbability
  dsimp only
  intro hRec
  obtain ⟨a,ha,hA,hCal⟩ := Bridges.m4FeedbackRulesForHorizon L h p q hp n ε hε hε' V hV hRec
  let g (i : ℕ) := (i:ℝ≥0)*h
  let B (f : ℝ≥0 → ℝ) : ℕ → ℝ := Nat.rec 0 (fun i b => b+a i (f (g i)-b))
  let d (i : ℕ) (f : ℝ≥0 → ℝ) := a i (f (g i)-B f i)
  let F (ω : Ω) := fun t => L.X t ω
  let D (t : ℝ≥0) (f : ℝ≥0 → ℝ) := ∑ i : Fin n, if g i < t then d i f else 0
  let d' (i : Fin n) (ω : Ω) := d i (F ω)
  let v (f : ℝ≥0 → ℝ) := ∑ i : Fin n, ENNReal.ofReal (d i f)*ENNReal.ofReal (Real.exp
    (-q*(g i:ℝ)-p*(negativeOccupation (fun t (_ : Unit) => f t-D t f) (g i) ()).toReal))
  have hs (i : ℕ) : IsStoppingTime 𝓕 (fun _ : Ω => ((0+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)) :=
    isStoppingTime_const 𝓕 _
  have HE (i : ℕ) : MeasurableSet[(hs i).measurableSpace] (univ : Set Ω) := MeasurableSet.univ
  have H := Bridges.m4TransportFeedbackGridPolicy L 0 (fun _ => 0) h hh n univ hs HE
    (fun ω _ => by simp [L.X_zero ω]) a ha hA
  let G (i : ℕ) (ω : Ω) := L.X (0+g i) ω-L.X 0 ω
  let B' : ℕ → Ω → ℝ := Nat.rec (fun _ => 0) (fun i b ω => b ω+a i (G i ω-b ω))
  let da (i : ℕ) (ω : Ω) := a i (G i ω-B' i ω)
  have hG (i : ℕ) (ω : Ω) : G i ω = F ω (g i) := by simp [G,F,L.X_zero ω]
  have hBB (i : ℕ) (ω : Ω) : B' i ω = B (F ω) i := by
    induction i with
    | zero => rfl
    | succ k ih =>
      change B' k ω+a k (G k ω-B' k ω) = B (F ω) k+a k (F ω (g k)-B (F ω) k)
      rw [ih,hG]
  have hda (i : Fin n) : da i = d' i := by
    funext ω
    change a i (G i ω-B' i ω) = a i (F ω (g i)-B (F ω) i)
    rw [hG,hBB]
  have hD : IsParisianPolicy L 0 (fun t ω => ∑ j : Fin n, if 0+(j:ℝ≥0)*h < t then d' j ω else 0) := by
    have H₀ := H.1
    change IsParisianPolicy L 0 (fun t ω => ∑ j : Fin n, if 0+(j:ℝ≥0)*h < t then
      (univ : Set Ω).indicator (da j) ω else 0) at H₀
    simpa only [hda,Set.indicator_univ] using H₀
  have hd (i : Fin n) : Measurable[(hs i).measurableSpace] (d' i) := by
    rw [← hda]
    exact H.2.2.2.2 i
  have hg : StrictMono g := fun i j hij =>
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) hh
  have hB (k : ℕ) (ω : Ω) : (∑ i ∈ Finset.range k, d i (F ω)) = B (F ω) k := by
    induction k with
    | zero => simp [B]
    | succ k ih => rw [Finset.sum_range_succ,ih] <;> rfl
  have hP (i : Fin n) (ω : Ω) :
      (∑ j : Fin n, if (j:ℕ) < i then d' j ω else 0) = B (F ω) i := by
    have H' := (Bridges.m4OrderedFiniteGridSums g hg (fun i => d i (F ω)) n i i.isLt).1
    rw [hB i ω] at H'
    simpa only [hg.lt_iff_lt,d'] using H'
  have H' := Bridges.m4ActualArithmeticGridFeedbackCalibration L hL 0 p q hp h hh n
    (fun _ => 0) univ hs HE d' hd V (fun i => ⟨(hV i).1,(hV i).2.1⟩) hq ε hTerm
  have hhBell := H' (fun i ω => by
    rw [hP i ω]
    simpa only [g,d',d,F,zero_add] using hCal i i.isLt (F ω (g i)-B (F ω) i)) hD
  have hO (ω : Ω) (U : ℝ≥0 → Ω → ℝ) : negativeOccupation U 0 ω = 0 := by
    unfold negativeOccupation
    have H₀ : {t : ℝ | 0 < t ∧ t ≤ ((0:ℝ≥0):ℝ) ∧ U t.toNNReal ω < 0} = ∅ := by
      exact eq_empty_iff_forall_notMem.2 (fun t ht => ht.1.not_ge (by simpa using ht.2.1))
    rw [H₀,measure_empty]
  refine ⟨a,ha,hA,?_⟩
  have hPay (ω : Ω) (t : ℝ≥0) :
      negativeOccupation (riskProcess L 0 (fun u ξ => ∑ j : Fin n,
        if 0+(j:ℝ≥0)*h < u then d' j ξ else 0)) t ω =
      negativeOccupation (fun u (_ : Unit) => F ω u-D u (F ω)) t () := by
    simp only [negativeOccupation,riskProcess,zero_add,D,g,d',F]
  simp only [Set.mem_univ,if_true,Set.indicator_univ,zero_add,hO,NNReal.coe_zero,mul_zero,
    ENNReal.toReal_zero,sub_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul,L.X_zero,
    lintegral_const,measure_univ,mul_one,hPay] at hhBell
  convert hhBell using 1
  congr 1
  apply lintegral_congr
  intro ω
  apply Finset.sum_congr rfl
  intro i _
  have hOcc : negativeOccupation (riskProcess L 0 (fun u ξ => ∑ j : Fin n,
      if g j < u then d' j ξ else 0)) (g i) ω =
      negativeOccupation (fun u (_ : Unit) => F ω u-D u (F ω)) (g i) () := by
    simpa only [zero_add,g] using hPay ω (g i)
  change ENNReal.ofReal (d' i ω) * ENNReal.ofReal (Real.exp
       (-q*(g i:ℝ)-p*(negativeOccupation (fun u (_ : Unit) => F ω u-D u (F ω)) (g i) ()).toReal)) =
    ENNReal.ofReal (Real.exp (-q*(g i:ℝ)-p*(negativeOccupation (riskProcess L 0
        (fun u ξ => ∑ j : Fin n, if g j < u then d' j ξ else 0)) (g i) ω).toReal)) *
       ENNReal.ofReal (d' i ω)
  rw [hOcc,mul_comm]
