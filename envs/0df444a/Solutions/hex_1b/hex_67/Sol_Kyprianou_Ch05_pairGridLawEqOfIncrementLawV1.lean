-- Prove2me | solution 1 for Kyprianou.Ch05.pairGridLawEqOfIncrementLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:16:42.3578+00:00
-- url     : https://prove2.me/submissions/23dbdf19-d6d1-4cae-8ffc-a49ad67d19bc

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda)
    (X : NNReal → Omega → ℝ × ℝ) (Y : NNReal → Lambda → ℝ × ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hY : ∀ t, AEMeasurable (Y t) Q)
    (hzX : X 0 = fun _ => 0) (hzY : Y 0 = fun _ => 0)
    (t : ℕ → NNReal) (n : ℕ) (ht0 : t 0 = 0)
    (hInc : P.map (fun w => fun i : Fin n => X (t (i.val+1)) w - X (t i.val) w) =
      Q.map (fun w => fun i : Fin n => Y (t (i.val+1)) w - Y (t i.val) w)) :
    P.map (fun w => fun i : Fin n => X (t (i.val+1)) w) =
      Q.map (fun w => fun i : Fin n => Y (t (i.val+1)) w) := by
  let g : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun v i =>
    ∑ k ∈ Finset.range (i.val + 1), (if h : k < n then v ⟨k,h⟩ else 0)
  have hg : Measurable g := by
    refine measurable_pi_lambda _ fun i => Finset.measurable_sum _ fun k _ => ?_
    split_ifs <;> first | exact measurable_pi_apply _ | exact measurable_const
  have key {A : Type} (Z : NNReal → A → ℝ × ℝ) (hz : Z 0 = fun _ => 0) :
      (fun w : A => fun i : Fin n => Z (t (i.val+1)) w) =
        g ∘ (fun w : A => fun i : Fin n => Z (t (i.val+1)) w - Z (t i.val) w) := by
    funext w i
    simp only [Function.comp_apply,g]
    have hsum (m : ℕ) : (∑ k ∈ Finset.range m,
        (Z (t (k+1)) w - Z (t k) w)) = Z (t m) w - Z (t 0) w := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ,ih]; abel
    rw [← sub_zero (Z (t (i.val+1)) w), ← show Z (t 0) w = 0 by simp only [ht0,hz]]
    rw [← hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [dif_pos (lt_of_lt_of_le (Finset.mem_range.mp hk) i.isLt)]
  have hmX : AEMeasurable (fun w => fun i : Fin n =>
      X (t (i.val+1)) w - X (t i.val) w) P :=
    aemeasurable_pi_iff.mpr (fun _ => (hX _).sub (hX _))
  have hmY : AEMeasurable (fun w => fun i : Fin n =>
      Y (t (i.val+1)) w - Y (t i.val) w) Q :=
    aemeasurable_pi_iff.mpr (fun _ => (hY _).sub (hY _))
  rw [key X hzX,key Y hzY]
  rw [← hg.aemeasurable.map_map_of_aemeasurable hmX,
    ← hg.aemeasurable.map_map_of_aemeasurable hmY,hInc]
