-- Prove2me | solution 1 for MetricTSPSublinear.half_integral_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:49:09.718055+00:00
-- url     : https://prove2.me/submissions/5395ab4a-ec3a-4684-bca8-981e63af7334

import Mathlib
import Definitions.hex_de.hex_56.Def_GraphMatching_basic
import Theorems.hex_cf.hex_d2.Thm_GraphMatching_konig
import Theorems.hex_f6.hex_15.Thm_GraphMatching_fracVC_eq

open Finset GraphMatching

theorem solution {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ y : V → ℝ, GraphMatching.IsFracVC G y ∧ (∀ v, y v = 0 ∨ y v = 1 / 2 ∨ y v = 1) ∧
      ∑ v, y v = GraphMatching.fracVC G := by
  classical
  have hk := konig (doubleCover G) (fun a u b v h => h.1)
  have hf := fracVC_eq G
  obtain ⟨C, hC, hcard⟩ := Nat.find_spec
    (⟨_, univ, isVC_univ (doubleCover G), rfl⟩ : ∃ n, ∃ C : Finset (Bool × V), IsVC (doubleCover G) C ∧ C.card = n)
  have hcard' : C.card = vcNumber (doubleCover G) := by
    rw [hcard]; unfold vcNumber; congr
  let ind : Bool × V → ℝ := fun x => if x ∈ C then 1 else 0
  have ind01 : ∀ x, ind x = 0 ∨ ind x = 1 := fun x => by
    by_cases h : x ∈ C <;> simp [ind, h]
  refine ⟨fun v => (ind (false, v) + ind (true, v)) / 2, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    show 0 ≤ (ind (false, v) + ind (true, v)) / 2 ∧ (ind (false, v) + ind (true, v)) / 2 ≤ 1
    rcases ind01 (false, v) with h1 | h1 <;> rcases ind01 (true, v) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  · intro u v huv
    show 1 ≤ (ind (false, u) + ind (true, u)) / 2 + (ind (false, v) + ind (true, v)) / 2
    have c1 := hC (false, u) (true, v) ((doubleCover_adj G _ _ _ _).mpr ⟨by simp, huv⟩)
    have c2 := hC (true, u) (false, v) ((doubleCover_adj G _ _ _ _).mpr ⟨by simp, huv⟩)
    have e1 : 1 ≤ ind (false, u) + ind (true, v) := by
      rcases c1 with h | h
      · have : ind (false, u) = 1 := by simp [ind, h]
        rcases ind01 (true, v) with h2 | h2 <;> rw [this, h2] <;> norm_num
      · have : ind (true, v) = 1 := by simp [ind, h]
        rcases ind01 (false, u) with h2 | h2 <;> rw [this, h2] <;> norm_num
    have e2 : 1 ≤ ind (true, u) + ind (false, v) := by
      rcases c2 with h | h
      · have : ind (true, u) = 1 := by simp [ind, h]
        rcases ind01 (false, v) with h2 | h2 <;> rw [this, h2] <;> norm_num
      · have : ind (false, v) = 1 := by simp [ind, h]
        rcases ind01 (true, u) with h2 | h2 <;> rw [this, h2] <;> norm_num
    linarith
  · intro v
    show (ind (false, v) + ind (true, v)) / 2 = 0 ∨ (ind (false, v) + ind (true, v)) / 2 = 1 / 2 ∨
      (ind (false, v) + ind (true, v)) / 2 = 1
    rcases ind01 (false, v) with h1 | h1 <;> rcases ind01 (true, v) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  · have hsum : ∑ v, (ind (false, v) + ind (true, v)) = (C.card : ℝ) := by
      have : (C.card : ℝ) = ∑ x : Bool × V, ind x := by
        simp only [ind]; rw [sum_boole]; simp
      rw [this, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]; rw [sum_add_distrib, add_comm]
    rw [← sum_div, hsum, hcard', hk]
    linarith
