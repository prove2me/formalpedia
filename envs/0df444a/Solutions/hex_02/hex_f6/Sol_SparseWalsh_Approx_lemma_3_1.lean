-- Prove2me | solution 1 for SparseWalsh.Approx.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:16:51.044144+00:00
-- url     : https://prove2.me/submissions/c5109f74-b4ed-475a-b2c7-979f5b50ed54

import Mathlib
import Definitions.hex_77.hex_d5.Def_SparseWalsh_Approx_Fourier
open scoped BigOperators Matrix

open SparseWalsh.Approx

namespace SparseWalshAux

def sgn (s : ZMod 2) : ℝ := if s = 0 then 1 else -1

theorem chi_eq {d : ℕ} (a x : Cube d) : chi a x = sgn (dot a x) := rfl

theorem sgn_add : ∀ s t : ZMod 2, sgn (s + t) = sgn s * sgn t := by
  have h : ∀ s t : ZMod 2, (s + t = 0) ↔ (s = 0 ↔ t = 0) := by decide
  intro s t
  unfold sgn
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [h, hs, ht]

theorem dot_add_left {d : ℕ} (a b x : Cube d) : dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right {d : ℕ} (a x y : Cube d) : dot a (x + y) = dot a x + dot a y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_comm {d : ℕ} (a x : Cube d) : dot a x = dot x a := by
  simp [dot, mul_comm]

theorem dot_transpose {d m : ℕ} (B : Matrix (Fin m) (Fin d) (ZMod 2)) (a : Cube d) (z : Cube m) :
    dot a (Bᵀ *ᵥ z) = dot (B *ᵥ a) z := by
  show a ⬝ᵥ (Bᵀ *ᵥ z) = (B *ᵥ a) ⬝ᵥ z
  rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

theorem two_a : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

theorem two_b : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

theorem sum_chi {m : ℕ} (w : Cube m) :
    ∑ z : Cube m, chi w z = if w = 0 then (2 : ℝ) ^ m else 0 := by
  split_ifs with hw
  · subst hw
    have : ∀ z : Cube m, chi 0 z = 1 := fun z => by simp [chi, dot]
    simp [this, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hw (funext hc)
    have hi1 := two_a _ hi
    have hneg : ∀ z : Cube m, chi w (z + Pi.single i 1) = -chi w z := by
      intro z
      have hd : dot w (Pi.single i 1) = 1 := by
        simp [dot, Pi.single_apply, hi1]
      rw [chi_eq, chi_eq, dot_add_right, sgn_add, hd]
      simp [sgn]
    have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2) : Cube m))
      (fun z : Cube m => chi w z)
    simp only [Equiv.coe_addRight, hneg, Finset.sum_neg_distrib] at hS
    linarith

theorem orth {m : ℕ} (u v : Cube m) :
    ∑ z : Cube m, chi u z * chi v z = if u = v then (2 : ℝ) ^ m else 0 := by
  have h1 : ∀ z : Cube m, chi u z * chi v z = chi (u + v) z := fun z => by
    rw [chi_eq, chi_eq, chi_eq, dot_add_left, sgn_add]
  have h2 : u + v = 0 ↔ u = v :=
    ⟨fun h => funext fun i => two_b _ _ (congrFun h i), fun h => by
      subst h
      funext i
      exact CharTwo.add_self_eq_zero (u i)⟩
  simp only [h1, sum_chi, h2]

theorem inversion {d : ℕ} (f : Cube d → ℝ) (x : Cube d) :
    f x = ∑ a, hat f a * chi a x := by
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  have e : ∀ a : Cube d, hat f a * chi a x =
      ∑ x' : Cube d, ((2 : ℝ) ^ d)⁻¹ * f x' * (chi x' a * chi x a) := by
    intro a
    unfold hat
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [chi_eq a x', chi_eq a x, chi_eq x' a, chi_eq x a, dot_comm a x', dot_comm a x]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orth]
  simp
  field_simp

end SparseWalshAux

theorem solution {d m : ℕ} (f : Cube d → ℝ) (B : Matrix (Fin m) (Fin d) (ZMod 2))
    (y : Cube d) (v : Cube m) :
    bucket f B y v =
      ∑ a ∈ Finset.univ.filter (fun a : Cube d => B *ᵥ a = v), hat f a * chi a y := by
  open SparseWalshAux in
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have e : ∀ z : Cube m, f (y + Bᵀ *ᵥ z) * chi v z =
      ∑ a : Cube d, hat f a * chi a y * (chi (B *ᵥ a) z * chi v z) := by
    intro z
    rw [inversion f (y + Bᵀ *ᵥ z), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [chi_eq a (y + Bᵀ *ᵥ z), dot_add_right, sgn_add, dot_transpose, ← chi_eq, ← chi_eq]
    ring
  unfold bucket
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orth]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · field_simp
  · simp
