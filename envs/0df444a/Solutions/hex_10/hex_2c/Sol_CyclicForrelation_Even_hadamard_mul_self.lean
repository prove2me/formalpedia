-- Prove2me | solution 1 for CyclicForrelation.Even.hadamard_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-11-27T17:29:48.866419+00:00
-- url     : https://prove2.me/submissions/ce2047a5-b01d-4443-84c0-34c9ef9ad3d3

import Definitions.hex_65.hex_d1.Def_CyclicForrelation_Even_cyclicTrace

open CyclicForrelation.Even

theorem solution (n : ℕ) :
    hadamard n * hadamard n = (1 : Matrix (Cube n) (Cube n) ℝ) := by
  classical
  -- Arithmetic in ZMod 2.
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have e1 : (0 : ZMod 2) ≠ 1 := by decide
  have e2 : (1 : ZMod 2) + 1 = 0 := by decide
  have e2' : (2 : ZMod 2) = 0 := by decide
  have hself : ∀ c : ZMod 2, c + c = 0 := by decide
  have hcancel : ∀ c d : ZMod 2, c + d = 0 → c = d := by decide
  -- The sign (-1)^c is a homomorphism from ZMod 2.
  have hmul : ∀ c d : ZMod 2,
      (if c = 1 then (-1 : ℝ) else 1) * (if d = 1 then (-1 : ℝ) else 1) =
        (if c + d = 1 then (-1 : ℝ) else 1) := by
    intro c d
    rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl <;> simp [e1, e2, e2']
  have hflip : ∀ c : ZMod 2,
      (if c + 1 = 1 then (-1 : ℝ) else 1) = -(if c = 1 then (-1 : ℝ) else 1) := by
    intro c
    rcases h01 c with rfl | rfl <;> simp [e1, e2, e2']
  -- Characters as signs of the dot product.
  have hchar : ∀ a x : Cube n,
      character a x = if binaryDot a x = 1 then (-1 : ℝ) else 1 := by
    intro a x
    unfold character characterBit signValue
    by_cases h : binaryDot a x = 1 <;> simp [h]
  -- Bilinearity and symmetry of the dot product.
  have hdot_add : ∀ x z y : Cube n, binaryDot (x + z) y = binaryDot x y + binaryDot z y := by
    intro x z y
    unfold binaryDot
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.add_apply, add_mul]
  have hdot_comm : ∀ x y : Cube n, binaryDot x y = binaryDot y x := by
    intro x y
    unfold binaryDot
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_comm]
  have hdot_add_r : ∀ w y e : Cube n, binaryDot w (y + e) = binaryDot w y + binaryDot w e := by
    intro w y e
    unfold binaryDot
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.add_apply, mul_add]
  have hdot_single : ∀ (w : Cube n) (i : Fin n),
      binaryDot w (Pi.single i (1 : ZMod 2) : Cube n) = w i := by
    intro w i
    unfold binaryDot
    simp [Pi.single_apply]
  have hb0 : ∀ y : Cube n, binaryDot (0 : Cube n) y = 0 := by
    intro y
    unfold binaryDot
    simp
  -- Orthogonality: a nontrivial character sums to zero.
  have horth : ∀ w : Cube n, w ≠ 0 →
      ∑ y : Cube n, (if binaryDot w y = 1 then (-1 : ℝ) else 1) = 0 := by
    intro w hw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hw (funext hcon)
    have hwi : w i = 1 := (h01 (w i)).resolve_left hi
    obtain ⟨e, he⟩ : ∃ e : Cube n, e = (Pi.single i (1 : ZMod 2) : Cube n) := ⟨_, rfl⟩
    have hS : ∑ y : Cube n, (if binaryDot w y = 1 then (-1 : ℝ) else 1) =
        ∑ y : Cube n, (if binaryDot w (y + e) = 1 then (-1 : ℝ) else 1) :=
      (Equiv.sum_comp (Equiv.addRight e) (fun y => if binaryDot w y = 1 then (-1 : ℝ) else 1)).symm
    have hneg : ∀ y : Cube n, (if binaryDot w (y + e) = 1 then (-1 : ℝ) else 1) =
        -(if binaryDot w y = 1 then (-1 : ℝ) else 1) := by
      intro y
      rw [hdot_add_r, he, hdot_single, hwi]
      exact hflip _
    rw [Finset.sum_congr rfl (fun y _ => hneg y), Finset.sum_neg_distrib] at hS
    linarith
  -- Normalization.
  have hcard : Fintype.card (Cube n) = cubeSize n := by
    first
      | (simp [cubeSize]; done)
      | (simp [cubeSize, Fintype.card_fun, ZMod.card]; done)
      | (rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl)
  have hN : (0 : ℝ) < (cubeSize n : ℝ) := by
    have h : 0 < cubeSize n := by
      first
        | exact Nat.two_pow_pos n
        | (unfold cubeSize; positivity)
    exact_mod_cast h
  have hsq : Real.sqrt (cubeSize n : ℝ) * Real.sqrt (cubeSize n : ℝ) = (cubeSize n : ℝ) :=
    Real.mul_self_sqrt hN.le
  -- Entrywise computation.
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ y : Cube n, hadamard n x y * hadamard n y z =
      (if binaryDot (x + z) y = 1 then (-1 : ℝ) else 1) / (cubeSize n : ℝ) := by
    intro y
    simp only [hadamard]
    rw [hchar, hchar, div_mul_div_comm, hsq, hmul, hdot_add, hdot_comm y z]
  rw [Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.sum_div]
  by_cases hxz : x = z
  · subst hxz
    have h0 : x + x = 0 := by
      funext i
      exact hself (x i)
    have hsum1 : ∑ y : Cube n, (if binaryDot (0 : Cube n) y = 1 then (-1 : ℝ) else 1) =
        (cubeSize n : ℝ) := by
      first
        | (simp only [hb0, if_neg e1, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
            mul_one]; done)
        | (simp [hb0, e1, hcard]; done)
        | simp [hb0, e1, hcard, cubeSize]
    rw [if_pos rfl, h0, hsum1, div_self hN.ne']
  · have hne : x + z ≠ 0 := by
      intro h
      apply hxz
      funext i
      exact hcancel _ _ (congrFun h i)
    rw [if_neg hxz, horth (x + z) hne, zero_div]
