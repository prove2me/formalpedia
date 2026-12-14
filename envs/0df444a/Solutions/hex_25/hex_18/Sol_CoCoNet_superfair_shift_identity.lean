-- Prove2me | solution 1 for CoCoNet.superfair_shift_identity
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:32.327618+00:00
-- url     : https://prove2.me/submissions/f5cce7c4-0871-447f-a65a-2426d2f8ece3

import Mathlib
import Definitions.hex_74.hex_1f.Def_CoCoNet_IsAdmissible
import Definitions.hex_0b.hex_ff.Def_CoCoNet_restrictTo
import Definitions.hex_f3.hex_60.Def_CoCoNet_Phi
import Definitions.hex_ce.hex_be.Def_CoCoNet_Hfair

open Matrix CoCoNet

private noncomputable def payment {n : ℕ} (m l s : Fin n → ℝ) : Fin n → ℝ :=
  fun i => m i * min (max (s i) 0) (l i)

private lemma fair_form {n : ℕ} (m : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l s : Fin n → ℝ) (hl : 0 ≤ l) :
    Phi m W l (m * l) s =
      s + (fun i => m i * min (s i) 0) + (1 - W) *ᵥ payment m l s := by
  have hb : diagonal (restrictTo (bankrupt s) m) *ᵥ s =
      (fun i => m i * min (s i) 0) := by
    funext i
    by_cases h : s i < 0
    · simp [mulVec_diagonal, restrictTo, bankrupt, h, min_eq_left h.le]
    · simp [mulVec_diagonal, restrictTo, bankrupt, h, min_eq_right (le_of_not_gt h)]
  have hp : diagonal (restrictTo (converting l s) m) *ᵥ s +
      restrictTo (healthy l s) (m * l) = payment m l s := by
    funext i
    have hi : 0 ≤ l i := hl i
    rcases lt_or_ge (s i) 0 with h | h
    · simp [mulVec_diagonal, restrictTo, converting, healthy, payment, not_le.mpr h,
        not_lt.mpr (h.le.trans hi), max_eq_right h.le, min_eq_left hi]
    · rcases le_or_gt (s i) (l i) with h' | h'
      · simp [mulVec_diagonal, restrictTo, converting, healthy, payment, h, h',
          not_lt.mpr h']
      · simp [mulVec_diagonal, restrictTo, converting, healthy, payment, h, h',
          not_le.mpr h', min_eq_right h'.le]
  rw [Phi, Lmat, add_mulVec, add_mulVec, one_mulVec, hb, ← mulVec_mulVec, add_assoc,
    ← mulVec_add, hp]

private lemma network_bound {n : ℕ} {m : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hadm : IsAdmissible m W) (v : Fin n → ℝ) :
    ∑ i, |(W *ᵥ v) i| ≤ ∑ i, |v i| := by
  calc
    _ ≤ ∑ i, ∑ j, |W i j * v j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs (fun j => W i j * v j) _
    _ = ∑ j, (∑ i, W i j) * |v j| := by
      rw [Finset.sum_comm]
      simp_rw [abs_mul, abs_of_nonneg (hadm.W_nonneg _ _), Finset.sum_mul]
    _ ≤ ∑ j, |v j| := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_of_le_one_left (abs_nonneg _) (hadm.colSum_le j)

private lemma fair_injective {n : ℕ} {m : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {l : Fin n → ℝ} (hadm : IsAdmissible m W) (hl : 0 ≤ l) :
    Function.Injective (Phi m W l (m * l)) := by
  intro s t he
  rw [fair_form m W l s hl, fair_form m W l t hl] at he
  let v := payment m l s - payment m l t
  have hcoord (i : Fin n) : |s i - t i| + |v i| ≤ |(W *ᵥ v) i| := by
    have hi := congrFun he i
    simp only [sub_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply] at hi
    dsimp only [v]
    rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply]
    have hm := (hadm.m_pos i).le
    rcases le_total (t i) (s i) with h | h
    · have hb := mul_le_mul_of_nonneg_left (min_le_min h (le_refl (0 : ℝ))) hm
      have hp : payment m l t i ≤ payment m l s i :=
        mul_le_mul_of_nonneg_left (min_le_min (max_le_max h le_rfl) le_rfl) hm
      rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hp)]
      apply le_trans _ (le_abs_self _)
      linarith only [hb, hi]
    · have hb := mul_le_mul_of_nonneg_left (min_le_min h (le_refl (0 : ℝ))) hm
      have hp : payment m l s i ≤ payment m l t i :=
        mul_le_mul_of_nonneg_left (min_le_min (max_le_max h le_rfl) le_rfl) hm
      rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr hp)]
      apply le_trans _ (neg_le_abs _)
      linarith only [hb, hi]
  have hsum := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)).trans
    (network_bound hadm v)
  rw [Finset.sum_add_distrib] at hsum
  have hz : ∑ i, |s i - t i| ≤ 0 := by linarith only [hsum]
  funext i
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  exact le_antisymm ((Finset.single_le_sum (f := fun j => |s j - t j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hz) (abs_nonneg _)

theorem solution {n : ℕ} (m : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l d : Fin n → ℝ) (hadm : IsAdmissible m W) (hl : 0 ≤ l) (hd : 0 ≤ d) (s : Fin n → ℝ) :
    Phi m W l (m * l - d) s =
      Phi m W l (m * l) s - (1 - W) *ᵥ restrictTo (Hfair m W l (Phi m W l (m * l) s)) d := by
  clear hd -- The shift formula is linear in d, regardless of its sign.
  have hH : Hfair m W l (Phi m W l (m * l) s) = healthy l s := by
    unfold Hfair
    rw [Function.leftInverse_invFun (fair_injective hadm hl) s]
  have hr : restrictTo (healthy l s) (m * l - d) =
      restrictTo (healthy l s) (m * l) - restrictTo (healthy l s) d := by
    funext i
    by_cases h : i ∈ healthy l s <;> simp [restrictTo, h]
  rw [hH, Phi, Phi, hr, mulVec_sub, add_sub_assoc]
