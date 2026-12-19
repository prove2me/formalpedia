-- Prove2me | solution 1 for AutobidInapprox.rational_approx_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:50:32.616931+00:00
-- url     : https://prove2.me/submissions/79c2e1f0-c5ac-4ef4-bb01-3e8b79e513b9

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem solution (β : ℝ) (hβ : 0 < β) :
    ∃ (m : Fin 2 → ℚ) (x : Fin 2 → Fin 3 → ℚ),
      (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
        Instance (Fin 2) (Fin 3)).IsApproxEquilibrium β (fun i => (m i : ℝ))
          (fun i j => (x i j : ℝ)) := by
  set I : Instance (Fin 2) (Fin 3) := ⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ with hI
  have hs5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hs2 : 2 < √5 := by nlinarith
  have hs3 : √5 < 3 := by nlinarith
  set r : ℝ := (5 + √5) / 2 with hr
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 3 (r - β) < r by
    rw [max_lt_iff]; constructor <;> linarith)
  set Q : ℝ := (q : ℝ) with hQ
  have hQ3 : 3 < Q := lt_of_le_of_lt (le_max_left _ _) hq1
  have hQb : r - β < Q := lt_of_le_of_lt (le_max_right _ _) hq1
  have hQr : Q < r := hq2
  -- the key quadratic inequalities
  have hneg : Q ^ 2 - 5 * Q + 5 ≤ 0 := by nlinarith
  have hpos : -(Q ^ 2 - 5 * Q + 5) ≤ β * (Q * (Q - 2)) := by
    have hfac : -(Q ^ 2 - 5 * Q + 5) = (r - Q) * (Q - (5 - √5) / 2) := by
      rw [hr]; linear_combination (-1 / 4 : ℝ) * hs5
    have h1 : (r - Q) * (Q - (5 - √5) / 2) ≤ β * 3 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hβ.le
    have h2 : β * 3 ≤ β * (Q * (Q - 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  refine ⟨![q, q / 2], ![![1, 1 / (q - 1), 0], ![0, 1 - 1 / (q - 1), 1]], ?_⟩
  have hmR : (fun i => ((![q, q / 2] i : ℚ) : ℝ)) = ![Q, Q / 2] := by
    ext i; fin_cases i <;> simp [hQ]
  have hxR : (fun i j => ((![![1, 1 / (q - 1), 0], ![0, 1 - 1 / (q - 1), 1]] i j : ℚ) : ℝ)) =
      ![![1, 1 / (Q - 1), 0], ![0, 1 - 1 / (Q - 1), 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hQ]
  rw [hmR, hxR]
  set m : Fin 2 → ℝ := ![Q, Q / 2] with hmdef
  set x : Fin 2 → Fin 3 → ℝ := ![![1, 1 / (Q - 1), 0], ![0, 1 - 1 / (Q - 1), 1]] with hxdef
  have hho : ∀ i j, I.highestOther m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have hb00 : I.bid m 0 0 = Q := by simp [Instance.bid, hI, hmdef]
  have hb01 : I.bid m 0 1 = Q := by simp [Instance.bid, hI, hmdef]
  have hb02 : I.bid m 0 2 = 0 := by simp [Instance.bid, hI, hmdef]
  have hb10 : I.bid m 1 0 = 0 := by simp [Instance.bid, hI, hmdef]
  have hb11 : I.bid m 1 1 = Q := by simp [Instance.bid, hI, hmdef]
  have hb12 : I.bid m 1 2 = Q / 2 := by simp [Instance.bid, hI, hmdef]
  have h00 : I.highestOther m 0 0 = 0 := by
    rw [hho, show (1 : Fin 2) - 0 = 1 from rfl, hb10]; simp
  have h01 : I.highestOther m 0 1 = Q := by
    rw [hho, show (1 : Fin 2) - 0 = 1 from rfl, hb11]; exact max_eq_left (by linarith)
  have h02 : I.highestOther m 0 2 = Q / 2 := by
    rw [hho, show (1 : Fin 2) - 0 = 1 from rfl, hb12]; exact max_eq_left (by linarith)
  have h10 : I.highestOther m 1 0 = Q := by
    rw [hho, show (1 : Fin 2) - 1 = 0 from rfl, hb00]; exact max_eq_left (by linarith)
  have h11 : I.highestOther m 1 1 = Q := by
    rw [hho, show (1 : Fin 2) - 1 = 0 from rfl, hb01]; exact max_eq_left (by linarith)
  have h12 : I.highestOther m 1 2 = 0 := by
    rw [hho, show (1 : Fin 2) - 1 = 0 from rfl, hb02]; simp
  have hv : I.val = ![![1, 1, 0], ![0, 2, 1]] := rfl
  have hMv : I.M = 4 := rfl
  have hQ1 : Q - 1 ≠ 0 := by linarith
  have ha : 1 / (Q - 1) * (Q - 1) = 1 := by field_simp
  have ha0 : 0 < 1 / (Q - 1) := by apply div_pos <;> linarith
  have ha1 : 1 / (Q - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hr4 : r < 4 := by rw [hr]; linarith
  -- sums
  have sA_v : ∑ j, x 0 j * I.val 0 j = 1 + 1 / (Q - 1) := by
    simp [Fin.sum_univ_three, hv, hxdef]
  have sA_p : ∑ j, x 0 j * I.highestOther m 0 j = 1 / (Q - 1) * Q := by
    simp [Fin.sum_univ_three, h00, h01, h02, hxdef]
  have sB_v : ∑ j, x 1 j * I.val 1 j = (1 - 1 / (Q - 1)) * 2 + 1 := by
    simp [Fin.sum_univ_three, hv, hxdef]
  have sB_p : ∑ j, x 1 j * I.highestOther m 1 j = (1 - 1 / (Q - 1)) * Q := by
    simp [Fin.sum_univ_three, h10, h11, h12, hxdef]
  set a := 1 / (Q - 1) with hadef
  have eA : a * Q = 1 + a := by linarith
  -- B's RoS slack: (1-a) Q - ((1-a) 2 + 1) = (Q^2-5Q+5)/(Q-1)
  have eB : ((1 - a) * Q - ((1 - a) * 2 + 1)) * (Q - 1) = Q ^ 2 - 5 * Q + 5 := by
    have : a * (Q - 1) = 1 := ha
    linear_combination (-(Q - 2)) * this
  have hBle : (1 - a) * Q ≤ (1 - a) * 2 + 1 := by
    by_contra h; rw [not_le] at h
    have : 0 < ((1 - a) * Q - ((1 - a) * 2 + 1)) * (Q - 1) := mul_pos (by linarith) (by linarith)
    linarith
  have hBge : (1 - a) * 2 + 1 ≤ (1 + β) * ((1 - a) * Q) := by
    have key : ((1 - a) * 2 + 1 - (1 + β) * ((1 - a) * Q)) * (Q - 1) =
        -(Q ^ 2 - 5 * Q + 5) - β * (Q * (Q - 2)) := by
      have : a * (Q - 1) = 1 := ha
      linear_combination (Q - 2 + β * Q) * this
    by_contra h; rw [not_le] at h
    have : 0 < ((1 - a) * 2 + 1 - (1 + β) * ((1 - a) * Q)) * (Q - 1) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have hBQ : 0 ≤ (1 - a) * Q := mul_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hMv, hmdef] <;> constructor <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hxdef] <;> constructor <;> linarith
  · intro i j hx i'
    fin_cases i <;> fin_cases j
    · fin_cases i'
      · show (1 - β) * I.bid m 0 0 ≤ I.bid m 0 0; rw [hb00]; linarith [mul_pos hβ (show (0:ℝ) < Q by linarith)]
      · show (1 - β) * I.bid m 1 0 ≤ I.bid m 0 0; rw [hb10, hb00]; linarith
    · fin_cases i'
      · show (1 - β) * I.bid m 0 1 ≤ I.bid m 0 1; rw [hb01]; linarith [mul_pos hβ (show (0:ℝ) < Q by linarith)]
      · show (1 - β) * I.bid m 1 1 ≤ I.bid m 0 1; rw [hb11, hb01]; linarith [mul_pos hβ (show (0:ℝ) < Q by linarith)]
    · simp [hxdef] at hx
    · simp [hxdef] at hx
    · fin_cases i'
      · show (1 - β) * I.bid m 0 1 ≤ I.bid m 1 1; rw [hb11, hb01]; linarith [mul_pos hβ (show (0:ℝ) < Q by linarith)]
      · show (1 - β) * I.bid m 1 1 ≤ I.bid m 1 1; rw [hb11]; linarith [mul_pos hβ (show (0:ℝ) < Q by linarith)]
    · fin_cases i'
      · show (1 - β) * I.bid m 0 2 ≤ I.bid m 1 2; rw [hb02, hb12]; linarith
      · show (1 - β) * I.bid m 1 2 ≤ I.bid m 1 2; rw [hb12]; linarith [mul_pos hβ (show (0:ℝ) < Q by linarith)]
  · intro j; rw [Fin.sum_univ_two]; fin_cases j <;> simp [hxdef]
  · intro i; fin_cases i
    · show (1 - β) * ∑ j, x 0 j * I.highestOther m 0 j ≤ ∑ j, x 0 j * I.val 0 j
      rw [sA_p, sA_v, eA]; linarith [mul_pos hβ (show (0:ℝ) < 1 + a by linarith)]
    · show (1 - β) * ∑ j, x 1 j * I.highestOther m 1 j ≤ ∑ j, x 1 j * I.val 1 j
      rw [sB_p, sB_v]; linarith [mul_nonneg hβ.le hBQ]
  · intro i _; fin_cases i
    · show ∑ j, x 0 j * I.val 0 j ≤ (1 + β) * ∑ j, x 0 j * I.highestOther m 0 j
      rw [sA_p, sA_v, eA]; linarith [mul_pos hβ (show (0:ℝ) < 1 + a by linarith)]
    · show ∑ j, x 1 j * I.val 1 j ≤ (1 + β) * ∑ j, x 1 j * I.highestOther m 1 j
      rw [sB_p, sB_v]; exact hBge
