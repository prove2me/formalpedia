-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.kbig_le_theta9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:30:48.809764+00:00
-- url     : https://prove2.me/submissions/7f2845de-8890-4164-84cf-7bd468a4a443

import Mathlib
import Definitions.hex_37.hex_6a.Def_RobertsonSeymour1986_GM5_Params
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid

namespace ExGrid_kbig_aux

lemma alpha_pos (θ : ℕ) (k n : ℕ) : 1 ≤ alpha θ k n := by
  match k with
  | 0 => simp [alpha]
  | 1 => simp [alpha]
  | 2 => simp [alpha]
  | k + 3 =>
    rw [alpha]
    exact le_add_right Nat.one_le_two_pow

lemma le_two_pow_pred (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  have := Nat.lt_two_pow_self (n := n - 1)
  omega

lemma phiAux_mono (θ : ℕ) (_hθ : 2 ≤ θ ^ 2 / 2) : ∀ j, phiAux θ j ≤ phiAux θ (j + 1) := by
  intro j
  rw [phiAux]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

lemma phiAux_mono' (θ : ℕ) (hθ : 2 ≤ θ ^ 2 / 2) (i j : ℕ) (h : i ≤ j) :
    phiAux θ i ≤ phiAux θ j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (phiAux_mono θ hθ j)
    · have : i = j + 1 := by omega
      subst this; rfl

/-- lower bound: θ₂ ≥ 2^P with P = (θ²/2)θ² -/
lemma theta2_ge (θ : ℕ) (hθ : 2 ≤ θ ^ 2 / 2) :
    2 ^ ((θ ^ 2 / 2) * θ ^ 2) ≤ theta2 θ := by
  have h1 : 2 ≤ theta1 θ := by
    unfold theta1; have := alpha_pos θ (θ ^ 2 / 2) (θ ^ 2 / 2); omega
  have hφ : phiAux θ 1 ≤ phi θ 0 := by
    unfold phi; exact phiAux_mono' θ hθ 1 _ (by omega)
  have hp1 : 2 ^ ((θ ^ 2 / 2) * θ ^ 2) ≤ phiAux θ 1 := by
    simp only [phiAux]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have : phi θ 0 ≤ theta2 θ := by unfold theta2; omega
  omega

lemma upper (r : ℕ) (hr : 6 ≤ r) : Kbig r ≤ 2 ^ (4 * r ^ 7) := by
  have hrx : r ≤ 2 ^ r := (Nat.lt_two_pow_self).le
  have hrr : r ^ r ≤ 2 ^ (r * r) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hrx r
  have hN : Nrows r ≤ 2 ^ (r * r + 1) := by
    unfold Nrows; rw [pow_succ]; have := Nat.one_le_two_pow (n := r * r); omega
  have hNr : Nrows r ^ r ≤ 2 ^ ((r * r + 1) * r) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hN r
  have hr2 : r ^ 2 ≤ 2 ^ (2 * r) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left hrx 2
  have hD : Dcols r ≤ 2 ^ (2 * r + (r * r + 1) * r) := by
    unfold Dcols; rw [pow_add]; exact Nat.mul_le_mul hr2 hNr
  have hD2 : Dcols r ^ 2 ≤ 2 ^ (2 * (2 * r + (r * r + 1) * r)) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left hD 2
  have hc : cfac r ≤ 2 ^ (r * r + 4) := by
    unfold cfac
    have : 2 ^ (r * r + 4) = 8 * 2 ^ (r * r + 1) := by
      rw [show r * r + 4 = (r * r + 1) + 3 by ring, pow_add]; ring
    have := Nat.one_le_two_pow (n := r * r + 1)
    omega
  have hM : r * r * (r * r) ≤ 2 ^ (4 * r) := by
    have : r * r * (r * r) = r ^ 4 := by ring
    rw [this, pow_mul']; exact Nat.pow_le_pow_left hrx 4
  set E := 2 + 4 * r + 2 * (2 * r + (r * r + 1) * r) + (r * r + 4) with hE
  have hbase : 2 * (r * r * (r * r)) * Dcols r ^ 2 * cfac r + 1 ≤ 2 ^ E := by
    have hprod : 2 * (r * r * (r * r)) * Dcols r ^ 2 * cfac r ≤
        2 ^ (1 + 4 * r + 2 * (2 * r + (r * r + 1) * r) + (r * r + 4)) := by
      rw [pow_add, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hM) hD2) hc
    have : 2 ^ E = 2 * 2 ^ (1 + 4 * r + 2 * (2 * r + (r * r + 1) * r) + (r * r + 4)) := by
      rw [hE, ← pow_succ']; congr 1; ring
    have hpos : 1 ≤ 2 ^ (1 + 4 * r + 2 * (2 * r + (r * r + 1) * r) + (r * r + 4)) :=
      Nat.one_le_two_pow
    omega
  have hpow : Kdem r (r * r * (r * r)) ≤ 2 ^ (E * (r * r * (r * r))) := by
    unfold Kdem
    calc _ ≤ (2 ^ E) ^ (r * r * (r * r)) := Nat.pow_le_pow_left hbase _
      _ = _ := (pow_mul _ _ _).symm
  have hEle : E ≤ 3 * r ^ 3 := by
    rw [hE]; nlinarith [hr]
  have hsq : r * r + 1 ≤ 2 ^ (2 * r) := by
    have h36 : 36 ≤ r * r := by nlinarith
    have : r * r < 2 ^ (2 * r) := by
      calc r * r = r ^ 2 := by ring
        _ < (2 ^ r) ^ 2 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
        _ = 2 ^ (2 * r) := by rw [← pow_mul, mul_comm]
    omega
  have hexp : 2 * r + E * (r * r * (r * r)) ≤ 4 * r ^ 7 := by
    have h1 : E * (r * r * (r * r)) ≤ 3 * r ^ 3 * (r * r * (r * r)) :=
      Nat.mul_le_mul_right _ hEle
    have h2 : 2 * r ≤ r ^ 7 := by
      have : r ≤ r ^ 7 := Nat.le_self_pow (by norm_num) r
      have : 2 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
      have : r * r ≤ r ^ 7 := by
        calc r * r = r ^ 2 := by ring
          _ ≤ r ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h3 : 3 * r ^ 3 * (r * r * (r * r)) = 3 * r ^ 7 := by ring
    omega
  unfold Kbig
  calc (r * r + 1) * Kdem r (r * r * (r * r))
      ≤ 2 ^ (2 * r) * 2 ^ (E * (r * r * (r * r))) := Nat.mul_le_mul hsq hpow
    _ = 2 ^ (2 * r + E * (r * r * (r * r))) := by rw [pow_add]
    _ ≤ 2 ^ (4 * r ^ 7) := Nat.pow_le_pow_right (by norm_num) hexp

lemma lower (θ : ℕ) (h6 : 6 ≤ θ) : 2 ^ (4 * θ ^ 7) ≤ theta9 θ := by
  have hsq : 36 ≤ θ ^ 2 := by nlinarith
  have hh : 18 ≤ θ ^ 2 / 2 := by omega
  have hh2 : 2 ≤ θ ^ 2 / 2 := by omega
  set P := (θ ^ 2 / 2) * θ ^ 2 with hP
  have hP7 : 7 * θ + 2 ≤ P := by
    have : 18 * θ ^ 2 ≤ P := Nat.mul_le_mul_right _ hh
    nlinarith
  have h2 : 2 ^ P ≤ theta2 θ := theta2_ge θ hh2
  have hPlt : P < 2 ^ P := Nat.lt_two_pow_self
  -- θ₃ ≥ θ₂
  have h32 : theta2 θ ≤ theta3 θ := by
    unfold theta3
    have hθ2 : 1 ≤ theta2 θ := le_trans Nat.one_le_two_pow h2
    calc theta2 θ ≤ 2 ^ (theta2 θ - 1) := le_two_pow_pred _ hθ2
      _ ≤ (θ ^ 2 / 2) ^ (theta2 θ - 1) := Nat.pow_le_pow_left hh2 _
  have h4 : theta2 θ ≤ theta4 θ := by
    unfold theta4
    have := Nat.choose_pos h32
    have : theta2 θ ≤ theta2 θ * Nat.choose (theta3 θ) (theta2 θ) :=
      Nat.le_mul_of_pos_right _ this
    omega
  have h5 : 2 ^ P ≤ theta5 θ := by
    unfold theta5
    calc 2 ^ P ≤ 2 ^ (theta4 θ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ (θ ^ 2 / 2) ^ (theta4 θ - 1) := Nat.pow_le_pow_left hh2 _
  have h57 : 4 * θ ^ 7 ≤ theta5 θ := by
    have hx : θ ^ 7 ≤ (2 ^ θ) ^ 7 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 7
    have : 2 ^ (7 * θ + 2) = 4 * (2 ^ θ) ^ 7 := by
      rw [pow_add, mul_comm 7 θ, pow_mul]; ring
    have : 2 ^ (7 * θ + 2) ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP7
    omega
  have h8 : 2 ^ theta5 θ ≤ theta8 θ + 1 := by
    unfold theta8
    set X := 3 ^ theta5 θ - 1 with hX
    have h3 : 1 ≤ 3 ^ theta5 θ := Nat.one_le_pow _ _ (by norm_num)
    have hXle : X ≤ 3 * theta5 θ * X / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : 4 ≤ 3 * theta5 θ := by omega
      calc X * 4 = 4 * X := by ring
        _ ≤ 3 * theta5 θ * X := Nat.mul_le_mul_right X this
    have h23 : 2 ^ theta5 θ ≤ 3 ^ theta5 θ := Nat.pow_le_pow_left (by norm_num) _
    omega
  have h9 : theta8 θ + 1 ≤ theta9 θ := by
    unfold theta9
    have : 1 ≤ theta7 θ := by unfold theta7; exact alpha_pos _ _ _
    have : theta8 θ + 1 ≤ theta7 θ * (theta8 θ + 1) := Nat.le_mul_of_pos_left _ this
    omega
  calc 2 ^ (4 * θ ^ 7) ≤ 2 ^ theta5 θ := Nat.pow_le_pow_right (by norm_num) h57
    _ ≤ theta9 θ := h8.trans h9

end ExGrid_kbig_aux

theorem solution (θ : ℕ) (_hθe : Even θ) (hθ6 : 6 ≤ θ) : Kbig θ ≤ theta9 θ + 2 :=
  ((ExGrid_kbig_aux.upper θ hθ6).trans (ExGrid_kbig_aux.lower θ hθ6)).trans (Nat.le_add_right _ _)
