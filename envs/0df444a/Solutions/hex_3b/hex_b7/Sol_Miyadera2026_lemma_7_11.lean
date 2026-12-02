-- Prove2me | solution 1 for Miyadera2026.lemma_7_11
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:28:58.622684+00:00
-- url     : https://prove2.me/submissions/fea87deb-b6bc-4030-acea-926496eaabe3

import Theorems.hex_6b.hex_91.Thm_Miyadera2026_W_formula
import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace Miyadera2026

local notation "ψ" => Real.goldenConj
local notation "ρ" => phi⁻¹

private theorem phi_pos : 0 < phi := Real.goldenRatio_pos
private theorem phi_one_lt : 1 < phi := Real.one_lt_goldenRatio
private theorem rho_pos : 0 < ρ := inv_pos.mpr phi_pos
private theorem rho_le_one : ρ ≤ 1 := (inv_lt_one_of_one_lt₀ phi_one_lt).le

private theorem rho_pow_le {m n : ℕ} (h : m ≤ n) : ρ ^ n ≤ ρ ^ m :=
  pow_le_pow_of_le_one rho_pos.le rho_le_one h

private theorem phi_pow_ge_one (n : ℕ) : 1 ≤ phi ^ n :=
  one_le_pow₀ phi_one_lt.le

private theorem sqrt_five_ge_phi : phi ≤ Real.sqrt 5 := by
  rw [← Real.goldenRatio_sub_goldenConj]
  change phi ≤ phi - ψ
  linarith only [Real.goldenConj_neg]

private theorem conj_eq : ψ = -ρ := by
  have h : ρ = -ψ := Real.inv_goldenRatio
  rw [h, neg_neg]

private theorem abs_conj_pow (n : ℕ) : |ψ ^ n| = ρ ^ n := by
  rw [conj_eq, abs_pow, abs_neg, abs_of_pos rho_pos]

private theorem fibZ_real_nat (n : ℕ) : (fibZ (n : ℤ) : ℝ) = Nat.fib n := by
  simp [fibZ]

private theorem lucas_binet (n : ℕ) :
    (lucas ((n : ℤ) + 1) : ℝ) = phi ^ (n + 1) + ψ ^ (n + 1) := by
  have hprod : phi * ψ = -1 := Real.goldenRatio_mul_goldenConj
  have hdiff : phi - ψ = Real.sqrt 5 := Real.goldenRatio_sub_goldenConj
  have hp : 1 + phi ^ 2 = Real.sqrt 5 * phi := by
    rw [← hdiff]
    nlinarith only [hprod]
  have hq : 1 + ψ ^ 2 = -(Real.sqrt 5 * ψ) := by
    rw [← hdiff]
    nlinarith only [hprod]
  unfold lucas
  rw [add_sub_cancel_right, show (n : ℤ) + 1 + 1 = ((n + 2 : ℕ) : ℤ) by push_cast; ring,
    Int.cast_add, fibZ_real_nat, fibZ_real_nat, Real.coe_fib_eq, Real.coe_fib_eq]
  change (phi ^ n - ψ ^ n) / Real.sqrt 5 +
    (phi ^ (n + 2) - ψ ^ (n + 2)) / Real.sqrt 5 = _
  calc
    _ = (phi ^ n * (1 + phi ^ 2) - ψ ^ n * (1 + ψ ^ 2)) / Real.sqrt 5 := by
      rw [pow_add phi, pow_add ψ]
      ring
    _ = _ := by
      rw [hp, hq, pow_succ phi, pow_succ ψ]
      field_simp
      ring

private theorem fib_succ_le_phi_pow (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ phi ^ n := by
  have h : phi * (Nat.fib (n + 1) : ℝ) + Nat.fib n = phi ^ (n + 1) :=
    Real.goldenRatio_mul_fib_succ_add_fib n
  rw [pow_succ'] at h
  apply le_of_mul_le_mul_left _ phi_pos
  linarith only [h, show (0 : ℝ) ≤ Nat.fib n by positivity]

private theorem g_binet_error (l m : ℕ) (hm : 1 ≤ m) :
    |(g l m : ℝ) - gam l * phi ^ m| ≤ ρ ^ m := by
  have hs : 0 < Real.sqrt 5 := by positivity
  rcases (show l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 by omega) with h | h | h
  · rw [g, gam, if_pos h, if_pos h, lucas_binet]
    rw [show phi ^ (m + 1) + ψ ^ (m + 1) - phi * phi ^ m = ψ ^ (m + 1) by
      rw [pow_succ phi]; ring, abs_conj_pow]
    exact rho_pow_le (Nat.le_succ m)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [g, gam, if_neg (show l % 3 ≠ 0 by omega), if_neg (show l % 3 ≠ 0 by omega),
      if_pos h, if_pos h, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
      fibZ_real_nat, Real.coe_fib_eq]
    change |(phi ^ k - ψ ^ k) / Real.sqrt 5 -
      1 / (Real.sqrt 5 * phi) * phi ^ (k + 1)| ≤ ρ ^ (k + 1)
    have he : (phi ^ k - ψ ^ k) / Real.sqrt 5 -
        1 / (Real.sqrt 5 * phi) * phi ^ (k + 1) = -(ψ ^ k) / Real.sqrt 5 := by
      rw [pow_succ phi]
      field_simp [phi_pos.ne']
      ring
    rw [he, abs_div, abs_neg, abs_conj_pow, abs_of_pos hs, pow_succ ρ]
    apply (div_le_iff₀ hs).2
    calc
      ρ ^ k = ρ ^ k * (ρ * phi) := by rw [inv_mul_cancel₀ phi_pos.ne', mul_one]
      _ ≤ ρ ^ k * (ρ * Real.sqrt 5) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sqrt_five_ge_phi rho_pos.le)
          (pow_nonneg rho_pos.le _)
      _ = _ := by ring
  · have h0 : l % 3 ≠ 0 := by omega
    have h1 : l % 3 ≠ 1 := by omega
    rw [g, gam, if_neg h0, if_neg h0, if_neg h1, if_neg h1, Int.cast_neg,
      show (m : ℤ) + 3 = ((m + 3 : ℕ) : ℤ) by push_cast; ring,
      fibZ_real_nat, Real.coe_fib_eq]
    change |-((phi ^ (m + 3) - ψ ^ (m + 3)) / Real.sqrt 5) -
      (-phi ^ 3 / Real.sqrt 5) * phi ^ m| ≤ ρ ^ m
    rw [show -((phi ^ (m + 3) - ψ ^ (m + 3)) / Real.sqrt 5) -
        (-phi ^ 3 / Real.sqrt 5) * phi ^ m = ψ ^ (m + 3) / Real.sqrt 5 by
      rw [pow_add phi]; ring, abs_div, abs_conj_pow, abs_of_pos hs]
    exact (div_le_self (pow_nonneg rho_pos.le _) (phi_one_lt.le.trans sqrt_five_ge_phi)).trans
      (rho_pow_le (by omega))

private theorem g_abs_le (m l : ℕ) : |(g m l : ℝ)| ≤ 3 * phi ^ l := by
  have hfib : (Nat.fib (l + 3) : ℝ) ≤ 3 * phi ^ l := by
    calc
      _ ≤ phi ^ (l + 2) := fib_succ_le_phi_pow (l + 2)
      _ = phi ^ l * phi ^ 2 := pow_add phi l 2
      _ ≤ 3 * phi ^ l := by
        rw [show phi ^ 2 = phi + 1 from Real.goldenRatio_sq, mul_comm 3]
        have hp : phi < 2 := Real.goldenRatio_lt_two
        exact mul_le_mul_of_nonneg_left (by linarith only [hp]) (pow_nonneg phi_pos.le _)
  rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h | h | h
  · rw [g, if_pos h, lucas_binet]
    calc
      _ ≤ |phi ^ (l + 1)| + |ψ ^ (l + 1)| := abs_add_le _ _
      _ = phi ^ (l + 1) + ρ ^ (l + 1) := by rw [abs_of_pos (pow_pos phi_pos _), abs_conj_pow]
      _ ≤ 3 * phi ^ l := by
        rw [pow_succ phi, pow_succ ρ]
        have hr : ρ ^ l ≤ phi ^ l := (rho_pow_le (Nat.zero_le l)).trans
          (by rw [pow_zero]; exact phi_pow_ge_one l)
        have hterm : ρ ^ l * ρ ≤ phi ^ l * 1 :=
          mul_le_mul hr rho_le_one rho_pos.le (pow_nonneg phi_pos.le _)
        have hmain : phi ^ l * phi ≤ phi ^ l * 2 :=
          mul_le_mul_of_nonneg_left Real.goldenRatio_lt_two.le (pow_nonneg phi_pos.le _)
        linarith only [hterm, hmain]
  · rw [g, if_neg (show m % 3 ≠ 0 by omega), if_pos h]
    cases l with
    | zero => norm_num [fibZ]
    | succ l =>
      rw [show ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) by push_cast; ring, fibZ_real_nat,
        abs_of_nonneg (by positivity)]
      exact (show (Nat.fib l : ℝ) ≤ Nat.fib (l + 1 + 3) by
        exact_mod_cast Nat.fib_mono (show l ≤ l + 1 + 3 by omega)).trans hfib
  · rw [g, if_neg (show m % 3 ≠ 0 by omega), if_neg (show m % 3 ≠ 1 by omega), Int.cast_neg,
      show (l : ℤ) + 3 = ((l + 3 : ℕ) : ℤ) by push_cast; ring,
      fibZ_real_nat, abs_neg, abs_of_nonneg (by positivity)]
    exact hfib

private theorem abs_signed_rho_pow (n : ℕ) :
    |(-1 : ℝ) ^ n * ρ ^ (2 * n)| = ρ ^ (2 * n) := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg rho_pos.le _)]

private theorem fib_scaled (n : ℕ) :
    (fibZ (n : ℤ) : ℝ) / phi ^ n = (1 - (-1) ^ n * ρ ^ (2 * n)) / Real.sqrt 5 := by
  have hconj : ψ ^ n = (-1 : ℝ) ^ n * ρ ^ (2 * n) * phi ^ n := by
    rw [conj_eq, neg_eq_neg_one_mul, mul_pow, two_mul, pow_add]
    simp only [inv_pow]
    field_simp [pow_ne_zero _ phi_pos.ne']
  rw [fibZ_real_nat, Real.coe_fib_eq, hconj]
  change (phi ^ n - (-1 : ℝ) ^ n * ρ ^ (2 * n) * phi ^ n) / Real.sqrt 5 / phi ^ n = _
  field_simp [pow_ne_zero _ phi_pos.ne']

private theorem fib_product_error (l m : ℕ) :
    |2 * (fibZ (l : ℤ) : ℝ) * (fibZ (m : ℤ) : ℝ) / (2 * phi ^ (l + m)) -
      (1 - (-1) ^ l * ρ ^ (2 * l)) / 5| ≤ (2 / 5) * ρ ^ m := by
  have hfactor : |1 - (-1 : ℝ) ^ l * ρ ^ (2 * l)| ≤ 2 := by
    calc
      _ ≤ |(1 : ℝ)| + |(-1 : ℝ) ^ l * ρ ^ (2 * l)| := abs_sub _ _
      _ = 1 + ρ ^ (2 * l) := by rw [abs_one, abs_signed_rho_pow]
      _ ≤ 2 := by
        have h := rho_pow_le (Nat.zero_le (2 * l))
        rw [pow_zero] at h
        linarith only [h]
  have hprod : 2 * (fibZ (l : ℤ) : ℝ) * (fibZ (m : ℤ) : ℝ) / (2 * phi ^ (l + m)) =
      (1 - (-1) ^ l * ρ ^ (2 * l)) * (1 - (-1) ^ m * ρ ^ (2 * m)) / 5 := by
    calc
      _ = ((fibZ (l : ℤ) : ℝ) / phi ^ l) * ((fibZ (m : ℤ) : ℝ) / phi ^ m) := by
        rw [pow_add phi]; ring
      _ = _ := by
        rw [fib_scaled, fib_scaled, div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [hprod, show (1 - (-1 : ℝ) ^ l * ρ ^ (2 * l)) * (1 - (-1) ^ m * ρ ^ (2 * m)) / 5 -
      (1 - (-1) ^ l * ρ ^ (2 * l)) / 5 =
      -((1 - (-1) ^ l * ρ ^ (2 * l)) * ((-1) ^ m * ρ ^ (2 * m))) / 5 by ring,
    abs_div, abs_neg, abs_mul, abs_signed_rho_pow, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  calc
    _ ≤ 2 * ρ ^ m / 5 :=
      div_le_div_of_nonneg_right
        (mul_le_mul hfactor (rho_pow_le (show m ≤ 2 * m by omega))
          (pow_nonneg rho_pos.le _) (by norm_num)) (by norm_num)
    _ = _ := by ring

private theorem g_reverse_scaled (l m : ℕ) :
    |(g m l : ℝ) / (2 * phi ^ (l + m))| ≤ (3 / 2) * ρ ^ m := by
  have hd : 0 < 2 * phi ^ (l + m) := mul_pos (by norm_num) (pow_pos phi_pos _)
  rw [abs_div, abs_of_pos hd]
  calc
    _ ≤ (3 * phi ^ l) / (2 * phi ^ (l + m)) :=
      div_le_div_of_nonneg_right (g_abs_le m l) hd.le
    _ = _ := by
      rw [pow_add, inv_pow]
      field_simp [pow_ne_zero _ phi_pos.ne']

private theorem g_forward_scaled (l m : ℕ) (hm : 1 ≤ m) :
    |(g l m : ℝ) / (2 * phi ^ (l + m)) - gam l / (2 * phi ^ l)| ≤ (1 / 2) * ρ ^ m := by
  have hd : 0 < 2 * phi ^ (l + m) := mul_pos (by norm_num) (pow_pos phi_pos _)
  have he : (g l m : ℝ) / (2 * phi ^ (l + m)) - gam l / (2 * phi ^ l) =
      ((g l m : ℝ) - gam l * phi ^ m) / (2 * phi ^ (l + m)) := by
    rw [pow_add]
    field_simp [pow_ne_zero _ phi_pos.ne']
  rw [he, abs_div, abs_of_pos hd]
  calc
    _ ≤ ρ ^ m / (2 * phi ^ (l + m)) := div_le_div_of_nonneg_right (g_binet_error l m hm) hd.le
    _ ≤ ρ ^ m / 2 := div_le_div_of_nonneg_left (pow_nonneg rho_pos.le _) (by norm_num)
      (by linarith only [phi_pow_ge_one (l + m)])
    _ = _ := by ring

private theorem gam_lower (l : ℕ) : -(phi ^ 3 / Real.sqrt 5) ≤ gam l := by
  have hs : 0 < Real.sqrt 5 := by positivity
  have hneg : -(phi ^ 3 / Real.sqrt 5) ≤ 0 := neg_nonpos.mpr (div_nonneg (pow_nonneg phi_pos.le _) hs.le)
  unfold gam
  split_ifs
  · exact hneg.trans phi_pos.le
  · exact hneg.trans (div_nonneg zero_le_one (mul_nonneg hs.le phi_pos.le))
  · rw [neg_div]

private theorem Acoef_lower (l l₁ : ℕ) (hl : l₁ ≤ l) :
    1 / 5 - ρ ^ (2 * l₁) / 5 - phi ^ 3 / (2 * Real.sqrt 5) * ρ ^ l₁ ≤ Acoef l := by
  have hsign : (-1 : ℝ) ^ l * ρ ^ (2 * l) ≤ ρ ^ (2 * l) :=
    (le_abs_self _).trans_eq (abs_signed_rho_pow l)
  have hg : -(phi ^ 3 / (2 * Real.sqrt 5)) * ρ ^ l ≤ gam l / (2 * phi ^ l) := by
    calc
      _ = -(phi ^ 3 / Real.sqrt 5) / (2 * phi ^ l) := by rw [inv_pow]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (gam_lower l) (mul_nonneg (by norm_num) (pow_nonneg phi_pos.le _))
  have hpow := rho_pow_le (show 2 * l₁ ≤ 2 * l by omega)
  have hcoef : 0 ≤ phi ^ 3 / (2 * Real.sqrt 5) :=
    div_nonneg (pow_nonneg phi_pos.le _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hgam := mul_le_mul_of_nonneg_left (rho_pow_le hl) hcoef
  unfold Acoef
  linarith only [hsign, hg, hpow, hgam]

/-- The signed asymptotic bound and the lower bound on its leading coefficient. -/
private theorem lemma_7_11
    (W_formula : ∀ (n : ℕ) (i : Fin n),
      W n i = 2 * fibZ i.val * fibZ (n - 1 - i.val) + g (n - 1 - i.val) i.val +
        g i.val (n - 1 - i.val)) :
    (∀ L M : ℕ, 1 ≤ M →
      |(W (L + M + 1) ⟨L, by omega⟩ : ℝ) / (2 * phi ^ (L + M)) - Acoef L| ≤ 3 * phi⁻¹ ^ M) ∧
    ∀ L L₁ : ℕ, L₁ ≤ L →
      1 / 5 - phi⁻¹ ^ (2 * L₁) / 5 - phi ^ 3 / (2 * Real.sqrt 5) * phi⁻¹ ^ L₁ ≤ Acoef L := by
  refine ⟨?_, Acoef_lower⟩
  intro l m hm
  have hw := W_formula (l + m + 1) ⟨l, by omega⟩
  change W (l + m + 1) ⟨l, by omega⟩ = 2 * fibZ (l : ℤ) *
    fibZ ((l + m + 1 : ℕ) - 1 - (l : ℤ)) + g (l + m + 1 - 1 - l) l +
    g l (l + m + 1 - 1 - l) at hw
  rw [show ((l + m + 1 : ℕ) : ℤ) - 1 - (l : ℤ) = (m : ℤ) by push_cast; ring,
    show l + m + 1 - 1 - l = m by omega] at hw
  rw [hw, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Acoef]
  let d := 2 * phi ^ (l + m)
  let a := 2 * (fibZ (l : ℤ) : ℝ) * (fibZ (m : ℤ) : ℝ) / d -
    (1 - (-1) ^ l * ρ ^ (2 * l)) / 5
  let b := (g m l : ℝ) / d
  let c := (g l m : ℝ) / d - gam l / (2 * phi ^ l)
  rw [show (2 * (fibZ (l : ℤ) : ℝ) * (fibZ (m : ℤ) : ℝ) + g m l + g l m) / d -
      ((1 - (-1 : ℝ) ^ l * ρ ^ (2 * l)) / 5 + gam l / (2 * phi ^ l)) = a + b + c by
    dsimp only [a, b, c]
    ring]
  have ha : |a| ≤ (2 / 5) * ρ ^ m := fib_product_error l m
  have hb : |b| ≤ (3 / 2) * ρ ^ m := g_reverse_scaled l m
  have hc : |c| ≤ (1 / 2) * ρ ^ m := g_forward_scaled l m hm
  calc
    _ ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ |a| + |b| + |c| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by linarith only [ha, hb, hc, pow_nonneg rho_pos.le m]

end Miyadera2026

namespace Miyadera2026
open Finset Matrix

theorem _root_.solution :
    (∀ L M : ℕ, 1 ≤ M →
      |(W (L + M + 1) ⟨L, by omega⟩ : ℝ) / (2 * phi ^ (L + M)) - Acoef L| ≤ 3 * phi⁻¹ ^ M) ∧
    ∀ L L₁ : ℕ, L₁ ≤ L →
      1 / 5 - phi⁻¹ ^ (2 * L₁) / 5 - phi ^ 3 / (2 * Real.sqrt 5) * phi⁻¹ ^ L₁ ≤ Acoef L := 
  lemma_7_11 Miyadera2026.W_formula

end Miyadera2026
