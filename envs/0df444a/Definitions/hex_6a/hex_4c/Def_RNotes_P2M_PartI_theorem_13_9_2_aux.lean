-- Prove2me | Definitions.hex_6a.hex_4c.Def_RNotes_P2M_PartI_theorem_13_9_2_aux
-- name    : RNotes_P2M_PartI_theorem_13_9_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:02.79191+00:00
-- url     : https://prove2.me/theorems/6a4c88fe-02ce-5b61-8556-5eb37c1e4df3
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_9_2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_9_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_9_2_aux of the rnote repository at d8d674d3.

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_22.hex_57.Def_RamanujanLostNotebook_PartI_ch13_ch13PBar
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_c7.hex_e7.Def_RamanujanLostNotebook_PartI_ch13_ch13PRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ba.hex_2f.Def_RNotes_P2M_PartI_theorem_13_9_1_complete
import Definitions.hex_e7.hex_68.Def_RNotes_P2M_PartI_theorem_13_8_4
import Definitions.hex_9b.hex_fd.Def_RNotes_P2M_PartI_theorem_13_8_5
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Auxiliary lemmas for `theorem_13_9_2_even` and `theorem_13_9_2_odd`.
-/
namespace RamanujanLostNotebook.PartI

/-- The bracket multiplied by `q^2` lies inside the positivity interval of
`theorem_13_8_5`, with index `(i-1)/2`. -/
theorem t1392_bracket_mul_sq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (i : ℕ) (hi : 0 < i) (x : ℝ)
    (hlo : ch13PLo q i < x) (hhi : x < ch13PHi q i) :
    -(q ^ (4 * ((i - 1) / 2) + 1))⁻¹ < x * q ^ 2 ∧
      x * q ^ 2 < -(q ^ (1 - 4 * (((i - 1) / 2 : ℕ) : ℤ))) := by
  have hq2pos : 0 < q^2 := pow_pos hq0 2
  have hqne : q ≠ 0 := ne_of_gt hq0
  rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- i = j + j, j ≥ 1, so i = 2*k+2
    have hj1 : 1 ≤ j := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj1
    have hi2 : i = 2*k+2 := by omega
    rw [hi2] at hlo hhi ⊢
    have hkdiv : (2*k+2 - 1) / 2 = k := by omega
    rw [hkdiv] at ⊢
    rw [t1391_PLo_even q k] at hlo
    rw [t1391_PHi_even q k] at hhi
    constructor
    · -- lower bound
      have hmul := mul_lt_mul_of_pos_right hlo hq2pos
      rw [show 2*(2*k+1)+1 = 4*k+3 by omega] at hmul
      have heq : -(q^(4*k+3))⁻¹ * q^2 = -(q^(4*k+1))⁻¹ := by
        have hp : q^(4*k+3) = q^2 * q^(4*k+1) := by
          rw [show 4*k+3 = 2 + (4*k+1) by omega, pow_add]
        rw [hp]
        field_simp [hqne]
      rw [heq] at hmul
      exact hmul
    · -- upper bound
      have hmul := mul_lt_mul_of_pos_right hhi hq2pos
      have heq : -(q^(4*k+2))⁻¹ * q^2 = -(q^(4*k))⁻¹ := by
        have hp : q^(4*k+2) = q^2 * q^(4*k) := by
          rw [show 4*k+2 = 2 + (4*k) by omega, pow_add]
        rw [hp]
        field_simp [hqne]
      rw [heq] at hmul
      have hz : q^(1 - 4*(k:ℤ)) = q * (q^(4*k))⁻¹ := by
        rw [show (1 - 4*(k:ℤ)) = 1 - ((4*k:ℕ):ℤ) by omega,
          zpow_sub₀ hqne, zpow_one, zpow_natCast, div_eq_mul_inv]
      have hlt : q^(1 - 4*(k:ℤ)) < (q^(4*k))⁻¹ := by
        rw [hz]
        have hpos : 0 < (q^(4*k))⁻¹ := inv_pos.mpr (pow_pos hq0 _)
        nlinarith [mul_lt_mul_of_pos_right hq1 hpos]
      exact hmul.trans (neg_lt_neg hlt)
  · -- i = 2*j+1, odd
    rw [hj] at hlo hhi ⊢
    have hkdiv : (2*j+1 - 1) / 2 = j := by omega
    rw [hkdiv] at ⊢
    rw [t1391_PLo_odd q j] at hlo
    rw [t1391_PHi_odd q j] at hhi
    rw [show 2*(2*j)+1 = 4*j+1 by omega] at hhi
    constructor
    · -- lower bound
      have hmul := mul_lt_mul_of_pos_right hlo hq2pos
      have heq : -(q^(4*j+2))⁻¹ * q^2 = -(q^(4*j))⁻¹ := by
        have hp : q^(4*j+2) = q^2 * q^(4*j) := by
          rw [show 4*j+2 = 2 + (4*j) by omega, pow_add]
        rw [hp]
        field_simp [hqne]
      rw [heq] at hmul
      have hpow : q^(4*j+1) < q^(4*j) := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
      have hinv : (q^(4*j))⁻¹ < (q^(4*j+1))⁻¹ :=
        (inv_lt_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2 hpow
      exact (neg_lt_neg hinv).trans hmul
    · -- upper bound
      have hmul := mul_lt_mul_of_pos_right hhi hq2pos
      have hz : q^(1 - 4*(j:ℤ)) = (q^(4*j+1))⁻¹ * q^2 := by
        have h : (1 - 4*(j:ℤ)) = ((2:ℕ):ℤ) - ((4*j+1:ℕ):ℤ) := by omega
        rw [h, zpow_sub₀ hqne, zpow_natCast, zpow_natCast, div_eq_inv_mul]
      rw [hz, ← neg_mul]
      exact hmul

/-- Core sign step: at a zero `x` of `p_n` inside the bracket, `p_{n+1}(x)` has
positive real part. -/
theorem t1392_key (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi : 0 < i) (hin : i ≤ n)
    (x : ℝ) (hlo : ch13PLo q i < x) (hhi : x < ch13PHi q i)
    (hz : ch13P (q : ℂ) n (x : ℂ) = 0) :
    0 < (ch13P (q : ℂ) (n + 1) (x : ℂ)).re := by
  have hq1' : q < 1 := by linarith
  have hnorm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1'
  have hrec := theorem_13_8_4 (q : ℂ) hnorm (x : ℂ) n
  rw [hz, mul_zero, sub_zero] at hrec
  have hb := t1392_bracket_mul_sq q hq0 hq1' i hi x hlo hhi
  have h85 := theorem_13_8_5 q hq0 hq1 n ((i-1)/2) (by omega) (x*q^2) hb.1 hb.2
  have hcast1 : (q : ℂ)^(2*n+2) = ((q^(2*n+2) : ℝ) : ℂ) :=
    (Complex.ofReal_pow q (2*n+2)).symm
  have hcast2 : (x : ℂ) * (q : ℂ)^2 = ((x*q^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hrec, hcast1, hcast2, Complex.re_ofReal_mul]
  exact mul_pos (pow_pos hq0 _) h85

/-- A zero of `p_n` in the open bracket `i` (with `i ≤ n`) is the selected root. -/
theorem t1392_unique (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi : 0 < i) (hin : i ≤ n)
    (x : ℝ) (hlo : ch13PLo q i < x) (hhi : x < ch13PHi q i)
    (hz : ch13P (q : ℂ) n (x : ℂ) = 0) :
    x = ch13PRoot q n i := by
  have hq1' : q < 1 := by linarith
  obtain ⟨j, hj0, hjn, he⟩ := (theorem_13_9_1_complete q hq0 hq1 n (x : ℂ)).1 hz
  have hx : x = ch13PRoot q n j := Complex.ofReal_injective he
  have hs := t1391_selected q hq0 hq1 n j hj0 hjn
  rcases lt_trichotomy i j with hij | hij | hji
  · -- i < j
    have h2 := t1391_PHi_le_grid q hq0 hq1' j (by omega)
    have h3 : -(q^(2*(j-1)))⁻¹ ≤ -(q^(2*i))⁻¹ := by
      have hpow : q^(2*(j-1)) ≤ q^(2*i) :=
        pow_le_pow_of_le_one hq0.le hq1'.le (by omega)
      exact neg_le_neg ((inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2 hpow)
    have h4 := t1391_grid_le_PLo q hq0 hq1' i (by omega)
    have hchain : ch13PRoot q n j < x := by
      calc ch13PRoot q n j < ch13PHi q j := hs.2.1
        _ ≤ -(q^(2*(j-1)))⁻¹ := h2
        _ ≤ -(q^(2*i))⁻¹ := h3
        _ ≤ ch13PLo q i := h4
        _ < x := hlo
    rw [hx] at hchain
    exact absurd hchain (lt_irrefl _)
  · rw [hij]
    exact hx
  · -- j < i
    have h2 := t1391_PHi_le_grid q hq0 hq1' i (by omega)
    have h3 : -(q^(2*(i-1)))⁻¹ ≤ -(q^(2*j))⁻¹ := by
      have hpow : q^(2*(i-1)) ≤ q^(2*j) :=
        pow_le_pow_of_le_one hq0.le hq1'.le (by omega)
      exact neg_le_neg ((inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2 hpow)
    have h4 := t1391_grid_le_PLo q hq0 hq1' j (by omega)
    have hchain : x < ch13PRoot q n j := by
      calc x < ch13PHi q i := hhi
        _ ≤ -(q^(2*(i-1)))⁻¹ := h2
        _ ≤ -(q^(2*j))⁻¹ := h3
        _ ≤ ch13PLo q j := h4
        _ < ch13PRoot q n j := hs.1
    rw [hx] at hchain
    exact absurd hchain (lt_irrefl _)

/-- One-step strict decrease of an odd-indexed root. -/
theorem t1392_step_odd (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi : 0 < i) (hin : i ≤ n)
    (hodd : i % 2 = 1) :
    ch13PRoot q (n + 1) i < ch13PRoot q n i := by
  have hq1' : q < 1 := by linarith
  rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
  · exfalso
    rw [hj] at hodd
    omega
  · rw [hj] at hin ⊢
    have hs := t1391_selected q hq0 hq1 n (2*j+1) (by omega) hin
    let r : ℝ := ch13PRoot q n (2*j+1)
    have hr_lo : ch13PLo q (2*j+1) < r := hs.1
    have hr_hi : r < ch13PHi q (2*j+1) := hs.2.1
    have hr_z : ch13P (q : ℂ) n (r : ℂ) = 0 := hs.2.2
    let f : ℝ → ℝ := fun y => (ch13P (q : ℂ) (n+1) (y : ℂ)).re
    have hpos : 0 < f r := by
      dsimp [f, r]
      exact t1392_key q hq0 hq1 n (2*j+1) (by omega) hin r hr_lo hr_hi hr_z
    have hneg : f (ch13PLo q (2*j+1)) < 0 := by
      dsimp [f]
      rw [t1391_PLo_odd q j]
      exact ch13P_even_grid_neg q hq0 hq1 j (n+1) (by omega)
    have hm : (0 : ℝ) ∈ Set.Ioo (f (ch13PLo q (2*j+1))) (f r) := ⟨hneg, hpos⟩
    have hcontOn : ContinuousOn f (Set.Icc (ch13PLo q (2*j+1)) r) :=
      (t1391_cont q (n+1)).continuousOn.mono (Set.subset_univ _)
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo hr_lo.le hcontOn hm
    have hyz : ch13P (q : ℂ) (n+1) (y : ℂ) = 0 := by
      have hz : f y = 0 := hfy
      dsimp [f] at hz
      rw [t1391_P_real q hq0 hq1' (n+1) y, Complex.ofReal_eq_zero]
      exact hz
    have hy_eq : y = ch13PRoot q (n+1) (2*j+1) := by
      refine t1392_unique q hq0 hq1 (n+1) (2*j+1) (by omega) (by omega) y hy.1 ?_ hyz
      exact lt_trans hy.2 hr_hi
    rw [hy_eq] at hy
    exact hy.2

/-- One-step strict increase of an even-indexed root. -/
theorem t1392_step_even (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi : 0 < i) (hin : i ≤ n)
    (heven : i % 2 = 0) :
    ch13PRoot q n i < ch13PRoot q (n + 1) i := by
  have hq1' : q < 1 := by linarith
  rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- i = j+j, j ≥ 1, so i = 2*k+2
    have hj1 : 1 ≤ j := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj1
    have hi2 : i = 2*k+2 := by omega
    rw [hi2] at hin ⊢
    have hs := t1391_selected q hq0 hq1 n (2*k+2) (by omega) hin
    let r : ℝ := ch13PRoot q n (2*k+2)
    have hr_lo : ch13PLo q (2*k+2) < r := hs.1
    have hr_hi : r < ch13PHi q (2*k+2) := hs.2.1
    have hr_z : ch13P (q : ℂ) n (r : ℂ) = 0 := hs.2.2
    let f : ℝ → ℝ := fun y => (ch13P (q : ℂ) (n+1) (y : ℂ)).re
    have hpos : 0 < f r := by
      dsimp [f, r]
      exact t1392_key q hq0 hq1 n (2*k+2) (by omega) hin r hr_lo hr_hi hr_z
    have hneg : f (ch13PHi q (2*k+2)) < 0 := by
      dsimp [f]
      rw [t1391_PHi_even q k]
      exact ch13P_even_grid_neg q hq0 hq1 k (n+1) (by omega)
    have hm : (0 : ℝ) ∈ Set.Ioo (f (ch13PHi q (2*k+2))) (f r) := ⟨hneg, hpos⟩
    have hcontOn : ContinuousOn f (Set.Icc r (ch13PHi q (2*k+2))) :=
      (t1391_cont q (n+1)).continuousOn.mono (Set.subset_univ _)
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo' hr_hi.le hcontOn hm
    have hyz : ch13P (q : ℂ) (n+1) (y : ℂ) = 0 := by
      have hz : f y = 0 := hfy
      dsimp [f] at hz
      rw [t1391_P_real q hq0 hq1' (n+1) y, Complex.ofReal_eq_zero]
      exact hz
    have hy_eq : y = ch13PRoot q (n+1) (2*k+2) := by
      refine t1392_unique q hq0 hq1 (n+1) (2*k+2) (by omega) (by omega) y ?_ ?_ hyz
      · exact lt_trans hr_lo hy.1
      · exact hy.2
    rw [hy_eq] at hy
    exact hy.1
  · exfalso
    rw [hj] at heven
    omega

/-- Iterate the odd step: for `m < n`, the odd-indexed root strictly decreases. -/
theorem t1392_chain_odd (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (i m : ℕ)
    (hi0 : 0 < i) (hi : i ≤ m) (hodd : i % 2 = 1) :
    ∀ n, m < n → ch13PRoot q n i < ch13PRoot q m i := by
  intro n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hmn
  induction d with
  | zero => exact t1392_step_odd q hq0 hq1 m i hi0 hi hodd
  | succ d ih =>
    exact (t1392_step_odd q hq0 hq1 (m + d + 1) i hi0 (by omega) hodd).trans ih

/-- Iterate the even step: for `m < n`, the even-indexed root strictly increases. -/
theorem t1392_chain_even (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (i m : ℕ)
    (hi0 : 0 < i) (hi : i ≤ m) (heven : i % 2 = 0) :
    ∀ n, m < n → ch13PRoot q m i < ch13PRoot q n i := by
  intro n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hmn
  induction d with
  | zero => exact t1392_step_even q hq0 hq1 m i hi0 hi heven
  | succ d ih =>
    exact ih.trans (t1392_step_even q hq0 hq1 (m + d + 1) i hi0 (by omega) heven)

end RamanujanLostNotebook.PartI


