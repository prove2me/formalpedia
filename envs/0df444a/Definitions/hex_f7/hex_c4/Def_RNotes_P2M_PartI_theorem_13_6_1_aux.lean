-- Prove2me | Definitions.hex_f7.hex_c4.Def_RNotes_P2M_PartI_theorem_13_6_1_aux
-- name    : RNotes_P2M_PartI_theorem_13_6_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:09:41.905361+00:00
-- url     : https://prove2.me/theorems/f7c4bebc-de6a-5ec6-b4ba-77f070dfb874
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_6_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_6_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 52 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_6_1_aux of the rnote repository at 968ff9e5.

import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open Filter Set
open scoped BigOperators Topology

namespace RamanujanLostNotebook.PartI

noncomputable section

private def k136Poch (q : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (1 - q ^ (k + 1))

private def k136A (q : ℝ) (n : ℕ) : ℝ :=
  (k136Poch q n)⁻¹

private def k136B (q u : ℝ) (n : ℕ) : ℝ :=
  k136A q n * u ^ n

private def k136D (q u : ℝ) (n : ℕ) : ℝ :=
  k136B q u (n + 1) - k136B q u n

private noncomputable def k136F (q x : ℝ) : ℝ :=
  ∑' n : ℕ, k136A q n * q ^ (n * n + n) * x ^ n

private theorem k136_factor_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (n : ℕ) : 0 < 1 - q ^ (n + 1) := by
  have hq : q < 1 := by linarith
  exact sub_pos.mpr (pow_lt_one₀ hq0.le hq (by omega))

private theorem k136Poch_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (n : ℕ) : 0 < k136Poch q n := by
  unfold k136Poch
  exact Finset.prod_pos fun k _ => k136_factor_pos q hq0 hq1 k

private theorem k136Poch_succ (q : ℝ) (n : ℕ) :
    k136Poch q (n + 1) = k136Poch q n * (1 - q ^ (n + 1)) := by
  simp [k136Poch, Finset.prod_range_succ]

private theorem k136A_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (n : ℕ) : 0 < k136A q n :=
  inv_pos.mpr (k136Poch_pos q hq0 hq1 n)

private theorem k136A_zero (q : ℝ) : k136A q 0 = 1 := by
  simp [k136A, k136Poch]

private theorem k136A_step (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (n : ℕ) :
    k136A q (n + 1) * (1 - q ^ (n + 1)) = k136A q n := by
  unfold k136A
  rw [k136Poch_succ]
  field_simp [(k136Poch_pos q hq0 hq1 n).ne',
    (k136_factor_pos q hq0 hq1 n).ne'] <;> ring

private theorem k136A_delta (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (n : ℕ) :
    k136A q (n + 1) - k136A q n =
      k136A q (n + 1) * q ^ (n + 1) := by
  rw [← k136A_step q hq0 hq1 n]
  ring

private theorem k136A_lt_succ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (n : ℕ) : k136A q n < k136A q (n + 1) := by
  rw [← sub_pos, k136A_delta q hq0 hq1]
  exact mul_pos (k136A_pos q hq0 hq1 _) (pow_pos hq0 _)

private theorem k136A_strictMono (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    StrictMono (k136A q) :=
  strictMono_nat_of_lt_succ (k136A_lt_succ q hq0 hq1)

private theorem k136B_zero (q u : ℝ) : k136B q u 0 = 1 := by
  simp [k136B, k136A_zero]

private theorem k136D_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (u : ℝ) (n : ℕ) :
    k136D q u n =
      k136A q (n + 1) * u ^ n * (u - 1 + q ^ (n + 1)) := by
  unfold k136D k136B
  rw [pow_succ, ← k136A_step q hq0 hq1 n]
  ring

private theorem k136D_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (u : ℝ) (hu : 1 ≤ u) (n : ℕ) : 0 < k136D q u n := by
  rw [k136D_eq q hq0 hq1]
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hf : 0 < u - 1 + q ^ (n + 1) := by
    nlinarith [pow_pos hq0 (n + 1)]
  exact mul_pos (mul_pos (k136A_pos q hq0 hq1 _) (pow_pos hu0 _)) hf

private theorem k136B_strictMono (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (u : ℝ) (hu : 1 ≤ u) : StrictMono (k136B q u) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := k136D_pos q hq0 hq1 u hu n
  simpa [k136D] using h

private theorem k136D_left_step (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (u : ℝ) (hu : 1 ≤ u) (n : ℕ) :
    q * k136D q u n ≤ k136D q u (n + 1) := by
  have hq : q < 1 := by linarith
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hpow : q ^ (n + 2) = q * q ^ (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    ring
  have hfac :
      q * (u - 1 + q ^ (n + 1)) ≤ u - 1 + q ^ (n + 2) := by
    rw [hpow]
    nlinarith [mul_nonneg (show 0 ≤ 1 - q by linarith)
      (show 0 ≤ u - 1 by linarith)]
  have hA : k136A q (n + 1) ≤ k136A q (n + 2) :=
    (k136A_strictMono q hq0 hq1).monotone (by omega)
  have huPow : u ^ n ≤ u ^ (n + 1) :=
    pow_le_pow_right₀ hu (Nat.le_succ n)
  have hAU :
      k136A q (n + 1) * u ^ n ≤ k136A q (n + 2) * u ^ (n + 1) := by
    calc
      k136A q (n + 1) * u ^ n
          ≤ k136A q (n + 2) * u ^ n :=
        mul_le_mul_of_nonneg_right hA (pow_nonneg hu0.le _)
      _ ≤ k136A q (n + 2) * u ^ (n + 1) :=
        mul_le_mul_of_nonneg_left huPow (k136A_pos q hq0 hq1 _).le
  rw [k136D_eq q hq0 hq1, k136D_eq q hq0 hq1]
  calc
    q * (k136A q (n + 1) * u ^ n * (u - 1 + q ^ (n + 1)))
        = (k136A q (n + 1) * u ^ n) *
            (q * (u - 1 + q ^ (n + 1))) := by ring
    _ ≤ (k136A q (n + 2) * u ^ (n + 1)) *
          (u - 1 + q ^ (n + 2)) := by
      exact mul_le_mul hAU hfac
        (mul_nonneg hq0.le (by nlinarith [pow_nonneg hq0.le (n + 1)]))
        (mul_nonneg (k136A_pos q hq0 hq1 _).le (pow_nonneg hu0.le _))
    _ = _ := by ring

private theorem k136D_right_step (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹) (n : ℕ) :
    q * (1 - q) * k136D q u (n + 1) ≤ k136D q u n := by
  have hq : q < 1 := by linarith
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hqu : q * u ≤ 1 := by
    calc
      q * u ≤ q * q⁻¹ := mul_le_mul_of_nonneg_left huq hq0.le
      _ = 1 := mul_inv_cancel₀ hq0.ne'
  have hp : q ^ (n + 2) ≤ q := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one hq0.le hq.le (by omega : 1 ≤ n + 2))
  have hcoef : q * (1 - q) * u ≤ 1 - q ^ (n + 2) := by
    have hm : q * (1 - q) * u ≤ 1 - q := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - q by linarith)
        (show 0 ≤ 1 - q * u by linarith)]
    linarith
  have hp' : q ^ (n + 2) ≤ q ^ (n + 1) :=
    pow_le_pow_of_le_one hq0.le hq.le (by omega)
  have hfac :
      u - 1 + q ^ (n + 2) ≤ u - 1 + q ^ (n + 1) := by linarith
  have hstep :
      k136A q (n + 2) * (1 - q ^ (n + 2)) = k136A q (n + 1) := by
    simpa only [show n + 1 + 1 = n + 2 by omega] using
      k136A_step q hq0 hq1 (n + 1)
  rw [k136D_eq q hq0 hq1, k136D_eq q hq0 hq1]
  calc
    q * (1 - q) *
        (k136A q (n + 2) * u ^ (n + 1) * (u - 1 + q ^ (n + 2)))
        = (k136A q (n + 2) * (q * (1 - q) * u)) *
            u ^ n * (u - 1 + q ^ (n + 2)) := by
              rw [pow_succ]
              ring
    _ ≤ (k136A q (n + 2) * (1 - q ^ (n + 2))) *
          u ^ n * (u - 1 + q ^ (n + 2)) := by
      have hAcoef :
          k136A q (n + 2) * (q * (1 - q) * u) ≤
            k136A q (n + 2) * (1 - q ^ (n + 2)) :=
        mul_le_mul_of_nonneg_left hcoef (k136A_pos q hq0 hq1 _).le
      have huPow0 : 0 ≤ u ^ n := pow_nonneg hu0.le n
      have hfac0 : 0 ≤ u - 1 + q ^ (n + 2) := by
        nlinarith [pow_nonneg hq0.le (n + 2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAcoef huPow0) hfac0
    _ = k136A q (n + 1) * u ^ n * (u - 1 + q ^ (n + 2)) := by
      rw [hstep]
    _ ≤ k136A q (n + 1) * u ^ n * (u - 1 + q ^ (n + 1)) := by
      exact mul_le_mul_of_nonneg_left hfac
        (mul_nonneg (k136A_pos q hq0 hq1 _).le (pow_nonneg hu0.le n))

private theorem k136B_step (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹) (n : ℕ) :
    q * (1 - q) * k136B q u (n + 1) ≤ k136B q u n := by
  have hq : q < 1 := by linarith
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hqu : q * u ≤ 1 := by
    calc
      q * u ≤ q * q⁻¹ := mul_le_mul_of_nonneg_left huq hq0.le
      _ = 1 := mul_inv_cancel₀ hq0.ne'
  have hp : q ^ (n + 1) ≤ q := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one hq0.le hq.le (by omega : 1 ≤ n + 1))
  have hcoef : q * (1 - q) * u ≤ 1 - q ^ (n + 1) := by
    have hm : q * (1 - q) * u ≤ 1 - q := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - q by linarith)
        (show 0 ≤ 1 - q * u by linarith)]
    linarith
  unfold k136B
  rw [pow_succ]
  calc
    q * (1 - q) * (k136A q (n + 1) * (u ^ n * u))
        = (k136A q (n + 1) * (q * (1 - q) * u)) * u ^ n := by ring
    _ ≤ (k136A q (n + 1) * (1 - q ^ (n + 1))) * u ^ n := by
      have hAcoef :
          k136A q (n + 1) * (q * (1 - q) * u) ≤
            k136A q (n + 1) * (1 - q ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hcoef (k136A_pos q hq0 hq1 _).le
      exact mul_le_mul_of_nonneg_right hAcoef (pow_nonneg hu0.le n)
    _ = k136A q n * u ^ n := by rw [k136A_step q hq0 hq1]

private theorem k136Poch_lower (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (n : ℕ) : (1 - q) ^ n ≤ k136Poch q n := by
  have hq : q < 1 := by linarith
  calc
    (1 - q) ^ n = ∏ _k ∈ Finset.range n, (1 - q) := by simp
    _ ≤ ∏ k ∈ Finset.range n, (1 - q ^ (k + 1)) := by
      apply Finset.prod_le_prod
      · intro k hk
        linarith
      · intro k hk
        have hp : q ^ (k + 1) ≤ q := by
          simpa only [pow_one] using
            (pow_le_pow_of_le_one hq0.le hq.le (by omega : 1 ≤ k + 1))
        linarith
    _ = k136Poch q n := rfl

private theorem k136A_le_pow_inv (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (n : ℕ) : k136A q n ≤ ((1 - q)⁻¹) ^ n := by
  rw [k136A, inv_eq_one_div]
  apply (div_le_iff₀ (k136Poch_pos q hq0 hq1 n)).2
  calc
    1 = ((1 - q)⁻¹) ^ n * (1 - q) ^ n := by
      rw [← mul_pow, inv_mul_cancel₀ (by linarith : 1 - q ≠ 0), one_pow]
    _ ≤ ((1 - q)⁻¹) ^ n * k136Poch q n :=
      mul_le_mul_of_nonneg_left (k136Poch_lower q hq0 hq1 n)
        (pow_nonneg (inv_nonneg.mpr (by linarith)) _)

private theorem k136Poch_cast (q : ℝ) (n : ℕ) :
    (k136Poch q n : ℂ) = qPoch (q : ℂ) (q : ℂ) n := by
  unfold k136Poch qPoch
  simp only [Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow]
  apply Finset.prod_congr rfl
  intro k hk
  rw [pow_succ]
  ring

private theorem k136A_cast (q : ℝ) (n : ℕ) :
    (k136A q n : ℂ) = (qPoch (q : ℂ) (q : ℂ) n)⁻¹ := by
  unfold k136A
  rw [Complex.ofReal_inv, k136Poch_cast]

private theorem k136F_cast (q x : ℝ) :
    (k136F q x : ℂ) = ch13KInf (q : ℂ) (x : ℂ) := by
  unfold k136F ch13KInf
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_pow, k136A_cast]
  simp only [div_eq_mul_inv]
  ring

private theorem k136_summable_square (q R : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (hR : 0 ≤ R) :
    Summable (fun n : ℕ => R ^ n * q ^ (n * n)) := by
  have hq : q < 1 := by linarith
  have ht : Tendsto (fun n : ℕ => R * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq).const_mul R
  have he : ∀ᶠ n : ℕ in atTop, R * q ^ n < (1 / 2 : ℝ) :=
    ht.eventually (Iio_mem_nhds (by norm_num))
  apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).of_norm_bounded_eventually_nat
  filter_upwards [he] with n hn
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg hR _) (pow_nonneg hq0.le _)),
    pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hR (pow_nonneg hq0.le _)) hn.le _

private theorem k136_weight_summable (q R : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (hR : 0 ≤ R) :
    Summable (fun n : ℕ => R ^ n * q ^ (n * n + n)) := by
  have hs := k136_summable_square q (R * q) hq0 hq1 (mul_nonneg hR hq0.le)
  refine hs.congr (fun n => ?_)
  rw [mul_pow, pow_add]
  ring

private theorem k136F_term_summable (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (x : ℝ) :
    Summable (fun n : ℕ => k136A q n * q ^ (n * n + n) * x ^ n) := by
  let R : ℝ := (1 - q)⁻¹ * |x|
  have hR : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (abs_nonneg x)
  apply Summable.of_norm_bounded (k136_weight_summable q R hq0 hq1 hR)
  intro n
  simp only [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (k136A_pos q hq0 hq1 n), abs_of_pos hq0]
  calc
    k136A q n * q ^ (n * n + n) * |x| ^ n
        ≤ ((1 - q)⁻¹) ^ n * q ^ (n * n + n) * |x| ^ n := by
          gcongr
          exact k136A_le_pow_inv q hq0 hq1 n
    _ = R ^ n * q ^ (n * n + n) := by
      dsimp [R]
      rw [mul_pow]
      ring

private theorem k136F_continuousOn (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (R : ℝ) (hR : 0 ≤ R) (s : Set ℝ)
    (hs : ∀ x ∈ s, |x| ≤ R) : ContinuousOn (k136F q) s := by
  let M : ℝ := (1 - q)⁻¹ * R
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) hR
  unfold k136F
  apply continuousOn_tsum (u := fun n : ℕ => M ^ n * q ^ (n * n + n))
  · intro n
    fun_prop
  · exact k136_weight_summable q M hq0 hq1 hM
  · intro n x hx
    have hxR := hs x hx
    simp only [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (k136A_pos q hq0 hq1 n), abs_of_pos hq0]
    calc
      k136A q n * q ^ (n * n + n) * |x| ^ n
          ≤ ((1 - q)⁻¹) ^ n * q ^ (n * n + n) * R ^ n := by
            calc
              k136A q n * q ^ (n * n + n) * |x| ^ n
                  ≤ ((1 - q)⁻¹) ^ n * q ^ (n * n + n) * |x| ^ n := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (k136A_le_pow_inv q hq0 hq1 n)
                    (pow_nonneg hq0.le _))
                  (pow_nonneg (abs_nonneg x) _)
              _ ≤ ((1 - q)⁻¹) ^ n * q ^ (n * n + n) * R ^ n := by
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (abs_nonneg x) hxR n)
                  (mul_nonneg
                    (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
                    (pow_nonneg hq0.le _))
      _ = M ^ n * q ^ (n * n + n) := by
        dsimp [M]
        rw [mul_pow]
        ring

private def k136C (q : ℝ) (N : ℕ) (u : ℝ) (r : ℕ) : ℝ :=
  if r < N then
    q ^ (r * (r + 1)) *
      (k136B q u (N + r) - k136B q u (N - 1 - r))
  else
    q ^ (r * (r + 1)) * k136B q u (N + r)

private theorem k136C_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) (hu : 1 ≤ u) (r : ℕ) :
    0 < k136C q N u r := by
  by_cases hr : r < N
  · rw [k136C, if_pos hr]
    exact mul_pos (pow_pos hq0 _)
      (sub_pos.mpr ((k136B_strictMono q hq0 hq1 u hu) (by omega)))
  · rw [k136C, if_neg hr]
    exact mul_pos (pow_pos hq0 _)
      (mul_pos (k136A_pos q hq0 hq1 _) (pow_pos (zero_lt_one.trans_le hu) _))

private theorem k136_coeff_small (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    q ^ 2 * (q + 2) < q * (1 - q) := by
  have hqq : q ^ 2 < q / 4 := by
    nlinarith [mul_pos hq0 (sub_pos.mpr hq1)]
  nlinarith

private theorem k136C_succ_pair (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹)
    (r : ℕ) (hr : r + 1 < N) :
    k136C q N u (r + 1) < k136C q N u r := by
  let a := N - 1 - r
  let b := N + r
  let d := 2 * r + 2
  let S := k136B q u b - k136B q u a
  have hra : r < N := by omega
  have ha : 0 < a := by dsimp [a]; omega
  have hab : a < b := by dsimp [a, b]; omega
  have hS : 0 < S := by
    dsimp [S]
    exact sub_pos.mpr ((k136B_strictMono q hq0 hq1 u hu) hab)
  have hDa : k136D q u a ≤ S := by
    dsimp [k136D, S]
    have hm := (k136B_strictMono q hq0 hq1 u hu).monotone
      (show a + 1 ≤ b by omega)
    linarith
  have hDb : k136D q u (b - 1) ≤ S := by
    dsimp [k136D, S]
    rw [show b - 1 + 1 = b by omega]
    have hm := (k136B_strictMono q hq0 hq1 u hu).monotone
      (show a ≤ b - 1 by omega)
    linarith
  have hleft0 := k136D_left_step q hq0 hq1 u hu (a - 1)
  have hleft1 : q * k136D q u (a - 1) ≤ k136D q u a := by
    simpa only [show a - 1 + 1 = a by omega] using hleft0
  have hleft : q * (1 - q) * k136D q u (a - 1) ≤ S := by
    calc
      q * (1 - q) * k136D q u (a - 1)
          = (1 - q) * (q * k136D q u (a - 1)) := by ring
      _ ≤ 1 * (q * k136D q u (a - 1)) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg hq0.le (k136D_pos q hq0 hq1 u hu _).le)
      _ = q * k136D q u (a - 1) := one_mul _
      _ ≤ k136D q u a := hleft1
      _ ≤ S := hDa
  have hright0 := k136D_right_step q hq0 hq1 u hu huq (b - 1)
  have hright : q * (1 - q) * k136D q u b ≤ S := by
    calc
      q * (1 - q) * k136D q u b
          ≤ k136D q u (b - 1) := by
            simpa only [show b - 1 + 1 = b by omega] using hright0
      _ ≤ S := hDb
  have hext :
      k136B q u (b + 1) - k136B q u (a - 1) =
        k136D q u (a - 1) + S + k136D q u b := by
    dsimp [k136D, S]
    rw [show a - 1 + 1 = a by omega]
    ring
  have hmid : q * (1 - q) * S ≤ q * S := by
    calc
      q * (1 - q) * S = (1 - q) * (q * S) := by ring
      _ ≤ 1 * (q * S) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hq0.le hS.le)
      _ = q * S := one_mul _
  have hbound :
      q * (1 - q) *
          (k136B q u (b + 1) - k136B q u (a - 1)) ≤
        (q + 2) * S := by
    rw [hext]
    calc
      q * (1 - q) * (k136D q u (a - 1) + S + k136D q u b)
          = q * (1 - q) * k136D q u (a - 1) +
              q * (1 - q) * S + q * (1 - q) * k136D q u b := by ring
      _ ≤ S + q * S + S := add_le_add (add_le_add hleft hmid) hright
      _ = (q + 2) * S := by ring
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hpow : q ^ d ≤ q ^ 2 :=
    pow_le_pow_of_le_one hq0.le (by linarith) hd
  have hcoef : q ^ d * (q + 2) < q * (1 - q) :=
    (mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ q + 2)).trans_lt
      (k136_coeff_small q hq0 hq1)
  have hden : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hmul :
      q * (1 - q) *
          (q ^ d * (k136B q u (b + 1) - k136B q u (a - 1))) <
        q * (1 - q) * S := by
    calc
      q * (1 - q) *
          (q ^ d * (k136B q u (b + 1) - k136B q u (a - 1)))
          = q ^ d *
              (q * (1 - q) *
                (k136B q u (b + 1) - k136B q u (a - 1))) := by ring
      _ ≤ q ^ d * ((q + 2) * S) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg hq0.le _)
      _ = (q ^ d * (q + 2)) * S := by ring
      _ < (q * (1 - q)) * S := by
        have hp : 0 < ((q * (1 - q)) - q ^ d * (q + 2)) * S :=
          mul_pos (sub_pos.mpr hcoef) hS
        nlinarith
      _ = q * (1 - q) * S := by ring
  have hinner :
      q ^ d * (k136B q u (b + 1) - k136B q u (a - 1)) < S := by
    by_contra hnot
    have hge :
        S ≤ q ^ d * (k136B q u (b + 1) - k136B q u (a - 1)) :=
      le_of_not_gt hnot
    have hscaled := mul_le_mul_of_nonneg_left hge hden.le
    exact (not_lt_of_ge hscaled) hmul
  have hb1 : N + (r + 1) = b + 1 := by dsimp [b]; omega
  have ha1 : N - 1 - (r + 1) = a - 1 := by dsimp [a]; omega
  have hepow : (r + 1) * (r + 1 + 1) = r * (r + 1) + d := by
    dsimp [d]
    ring
  calc
    k136C q N u (r + 1) =
        q ^ (r * (r + 1)) *
          (q ^ d * (k136B q u (b + 1) - k136B q u (a - 1))) := by
      rw [k136C, if_pos hr, hb1, ha1, hepow, pow_add]
      ring
    _ < q ^ (r * (r + 1)) * S := by
      have hp : 0 < q ^ (r * (r + 1)) *
          (S - q ^ d * (k136B q u (b + 1) - k136B q u (a - 1))) :=
        mul_pos (pow_pos hq0 _) (sub_pos.mpr hinner)
      nlinarith
    _ = k136C q N u r := by
      simp only [k136C, if_pos hra]
      rfl

private theorem k136_transition_core (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (hN : 0 < N) (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹) :
    q ^ (2 * N) * k136B q u (2 * N) <
      k136B q u (2 * N - 1) - k136B q u 0 := by
  let b := 2 * N - 1
  let S := k136B q u b - k136B q u 0
  have hb : 0 < b := by dsimp [b]; omega
  have hS : 0 < S := by
    dsimp [S]
    exact sub_pos.mpr ((k136B_strictMono q hq0 hq1 u hu) (by omega))
  have hD0 : k136D q u 0 ≤ S := by
    dsimp [k136D, S]
    have hm := (k136B_strictMono q hq0 hq1 u hu).monotone
      (show 1 ≤ b by omega)
    linarith
  have hA1 : 1 < k136A q 1 := by
    simpa only [k136A_zero] using k136A_lt_succ q hq0 hq1 0
  have hD0q : q < k136D q u 0 := by
    rw [k136D_eq q hq0 hq1]
    simp only [Nat.zero_add, pow_zero, pow_one, mul_one]
    have hf : q ≤ u - 1 + q := by linarith
    calc
      q = 1 * q := by ring
      _ < k136A q 1 * q := by
        have hp : 0 < (k136A q 1 - 1) * q :=
          mul_pos (sub_pos.mpr hA1) hq0
        nlinarith
      _ ≤ k136A q 1 * (u - 1 + q) :=
        mul_le_mul_of_nonneg_left hf (k136A_pos q hq0 hq1 _).le
  have hqS : q < S := hD0q.trans_le hD0
  have hDb : k136D q u (b - 1) ≤ S := by
    dsimp [k136D, S]
    rw [show b - 1 + 1 = b by omega]
    have hm := (k136B_strictMono q hq0 hq1 u hu).monotone
      (show 0 ≤ b - 1 by omega)
    linarith
  have hright0 := k136D_right_step q hq0 hq1 u hu huq (b - 1)
  have hright : q * (1 - q) * k136D q u b ≤ S := by
    calc
      q * (1 - q) * k136D q u b
          ≤ k136D q u (b - 1) := by
            simpa only [show b - 1 + 1 = b by omega] using hright0
      _ ≤ S := hDb
  have hext : k136B q u (2 * N) = 1 + S + k136D q u b := by
    rw [show 2 * N = b + 1 by dsimp [b]; omega]
    dsimp [k136D, S]
    rw [k136B_zero]
    ring
  have hmid : q * (1 - q) * S ≤ q * S := by
    calc
      q * (1 - q) * S = (1 - q) * (q * S) := by ring
      _ ≤ 1 * (q * S) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hq0.le hS.le)
      _ = q * S := one_mul _
  have hconst : q * (1 - q) ≤ q := by nlinarith
  have hbound :
      q * (1 - q) * k136B q u (2 * N) ≤ q + (q + 1) * S := by
    rw [hext]
    calc
      q * (1 - q) * (1 + S + k136D q u b)
          = q * (1 - q) + q * (1 - q) * S +
              q * (1 - q) * k136D q u b := by ring
      _ ≤ q + q * S + S := add_le_add (add_le_add hconst hmid) hright
      _ = q + (q + 1) * S := by ring
  have hpow : q ^ (2 * N) ≤ q ^ 2 :=
    pow_le_pow_of_le_one hq0.le (by linarith) (by omega)
  have hfirst : q ^ (2 * N) * q < q ^ 2 * S := by
    calc
      q ^ (2 * N) * q ≤ q ^ 2 * q :=
        mul_le_mul_of_nonneg_right hpow hq0.le
      _ < q ^ 2 * S := by
        have hp : 0 < q ^ 2 * (S - q) :=
          mul_pos (pow_pos hq0 2) (sub_pos.mpr hqS)
        nlinarith
  have hsecond :
      q ^ (2 * N) * (q + 1) * S ≤ q ^ 2 * (q + 1) * S := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ q + 1)) hS.le
  have hden : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hmul :
      q * (1 - q) * (q ^ (2 * N) * k136B q u (2 * N)) <
        q * (1 - q) *
          (k136B q u (2 * N - 1) - k136B q u 0) := by
    calc
      q * (1 - q) * (q ^ (2 * N) * k136B q u (2 * N))
          = q ^ (2 * N) * (q * (1 - q) * k136B q u (2 * N)) := by ring
      _ ≤ q ^ (2 * N) * (q + (q + 1) * S) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg hq0.le _)
      _ = q ^ (2 * N) * q + q ^ (2 * N) * (q + 1) * S := by ring
      _ < q ^ 2 * S + q ^ 2 * (q + 1) * S :=
        add_lt_add_of_lt_of_le hfirst hsecond
      _ = (q ^ 2 * (q + 2)) * S := by ring
      _ < (q * (1 - q)) * S := by
        have hp : 0 <
            ((q * (1 - q)) - q ^ 2 * (q + 2)) * S :=
          mul_pos (sub_pos.mpr (k136_coeff_small q hq0 hq1)) hS
        nlinarith
      _ = q * (1 - q) *
          (k136B q u (2 * N - 1) - k136B q u 0) := by
        dsimp [S, b]
  by_contra hnot
  have hge :
      k136B q u (2 * N - 1) - k136B q u 0 ≤
        q ^ (2 * N) * k136B q u (2 * N) := le_of_not_gt hnot
  have hscaled := mul_le_mul_of_nonneg_left hge hden.le
  exact (not_lt_of_ge hscaled) hmul

private theorem k136C_succ_transition (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹)
    (r : ℕ) (hr : r < N) (hrn : ¬r + 1 < N) :
    k136C q N u (r + 1) < k136C q N u r := by
  have hN : 0 < N := by omega
  have hre : r = N - 1 := by omega
  subst r
  have hcore := k136_transition_core q hq0 hq1 N hN u hu huq
  have hepow : N * (N + 1) = (N - 1) * N + 2 * N := by
    let m := N - 1
    have hNm : N = m + 1 := by
      dsimp [m]
      omega
    rw [hNm]
    simp only [Nat.add_sub_cancel]
    ring
  calc
    k136C q N u (N - 1 + 1) =
        q ^ ((N - 1) * N) *
          (q ^ (2 * N) * k136B q u (2 * N)) := by
      rw [show N - 1 + 1 = N by omega, k136C,
        if_neg (lt_irrefl N), show N + N = 2 * N by omega,
        hepow, pow_add]
      ring
    _ < q ^ ((N - 1) * N) *
        (k136B q u (2 * N - 1) - k136B q u 0) := by
      have hp : 0 < q ^ ((N - 1) * N) *
          ((k136B q u (2 * N - 1) - k136B q u 0) -
            q ^ (2 * N) * k136B q u (2 * N)) :=
        mul_pos (pow_pos hq0 _) (sub_pos.mpr hcore)
      nlinarith
    _ = k136C q N u (N - 1) := by
      rw [k136C, if_pos (by omega : N - 1 < N),
        show (N - 1) + 1 = N by omega,
        show N + (N - 1) = 2 * N - 1 by omega,
        show N - 1 - (N - 1) = 0 by omega]

private theorem k136C_succ_tail (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹)
    (r : ℕ) (hr : ¬r < N) :
    k136C q N u (r + 1) < k136C q N u r := by
  let d := 2 * r + 2
  let k := N + r
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hpow : q ^ d ≤ q ^ 2 :=
    pow_le_pow_of_le_one hq0.le (by linarith) hd
  have hbase : q ^ 2 < q * (1 - q) := by nlinarith
  have hcoef : q ^ d < q * (1 - q) := hpow.trans_lt hbase
  have hB := k136B_step q hq0 hq1 u hu huq k
  have hBpos : 0 < k136B q u (k + 1) :=
    mul_pos (k136A_pos q hq0 hq1 _)
      (pow_pos (zero_lt_one.trans_le hu) _)
  have hinner : q ^ d * k136B q u (k + 1) < k136B q u k := by
    calc
      q ^ d * k136B q u (k + 1)
          < (q * (1 - q)) * k136B q u (k + 1) := by
        have hp : 0 < ((q * (1 - q)) - q ^ d) * k136B q u (k + 1) :=
          mul_pos (sub_pos.mpr hcoef) hBpos
        nlinarith
      _ ≤ k136B q u k := hB
  have hb1 : N + (r + 1) = k + 1 := by dsimp [k]; omega
  have hepow : (r + 1) * (r + 1 + 1) = r * (r + 1) + d := by
    dsimp [d]
    ring
  calc
    k136C q N u (r + 1) =
        q ^ (r * (r + 1)) * (q ^ d * k136B q u (k + 1)) := by
      rw [k136C, if_neg (by omega : ¬r + 1 < N), hb1, hepow, pow_add]
      ring
    _ < q ^ (r * (r + 1)) * k136B q u k := by
      have hp : 0 < q ^ (r * (r + 1)) *
          (k136B q u k - q ^ d * k136B q u (k + 1)) :=
        mul_pos (pow_pos hq0 _) (sub_pos.mpr hinner)
      nlinarith
    _ = k136C q N u r := by
      rw [k136C, if_neg hr]

private theorem k136C_succ_lt (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹) (r : ℕ) :
    k136C q N u (r + 1) < k136C q N u r := by
  by_cases hp : r + 1 < N
  · exact k136C_succ_pair q hq0 hq1 N u hu huq r hp
  by_cases hr : r < N
  · exact k136C_succ_transition q hq0 hq1 N u hu huq r hr hp
  · exact k136C_succ_tail q hq0 hq1 N u hu huq r hr

private theorem k136C_antitone (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹) :
    Antitone (k136C q N u) :=
  antitone_nat_of_succ_le fun r =>
    (k136C_succ_lt q hq0 hq1 N u hu huq r).le

private theorem k136C_summable (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) (hu : 1 ≤ u) : Summable (k136C q N u) := by
  let R : ℝ := (1 - q)⁻¹ * u
  have hR : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (inv_nonneg.mpr (by linarith))
      (zero_lt_one.trans_le hu).le
  apply Summable.of_norm_bounded
    ((k136_weight_summable q R hq0 hq1 hR).mul_left (R ^ N))
  intro r
  rw [Real.norm_eq_abs, abs_of_pos (k136C_pos q hq0 hq1 N u hu r)]
  have hCup :
      k136C q N u r ≤ q ^ (r * (r + 1)) * k136B q u (N + r) := by
    by_cases hr : r < N
    · rw [k136C, if_pos hr]
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg (k136A_pos q hq0 hq1 _).le
          (pow_nonneg (zero_lt_one.trans_le hu).le _)))
        (pow_nonneg hq0.le _)
    · rw [k136C, if_neg hr]
  have hB : k136B q u (N + r) ≤ R ^ (N + r) := by
    unfold k136B
    calc
      k136A q (N + r) * u ^ (N + r)
          ≤ ((1 - q)⁻¹) ^ (N + r) * u ^ (N + r) := by
            gcongr
            exact k136A_le_pow_inv q hq0 hq1 (N + r)
      _ = R ^ (N + r) := by
        dsimp [R]
        rw [mul_pow]
  calc
    k136C q N u r
        ≤ q ^ (r * (r + 1)) * k136B q u (N + r) := hCup
    _ ≤ q ^ (r * (r + 1)) * R ^ (N + r) :=
      mul_le_mul_of_nonneg_left hB (pow_nonneg hq0.le _)
    _ = R ^ N * (R ^ r * q ^ (r * r + r)) := by
      rw [pow_add]
      ring

private def k136G (q : ℝ) (N : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ N * q ^ (N * (N - 1)) *
    (k136A q j * q ^ (j * j + j) * (-(u / q ^ (2 * N))) ^ j)

private theorem k136G_right (q : ℝ) (hq0 : 0 < q) (N : ℕ) (u : ℝ) (r : ℕ) :
    k136G q N u (N + r) =
      (-1 : ℝ) ^ r * q ^ (r * (r + 1)) * k136B q u (N + r) := by
  have hs : (-1 : ℝ) ^ N * (-1 : ℝ) ^ (N + r) = (-1 : ℝ) ^ r := by
    rw [pow_add]
    have hh : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℝ) ^ N * ((-1 : ℝ) ^ N * (-1 : ℝ) ^ r)
          = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) * (-1 : ℝ) ^ r := by ring
      _ = (-1 : ℝ) ^ r := by rw [hh, one_mul]
  have he :
      N * (N - 1) + ((N + r) * (N + r) + (N + r)) =
        (2 * N) * (N + r) + r * (r + 1) := by
    cases N with
    | zero => simp; ring
    | succ N => simp; ring
  have hq :
      q ^ (N * (N - 1)) * q ^ ((N + r) * (N + r) + (N + r)) /
          (q ^ (2 * N)) ^ (N + r) = q ^ (r * (r + 1)) := by
    rw [← pow_add, ← pow_mul, he, pow_add]
    field_simp [hq0.ne']
  have hx :
      (-(u / q ^ (2 * N))) ^ (N + r) =
        (-1 : ℝ) ^ (N + r) * u ^ (N + r) /
          (q ^ (2 * N)) ^ (N + r) := by
    rw [show -(u / q ^ (2 * N)) = (-1 : ℝ) * u / q ^ (2 * N) by ring,
      div_pow, mul_pow]
  unfold k136G k136B
  rw [hx]
  calc
    (-1 : ℝ) ^ N * q ^ (N * (N - 1)) *
        (k136A q (N + r) * q ^ ((N + r) * (N + r) + (N + r)) *
          ((-1 : ℝ) ^ (N + r) * u ^ (N + r) /
            (q ^ (2 * N)) ^ (N + r)))
        = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ (N + r)) *
            k136A q (N + r) * u ^ (N + r) *
              (q ^ (N * (N - 1)) * q ^ ((N + r) * (N + r) + (N + r)) /
                (q ^ (2 * N)) ^ (N + r)) := by ring
    _ = _ := by rw [hs, hq]; ring

private theorem k136G_left (q : ℝ) (hq0 : 0 < q) (N : ℕ) (u : ℝ) (r : ℕ)
    (hr : r < N) :
    k136G q N u (N - 1 - r) =
      -((-1 : ℝ) ^ r * q ^ (r * (r + 1)) *
        k136B q u (N - 1 - r)) := by
  let a := N - 1 - r
  have hN : N = a + r + 1 := by dsimp [a]; omega
  have hs : (-1 : ℝ) ^ N * (-1 : ℝ) ^ a = -(-1 : ℝ) ^ r := by
    rw [hN, pow_add, pow_add, pow_one]
    have hh : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℝ) ^ a * (-1 : ℝ) ^ r * (-1 : ℝ) * (-1 : ℝ) ^ a
          = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ a) *
              ((-1 : ℝ) ^ r * (-1 : ℝ)) := by ring
      _ = -(-1 : ℝ) ^ r := by rw [hh, one_mul]; ring
  have he :
      N * (N - 1) + (a * a + a) = (2 * N) * a + r * (r + 1) := by
    have hNm : N - 1 = a + r := by omega
    rw [hNm, hN]
    ring
  have hq :
      q ^ (N * (N - 1)) * q ^ (a * a + a) /
          (q ^ (2 * N)) ^ a = q ^ (r * (r + 1)) := by
    rw [← pow_add, ← pow_mul, he, pow_add]
    field_simp [hq0.ne']
  have hx :
      (-(u / q ^ (2 * N))) ^ a =
        (-1 : ℝ) ^ a * u ^ a / (q ^ (2 * N)) ^ a := by
    rw [show -(u / q ^ (2 * N)) = (-1 : ℝ) * u / q ^ (2 * N) by ring,
      div_pow, mul_pow]
  unfold k136G k136B
  change (-1 : ℝ) ^ N * q ^ (N * (N - 1)) *
      (k136A q a * q ^ (a * a + a) * (-(u / q ^ (2 * N))) ^ a) = _
  rw [hx]
  calc
    (-1 : ℝ) ^ N * q ^ (N * (N - 1)) *
        (k136A q a * q ^ (a * a + a) *
          ((-1 : ℝ) ^ a * u ^ a / (q ^ (2 * N)) ^ a))
        = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ a) * k136A q a * u ^ a *
            (q ^ (N * (N - 1)) * q ^ (a * a + a) /
              (q ^ (2 * N)) ^ a) := by ring
    _ = _ := by rw [hs, hq]; ring

private theorem k136G_right_C (q : ℝ) (hq0 : 0 < q) (N : ℕ) (u : ℝ) (r : ℕ)
    (hr : ¬r < N) :
    k136G q N u (N + r) = (-1 : ℝ) ^ r * k136C q N u r := by
  rw [k136G_right q hq0, k136C, if_neg hr]
  ring

private theorem k136G_summable (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) : Summable (k136G q N u) := by
  have hs := k136F_term_summable q hq0 hq1 (-(u / q ^ (2 * N)))
  have hm := hs.mul_left ((-1 : ℝ) ^ N * q ^ (N * (N - 1)))
  change Summable (fun j : ℕ =>
    (-1 : ℝ) ^ N * q ^ (N * (N - 1)) *
      (k136A q j * q ^ (j * j + j) * (-(u / q ^ (2 * N))) ^ j))
  exact hm

private theorem k136_alt_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹) :
    0 < ∑' r : ℕ, (-1 : ℝ) ^ r * k136C q N u r := by
  have hs := k136C_summable q hq0 hq1 N u hu
  have ht := hs.tendsto_alternating_series_tsum
  have hle0 :=
    (k136C_antitone q hq0 hq1 N u hu huq).alternating_series_le_tendsto ht 1
  have hle : k136C q N u 0 - k136C q N u 1 ≤
      ∑' r : ℕ, (-1 : ℝ) ^ r * k136C q N u r := by
    simpa [Finset.sum_range_succ] using hle0
  exact (sub_pos.mpr (k136C_succ_lt q hq0 hq1 N u hu huq 0)).trans_le hle

private theorem k136_pairing (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹) :
    (-1 : ℝ) ^ N * q ^ (N * (N - 1)) *
        k136F q (-(u / q ^ (2 * N))) =
      ∑' r : ℕ, (-1 : ℝ) ^ r * k136C q N u r := by
  let g : ℕ → ℝ := k136G q N u
  let c : ℕ → ℝ := k136C q N u
  have hg : Summable g := k136G_summable q hq0 hq1 N u
  have hc : Summable c := k136C_summable q hq0 hq1 N u hu
  have ha : Summable (fun r : ℕ => (-1 : ℝ) ^ r * c r) := hc.alternating
  have hleft :
      (-1 : ℝ) ^ N * q ^ (N * (N - 1)) *
          k136F q (-(u / q ^ (2 * N))) = ∑' j : ℕ, g j := by
    dsimp [g]
    unfold k136F k136G
    rw [← tsum_mul_left]
  have hgsplit := hg.sum_add_tsum_nat_add N
  have hright : Summable (fun r : ℕ => g (r + N)) :=
    (summable_nat_add_iff N).2 hg
  have hrsplit := hright.sum_add_tsum_nat_add N
  have hasplit := ha.sum_add_tsum_nat_add N
  have hpair (r : ℕ) (hr : r < N) :
      g (N - 1 - r) + g (r + N) = (-1 : ℝ) ^ r * c r := by
    dsimp [g, c]
    rw [k136G_left q hq0 N u r hr,
      show r + N = N + r by omega, k136G_right q hq0 N u r,
      k136C, if_pos hr]
    ring
  have hfin :
      (∑ r ∈ Finset.range N, g (N - 1 - r)) +
          (∑ r ∈ Finset.range N, g (r + N)) =
        ∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * c r := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    exact hpair r (Finset.mem_range.mp hr)
  have htail :
      (∑' k : ℕ, g ((k + N) + N)) =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + N) * c (k + N) := by
    apply tsum_congr
    intro k
    dsimp [g, c]
    rw [show (k + N) + N = N + (k + N) by omega,
      k136G_right_C q hq0 N u (k + N) (by omega)]
  rw [hleft]
  calc
    (∑' j : ℕ, g j)
        = (∑ j ∈ Finset.range N, g j) + ∑' r : ℕ, g (r + N) := hgsplit.symm
    _ = (∑ r ∈ Finset.range N, g (N - 1 - r)) +
          ∑' r : ℕ, g (r + N) := by
            rw [← Finset.sum_range_reflect g N]
    _ = (∑ r ∈ Finset.range N, g (N - 1 - r)) +
          ((∑ r ∈ Finset.range N, g (r + N)) +
            ∑' k : ℕ, g ((k + N) + N)) := by rw [← hrsplit]
    _ = ((∑ r ∈ Finset.range N, g (N - 1 - r)) +
          (∑ r ∈ Finset.range N, g (r + N))) +
            ∑' k : ℕ, g ((k + N) + N) := by ring
    _ = (∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * c r) +
          ∑' k : ℕ, (-1 : ℝ) ^ (k + N) * c (k + N) := by
            rw [hfin, htail]
    _ = ∑' r : ℕ, (-1 : ℝ) ^ r * c r := hasplit

private theorem k136_lower_slice_sign (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (u : ℝ) (hu : 1 ≤ u) (huq : u ≤ q⁻¹) :
    0 < (-1 : ℝ) ^ N * k136F q (-(u / q ^ (2 * N))) := by
  have hp := k136_alt_pos q hq0 hq1 N u hu huq
  rw [← k136_pairing q hq0 hq1 N u hu huq] at hp
  have he :
      (-1 : ℝ) ^ N * q ^ (N * (N - 1)) *
          k136F q (-(u / q ^ (2 * N))) =
        q ^ (N * (N - 1)) *
          ((-1 : ℝ) ^ N * k136F q (-(u / q ^ (2 * N)))) := by ring
  rw [he] at hp
  by_contra! hn
  exact (not_lt_of_ge
    (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq0.le _) hn)) hp

private theorem k136_narrow_exists (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (hN : 0 < N) :
    ∃ x : ℝ, -(q ^ (2 * N))⁻¹ < x ∧
      x < -(q ^ (2 * N - 1))⁻¹ ∧
      ch13KInf (q : ℂ) (x : ℂ) = 0 := by
  let lo : ℝ := -(q ^ (2 * N))⁻¹
  let hi : ℝ := -(q ^ (2 * N - 1))⁻¹
  let R : ℝ := (q ^ (2 * N))⁻¹
  let f : ℝ → ℝ := fun x => (-1 : ℝ) ^ N * k136F q x
  have hR : 0 ≤ R := by
    dsimp [R]
    exact inv_nonneg.mpr (pow_nonneg hq0.le _)
  have hlo : 0 < f lo := by
    dsimp [f, lo]
    simpa only [one_div] using
      k136_lower_slice_sign q hq0 hq1 N 1 (by norm_num)
        ((one_le_inv₀ hq0).2 (by linarith))
  have harg : -(q⁻¹ / q ^ (2 * (N - 1))) = hi := by
    dsimp [hi]
    rw [show 2 * N - 1 = 2 * (N - 1) + 1 by omega, pow_succ]
    field_simp [hq0.ne'] <;> ring
  have hupper : 0 < (-1 : ℝ) ^ (N - 1) * k136F q hi := by
    rw [← harg]
    exact k136_lower_slice_sign q hq0 hq1 (N - 1) q⁻¹
      ((one_le_inv₀ hq0).2 (by linarith)) le_rfl
  have hsign : (-1 : ℝ) ^ N = -(-1 : ℝ) ^ (N - 1) := by
    calc
      (-1 : ℝ) ^ N = (-1 : ℝ) ^ ((N - 1) + 1) := by
        rw [show (N - 1) + 1 = N by omega]
      _ = (-1 : ℝ) ^ (N - 1) * (-1 : ℝ) := by rw [pow_succ]
      _ = -(-1 : ℝ) ^ (N - 1) := by ring
  have hhi : f hi < 0 := by
    dsimp [f]
    rw [hsign]
    linarith
  have horder : lo < hi := by
    dsimp [lo, hi]
    apply neg_lt_neg
    exact (inv_lt_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2
      (pow_lt_pow_right_of_lt_one₀ hq0 (by linarith) (by omega))
  have habs (x : ℝ) (hx : x ∈ Set.Icc lo hi) : |x| ≤ R := by
    have hhi0 : hi < 0 := by
      dsimp [hi]
      exact neg_neg_of_pos (inv_pos.mpr (pow_pos hq0 _))
    have hlo' := hx.1
    rw [abs_of_nonpos (hx.2.trans hhi0.le)]
    dsimp [lo] at hlo'
    dsimp [R]
    linarith
  have hcF : ContinuousOn (k136F q) (Set.Icc lo hi) :=
    k136F_continuousOn q hq0 hq1 R hR (Set.Icc lo hi) habs
  have hcf : ContinuousOn f (Set.Icc lo hi) := by
    dsimp [f]
    exact continuousOn_const.mul hcF
  have hm : (0 : ℝ) ∈ Set.Ioo (f hi) (f lo) := ⟨hhi, hlo⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' horder.le hcf hm
  have hz : k136F q x = 0 :=
    (mul_eq_zero.mp hfx).resolve_left (pow_ne_zero _ (by norm_num))
  refine ⟨x, hx.1, hx.2, ?_⟩
  rw [← k136F_cast, hz]
  simp

private theorem k136_broad_lower_lt (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) :
    -(q ^ (2 * N + 1))⁻¹ < -(q ^ (2 * N))⁻¹ := by
  apply neg_lt_neg
  exact (inv_lt_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2
    (pow_lt_pow_right_of_lt_one₀ hq0 (by linarith) (by omega))

private theorem k136_lower_slice_ne_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (x : ℝ)
    (hlo : -(q ^ (2 * N + 1))⁻¹ < x)
    (hhi : x ≤ -(q ^ (2 * N))⁻¹) :
    ch13KInf (q : ℂ) (x : ℂ) ≠ 0 := by
  let u : ℝ := -x * q ^ (2 * N)
  have hp : 0 < q ^ (2 * N) := pow_pos hq0 _
  have hu : 1 ≤ u := by
    have hneg : (q ^ (2 * N))⁻¹ ≤ -x := by
      simpa only [neg_neg] using neg_le_neg hhi
    have hcancel : (q ^ (2 * N))⁻¹ * q ^ (2 * N) = 1 :=
      inv_mul_cancel₀ hp.ne'
    dsimp [u]
    calc
      1 = (q ^ (2 * N))⁻¹ * q ^ (2 * N) := hcancel.symm
      _ ≤ -x * q ^ (2 * N) :=
        mul_le_mul_of_nonneg_right hneg hp.le
  have huq : u ≤ q⁻¹ := by
    have hneg : -x < (q ^ (2 * N + 1))⁻¹ := by
      simpa only [neg_neg] using neg_lt_neg hlo
    have he : (q ^ (2 * N + 1))⁻¹ * q ^ (2 * N) = q⁻¹ := by
      field_simp [hq0.ne'] <;> ring
    have hlt : u < q⁻¹ := by
      dsimp [u]
      calc
        -x * q ^ (2 * N) <
            (q ^ (2 * N + 1))⁻¹ * q ^ (2 * N) :=
          mul_lt_mul_of_pos_right hneg hp
        _ = q⁻¹ := he
    exact hlt.le
  have hx : x = -(u / q ^ (2 * N)) := by
    dsimp [u]
    field_simp [hp.ne'] <;> ring
  have hs := k136_lower_slice_sign q hq0 hq1 N u hu huq
  rw [← hx] at hs
  intro hz
  have hz' : k136F q x = 0 :=
    Complex.ofReal_eq_zero.mp ((k136F_cast q x).trans hz)
  rw [hz', mul_zero] at hs
  exact lt_irrefl 0 hs

theorem theorem_13_6_1_core (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (N : ℕ) (hN : 0 < N) :
    -(q ^ (2 * N))⁻¹ < ch13KInfRoot q N ∧
    ch13KInfRoot q N < -(q ^ (2 * N - 1))⁻¹ ∧
    ch13KInf (q : ℂ) (ch13KInfRoot q N : ℂ) = 0 := by
  classical
  obtain ⟨x, hxlo, hxhi, hx0⟩ := k136_narrow_exists q hq0 hq1 N hN
  have hwide :
      ∃ y : ℝ, -(q ^ (2 * N + 1))⁻¹ < y ∧
        y < -(q ^ (2 * N - 1))⁻¹ ∧
        ch13KInf (q : ℂ) (y : ℂ) = 0 := by
    exact ⟨x, (k136_broad_lower_lt q hq0 hq1 N).trans hxlo, hxhi, hx0⟩
  have hroot : ch13KInfRoot q N = Classical.choose hwide := by
    rw [ch13KInfRoot, ch13RootIn, dif_pos hwide]
  have hspec := Classical.choose_spec hwide
  rw [hroot]
  refine ⟨?_, hspec.2.1, hspec.2.2⟩
  by_contra hn
  have hle : Classical.choose hwide ≤ -(q ^ (2 * N))⁻¹ := le_of_not_gt hn
  exact (k136_lower_slice_ne_zero q hq0 hq1 N (Classical.choose hwide)
    hspec.1 hle) hspec.2.2

end

end RamanujanLostNotebook.PartI


