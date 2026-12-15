-- Prove2me | Definitions.hex_07.hex_b9.Def_RNotes_P2M_PartI_entry_13_6_1_product_branch_r3
-- name    : RNotes_P2M_PartI_entry_13_6_1_product_branch_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:03:55.781349+00:00
-- url     : https://prove2.me/theorems/07b9922d-94df-5c6a-987c-86aa1daa381f
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_13_6_1_product_branch
-- statement:
--   Support module `RNotes.P2M.PartI.entry_13_6_1_product_branch` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 79 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_13_6_1_product_branch of the rnote repository at 4d5ddaa8.

import Mathlib
import Definitions.hex_bf.hex_8d.Def_RNotes_P2M_PartI_entry_13_6_1_product_euler_r3
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Part C of `entry_13_6_1_product`: the holomorphic branch `w` on the disc
`‖z‖ < 1/4`, built as a contraction of `u ↦ 1 - S(z,u)` on the closed ball
`closedBall 1 (1/5)`.
-/
namespace RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology NNReal

noncomputable section

section C1

/-- C1: `3/4 ≤ ‖1-z‖ ≤ 5/4` for `z ∈ D`. -/
lemma e1361_one_sub_z_bounds (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    (3/4 : ℝ) ≤ ‖1 - z‖ ∧ ‖1 - z‖ ≤ 5/4 := by
  have hz' : ‖z‖ < 1/4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  constructor
  · have h : ‖(1:ℂ)‖ - ‖z‖ ≤ ‖1 - z‖ := norm_sub_norm_le (1:ℂ) z
    simp at h
    linarith
  · have h : ‖1 - z‖ ≤ ‖(1:ℂ)‖ + ‖z‖ := norm_sub_le (1:ℂ) z
    simp at h
    linarith

/-- C1: `‖qPoch (z*Q) Q n‖ ≥ (15/16)^n` for `z ∈ D`. -/
lemma e1361_qPoch_bound (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (n : ℕ) :
    (15/16:ℝ)^n ≤ ‖qPoch (z*Q) Q n‖ := by
  have hz' : ‖z‖ < 1/4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hfac : ∀ k ∈ Finset.range n, (15/16:ℝ) ≤ ‖(1 - (z*Q) * Q^k : ℂ)‖ := by
    intro k hk
    have hlt : ‖(z*Q) * Q^k‖ ≤ 1/16 := by
      rw [norm_mul, norm_mul, norm_pow]
      have hQ0 : 0 ≤ ‖Q‖ := norm_nonneg _
      have hQle : ‖Q‖ ≤ 1 := le_of_lt hQ
      have hk1 : ‖Q‖ ^ k ≤ 1 := pow_le_one₀ hQ0 hQle
      have h1 : ‖z‖ * ‖Q‖ ≤ (1/4) * (1/4) :=
        mul_le_mul (le_of_lt hz') (le_of_lt hQ1) (norm_nonneg _) (by norm_num)
      calc ‖z‖ * ‖Q‖ * ‖Q‖ ^ k ≤ (1/4) * (1/4) * ‖Q‖ ^ k :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hQ0 k)
        _ ≤ (1/4) * (1/4) * 1 :=
            mul_le_mul_of_nonneg_left hk1 (by norm_num)
        _ = 1/16 := by norm_num
    have h := norm_sub_norm_le (1:ℂ) ((z*Q) * Q^k)
    simp only [norm_one] at h
    linarith
  unfold qPoch
  rw [norm_prod]
  calc (15/16:ℝ)^n = ∏ _k ∈ Finset.range n, (15/16:ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ k ∈ Finset.range n, ‖(1 - (z*Q) * Q^k : ℂ)‖ :=
        Finset.prod_le_prod (fun k _ => (by norm_num : (0:ℝ) ≤ 15/16))
          (fun k hk => hfac k hk)

/-- C1: `‖(qPoch (z*Q) Q n)⁻¹‖ ≤ (16/15)^n` for `z ∈ D`. -/
lemma e1361_qPoch_inv_bound (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (n : ℕ) :
    ‖(qPoch (z*Q) Q n)⁻¹‖ ≤ (16/15:ℝ)^n := by
  have hprod := e1361_qPoch_bound Q z hQ hQ1 hz n
  have hpos : 0 < ‖qPoch (z*Q) Q n‖ := by
    have : 0 < (15/16:ℝ)^n := by positivity
    linarith
  have hpos' : 0 < (15/16:ℝ)^n := by positivity
  have hinv : ‖qPoch (z*Q) Q n‖⁻¹ ≤ ((15/16:ℝ)^n)⁻¹ :=
    (inv_le_inv₀ hpos hpos').mpr hprod
  rw [norm_inv]
  have hfin : ((15/16:ℝ)^n)⁻¹ = (16/15)^n := by
    rw [← inv_pow]; norm_num
  rwa [hfin] at hinv

/-- C1: `‖e1361rho Q z l‖ ≤ (2/3) * (1/4)^l` for `z ∈ D`, `l ≥ 1`. -/
lemma e1361_rho_bound (Q z : ℂ) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (l : ℕ) (hl : 1 ≤ l) :
    ‖e1361rho Q z l‖ ≤ (2/3:ℝ) * (1/4)^l := by
  have hz' : ‖z‖ < 1/4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hQ0 : 0 ≤ ‖Q‖ := norm_nonneg _
  have hQl_le : ‖Q‖ ^ l ≤ 1/4 := by
    have hQle : ‖Q‖ ≤ 1 := by linarith
    calc ‖Q‖ ^ l ≤ ‖Q‖ ^ 1 := pow_le_pow_of_le_one hQ0 hQle hl
      _ = ‖Q‖ := by simp
      _ ≤ 1/4 := le_of_lt hQ1
  have h1z : (3/4:ℝ) ≤ ‖1 - z‖ := (e1361_one_sub_z_bounds z hz).1
  have hQlz : ‖Q^l - z‖ ≤ 1/2 := by
    have h : ‖Q^l - z‖ ≤ ‖Q^l‖ + ‖z‖ := norm_sub_le _ _
    rw [norm_pow] at h
    linarith
  have hmain : ‖Q‖^l * ‖Q^l - z‖ / ‖1 - z‖ ≤ (2/3) * ‖Q‖^l := by
    have hden : (0:ℝ) < ‖1 - z‖ := by linarith
    rw [div_le_iff₀ hden]
    nlinarith [hQlz, h1z, pow_nonneg hQ0 l]
  unfold e1361rho
  rw [norm_div, norm_mul, norm_pow]
  calc ‖Q‖^l * ‖Q^l - z‖ / ‖1 - z‖ ≤ (2/3) * ‖Q‖^l := hmain
    _ ≤ (2/3) * (1/4)^l := by
        apply mul_le_mul_of_nonneg_left
        · exact pow_le_pow_left₀ hQ0 (le_of_lt hQ1) l
        · norm_num

/-- C1: `4/5 ≤ ‖u‖ ≤ 6/5` for `u ∈ U`. -/
lemma e1361_u_bounds (u : ℂ) (hu : u ∈ Metric.closedBall (1:ℂ) (1/5)) :
    (4/5 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ 6/5 := by
  have hu' : ‖u - 1‖ ≤ 1/5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hnorm : ‖1 - u‖ = ‖u - 1‖ := by rw [← norm_neg, neg_sub]
  constructor
  · have h : ‖(1:ℂ)‖ - ‖u‖ ≤ ‖1 - u‖ := norm_sub_norm_le (1:ℂ) u
    rw [hnorm, norm_one] at h
    linarith
  · have h : ‖u‖ ≤ ‖(1:ℂ)‖ + ‖u - 1‖ := by
      calc ‖u‖ = ‖(1:ℂ) + (u - 1)‖ := by rw [show (1:ℂ) + (u - 1) = u by ring]
        _ ≤ ‖(1:ℂ)‖ + ‖u - 1‖ := norm_add_le _ _
    simp only [norm_one] at h
    linarith

end C1

section C2

/-- The majorant for the `a`-terms. -/
def e1361alpha (n : ℕ) : ℝ := (1/4)^(n*n+n) * (4/3)^n * (6/5)^(n+1)

/-- The majorant for the `b`-terms. -/
def e1361beta (m : ℕ) : ℝ := (2/3)^(m-1) * (1/4)^(m*(m-1)/2) * (5/4)^(m-1)

/-- `∑_{l ∈ Ico 1 m} l = m(m-1)/2`. -/
lemma e1361_sum_Ico_two (m : ℕ) : 2 * (∑ l ∈ Finset.Ico 1 m, l) = m*(m-1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), Nat.mul_add, ih (k+1) (by omega)]
      rw [show k + 1 - 1 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega]
      ring

lemma e1361_sum_Ico (m : ℕ) : ∑ l ∈ Finset.Ico 1 m, l = m*(m-1)/2 := by
  have h := e1361_sum_Ico_two m
  rw [← h, Nat.mul_comm 2]
  exact (Nat.mul_div_cancel _ (by norm_num : 0 < 2)).symm

/-- C2: `‖e1361a Q z u n‖ ≤ e1361alpha n`. -/
lemma e1361_a_bound (Q z u : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (hu : u ∈ Metric.closedBall (1:ℂ) (1/5)) (n : ℕ) :
    ‖e1361a Q z u n‖ ≤ e1361alpha n := by
  have hQpow : ‖Q‖^(n*n+n) ≤ (1/4)^(n*n+n) :=
    pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hQ1) _
  have h1z : ‖1 - z‖^n ≤ (5/4)^n :=
    pow_le_pow_left₀ (by positivity) (e1361_one_sub_z_bounds z hz).2 n
  have hupow : ‖u‖^(n+1) ≤ (6/5)^(n+1) :=
    pow_le_pow_left₀ (norm_nonneg _) (e1361_u_bounds u hu).2 _
  have hprod := e1361_qPoch_bound Q z hQ hQ1 hz n
  have hDpos : 0 < ‖qPoch (z*Q) Q n‖ := by
    have : 0 < (15/16:ℝ)^n := by positivity
    linarith
  have hnorm : ‖e1361a Q z u n‖
      = ‖Q‖^(n*n+n) * ‖1-z‖^n * ‖u‖^(n+1) / ‖qPoch (z*Q) Q n‖ := by
    unfold e1361a
    simp [norm_pow]
  rw [hnorm, div_le_iff₀ hDpos]
  have hABC : ‖Q‖^(n*n+n) * ‖1-z‖^n * ‖u‖^(n+1)
      ≤ (1/4)^(n*n+n) * (5/4)^n * (6/5)^(n+1) := by
    calc ‖Q‖^(n*n+n) * ‖1-z‖^n * ‖u‖^(n+1)
        ≤ ((1/4)^(n*n+n) * (5/4)^n) * (6/5)^(n+1) :=
          mul_le_mul (mul_le_mul hQpow h1z (by positivity) (by positivity))
            hupow (by positivity) (by positivity)
      _ = (1/4)^(n*n+n) * (5/4)^n * (6/5)^(n+1) := by ring
  have hkey : (1/4:ℝ)^(n*n+n) * (5/4)^n * (6/5)^(n+1)
      = ((1/4)^(n*n+n) * (4/3)^n * (6/5)^(n+1)) * (15/16)^n := by
    rw [show (5/4:ℝ) = (4/3) * (15/16) by norm_num, mul_pow]
    ring
  calc ‖Q‖^(n*n+n) * ‖1-z‖^n * ‖u‖^(n+1)
      ≤ (1/4)^(n*n+n) * (5/4)^n * (6/5)^(n+1) := hABC
    _ = ((1/4)^(n*n+n) * (4/3)^n * (6/5)^(n+1)) * (15/16)^n := hkey
    _ ≤ ((1/4)^(n*n+n) * (4/3)^n * (6/5)^(n+1)) * ‖qPoch (z*Q) Q n‖ :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = e1361alpha n * ‖qPoch (z*Q) Q n‖ := by
        unfold e1361alpha; ring

/-- C2: `‖e1361b Q z u m‖ ≤ e1361beta m` for `m ≥ 1`. -/
lemma e1361_b_bound (Q z u : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (hu : u ∈ Metric.closedBall (1:ℂ) (1/5))
    (m : ℕ) (hm : 1 ≤ m) :
    ‖e1361b Q z u m‖ ≤ e1361beta m := by
  have hprod : (∏ l ∈ Finset.Ico 1 m, ‖e1361rho Q z l‖)
      ≤ (2/3)^(m-1) * (1/4)^(m*(m-1)/2) := by
    calc (∏ l ∈ Finset.Ico 1 m, ‖e1361rho Q z l‖)
        ≤ ∏ l ∈ Finset.Ico 1 m, ((2/3) * (1/4)^l) :=
          Finset.prod_le_prod (fun l _ => by positivity)
            (fun l hl => e1361_rho_bound Q z hQ1 hz l (by
              have := Finset.mem_Ico.mp hl; omega))
      _ = (2/3)^(m-1) * (1/4)^(∑ l ∈ Finset.Ico 1 m, l) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
              Nat.card_Ico]
      _ = (2/3)^(m-1) * (1/4)^(m*(m-1)/2) := by rw [e1361_sum_Ico]
  have hupow : (4/5:ℝ)^(m-1) ≤ ‖u‖^(m-1) :=
    pow_le_pow_left₀ (by norm_num) (e1361_u_bounds u hu).1 _
  have hnorm : ‖e1361b Q z u m‖
      = (∏ l ∈ Finset.Ico 1 m, ‖e1361rho Q z l‖) / ‖u‖^(m-1) := by
    unfold e1361b
    simp [norm_pow]
  rw [hnorm]
  calc (∏ l ∈ Finset.Ico 1 m, ‖e1361rho Q z l‖) / ‖u‖^(m-1)
      ≤ ((2/3)^(m-1) * (1/4)^(m*(m-1)/2)) / (4/5)^(m-1) :=
        div_le_div₀ (by positivity) hprod (by positivity) hupow
    _ = e1361beta m := by
        unfold e1361beta
        rw [div_eq_mul_inv, ← inv_pow]
        norm_num

/-- C2: `Summable e1361alpha`. -/
lemma summable_e1361alpha : Summable e1361alpha := by
  have hbound : ∀ n, e1361alpha n ≤ (6/5:ℝ) * (1/10)^n := by
    intro n
    unfold e1361alpha
    rcases n with _ | n
    · norm_num
    · have hnn : 2*(n+1) ≤ (n+1)*(n+1)+(n+1) := by
        have hle : n+1 ≤ (n+1)*(n+1) := by
          calc n+1 = (n+1)*1 := by ring
            _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hpow : (1/4:ℝ)^((n+1)*(n+1)+(n+1)) ≤ (1/4)^(2*(n+1)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hnn
      calc (1/4)^((n+1)*(n+1)+(n+1)) * (4/3)^(n+1) * (6/5)^(n+1+1)
          ≤ (1/4)^(2*(n+1)) * (4/3)^(n+1) * (6/5)^(n+1+1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
        _ = (6/5) * (1/10)^(n+1) := by
            rw [show (6/5:ℝ)^(n+1+1) = (6/5)^(n+1) * (6/5) by rw [pow_succ]]
            rw [show (1/4:ℝ)^(2*(n+1)) = ((1/4)^2)^(n+1) by rw [pow_mul]]
            rw [show ((1/4:ℝ)^2)^(n+1) * (4/3)^(n+1) * ((6/5)^(n+1) * (6/5))
                = (((1/4)^2)^(n+1) * (4/3)^(n+1) * (6/5)^(n+1)) * (6/5) by ring]
            rw [← mul_pow, ← mul_pow]
            rw [show ((1/4:ℝ)^2 * (4/3) * (6/5)) = 1/10 by norm_num]
            ring
  have hgeom : Summable (fun n : ℕ => (6/5:ℝ) * (1/10)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)).mul_left _
  exact Summable.of_nonneg_of_le (fun n => by unfold e1361alpha; positivity) hbound hgeom

/-- C2: `Summable e1361beta`. -/
lemma summable_e1361beta : Summable e1361beta := by
  have hbound : ∀ m, e1361beta m ≤ (5/24:ℝ)^(m-1) := by
    intro m
    unfold e1361beta
    have hmn : m - 1 ≤ m * (m - 1) / 2 := by
      rcases m with _ | _ | k
      · omega
      · omega
      · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
        nlinarith
    have hpow : (1/4:ℝ)^(m*(m-1)/2) ≤ (1/4)^(m-1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
    calc (2/3:ℝ)^(m-1) * (1/4)^(m*(m-1)/2) * (5/4)^(m-1)
        ≤ (2/3:ℝ)^(m-1) * (1/4)^(m-1) * (5/4)^(m-1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) (m-1)))
            (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/4) (m-1))
      _ = (5/24:ℝ)^(m-1) := by
          rw [← mul_pow, ← mul_pow]; norm_num
  have hgeom : Summable (fun m : ℕ => (5/24:ℝ)^(m-1)) := by
    have h1 : Summable (fun m : ℕ => (24/5:ℝ) * (5/24)^m) :=
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(5/24:ℝ)‖ < 1)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h1
    rcases m with _ | m
    · norm_num
    · rw [show m+1-1 = m by omega]
      have hpow : (24/5:ℝ) * (5/24)^(m+1) = (5/24)^m := by
        rw [pow_succ]; ring
      rw [hpow]
  exact Summable.of_nonneg_of_le (fun m => by unfold e1361beta; positivity) hbound hgeom

end C2

section C3

/-- C3b majorant for the `a`-terms. -/
def e1361alpha' (n : ℕ) : ℝ := (1/4)^(n*n+n) * (4/3)^n * (n+1) * (6/5)^n

/-- C3b majorant for the `b`-terms. -/
def e1361beta' (m : ℕ) : ℝ :=
  (2/3)^(m-1) * (1/4)^(m*(m-1)/2) * (m-1) * (6/5)^(m-2) * (5/4)^(2*(m-1))

/-- C3a: `‖u^(j+1) - u'^(j+1)‖ ≤ (j+1)(6/5)^j ‖u-u'‖` for `u,u' ∈ U`. -/
lemma e1361_pow_sub_pow_norm (u u' : ℂ) (hu : u ∈ Metric.closedBall (1:ℂ) (1/5))
    (hu' : u' ∈ Metric.closedBall (1:ℂ) (1/5)) (j : ℕ) :
    ‖u^(j+1) - u'^(j+1)‖ ≤ (j+1) * (6/5:ℝ)^j * ‖u-u'‖ := by
  have hu6 : ‖u‖ ≤ 6/5 := (e1361_u_bounds u hu).2
  have hu'6 : ‖u'‖ ≤ 6/5 := (e1361_u_bounds u' hu').2
  induction j with
  | zero => simp
  | succ j ih =>
    have hdecomp : u^(j+1+1) - u'^(j+1+1)
        = u*(u^(j+1) - u'^(j+1)) + (u-u')*u'^(j+1) := by ring
    rw [hdecomp]
    calc ‖u*(u^(j+1) - u'^(j+1)) + (u-u')*u'^(j+1)‖
        ≤ ‖u*(u^(j+1) - u'^(j+1))‖ + ‖(u-u')*u'^(j+1)‖ := norm_add_le _ _
      _ = ‖u‖ * ‖u^(j+1) - u'^(j+1)‖ + ‖u-u'‖ * ‖u'‖^(j+1) := by
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖u‖ * ((j+1) * (6/5)^j * ‖u-u'‖) + ‖u-u'‖ * (6/5)^(j+1) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu'6 _) (norm_nonneg _)
      _ ≤ (6/5) * ((j+1) * (6/5)^j * ‖u-u'‖) + (6/5)^(j+1) * ‖u-u'‖ := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hu6 (by positivity)
          · rw [mul_comm]
      _ = (((j+1 : ℕ) : ℝ) + 1) * (6/5)^(j+1) * ‖u-u'‖ := by
          rw [pow_succ]
          push_cast
          ring

/-- C3a: `‖(u^(j+1))⁻¹ - (u'^(j+1))⁻¹‖ ≤ (j+1)(6/5)^j (5/4)^(2(j+1)) ‖u-u'‖`. -/
lemma e1361_pow_inv_sub_norm (u u' : ℂ) (hu : u ∈ Metric.closedBall (1:ℂ) (1/5))
    (hu' : u' ∈ Metric.closedBall (1:ℂ) (1/5)) (j : ℕ) :
    ‖(u^(j+1))⁻¹ - (u'^(j+1))⁻¹‖
      ≤ (j+1) * (6/5:ℝ)^j * (5/4:ℝ)^(2*(j+1)) * ‖u-u'‖ := by
  have hu4 : (4/5:ℝ) ≤ ‖u‖ := (e1361_u_bounds u hu).1
  have hu'4 : (4/5:ℝ) ≤ ‖u'‖ := (e1361_u_bounds u' hu').1
  have hupos : 0 < ‖u‖ := by linarith
  have hu'pos : 0 < ‖u'‖ := by linarith
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hupos; linarith
  have hu'_ne : u' ≠ 0 := by intro h; rw [h, norm_zero] at hu'pos; linarith
  have hupow_ne : u^(j+1) ≠ 0 := pow_ne_zero _ hu_ne
  have hu'pow_ne : u'^(j+1) ≠ 0 := pow_ne_zero _ hu'_ne
  have hdiff : (u^(j+1))⁻¹ - (u'^(j+1))⁻¹
      = (u'^(j+1) - u^(j+1)) / (u^(j+1) * u'^(j+1)) := by
    field_simp
  rw [hdiff, norm_div, norm_mul, norm_pow, norm_pow]
  have hnum : ‖u'^(j+1) - u^(j+1)‖ = ‖u^(j+1) - u'^(j+1)‖ := by
    rw [← norm_neg, neg_sub]
  rw [hnum]
  calc ‖u^(j+1) - u'^(j+1)‖ / (‖u‖^(j+1) * ‖u'‖^(j+1))
      ≤ ((j+1) * (6/5)^j * ‖u-u'‖) / ((4/5)^(j+1) * (4/5)^(j+1)) := by
        apply div_le_div₀
        · positivity
        · exact e1361_pow_sub_pow_norm u u' hu hu' j
        · positivity
        · exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hu4 _)
            (pow_le_pow_left₀ (by norm_num) hu'4 _) (by positivity) (by positivity)
    _ = (j+1) * (6/5)^j * (5/4)^(2*(j+1)) * ‖u-u'‖ := by
        rw [div_eq_mul_inv]
        rw [show (((4/5:ℝ)^(j+1) * (4/5)^(j+1))⁻¹) = (5/4)^(2*(j+1)) by
          rw [← pow_add, ← inv_pow, show ((4/5:ℝ)⁻¹) = 5/4 by norm_num]
          congr 1
          omega]
        ring

/-- C3b: termwise Lipschitz bound for `e1361a`. -/
lemma e1361_a_lipschitz (Q z u u' : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (hu : u ∈ Metric.closedBall (1:ℂ) (1/5))
    (hu' : u' ∈ Metric.closedBall (1:ℂ) (1/5)) (n : ℕ) :
    ‖e1361a Q z u (n+1) - e1361a Q z u' (n+1)‖
      ≤ e1361alpha' (n+1) * ‖u-u'‖ := by
  have hdiff : e1361a Q z u (n+1) - e1361a Q z u' (n+1)
      = (-1:ℂ)^(n+1) * Q^((n+1)*(n+1)+(n+1)) * (1-z)^(n+1)
          * (u^(n+2) - u'^(n+2)) / qPoch (z*Q) Q (n+1) := by
    unfold e1361a
    have h1 : (n+1)+1 = n+2 := by omega
    rw [h1]
    ring
  rw [hdiff]
  have hnorm : ‖(-1:ℂ)^(n+1) * Q^((n+1)*(n+1)+(n+1)) * (1-z)^(n+1)
          * (u^(n+2) - u'^(n+2)) / qPoch (z*Q) Q (n+1)‖
      = ‖Q‖^((n+1)*(n+1)+(n+1)) * ‖1-z‖^(n+1) * ‖u^(n+2) - u'^(n+2)‖
          / ‖qPoch (z*Q) Q (n+1)‖ := by
    simp [norm_mul, norm_pow, norm_div]
  rw [hnorm]
  have hQpow : ‖Q‖^((n+1)*(n+1)+(n+1)) ≤ (1/4)^((n+1)*(n+1)+(n+1)) :=
    pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hQ1) _
  have h1z : ‖1-z‖^(n+1) ≤ (5/4)^(n+1) :=
    pow_le_pow_left₀ (by positivity) (e1361_one_sub_z_bounds z hz).2 _
  have hpow : ‖u^(n+2) - u'^(n+2)‖ ≤ (n+2) * (6/5:ℝ)^(n+1) * ‖u-u'‖ := by
    have h := e1361_pow_sub_pow_norm u u' hu hu' (n+1)
    have hcast : ((n+1 : ℕ) : ℝ) + 1 = ((n+2 : ℕ) : ℝ) := by push_cast; ring
    rw [show (n+1)+1 = n+2 by omega, hcast] at h
    push_cast at h
    exact h
  have hDpos : 0 < ‖qPoch (z*Q) Q (n+1)‖ := by
    have h0 : 0 < (15/16:ℝ)^(n+1) := by positivity
    linarith [e1361_qPoch_bound Q z hQ hQ1 hz (n+1)]
  have hX : ‖Q‖^((n+1)*(n+1)+(n+1)) * ‖1-z‖^(n+1) * ‖u^(n+2) - u'^(n+2)‖
      ≤ (1/4)^((n+1)*(n+1)+(n+1)) * (5/4)^(n+1)
          * ((n+2) * (6/5)^(n+1) * ‖u-u'‖) := by
    calc ‖Q‖^((n+1)*(n+1)+(n+1)) * ‖1-z‖^(n+1) * ‖u^(n+2) - u'^(n+2)‖
        ≤ ((1/4)^((n+1)*(n+1)+(n+1)) * (5/4)^(n+1))
            * ((n+2) * (6/5)^(n+1) * ‖u-u'‖) := by
          apply mul_le_mul
          · exact mul_le_mul hQpow h1z (by positivity) (by positivity)
          · exact hpow
          · positivity
          · positivity
      _ = (1/4)^((n+1)*(n+1)+(n+1)) * (5/4)^(n+1)
            * ((n+2) * (6/5)^(n+1) * ‖u-u'‖) := by ring
  have hkey : (1/4)^((n+1)*(n+1)+(n+1)) * (5/4)^(n+1)
          * ((n+2) * (6/5)^(n+1) * ‖u-u'‖)
      = (e1361alpha' (n+1) * ‖u-u'‖) * (15/16)^(n+1) := by
    unfold e1361alpha'
    rw [show (5/4:ℝ) = (4/3)*(15/16) by norm_num, mul_pow]
    push_cast
    ring
  have hqle : (e1361alpha' (n+1) * ‖u-u'‖) * (15/16)^(n+1)
      ≤ (e1361alpha' (n+1) * ‖u-u'‖) * ‖qPoch (z*Q) Q (n+1)‖ := by
    apply mul_le_mul_of_nonneg_left
    · exact e1361_qPoch_bound Q z hQ hQ1 hz (n+1)
    · unfold e1361alpha'; positivity
  rw [div_le_iff₀ hDpos]
  calc ‖Q‖^((n+1)*(n+1)+(n+1)) * ‖1-z‖^(n+1) * ‖u^(n+2) - u'^(n+2)‖
      ≤ (1/4)^((n+1)*(n+1)+(n+1)) * (5/4)^(n+1)
          * ((n+2) * (6/5)^(n+1) * ‖u-u'‖) := hX
    _ = (e1361alpha' (n+1) * ‖u-u'‖) * (15/16)^(n+1) := hkey
    _ ≤ (e1361alpha' (n+1) * ‖u-u'‖) * ‖qPoch (z*Q) Q (n+1)‖ := hqle
    _ = e1361alpha' (n+1) * ‖u-u'‖ * ‖qPoch (z*Q) Q (n+1)‖ := by ring

/-- C2 helper: bound on `∏_{l<m} ρ_l(z)`. -/
lemma e1361_rho_prod_bound (Q z : ℂ) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (m : ℕ) (hm : 1 ≤ m) :
    ‖∏ l ∈ Finset.Ico 1 m, e1361rho Q z l‖
      ≤ (2/3:ℝ)^(m-1) * (1/4)^(m*(m-1)/2) := by
  rw [norm_prod]
  calc (∏ l ∈ Finset.Ico 1 m, ‖e1361rho Q z l‖)
      ≤ ∏ l ∈ Finset.Ico 1 m, ((2/3) * (1/4)^l) :=
        Finset.prod_le_prod (fun l _ => by positivity)
          (fun l hl => e1361_rho_bound Q z hQ1 hz l (by
            have := Finset.mem_Ico.mp hl; omega))
    _ = (2/3)^(m-1) * (1/4)^(∑ l ∈ Finset.Ico 1 m, l) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
            Nat.card_Ico]
    _ = (2/3)^(m-1) * (1/4)^(m*(m-1)/2) := by rw [e1361_sum_Ico]

/-- C3b: termwise Lipschitz bound for `e1361b`. -/
lemma e1361_b_lipschitz (Q z u u' : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (hu : u ∈ Metric.closedBall (1:ℂ) (1/5))
    (hu' : u' ∈ Metric.closedBall (1:ℂ) (1/5)) (m : ℕ) (hm : 2 ≤ m) :
    ‖e1361b Q z u m - e1361b Q z u' m‖ ≤ e1361beta' m * ‖u-u'‖ := by
  have hm1 : 1 ≤ m := by omega
  have hdiff : e1361b Q z u m - e1361b Q z u' m
      = (-1:ℂ)^m * (∏ l ∈ Finset.Ico 1 m, e1361rho Q z l)
          * ((u^(m-1))⁻¹ - (u'^(m-1))⁻¹) := by
    unfold e1361b
    ring
  rw [hdiff]
  have hnorm : ‖(-1:ℂ)^m * (∏ l ∈ Finset.Ico 1 m, e1361rho Q z l)
          * ((u^(m-1))⁻¹ - (u'^(m-1))⁻¹)‖
      = ‖∏ l ∈ Finset.Ico 1 m, e1361rho Q z l‖ * ‖(u^(m-1))⁻¹ - (u'^(m-1))⁻¹‖ := by
    simp [norm_mul, norm_pow]
  rw [hnorm]
  have hprod := e1361_rho_prod_bound Q z hQ1 hz m hm1
  have hinv : ‖(u^(m-1))⁻¹ - (u'^(m-1))⁻¹‖
      ≤ (m-1) * (6/5:ℝ)^(m-2) * (5/4:ℝ)^(2*(m-1)) * ‖u-u'‖ := by
    have h := e1361_pow_inv_sub_norm u u' hu hu' (m-2)
    rw [show m-2+1 = m-1 by omega] at h
    have hcast : ((m-2 : ℕ) : ℝ) + 1 = ((m-1 : ℕ) : ℝ) := by
      have : m - 1 = m - 2 + 1 := by omega
      rw [this]; push_cast; ring
    rw [hcast] at h
    have hcast2 : ((m-1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1]; norm_num
    rw [hcast2] at h
    exact h
  calc ‖∏ l ∈ Finset.Ico 1 m, e1361rho Q z l‖ * ‖(u^(m-1))⁻¹ - (u'^(m-1))⁻¹‖
      ≤ ((2/3)^(m-1) * (1/4)^(m*(m-1)/2))
          * ((m-1) * (6/5)^(m-2) * (5/4)^(2*(m-1)) * ‖u-u'‖) := by
        apply mul_le_mul
        · exact hprod
        · exact hinv
        · positivity
        · positivity
    _ = e1361beta' m * ‖u-u'‖ := by
        unfold e1361beta'
        ring

/-- C3c: ratio bound for the `alpha'` majorant. -/
lemma e1361alpha'_ratio (n : ℕ) : e1361alpha' (n+3) ≤ (1/10:ℝ) * e1361alpha' (n+2) := by
  have hpos : 0 < e1361alpha' (n+2) := by unfold e1361alpha'; positivity
  rw [← div_le_iff₀ hpos]
  have hratio : e1361alpha' (n+3) / e1361alpha' (n+2)
      = (1/4:ℝ)^(2*n+6) * (4/3) * ((n:ℝ)+4)/((n:ℝ)+3) * (6/5) := by
    unfold e1361alpha'
    have e1 : (n+3)*(n+3)+(n+3) = ((n+2)*(n+2)+(n+2)) + (2*n+6) := by ring
    rw [e1, pow_add]
    push_cast
    simp only [pow_succ]
    field_simp
    ring
  rw [hratio]
  have h1 : (1/4:ℝ)^(2*n+6) ≤ 1/4096 := by
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1/4:ℝ) ≤ 1) (by omega : 6 ≤ 2*n+6)
    norm_num at h ⊢
    exact h
  have h2 : ((n:ℝ)+4)/((n:ℝ)+3) ≤ 4/3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc (1/4:ℝ)^(2*n+6) * (4/3) * ((n:ℝ)+4)/((n:ℝ)+3) * (6/5)
      = (1/4)^(2*n+6) * (4/3) * (((n:ℝ)+4)/((n:ℝ)+3)) * (6/5) := by ring
    _ ≤ (1/4096) * (4/3) * (4/3) * (6/5) := by
        have h1' : (1/4:ℝ)^(2*n+6) * (4/3) ≤ (1/4096:ℝ) * (4/3) :=
          mul_le_mul_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 4/3)
        have h2' : (1/4096:ℝ) * (4/3) * (((n:ℝ)+4)/((n:ℝ)+3)) ≤ (1/4096:ℝ) * (4/3) * (4/3) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ (1/4096) * (4/3))
        calc (1/4)^(2*n+6) * (4/3) * (((n:ℝ)+4)/((n:ℝ)+3)) * (6/5)
            ≤ ((1/4096:ℝ) * (4/3) * (4/3)) * (6/5) := by
              apply mul_le_mul_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 6/5)
              calc (1/4)^(2*n+6) * (4/3) * (((n:ℝ)+4)/((n:ℝ)+3))
                  ≤ (1/4096:ℝ) * (4/3) * (((n:ℝ)+4)/((n:ℝ)+3)) :=
                    mul_le_mul_of_nonneg_right h1' (by positivity : (0:ℝ) ≤ ((n:ℝ)+4)/((n:ℝ)+3))
                _ ≤ (1/4096:ℝ) * (4/3) * (4/3) := h2'
          _ = (1/4096:ℝ) * (4/3) * (4/3) * (6/5) := by ring
    _ ≤ 1/10 := by norm_num

/-- C3c: pointwise bound for the `alpha'` majorant. -/
lemma e1361alpha'_bound : ∀ n, e1361alpha' (n+2) ≤ e1361alpha' 2 * (1/10:ℝ)^n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := e1361alpha'_ratio n
    calc e1361alpha' (n+1+2) = e1361alpha' (n+3) := by rw [show n+1+2 = n+3 by omega]
      _ ≤ (1/10) * e1361alpha' (n+2) := h
      _ ≤ (1/10) * (e1361alpha' 2 * (1/10)^n) := by
          apply mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = e1361alpha' 2 * (1/10)^(n+1) := by rw [pow_succ]; ring

/-- C3c: `alpha' 2 = 3/1600`. -/
lemma e1361alpha'_two : e1361alpha' 2 = 3/1600 := by
  unfold e1361alpha'; norm_num

/-- C3c: value of the geometric sum. -/
lemma e1361alpha'_sum_val :
    ∑' n : ℕ, e1361alpha' 2 * (1/10:ℝ)^n = e1361alpha' 2 * (10/9) := by
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)]
  norm_num

/-- C3c: tail bound for the `alpha'` majorant. -/
lemma e1361alpha'_tail : ∑' n : ℕ, e1361alpha' (n+2) ≤ 1/250 := by
  have hgeom : Summable (fun n : ℕ => e1361alpha' 2 * (1/10:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)).mul_left _
  have hf : Summable (fun n : ℕ => e1361alpha' (n+2)) :=
    Summable.of_nonneg_of_le (fun n => by unfold e1361alpha'; positivity)
      e1361alpha'_bound hgeom
  have hsum_le := hf.tsum_le_tsum e1361alpha'_bound hgeom
  rw [e1361alpha'_sum_val, e1361alpha'_two] at hsum_le
  norm_num at hsum_le
  linarith

/-- C3c: ratio bound for the `beta'` majorant, for `m ≥ 4`. -/
lemma e1361beta'_ratio (m : ℕ) (hm : 4 ≤ m) :
    e1361beta' (m+1) ≤ (1/10:ℝ) * e1361beta' m := by
  have hmR : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm1 : (0:ℝ) < (m:ℝ) - 1 := by linarith
  have hne : (m:ℝ) - 1 ≠ 0 := hm1.ne'
  have hpos : 0 < e1361beta' m := by
    unfold e1361beta'
    have h2 : (0:ℝ) < (2/3:ℝ)^(m-1) := by positivity
    have h3 : (0:ℝ) < (1/4:ℝ)^(m*(m-1)/2) := by positivity
    have h4 : (0:ℝ) < (6/5:ℝ)^(m-2) := by positivity
    have h5 : (0:ℝ) < (5/4:ℝ)^(2*(m-1)) := by positivity
    exact mul_pos (mul_pos (mul_pos (mul_pos h2 h3) hm1) h4) h5
  rw [← div_le_iff₀ hpos]
  have hratio : e1361beta' (m+1) / e1361beta' m
      = (2/3:ℝ) * (1/4)^m * ((m:ℝ)/((m:ℝ)-1)) * (6/5) * (5/4)^2 := by
    rw [div_eq_iff hpos.ne']
    unfold e1361beta'
    have h1 : (m+1)-1 = m := by omega
    have h2 : (m+1)-2 = m-1 := by omega
    have h3 : (m+1)*m/2 = m*(m-1)/2 + m := by
      have hrel : (m+1)*m = m*(m-1) + m*2 := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
        rw [show k+1-1 = k by omega]
        ring
      rw [hrel]
      omega
    have hA : (2/3:ℝ)^m = (2/3)^(m-1) * (2/3) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hB : (1/4:ℝ)^((m+1)*m/2) = (1/4)^(m*(m-1)/2) * (1/4)^m := by
      rw [h3, pow_add]
    have hC : (6/5:ℝ)^(m-1) = (6/5)^(m-2) * (6/5) := by
      rw [← pow_succ, show m-2+1 = m-1 by omega]
    have hD : (5/4:ℝ)^(2*m) = (5/4)^(2*(m-1)) * (5/4)^2 := by
      rw [← pow_add, show 2*(m-1)+2 = 2*m by omega]
    rw [h1, h2, hA, hB, hC, hD]
    push_cast
    have key : (m:ℝ) / ((m:ℝ)-1) * ((m:ℝ)-1) = m := div_mul_cancel₀ _ hne
    linear_combination
      (-((2/3:ℝ)^(m-1) * (1/4:ℝ)^(m*(m-1)/2) * (6/5:ℝ)^(m-2) * (5/4:ℝ)^(2*(m-1))
          * (2/3) * (1/4:ℝ)^m * (6/5) * (5/4)^2)) * key
  rw [hratio]
  have h1 : (1/4:ℝ)^m ≤ 1/256 := by
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1/4:ℝ) ≤ 1) (by omega : 4 ≤ m)
    norm_num at h ⊢
    exact h
  have h2 : (m:ℝ)/((m:ℝ)-1) ≤ 4/3 := by
    rw [div_le_iff₀ hm1]
    linarith
  calc (2/3:ℝ) * (1/4)^m * ((m:ℝ)/((m:ℝ)-1)) * (6/5) * (5/4)^2
      ≤ (2/3) * (1/256) * (4/3) * (6/5) * (5/4)^2 := by
        have h1' : (2/3:ℝ) * (1/4)^m ≤ (2/3) * (1/256) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
        have h2' : (2/3:ℝ) * (1/256) * ((m:ℝ)/((m:ℝ)-1)) ≤ (2/3) * (1/256) * (4/3) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
        apply mul_le_mul_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ (5/4)^2)
        apply mul_le_mul_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 6/5)
        calc (2/3:ℝ) * (1/4)^m * ((m:ℝ)/((m:ℝ)-1))
            ≤ (2/3) * (1/256) * ((m:ℝ)/((m:ℝ)-1)) :=
              mul_le_mul_of_nonneg_right h1' (div_nonneg (by positivity) hm1.le)
          _ ≤ (2/3) * (1/256) * (4/3) := h2'
    _ ≤ 1/10 := by norm_num

/-- C3c: pointwise bound for the `beta'` majorant, from index 4. -/
lemma e1361beta'_bound : ∀ n, e1361beta' (n+4) ≤ e1361beta' 4 * (1/10:ℝ)^n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := e1361beta'_ratio (n+4) (by omega)
    calc e1361beta' (n+1+4) = e1361beta' (n+4+1) := by rw [show n+1+4 = n+4+1 by omega]
      _ ≤ (1/10) * e1361beta' (n+4) := h
      _ ≤ (1/10) * (e1361beta' 4 * (1/10)^n) := by
          apply mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = e1361beta' 4 * (1/10)^(n+1) := by rw [pow_succ]; ring

/-- C3c: value of the geometric sum for `beta'`. -/
lemma e1361beta'_sum_val :
    ∑' n : ℕ, e1361beta' 4 * (1/10:ℝ)^n = e1361beta' 4 * (10/9) := by
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)]
  norm_num

/-- C3c: nonnegativity of the `beta'` majorant for `m ≥ 1`. -/
lemma e1361beta'_nonneg (m : ℕ) (hm : 1 ≤ m) : 0 ≤ e1361beta' m := by
  unfold e1361beta'
  have h1 : (0:ℝ) < (2/3:ℝ)^(m-1) := by positivity
  have h2 : (0:ℝ) < (1/4:ℝ)^(m*(m-1)/2) := by positivity
  have h3 : (0:ℝ) ≤ (m:ℝ) - 1 := by
    have : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  have h4 : (0:ℝ) < (6/5:ℝ)^(m-2) := by positivity
  have h5 : (0:ℝ) < (5/4:ℝ)^(2*(m-1)) := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt h1) (le_of_lt h2)) h3)
    (le_of_lt h4)) (le_of_lt h5)

/-- C3c: tail bound for the `beta'` majorant. -/
lemma e1361beta'_tail : ∑' n : ℕ, e1361beta' (n+4) ≤ 1/250 := by
  have hgeom : Summable (fun n : ℕ => e1361beta' 4 * (1/10:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)).mul_left _
  have hf : Summable (fun n : ℕ => e1361beta' (n+4)) :=
    Summable.of_nonneg_of_le (fun n => e1361beta'_nonneg (n+4) (by omega))
      e1361beta'_bound hgeom
  have hsum_le := hf.tsum_le_tsum e1361beta'_bound hgeom
  rw [e1361beta'_sum_val] at hsum_le
  unfold e1361beta' at hsum_le ⊢
  push_cast at hsum_le ⊢
  norm_num at hsum_le ⊢
  linarith

/-- C3c: `alpha' 1 = 1/5`. -/
lemma e1361alpha'_one : e1361alpha' 1 = 1/5 := by
  unfold e1361alpha'; norm_num

/-- C3c: `beta' 2 = 25/96`. -/
lemma e1361beta'_two : e1361beta' 2 = 25/96 := by
  unfold e1361beta'; norm_num

/-- C3c: `beta' 3 ≤ 1/24`. -/
lemma e1361beta'_three_le : e1361beta' 3 ≤ 1/24 := by
  unfold e1361beta'; norm_num

/-- C3c: the total majorant sum is at most `3/5`. -/
lemma e1361_c3c_total :
    (∑' n : ℕ, e1361alpha' (n+1)) + (∑' m : ℕ, e1361beta' (m+2)) ≤ 3/5 := by
  have hgeom_a : Summable (fun n : ℕ => e1361alpha' 2 * (1/10:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)).mul_left _
  have ha2 : Summable (fun n : ℕ => e1361alpha' (n+2)) :=
    Summable.of_nonneg_of_le (fun n => by unfold e1361alpha'; positivity)
      e1361alpha'_bound hgeom_a
  have ha1 : Summable (fun n : ℕ => e1361alpha' (n+1)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using ha2)
  have hgeom_b : Summable (fun n : ℕ => e1361beta' 4 * (1/10:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)).mul_left _
  have hb4 : Summable (fun n : ℕ => e1361beta' (n+4)) :=
    Summable.of_nonneg_of_le (fun n => e1361beta'_nonneg (n+4) (by omega))
      e1361beta'_bound hgeom_b
  have hb3 : Summable (fun n : ℕ => e1361beta' (n+3)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using hb4)
  have hb2 : Summable (fun n : ℕ => e1361beta' (n+2)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using hb3)
  rw [ha1.tsum_eq_zero_add, hb2.tsum_eq_zero_add, hb3.tsum_eq_zero_add]
  linarith [e1361alpha'_one, e1361alpha'_tail, e1361beta'_two, e1361beta'_three_le,
    e1361beta'_tail]

/-- C2: summability of the shifted `a`-sequence. -/
lemma summable_e1361a_shift (Q z u : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (hu : u ∈ Metric.closedBall (1:ℂ) (1/5)) :
    Summable (fun n : ℕ => e1361a Q z u (n+1)) := by
  have hgeom : Summable (fun n : ℕ => e1361alpha (n+1)) :=
    (summable_nat_add_iff 1).mpr (by simpa using summable_e1361alpha)
  exact Summable.of_norm_bounded hgeom (fun n => e1361_a_bound Q z u hQ hQ1 hz hu (n+1))

/-- C2: summability of the shifted `b`-sequence. -/
lemma summable_e1361b_shift (Q z u : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (hu : u ∈ Metric.closedBall (1:ℂ) (1/5)) :
    Summable (fun m : ℕ => e1361b Q z u (m+2)) := by
  have hgeom : Summable (fun m : ℕ => e1361beta (m+2)) :=
    (summable_nat_add_iff 2).mpr (by simpa using summable_e1361beta)
  exact Summable.of_norm_bounded hgeom
    (fun m => e1361_b_bound Q z u hQ hQ1 hz hu (m+2) (by omega))

/-- C3: Lipschitz bound for `e1361S` on `U`. -/
lemma e1361S_lipschitz (Q z u u' : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4))
    (hu : u ∈ Metric.closedBall (1:ℂ) (1/5))
    (hu' : u' ∈ Metric.closedBall (1:ℂ) (1/5)) :
    ‖e1361S Q z u - e1361S Q z u'‖ ≤ (3/5:ℝ) * ‖u-u'‖ := by
  have ha_u := summable_e1361a_shift Q z u hQ hQ1 hz hu
  have ha_u' := summable_e1361a_shift Q z u' hQ hQ1 hz hu'
  have hb_u := summable_e1361b_shift Q z u hQ hQ1 hz hu
  have hb_u' := summable_e1361b_shift Q z u' hQ hQ1 hz hu'
  have hsub_a := ha_u.sub ha_u'
  have hsub_b := hb_u.sub hb_u'
  have hgeom_a : Summable (fun n : ℕ => e1361alpha' (n+1)) := by
    have h2 : Summable (fun n : ℕ => e1361alpha' (n+2)) :=
      Summable.of_nonneg_of_le (fun n => by unfold e1361alpha'; positivity)
        e1361alpha'_bound
        ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)).mul_left _)
    exact (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using h2)
  have hgeom_b : Summable (fun m : ℕ => e1361beta' (m+2)) := by
    have h4 : Summable (fun n : ℕ => e1361beta' (n+4)) :=
      Summable.of_nonneg_of_le (fun n => e1361beta'_nonneg (n+4) (by omega))
        e1361beta'_bound
        ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)).mul_left _)
    have h3 : Summable (fun n : ℕ => e1361beta' (n+3)) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using h4)
    exact (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using h3)
  have hS : e1361S Q z u - e1361S Q z u'
      = (∑' n : ℕ, (e1361a Q z u (n+1) - e1361a Q z u' (n+1)))
        + (∑' m : ℕ, (e1361b Q z u (m+2) - e1361b Q z u' (m+2))) := by
    unfold e1361S
    rw [ha_u.tsum_sub ha_u', hb_u.tsum_sub hb_u']
    ring
  rw [hS]
  have hnorm1 : ‖∑' n : ℕ, (e1361a Q z u (n+1) - e1361a Q z u' (n+1))‖
      ≤ (∑' n : ℕ, e1361alpha' (n+1)) * ‖u-u'‖ := by
    calc _ ≤ ∑' n : ℕ, ‖e1361a Q z u (n+1) - e1361a Q z u' (n+1)‖ :=
          norm_tsum_le_tsum_norm hsub_a.norm
      _ ≤ ∑' n : ℕ, e1361alpha' (n+1) * ‖u-u'‖ := by
          apply hsub_a.norm.tsum_le_tsum
          · intro n
            exact e1361_a_lipschitz Q z u u' hQ hQ1 hz hu hu' n
          · exact hgeom_a.mul_right _
      _ = (∑' n : ℕ, e1361alpha' (n+1)) * ‖u-u'‖ := by rw [tsum_mul_right]
  have hnorm2 : ‖∑' m : ℕ, (e1361b Q z u (m+2) - e1361b Q z u' (m+2))‖
      ≤ (∑' m : ℕ, e1361beta' (m+2)) * ‖u-u'‖ := by
    calc _ ≤ ∑' m : ℕ, ‖e1361b Q z u (m+2) - e1361b Q z u' (m+2)‖ :=
          norm_tsum_le_tsum_norm hsub_b.norm
      _ ≤ ∑' m : ℕ, e1361beta' (m+2) * ‖u-u'‖ := by
          apply hsub_b.norm.tsum_le_tsum
          · intro m
            exact e1361_b_lipschitz Q z u u' hQ hQ1 hz hu hu' (m+2) (by omega)
          · exact hgeom_b.mul_right _
      _ = (∑' m : ℕ, e1361beta' (m+2)) * ‖u-u'‖ := by rw [tsum_mul_right]
  calc ‖(∑' n : ℕ, (e1361a Q z u (n+1) - e1361a Q z u' (n+1)))
        + (∑' m : ℕ, (e1361b Q z u (m+2) - e1361b Q z u' (m+2)))‖
      ≤ ‖∑' n : ℕ, (e1361a Q z u (n+1) - e1361a Q z u' (n+1))‖
        + ‖∑' m : ℕ, (e1361b Q z u (m+2) - e1361b Q z u' (m+2))‖ := norm_add_le _ _
    _ ≤ (∑' n : ℕ, e1361alpha' (n+1)) * ‖u-u'‖
        + (∑' m : ℕ, e1361beta' (m+2)) * ‖u-u'‖ := add_le_add hnorm1 hnorm2
    _ = ((∑' n : ℕ, e1361alpha' (n+1)) + (∑' m : ℕ, e1361beta' (m+2))) * ‖u-u'‖ := by ring
    _ ≤ (3/5:ℝ) * ‖u-u'‖ := by
        exact mul_le_mul_of_nonneg_right e1361_c3c_total (norm_nonneg _)

end C3

section C4

/-- C4: numeric bound for `alpha` at index `k ≥ 2`. -/
lemma e1361alpha_two_bound (k : ℕ) (hk : 2 ≤ k) :
    e1361alpha k ≤ (3/40:ℝ) * (1/10)^k := by
  unfold e1361alpha
  have hexp : 2*k+2 ≤ k*k+k := by nlinarith
  have hpow : (1/4:ℝ)^(k*k+k) ≤ (1/4)^(2*k+2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  have hstep1 : (1/4:ℝ)^(k*k+k) * (4/3)^k * (6/5)^(k+1)
      ≤ (1/4)^(2*k+2) * (4/3)^k * (6/5)^(k+1) := by
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hpow (by positivity)
    · positivity
  have hstep2 : (1/4:ℝ)^(2*k+2) * (4/3)^k * (6/5)^(k+1)
      = (3/40:ℝ) * (1/10)^k := by
    have h1 : (1/4:ℝ)^(2*k+2) = (1/16:ℝ)^(k+1) := by
      rw [show 2*k+2 = 2*(k+1) by ring, pow_mul]; norm_num
    have hp1 : (1/16:ℝ)^(k+1) = (1/16)^k * (1/16) := pow_succ _ _
    have hp2 : (6/5:ℝ)^(k+1) = (6/5)^k * (6/5) := pow_succ _ _
    have h3 : (1/16:ℝ)^k * (4/3)^k * (6/5)^k = ((1/16) * (4/3) * (6/5))^k := by
      rw [← mul_pow, ← mul_pow]
    rw [h1, hp1, hp2]
    calc ((1/16)^k * (1/16)) * (4/3)^k * ((6/5)^k * (6/5))
        = ((1/16:ℝ)^k * (4/3)^k * (6/5)^k) * ((1/16) * (6/5)) := by ring
      _ = ((1/16) * (4/3) * (6/5))^k * ((1/16) * (6/5)) := by rw [h3]
      _ = (1/10:ℝ)^k * (3/40) := by norm_num
      _ = (3/40) * (1/10)^k := by ring
  exact hstep1.trans_eq hstep2

/-- C4: geometric-series shift by two. -/
lemma e1361_tsum_shift_two (c : ℝ) :
    (∑' n : ℕ, c^(n+2)) = c^2 * (∑' n : ℕ, c^n) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_add]; ring

/-- C4: pointwise bound for the `a`-tail at `u = 1`. -/
lemma e1361a_tail_bound (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    ∀ n : ℕ, ‖e1361a Q z 1 (n+2)‖ ≤ (3/40:ℝ) * (1/10)^(n+2) := by
  intro n
  have hu : (1:ℂ) ∈ Metric.closedBall (1:ℂ) (1/5) := by simp
  exact (e1361_a_bound Q z 1 hQ hQ1 hz hu (n+2)).trans
    (e1361alpha_two_bound (n+2) (by omega))

/-- C4: summability of the geometric majorant for the `a`-tail. -/
lemma e1361a_tail_geom : Summable (fun n : ℕ => (3/40:ℝ) * (1/10)^(n+2)) := by
  have hgeom1 : Summable (fun n : ℕ => (1/10:ℝ)^(n+2)) :=
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)).mul_left ((1/10:ℝ)^2)).congr
      (fun n => by rw [pow_add]; ring)
  exact hgeom1.mul_left (3/40)

/-- C4: summability of the `a`-tail at `u = 1`. -/
lemma e1361a_tail_summable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    Summable (fun n : ℕ => ‖e1361a Q z 1 (n+2)‖) := by
  have hbound := e1361a_tail_bound Q z hQ hQ1 hz
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound e1361a_tail_geom

/-- C4: the `a`-tail at `u = 1`. -/
lemma e1361a_tail (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    ∑' n : ℕ, ‖e1361a Q z 1 (n+2)‖ ≤ 1/1000 := by
  have hbound := e1361a_tail_bound Q z hQ hQ1 hz
  have hf := e1361a_tail_summable Q z hQ hQ1 hz
  have hsum_le := hf.tsum_le_tsum hbound e1361a_tail_geom
  have h1 : (∑' n : ℕ, (3/40:ℝ) * (1/10)^(n+2))
      = (3/40) * (∑' n : ℕ, (1/10:ℝ)^(n+2)) := by rw [tsum_mul_left]
  have h2 : (∑' n : ℕ, (1/10:ℝ)^(n+2)) = (1/10)^2 * (∑' n : ℕ, (1/10:ℝ)^n) :=
    e1361_tsum_shift_two (1/10)
  have h3 : (3/40:ℝ) * ((1/10)^2 * (∑' n : ℕ, (1/10:ℝ)^n)) = 1/1200 := by
    rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/10:ℝ)‖ < 1)]
    norm_num
  rw [h1, h2, h3] at hsum_le
  linarith

/-- C4: bound for `‖b_m(z,1)‖` without the `(5/4)` factor. -/
lemma e1361b_one_bound (Q z : ℂ) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (m : ℕ) (hm : 1 ≤ m) :
    ‖e1361b Q z 1 m‖ ≤ (2/3:ℝ)^(m-1) * (1/4)^(m*(m-1)/2) := by
  have hprod := e1361_rho_prod_bound Q z hQ1 hz m hm
  have hnorm : ‖e1361b Q z 1 m‖ = ‖∏ l ∈ Finset.Ico 1 m, e1361rho Q z l‖ := by
    unfold e1361b
    simp [norm_pow]
  rw [hnorm]
  exact hprod

/-- C4: pointwise bound for the `b`-tail at `u = 1`. -/
lemma e1361b_tail_bound (Q z : ℂ) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    ∀ m : ℕ, ‖e1361b Q z 1 (m+3)‖ ≤ (1/144:ℝ) * (1/6)^m := by
  intro m
  have h := e1361b_one_bound Q z hQ1 hz (m+3) (by omega)
  have hexp : m+3 ≤ (m+3)*(m+2)/2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    nlinarith
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) ≤ 1) hexp
  calc ‖e1361b Q z 1 (m+3)‖
      ≤ (2/3:ℝ)^(m+3-1) * (1/4)^((m+3)*((m+3)-1)/2) := h
    _ = (2/3)^(m+2) * (1/4)^((m+3)*(m+2)/2) := rfl
    _ ≤ (2/3)^(m+2) * (1/4)^(m+3) := by
        apply mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (1/144:ℝ) * (1/6)^m := by
        have h1 : (2/3:ℝ)^(m+2) = (2/3)^m * (2/3)^2 := by rw [pow_add]
        have h2 : (1/4:ℝ)^(m+3) = (1/4)^m * (1/4)^3 := by rw [pow_add]
        have h3 : (2/3:ℝ)^m * (1/4)^m = (1/6:ℝ)^m := by rw [← mul_pow]; norm_num
        rw [h1, h2]
        calc (2/3)^m * (2/3)^2 * ((1/4)^m * (1/4)^3)
            = ((2/3:ℝ)^m * (1/4)^m) * ((2/3)^2 * (1/4)^3) := by ring
          _ = (1/6:ℝ)^m * (1/144) := by rw [h3]; norm_num
          _ = (1/144) * (1/6)^m := by ring

/-- C4: summability of the `b`-tail at `u = 1`. -/
lemma e1361b_tail_summable (Q z : ℂ) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    Summable (fun m : ℕ => ‖e1361b Q z 1 (m+3)‖) := by
  have hgeom : Summable (fun m : ℕ => (1/144:ℝ) * (1/6)^m) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/6:ℝ)‖ < 1)).mul_left _
  exact Summable.of_nonneg_of_le (fun m => norm_nonneg _)
    (e1361b_tail_bound Q z hQ1 hz) hgeom

/-- C4: the `b`-tail at `u = 1`. -/
lemma e1361b_tail (Q z : ℂ) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    ∑' m : ℕ, ‖e1361b Q z 1 (m+3)‖ ≤ 1/120 := by
  have hbound := e1361b_tail_bound Q z hQ1 hz
  have hf := e1361b_tail_summable Q z hQ1 hz
  have hgeom : Summable (fun m : ℕ => (1/144:ℝ) * (1/6)^m) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/6:ℝ)‖ < 1)).mul_left _
  have hsum_le := hf.tsum_le_tsum hbound hgeom
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/6:ℝ)‖ < 1)] at hsum_le
  norm_num at hsum_le
  exact hsum_le

/-- C4: the `a_1 + b_2` bound. -/
lemma e1361_a1b2_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    ‖e1361a (q:ℂ) z 1 1 + e1361b (q:ℂ) z 1 2‖ ≤ 1/20 := by
  have hqnorm : ‖(q:ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hznorm : ‖z‖ < 1/4 := by
    have := hz
    rw [Metric.mem_ball, dist_zero_right] at this
    exact this
  have hz1 : z ≠ 1 := by
    intro h
    have : ‖z‖ = 1 := by rw [h, norm_one]
    linarith
  have hzq : 1 - z*(q:ℂ) ≠ 0 := by
    intro h
    have hz' : z*(q:ℂ) = 1 := by linear_combination -h
    have hn : ‖z‖ * q = 1 := by
      have hcongr := congrArg Norm.norm hz'
      rw [norm_mul, hqnorm, norm_one] at hcongr
      exact hcongr
    nlinarith
  rw [e1361_a1b2 (q:ℂ) z hz1 hzq]
  have h1q : ‖(1:ℂ) - (q:ℂ)‖ = 1 - q := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 - q)]
  have hnorm : ‖-((q:ℂ)*z*(1-(q:ℂ))^2) / ((1 - z*(q:ℂ)) * (1 - z))‖
      = q * ‖z‖ * (1-q)^2 / (‖1 - z*(q:ℂ)‖ * ‖1-z‖) := by
    rw [norm_div, norm_mul, norm_neg, norm_mul, norm_mul, norm_pow, hqnorm, h1q]
  rw [hnorm]
  have hq2 : q*(1-q)^2 ≤ 9/64 := by
    have hfac : 9/64 - q*(1-q)^2 = (1/4 - q) * (q^2 - (7/4)*q + 9/16) := by ring
    have hpos1 : 0 ≤ 1/4 - q := by linarith
    have hpos2 : 0 ≤ q^2 - (7/4)*q + 9/16 := by
      have h1 : 0 ≤ q^2 := sq_nonneg q
      have h2 : -(7/4)*q ≥ -(7/16) := by nlinarith [le_of_lt hq1]
      linarith
    nlinarith [mul_nonneg hpos1 hpos2]
  have hnum : q * ‖z‖ * (1-q)^2 ≤ 9/256 := by
    have h := mul_le_mul_of_nonneg_left hq2 (norm_nonneg z)
    calc q * ‖z‖ * (1-q)^2 = ‖z‖ * (q*(1-q)^2) := by ring
      _ ≤ ‖z‖ * (9/64) := h
      _ ≤ (1/4) * (9/64) := mul_le_mul_of_nonneg_right (le_of_lt hznorm) (by norm_num)
      _ = 9/256 := by norm_num
  have hden : (15/16:ℝ)*(3/4) ≤ ‖1 - z*(q:ℂ)‖ * ‖1-z‖ := by
    have hzq_lt : ‖z‖ * q < 1/16 := by
      calc ‖z‖ * q < (1/4) * q := mul_lt_mul_of_pos_right hznorm (by linarith : 0 < q)
        _ ≤ (1/4) * (1/4) := mul_le_mul_of_nonneg_left (le_of_lt hq1) (by norm_num)
        _ = 1/16 := by norm_num
    have h1 : (15/16:ℝ) ≤ ‖1 - z*(q:ℂ)‖ := by
      have h := norm_sub_norm_le (1:ℂ) (z*(q:ℂ))
      rw [norm_one, norm_mul, hqnorm] at h
      linarith
    have h2 : (3/4:ℝ) ≤ ‖1-z‖ := by
      have h := norm_sub_norm_le (1:ℂ) z
      rw [norm_one] at h
      linarith
    exact mul_le_mul h1 h2 (by norm_num) (by positivity)
  calc q * ‖z‖ * (1-q)^2 / (‖1 - z*(q:ℂ)‖ * ‖1-z‖)
      ≤ q * ‖z‖ * (1-q)^2 / ((15/16)*(3/4)) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ ≤ 1/20 := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < (15/16)*(3/4))]
        nlinarith

/-- C4: `‖S(z,1)‖ ≤ 2/25`. -/
lemma e1361S_one_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    ‖e1361S (q:ℂ) z 1‖ ≤ 2/25 := by
  have hqnorm : ‖(q:ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hQ1 : ‖(q:ℂ)‖ < 1/4 := by rw [hqnorm]; exact hq1
  have hQ : ‖(q:ℂ)‖ < 1 := by linarith
  have hu : (1:ℂ) ∈ Metric.closedBall (1:ℂ) (1/5) := by simp
  have ha := summable_e1361a_shift (q:ℂ) z 1 hQ hQ1 hz hu
  have hb := summable_e1361b_shift (q:ℂ) z 1 hQ hQ1 hz hu
  have hS : e1361S (q:ℂ) z 1
      = ((e1361a (q:ℂ) z 1 1 + e1361b (q:ℂ) z 1 2)
          + (∑' n : ℕ, e1361a (q:ℂ) z 1 (n+2)))
        + (∑' m : ℕ, e1361b (q:ℂ) z 1 (m+3)) := by
    unfold e1361S
    rw [ha.tsum_eq_zero_add, hb.tsum_eq_zero_add]
    ring
  rw [hS]
  have h1 : ‖e1361a (q:ℂ) z 1 1 + e1361b (q:ℂ) z 1 2‖ ≤ 1/20 :=
    e1361_a1b2_bound q hq0 hq1 z hz
  have h2 : ‖∑' n : ℕ, e1361a (q:ℂ) z 1 (n+2)‖ ≤ 1/1000 := by
    calc _ ≤ ∑' n : ℕ, ‖e1361a (q:ℂ) z 1 (n+2)‖ :=
          norm_tsum_le_tsum_norm (e1361a_tail_summable (q:ℂ) z hQ hQ1 hz)
      _ ≤ 1/1000 := e1361a_tail (q:ℂ) z hQ hQ1 hz
  have h3 : ‖∑' m : ℕ, e1361b (q:ℂ) z 1 (m+3)‖ ≤ 1/120 := by
    calc _ ≤ ∑' m : ℕ, ‖e1361b (q:ℂ) z 1 (m+3)‖ :=
          norm_tsum_le_tsum_norm (e1361b_tail_summable (q:ℂ) z hQ1 hz)
      _ ≤ 1/120 := e1361b_tail (q:ℂ) z hQ1 hz
  calc ‖(e1361a (q:ℂ) z 1 1 + e1361b (q:ℂ) z 1 2)
        + (∑' n : ℕ, e1361a (q:ℂ) z 1 (n+2))
        + (∑' m : ℕ, e1361b (q:ℂ) z 1 (m+3))‖
      ≤ ‖e1361a (q:ℂ) z 1 1 + e1361b (q:ℂ) z 1 2‖
        + ‖∑' n : ℕ, e1361a (q:ℂ) z 1 (n+2)‖
        + ‖∑' m : ℕ, e1361b (q:ℂ) z 1 (m+3)‖ := by
        calc _ ≤ ‖(e1361a (q:ℂ) z 1 1 + e1361b (q:ℂ) z 1 2)
              + (∑' n : ℕ, e1361a (q:ℂ) z 1 (n+2))‖
              + ‖∑' m : ℕ, e1361b (q:ℂ) z 1 (m+3)‖ := norm_add_le _ _
          _ ≤ (‖e1361a (q:ℂ) z 1 1 + e1361b (q:ℂ) z 1 2‖
              + ‖∑' n : ℕ, e1361a (q:ℂ) z 1 (n+2)‖)
              + ‖∑' m : ℕ, e1361b (q:ℂ) z 1 (m+3)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 1/20 + 1/1000 + 1/120 := by linarith
    _ ≤ 2/25 := by norm_num

end C4

section C5

/-- C5: self-map `u ∈ U → 1 - S(z,u) ∈ U`. -/
lemma e1361S_self_map (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4))
    (u : ℂ) (hu : u ∈ Metric.closedBall (1:ℂ) (1/5)) :
    1 - e1361S (q:ℂ) z u ∈ Metric.closedBall (1:ℂ) (1/5) := by
  have hqnorm : ‖(q:ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hQ1 : ‖(q:ℂ)‖ < 1/4 := by rw [hqnorm]; exact hq1
  have hQ : ‖(q:ℂ)‖ < 1 := by linarith
  have h1 : (1:ℂ) ∈ Metric.closedBall (1:ℂ) (1/5) := by simp
  have hdist : ‖u - 1‖ ≤ 1/5 := by
    have := hu
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    exact this
  have hlip := e1361S_lipschitz (q:ℂ) z u 1 hQ hQ1 hz hu h1
  have hone := e1361S_one_bound q hq0 hq1 z hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hnorm : ‖1 - e1361S (q:ℂ) z u - 1‖ = ‖e1361S (q:ℂ) z u‖ := by
    have : (1:ℂ) - e1361S (q:ℂ) z u - 1 = - e1361S (q:ℂ) z u := by ring
    rw [this, norm_neg]
  rw [hnorm]
  calc ‖e1361S (q:ℂ) z u‖
      = ‖(e1361S (q:ℂ) z u - e1361S (q:ℂ) z 1) + e1361S (q:ℂ) z 1‖ := by
        congr 1; ring
    _ ≤ ‖e1361S (q:ℂ) z u - e1361S (q:ℂ) z 1‖ + ‖e1361S (q:ℂ) z 1‖ := norm_add_le _ _
    _ ≤ (3/5) * ‖u - 1‖ + 2/25 := add_le_add hlip hone
    _ ≤ (3/5) * (1/5) + 2/25 :=
        add_le_add (mul_le_mul_of_nonneg_left hdist (by norm_num)) le_rfl
    _ = 1/5 := by norm_num

end C5

section C6

/-- C6 helper: `z ↦ qPoch (z*Q) Q n` is holomorphic on `D`. -/
lemma e1361_qPoch_diff (Q : ℂ) (n : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ => qPoch (z*Q) Q n) (Metric.ball 0 (1/4)) := by
  unfold qPoch
  fun_prop

/-- C6 helper: `qPoch (z*Q) Q n ≠ 0` for `z ∈ D`. -/
lemma e1361_qPoch_ne (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (n : ℕ) :
    qPoch (z*Q) Q n ≠ 0 := by
  intro h
  have h0 : ‖qPoch (z*Q) Q n‖ = 0 := by simp [h]
  have hb := e1361_qPoch_bound Q z hQ hQ1 hz n
  have hpos : 0 < (15/16:ℝ)^n := by positivity
  linarith

/-- C6 helper: the `a`-term is holomorphic in `z` on `D`. -/
lemma e1361a_diff (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 (1/4)))
    (hgu : Set.MapsTo g (Metric.ball 0 (1/4)) (Metric.closedBall 1 (1/5)))
    (n : ℕ) :
    DifferentiableOn ℂ (fun z => e1361a Q z (g z) (n+1)) (Metric.ball 0 (1/4)) := by
  have h1z : DifferentiableOn ℂ (fun z : ℂ => (1 - z)^(n+1)) (Metric.ball 0 (1/4)) := by
    fun_prop
  have hgpow : DifferentiableOn ℂ (fun z : ℂ => (g z)^(n+2)) (Metric.ball 0 (1/4)) :=
    hg.pow _
  have hq : DifferentiableOn ℂ (fun z : ℂ => qPoch (z*Q) Q (n+1)) (Metric.ball 0 (1/4)) :=
    e1361_qPoch_diff Q (n+1)
  have hnum : DifferentiableOn ℂ
      (fun z : ℂ => (-1:ℂ)^(n+1) * Q^((n+1)*(n+1)+(n+1)) * (1-z)^(n+1) * (g z)^(n+2))
      (Metric.ball 0 (1/4)) := by
    have h := (h1z.mul hgpow).const_mul ((-1:ℂ)^(n+1) * Q^((n+1)*(n+1)+(n+1)))
    simpa [mul_assoc] using h
  have hmain : DifferentiableOn ℂ
      (fun z : ℂ => ((-1:ℂ)^(n+1) * Q^((n+1)*(n+1)+(n+1)) * (1-z)^(n+1) * (g z)^(n+2))
        / qPoch (z*Q) Q (n+1)) (Metric.ball 0 (1/4)) :=
    hnum.div hq (fun z hz => e1361_qPoch_ne Q z hQ hQ1 hz (n+1))
  convert hmain using 1
  ext z
  simp only [e1361a]

/-- C6 helper: the `b`-term is holomorphic in `z` on `D`. -/
lemma e1361b_diff (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 (1/4)))
    (hgu : Set.MapsTo g (Metric.ball 0 (1/4)) (Metric.closedBall 1 (1/5)))
    (m : ℕ) (hm : 1 ≤ m) :
    DifferentiableOn ℂ (fun z => e1361b Q z (g z) m) (Metric.ball 0 (1/4)) := by
  have hD : IsOpen (Metric.ball (0:ℂ) (1/4)) := Metric.isOpen_ball
  have hrho : ∀ l ∈ Finset.Ico 1 m,
      DifferentiableOn ℂ (fun z : ℂ => e1361rho Q z l) (Metric.ball 0 (1/4)) := by
    intro l hl
    unfold e1361rho
    have h1z : DifferentiableOn ℂ (fun z : ℂ => 1 - z) (Metric.ball 0 (1/4)) := by
      fun_prop
    have hnum : DifferentiableOn ℂ (fun z : ℂ => Q^l * (Q^l - z)) (Metric.ball 0 (1/4)) := by
      fun_prop
    refine hnum.div h1z ?_
    intro z hz
    have h := (e1361_one_sub_z_bounds z hz).1
    intro hz0
    rw [hz0, norm_zero] at h
    linarith
  have hprod : DifferentiableOn ℂ
      (fun z : ℂ => ∏ l ∈ Finset.Ico 1 m, e1361rho Q z l) (Metric.ball 0 (1/4)) :=
    DifferentiableOn.fun_finsetProd hrho
  have hgpow : DifferentiableOn ℂ (fun z : ℂ => (g z)^(m-1)) (Metric.ball 0 (1/4)) :=
    hg.pow _
  have hne : ∀ z ∈ Metric.ball (0:ℂ) (1/4), (g z)^(m-1) ≠ 0 := by
    intro z hz
    have hpos : 0 < ‖g z‖ := lt_of_lt_of_le (by norm_num)
      (e1361_u_bounds (g z) (hgu hz)).1
    exact pow_ne_zero _ (norm_pos_iff.mp hpos)
  have hmain : DifferentiableOn ℂ
      (fun z : ℂ => ((-1:ℂ)^m * ∏ l ∈ Finset.Ico 1 m, e1361rho Q z l) / (g z)^(m-1))
      (Metric.ball 0 (1/4)) :=
    (hprod.const_mul ((-1:ℂ)^m)).div hgpow hne
  convert hmain using 1
  ext z
  simp only [e1361b]

/-- C6: holomorphy of the composition `z ↦ S(z, g z)`. -/
lemma e1361S_diff (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 (1/4)))
    (hgu : Set.MapsTo g (Metric.ball 0 (1/4)) (Metric.closedBall 1 (1/5))) :
    DifferentiableOn ℂ (fun z => e1361S Q z (g z)) (Metric.ball 0 (1/4)) := by
  have hsa : Summable (fun n : ℕ => e1361alpha (n+1)) :=
    (summable_nat_add_iff 1).mpr (by simpa using summable_e1361alpha)
  have hsb : Summable (fun m : ℕ => e1361beta (m+2)) :=
    (summable_nat_add_iff 2).mpr (by simpa using summable_e1361beta)
  have ha : DifferentiableOn ℂ
      (fun z : ℂ => ∑' n : ℕ, e1361a Q z (g z) (n+1)) (Metric.ball 0 (1/4)) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ => e1361alpha (n+1))
      (F := fun (n : ℕ) (z : ℂ) => e1361a Q z (g z) (n+1))
      hsa
      (fun n => e1361a_diff Q hQ hQ1 g hg hgu n)
      Metric.isOpen_ball
      (fun n z hz => e1361_a_bound Q z (g z) hQ hQ1 hz (hgu hz) (n+1))
  have hb : DifferentiableOn ℂ
      (fun z : ℂ => ∑' m : ℕ, e1361b Q z (g z) (m+2)) (Metric.ball 0 (1/4)) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (u := fun m : ℕ => e1361beta (m+2))
      (F := fun (m : ℕ) (z : ℂ) => e1361b Q z (g z) (m+2))
      hsb
      (fun m => e1361b_diff Q hQ hQ1 g hg hgu (m+2) (by omega))
      Metric.isOpen_ball
      (fun m z hz => e1361_b_bound Q z (g z) hQ hQ1 hz (hgu hz) (m+2) (by omega))
  unfold e1361S
  exact ha.add hb

end C6

section C7

/-- The iterates of the contraction `u ↦ 1 - S(z,u)`. -/
def e1361u (Q : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 1
  | k+1 => fun z => 1 - e1361S Q z (e1361u Q k z)

@[simp] lemma e1361u_zero (Q : ℂ) : e1361u Q 0 = fun _ => 1 := rfl

@[simp] lemma e1361u_succ (Q : ℂ) (k : ℕ) :
    e1361u Q (k+1) = fun z => 1 - e1361S Q z (e1361u Q k z) := rfl

/-- C7: the iterates are holomorphic on `D` and map `D` into `U`. -/
lemma e1361u_diff_maps (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) :
    ∀ k : ℕ, DifferentiableOn ℂ (e1361u (q:ℂ) k) (Metric.ball 0 (1/4)) ∧
      Set.MapsTo (e1361u (q:ℂ) k) (Metric.ball 0 (1/4)) (Metric.closedBall 1 (1/5)) := by
  have hqnorm : ‖(q:ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hQ : ‖(q:ℂ)‖ < 1 := by rw [hqnorm]; linarith
  have hQ1 : ‖(q:ℂ)‖ < 1/4 := by rw [hqnorm]; exact hq1
  intro k
  induction k with
  | zero =>
    constructor
    · rw [e1361u_zero]; fun_prop
    · intro z hz
      simp
  | succ k ih =>
    obtain ⟨hdiff, hmaps⟩ := ih
    constructor
    · rw [e1361u_succ]
      have hS := e1361S_diff (q:ℂ) hQ hQ1 (e1361u (q:ℂ) k) hdiff hmaps
      exact (differentiableOn_const (1:ℂ)).sub hS
    · rw [e1361u_succ]
      intro z hz
      exact e1361S_self_map q hq0 hq1 z hz (e1361u (q:ℂ) k z) (hmaps hz)

/-- C7: `e1361u k 0 = 1`. -/
lemma e1361u_zero_at (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) :
    ∀ k : ℕ, e1361u (q:ℂ) k 0 = 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    simp [e1361u_succ, ih, e1361S_zero]

/-- C7: the telescoping bound `‖u_{k+1}(z) - u_k(z)‖ ≤ (2/25)(3/5)^k`. -/
lemma e1361u_step_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    ∀ k : ℕ, ‖e1361u (q:ℂ) (k+1) z - e1361u (q:ℂ) k z‖ ≤ (2/25) * (3/5)^k := by
  have hqnorm : ‖(q:ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hQ : ‖(q:ℂ)‖ < 1 := by rw [hqnorm]; linarith
  have hQ1 : ‖(q:ℂ)‖ < 1/4 := by rw [hqnorm]; exact hq1
  have hmaps : ∀ k, Set.MapsTo (e1361u (q:ℂ) k)
      (Metric.ball 0 (1/4)) (Metric.closedBall 1 (1/5)) :=
    fun k => (e1361u_diff_maps q hq0 hq1 k).2
  intro k
  induction k with
  | zero =>
    rw [e1361u_succ, e1361u_zero]
    have h : (1:ℂ) - e1361S (q:ℂ) z 1 - 1 = - e1361S (q:ℂ) z 1 := by ring
    rw [h, norm_neg]
    simpa using e1361S_one_bound q hq0 hq1 z hz
  | succ k ih =>
    rw [e1361u_succ, e1361u_succ]
    have hlip := e1361S_lipschitz (q:ℂ) z (e1361u (q:ℂ) k z) (e1361u (q:ℂ) (k+1) z)
      hQ hQ1 hz (hmaps k hz) (hmaps (k+1) hz)
    calc ‖(1 - e1361S (q:ℂ) z (e1361u (q:ℂ) (k+1) z))
          - (1 - e1361S (q:ℂ) z (e1361u (q:ℂ) k z))‖
        = ‖e1361S (q:ℂ) z (e1361u (q:ℂ) k z)
            - e1361S (q:ℂ) z (e1361u (q:ℂ) (k+1) z)‖ := by
          congr 1; ring
      _ ≤ (3/5) * ‖e1361u (q:ℂ) k z - e1361u (q:ℂ) (k+1) z‖ := hlip
      _ = (3/5) * ‖e1361u (q:ℂ) (k+1) z - e1361u (q:ℂ) k z‖ := by rw [norm_sub_rev]
      _ ≤ (3/5) * ((2/25) * (3/5)^k) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2/25) * (3/5)^(k+1) := by ring

end C7

section C8

/-- The uniform limit of the contraction iterates. -/
def e1361uLim (Q : ℂ) (z : ℂ) : ℂ :=
  1 + ∑' k : ℕ, (e1361u Q (k+1) z - e1361u Q k z)

/-- Telescoping: `∑_{k<N} (u_{k+1} - u_k) = u_N - 1`. -/
lemma e1361u_tel (Q : ℂ) (N : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range N, (e1361u Q (k+1) z - e1361u Q k z) = e1361u Q N z - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- C8a: uniform convergence of the iterates to `e1361uLim`. -/
lemma e1361uLim_tendsto (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) :
    TendstoUniformlyOn (fun k : ℕ => e1361u (q:ℂ) k) (e1361uLim (q:ℂ)) atTop
      (Metric.ball (0:ℂ) (1/4)) := by
  have hu : Summable (fun k : ℕ => (2/25:ℝ) * (3/5)^k) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(3/5:ℝ)‖ < 1)).mul_left _
  have hfu : ∀ k z, z ∈ Metric.ball (0:ℂ) (1/4) →
      ‖e1361u (q:ℂ) (k+1) z - e1361u (q:ℂ) k z‖ ≤ (2/25) * (3/5)^k :=
    fun k z hz => e1361u_step_bound q hq0 hq1 z hz k
  have htu := tendstoUniformlyOn_tsum_nat (s := Metric.ball (0:ℂ) (1/4)) hu hfu
  have htu' : TendstoUniformlyOn (fun N z => e1361u (q:ℂ) N z - 1)
      (fun z => ∑' k : ℕ, (e1361u (q:ℂ) (k+1) z - e1361u (q:ℂ) k z)) atTop
      (Metric.ball (0:ℂ) (1/4)) := by
    apply htu.congr
    filter_upwards with N
    intro z hz
    exact e1361u_tel (q:ℂ) N z
  have htu'' := (uniformContinuous_add_left (1:ℂ)).comp_tendstoUniformlyOn htu'
  refine (htu''.congr ?_).congr_right ?_
  · filter_upwards with N
    intro z _
    show (1:ℂ) + (e1361u (q:ℂ) N z - 1) = e1361u (q:ℂ) N z
    ring
  · intro z _
    show (1:ℂ) + ∑' k : ℕ, (e1361u (q:ℂ) (k+1) z - e1361u (q:ℂ) k z) = e1361uLim (q:ℂ) z
    rfl

/-- C8b: `e1361uLim` is holomorphic on `D`. -/
lemma e1361uLim_diff (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) :
    DifferentiableOn ℂ (e1361uLim (q:ℂ)) (Metric.ball 0 (1/4)) := by
  have htu := e1361uLim_tendsto q hq0 hq1
  have hloc : TendstoLocallyUniformlyOn (fun k : ℕ => e1361u (q:ℂ) k) (e1361uLim (q:ℂ))
      atTop (Metric.ball 0 (1/4)) := htu.tendstoLocallyUniformlyOn
  exact hloc.differentiableOn
    (Eventually.of_forall (fun k => (e1361u_diff_maps q hq0 hq1 k).1)) Metric.isOpen_ball

/-- C8b: `e1361uLim z ∈ U`. -/
lemma e1361uLim_mem (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    e1361uLim (q:ℂ) z ∈ Metric.closedBall (1:ℂ) (1/5) := by
  have htu := e1361uLim_tendsto q hq0 hq1
  exact IsClosed.mem_of_tendsto Metric.isClosed_closedBall (htu.tendsto_at hz)
    (Eventually.of_forall (fun k => (e1361u_diff_maps q hq0 hq1 k).2 hz))

/-- C8b: fixed point `e1361uLim z = 1 - S(z, e1361uLim z)`. -/
lemma e1361uLim_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    e1361uLim (q:ℂ) z = 1 - e1361S (q:ℂ) z (e1361uLim (q:ℂ) z) := by
  have hqnorm : ‖(q:ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hQ : ‖(q:ℂ)‖ < 1 := by rw [hqnorm]; linarith
  have hQ1 : ‖(q:ℂ)‖ < 1/4 := by rw [hqnorm]; exact hq1
  have htu := e1361uLim_tendsto q hq0 hq1
  have hTend : Tendsto (fun k => e1361u (q:ℂ) k z) atTop (𝓝 (e1361uLim (q:ℂ) z)) :=
    htu.tendsto_at hz
  have huU := e1361uLim_mem q hq0 hq1 z hz
  have hT_tendsto : Tendsto (fun k => 1 - e1361S (q:ℂ) z (e1361u (q:ℂ) k z)) atTop
      (𝓝 (1 - e1361S (q:ℂ) z (e1361uLim (q:ℂ) z))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < (5/3) * ε := by positivity
    have hnear := (Metric.tendsto_nhds.mp hTend) ((5/3) * ε) hε'
    filter_upwards [hnear] with k hk
    rw [dist_eq_norm] at hk ⊢
    have hmem : e1361u (q:ℂ) k z ∈ Metric.closedBall (1:ℂ) (1/5) :=
      (e1361u_diff_maps q hq0 hq1 k).2 hz
    have hlip := e1361S_lipschitz (q:ℂ) z (e1361u (q:ℂ) k z) (e1361uLim (q:ℂ) z)
      hQ hQ1 hz hmem huU
    rw [show (1 - e1361S (q:ℂ) z (e1361u (q:ℂ) k z))
          - (1 - e1361S (q:ℂ) z (e1361uLim (q:ℂ) z))
        = e1361S (q:ℂ) z (e1361uLim (q:ℂ) z)
          - e1361S (q:ℂ) z (e1361u (q:ℂ) k z) by ring, norm_sub_rev]
    calc ‖e1361S (q:ℂ) z (e1361u (q:ℂ) k z) - e1361S (q:ℂ) z (e1361uLim (q:ℂ) z)‖
        ≤ (3/5) * ‖e1361u (q:ℂ) k z - e1361uLim (q:ℂ) z‖ := hlip
      _ < (3/5) * ((5/3) * ε) := mul_lt_mul_of_pos_left hk (by norm_num)
      _ = ε := by ring
  have h1 : Tendsto (fun k => e1361u (q:ℂ) (k+1) z) atTop (𝓝 (e1361uLim (q:ℂ) z)) :=
    hTend.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k => e1361u (q:ℂ) (k+1) z) atTop
      (𝓝 (1 - e1361S (q:ℂ) z (e1361uLim (q:ℂ) z))) := by
    simpa [e1361u_succ] using hT_tendsto
  exact tendsto_nhds_unique h1 h2

/-- C8b: `e1361uLim 0 = 1`. -/
lemma e1361uLim_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) :
    e1361uLim (q:ℂ) 0 = 1 := by
  have hzero : ∀ k : ℕ, e1361u (q:ℂ) (k+1) 0 - e1361u (q:ℂ) k 0 = 0 := by
    intro k
    rw [e1361u_zero_at q hq0 hq1 (k+1), e1361u_zero_at q hq0 hq1 k]
    ring
  simp only [e1361uLim, hzero, tsum_zero, add_zero]

end C8

section C9

/-- The holomorphic branch `w(z) = (1-z) u(z)`. -/
def e1361w (Q : ℂ) (z : ℂ) : ℂ := (1 - z) * e1361uLim Q z

/-- `g_{m+1}(z) = (1-z)^{m+1} ∏_{1≤l<m+1} ρ_l(z)`. -/
lemma e1361g_eq (Q z : ℂ) (hz1 : 1 - z ≠ 0) (m : ℕ) :
    e1361g Q z (m+1) = (1-z)^(m+1) * (∏ l ∈ Finset.Ico 1 (m+1), e1361rho Q z l) := by
  induction m with
  | zero => simp [e1361g, e1361rho]
  | succ m ih =>
    have hstep : e1361g Q z (m+1+1) = e1361g Q z (m+1) * (Q^(2*(m+1)) - z*Q^(m+1)) := by
      unfold e1361g
      rw [Finset.prod_range_succ]
    rw [hstep, ih]
    have hP : (∏ l ∈ Finset.Ico 1 (m+1+1), e1361rho Q z l)
        = (∏ l ∈ Finset.Ico 1 (m+1), e1361rho Q z l) * e1361rho Q z (m+1) := by
      rw [Finset.prod_Ico_succ_top]
      omega
    rw [hP]
    have hrho : Q^(2*(m+1)) - z*Q^(m+1) = (1-z) * e1361rho Q z (m+1) := by
      unfold e1361rho
      rw [show 2*(m+1) = (m+1) + (m+1) by ring, pow_add]
      field_simp
    rw [hrho, pow_succ]
    ring

/-- C9: `e1361w` is holomorphic on `D`. -/
lemma e1361w_diff (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) :
    DifferentiableOn ℂ (e1361w (q:ℂ)) (Metric.ball 0 (1/4)) := by
  unfold e1361w
  have h1z : DifferentiableOn ℂ (fun z : ℂ => 1 - z) (Metric.ball 0 (1/4)) := by
    fun_prop
  exact h1z.mul (e1361uLim_diff q hq0 hq1)

/-- C9: `e1361w 0 = 1`. -/
lemma e1361w_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) :
    e1361w (q:ℂ) 0 = 1 := by
  unfold e1361w
  rw [e1361uLim_zero q hq0 hq1]
  ring

/-- C9: `3/5 ≤ ‖e1361w z‖ ≤ 3/2` for `z ∈ D`. -/
lemma e1361w_bounds (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    (3/5 : ℝ) ≤ ‖e1361w (q:ℂ) z‖ ∧ ‖e1361w (q:ℂ) z‖ ≤ 3/2 := by
  have hu := e1361uLim_mem q hq0 hq1 z hz
  have huz := e1361_u_bounds (e1361uLim (q:ℂ) z) hu
  have h1z := e1361_one_sub_z_bounds z hz
  unfold e1361w
  rw [norm_mul]
  constructor
  · calc (3/5 : ℝ) = (3/4) * (4/5) := by norm_num
      _ ≤ ‖1 - z‖ * ‖e1361uLim (q:ℂ) z‖ :=
        mul_le_mul h1z.1 huz.1 (by norm_num) (by norm_num)
  · calc ‖1 - z‖ * ‖e1361uLim (q:ℂ) z‖ ≤ (5/4) * (6/5) :=
        mul_le_mul h1z.2 huz.2 (norm_nonneg _) (by norm_num)
      _ = 3/2 := by norm_num

/-- C9: `e1361w z ≠ 0` for `z ∈ D`. -/
lemma e1361w_ne (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    e1361w (q:ℂ) z ≠ 0 := by
  intro h
  have hb := (e1361w_bounds q hq0 hq1 z hz).1
  rw [h, norm_zero] at hb
  norm_num at hb

/-- C9 side condition: the positive half of `H` is summable at `w = (1-z)u`. -/
lemma e1361w_summable_pos (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (u : ℂ)
    (hu : u ∈ Metric.closedBall (1:ℂ) (1/5)) :
    Summable (fun n : ℕ => Q^(n*n+n) * ((1-z)*u)^n / qPoch (z*Q) Q n) := by
  refine Summable.of_norm_bounded summable_e1361alpha (fun n => ?_)
  have hnorm : ‖Q^(n*n+n) * ((1-z)*u)^n / qPoch (z*Q) Q n‖
      = ‖Q‖^(n*n+n) * ‖(1-z)*u‖^n / ‖qPoch (z*Q) Q n‖ := by
    rw [norm_div, norm_mul, norm_pow, norm_pow]
  rw [hnorm]
  have hQpow : ‖Q‖^(n*n+n) ≤ (1/4)^(n*n+n) :=
    pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hQ1) _
  have h1z : ‖1-z‖ ≤ 5/4 := (e1361_one_sub_z_bounds z hz).2
  have hupow : ‖u‖ ≤ 6/5 := (e1361_u_bounds u hu).2
  have hzu : ‖(1-z)*u‖^n ≤ (3/2)^n := by
    rw [norm_mul, mul_pow]
    calc ‖1-z‖^n * ‖u‖^n ≤ (5/4)^n * (6/5)^n :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1z n)
            (pow_le_pow_left₀ (by positivity) hupow n) (by positivity) (by positivity)
      _ = (3/2)^n := by rw [← mul_pow]; norm_num
  have hnum : ‖Q‖^(n*n+n) * ‖(1-z)*u‖^n ≤ (1/4)^(n*n+n) * (3/2)^n :=
    mul_le_mul hQpow hzu (by positivity) (by positivity)
  have hden : (15/16:ℝ)^n ≤ ‖qPoch (z*Q) Q n‖ := e1361_qPoch_bound Q z hQ hQ1 hz n
  calc ‖Q‖^(n*n+n) * ‖(1-z)*u‖^n / ‖qPoch (z*Q) Q n‖
      ≤ ((1/4)^(n*n+n) * (3/2)^n) / (15/16)^n :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (1/4)^(n*n+n) * (8/5)^n := by
        rw [div_eq_mul_inv, ← inv_pow, mul_assoc, ← mul_pow]
        norm_num
    _ ≤ e1361alpha n := by
        unfold e1361alpha
        have hpow : (8/5:ℝ)^n ≤ (4/3)^n * (6/5)^(n+1) := by
          rw [show (6/5:ℝ)^(n+1) = (6/5)^n * (6/5) by rw [pow_succ]]
          rw [← mul_assoc, ← mul_pow, show (4/3:ℝ) * (6/5) = 8/5 by norm_num]
          calc (8/5:ℝ)^n = (8/5)^n * 1 := by rw [mul_one]
            _ ≤ (8/5)^n * (6/5) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        calc (1/4:ℝ)^(n*n+n) * (8/5)^n
            ≤ (1/4)^(n*n+n) * ((4/3)^n * (6/5)^(n+1)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (1/4)^(n*n+n) * (4/3)^n * (6/5)^(n+1) := by ring

/-- C9 side: `∏_{1≤l<m+1} ‖ρ_l(z)‖ ≤ (2/3)^m (1/4)^{m(m+1)/2}`. -/
lemma e1361prod_rho_bound (Q : ℂ) (hQ1 : ‖Q‖ < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (m : ℕ) :
    (∏ l ∈ Finset.Ico 1 (m+1), ‖e1361rho Q z l‖)
      ≤ (2/3)^m * (1/4)^(m*(m+1)/2) := by
  calc (∏ l ∈ Finset.Ico 1 (m+1), ‖e1361rho Q z l‖)
      ≤ ∏ l ∈ Finset.Ico 1 (m+1), ((2/3) * (1/4)^l) :=
        Finset.prod_le_prod (fun l _ => by positivity)
          (fun l hl => e1361_rho_bound Q z hQ1 hz l (by
            have := Finset.mem_Ico.mp hl; omega))
    _ = (2/3)^m * (1/4)^(∑ l ∈ Finset.Ico 1 (m+1), l) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
            Nat.card_Ico, Nat.add_sub_cancel]
    _ = (2/3)^m * (1/4)^(m*(m+1)/2) := by
        rw [e1361_sum_Ico, show m+1-1 = m by omega, Nat.mul_comm (m+1) m]

/-- C9 side: `‖g_{m+1}(z)‖ ≤ (5/4)^{m+1} (2/3)^m (1/4)^{m(m+1)/2}`. -/
lemma e1361g_norm_bound (Q : ℂ) (hQ1 : ‖Q‖ < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (m : ℕ) :
    ‖e1361g Q z (m+1)‖ ≤ (5/4)^(m+1) * ((2/3)^m * (1/4)^(m*(m+1)/2)) := by
  have hz1 : 1 - z ≠ 0 := by
    have h := (e1361_one_sub_z_bounds z hz).1
    intro h0
    rw [h0, norm_zero] at h
    norm_num at h
  rw [e1361g_eq Q z hz1 m, norm_mul, norm_pow, norm_prod]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (e1361_one_sub_z_bounds z hz).2 (m+1))
    (e1361prod_rho_bound Q hQ1 z hz m) (by positivity) (by positivity)

/-- C9 side condition: the negative half of `H` is summable at `w = (1-z)u`. -/
lemma e1361w_summable_neg (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ1 : ‖Q‖ < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) (u : ℂ)
    (hu : u ∈ Metric.closedBall (1:ℂ) (1/5)) :
    Summable (fun m : ℕ => e1361g Q z (m+1) / ((1-z)*u)^(m+1)) := by
  have hbeta0 : Summable (fun m : ℕ => e1361beta (m+1)) :=
    (summable_nat_add_iff 1).mpr (by simpa using summable_e1361beta)
  have hbeta : Summable (fun m : ℕ => (5/4:ℝ) * e1361beta (m+1)) :=
    hbeta0.mul_left _
  refine Summable.of_norm_bounded hbeta (fun m => ?_)
  have hnorm : ‖e1361g Q z (m+1) / ((1-z)*u)^(m+1)‖
      = ‖e1361g Q z (m+1)‖ / ‖(1-z)*u‖^(m+1) := by rw [norm_div, norm_pow]
  rw [hnorm]
  have hz1 : 1 - z ≠ 0 := by
    have h := (e1361_one_sub_z_bounds z hz).1
    intro h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hzu : ‖(1-z)*u‖^(m+1) = ‖1-z‖^(m+1) * ‖u‖^(m+1) := by rw [norm_mul, mul_pow]
  rw [e1361g_eq Q z hz1 m, norm_mul, norm_pow, norm_prod, hzu]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz1))]
  have hprod := e1361prod_rho_bound Q hQ1 z hz m
  have hupow : (4/5:ℝ) ≤ ‖u‖ := (e1361_u_bounds u hu).1
  have hden : (4/5:ℝ)^(m+1) ≤ ‖u‖^(m+1) :=
    pow_le_pow_left₀ (by positivity) hupow _
  calc (∏ l ∈ Finset.Ico 1 (m+1), ‖e1361rho Q z l‖) / ‖u‖^(m+1)
      ≤ ((2/3)^m * (1/4)^(m*(m+1)/2)) / ((4/5)^(m+1)) :=
        div_le_div₀ (by positivity) hprod (by positivity) hden
    _ = (5/4) * e1361beta (m+1) := by
        unfold e1361beta
        rw [show m+1-1 = m by omega]
        rw [div_eq_mul_inv, ← inv_pow]
        norm_num
        rw [pow_succ]
        ring

/-- C9: `e1361H Q z (e1361w Q z) = 0`. -/
lemma e1361H_w_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    e1361H (q:ℂ) z (e1361w (q:ℂ) z) = 0 := by
  have hqnorm : ‖(q:ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hQ : ‖(q:ℂ)‖ < 1 := by rw [hqnorm]; linarith
  have hQ1 : ‖(q:ℂ)‖ < 1/4 := by rw [hqnorm]; exact hq1
  have hz' : ‖z‖ < 1/4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hu := e1361uLim_mem q hq0 hq1 z hz
  have hune : e1361uLim (q:ℂ) z ≠ 0 := by
    have hpos : 0 < ‖e1361uLim (q:ℂ) z‖ :=
      lt_of_lt_of_le (by norm_num) (e1361_u_bounds _ hu).1
    exact norm_pos_iff.mp hpos
  have h1 := e1361w_summable_pos (q:ℂ) hQ hQ1 z hz (e1361uLim (q:ℂ) z) hu
  have h2 := e1361w_summable_neg (q:ℂ) hQ hQ1 z hz (e1361uLim (q:ℂ) z) hu
  change e1361H (q:ℂ) z ((1-z) * e1361uLim (q:ℂ) z) = 0
  have hB4 := e1361H_scaled (q:ℂ) z (e1361uLim (q:ℂ) z) hQ hz' hune h1 h2
  have hfix := e1361uLim_eq q hq0 hq1 z hz
  have hzero : e1361uLim (q:ℂ) z - 1 + e1361S (q:ℂ) z (e1361uLim (q:ℂ) z) = 0 := by
    linear_combination hfix
  rw [hzero] at hB4
  exact (mul_eq_zero.mp hB4).resolve_left hune

end C9

end
end RamanujanLostNotebook.PartI


