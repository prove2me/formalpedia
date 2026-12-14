-- Prove2me | Definitions.hex_7b.hex_07.Def_RNotes_P2M_PartI_equation_10_2_24_aux
-- name    : RNotes_P2M_PartI_equation_10_2_24_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:30:22.946566+00:00
-- url     : https://prove2.me/theorems/7b07a1fe-4af3-54cc-a0fd-7bc9d254e06e
-- title:
--   Lost Notebook formalization support module P2M.PartI.equation_10_2_24_aux
-- statement:
--   Support module `RNotes.P2M.PartI.equation_10_2_24_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.equation_10_2_24_aux of the rnote repository at d8d674d3.

import Definitions.hex_83.hex_d5.Def_RNotes_P2M_PartI_theorem_10_2_1_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary machinery for `equation_10_2_24`

The `a = q` Rogers--Ramanujan pair. No `# Prove2Me node` header: helper file.

Notation: `P k = (q;q)_k`.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

noncomputable section

/-- The `a = q` unit-pair sequence. -/
def ch10au_q (q : ℂ) (r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ (2 * r + 1))

/-- The `a = q` unit-pair certificate (vanishes at `r = 0` and `r > n`). -/
def ch10Gu_q (q : ℂ) (n r : ℕ) : ℂ :=
  if n < r then 0 else
    (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ r) /
      (ch10P q (n - r) * ch10P q (n + r))

lemma ch10_tri_succ (r : ℕ) : (r+1)*(r+1-1)/2 = r*(r-1)/2 + r := by
  rw [Nat.add_sub_cancel]
  rcases r with _ | t
  · simp
  · rw [Nat.add_sub_cancel,
      show (t+1+1)*(t+1) = (t+1)*t + (t+1)*2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

/-- The `a = q` unit-pair pointwise certificate step. -/
lemma ch10_U1b_step (q : ℂ) {n r : ℕ} (hH : ch10Hyp q (2*n+1))
    (hrn : r ≤ n) :
    (q^n - 1) * ch10au_q q r / (ch10P q (n-r) * ch10P q (n+r+1))
      = ch10Gu_q q n (r+1) - ch10Gu_q q n r := by
  rcases lt_or_eq_of_le hrn with hrlt | rfl
  · obtain ⟨s, rfl⟩ : ∃ s, n = r + s + 1 := ⟨n - r - 1, by omega⟩
    have hPs : ch10P q s ≠ 0 := hH s (by omega)
    have hP2rs1 : ch10P q (2*r+s+1) ≠ 0 := hH (2*r+s+1) (by omega)
    have hfac1 : 1 - q^(s+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
    have hfac3 : 1 - q^(2*r+s+2) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
    have hPsucc : ch10P q (s+1) = ch10P q s * (1 - q^(s+1)) := ch10P_succ q s
    have hP2rs2succ : ch10P q (2*r+s+2) = ch10P q (2*r+s+1) * (1 - q^(2*r+s+2)) :=
      ch10P_succ q (2*r+s+1)
    have eG1 : ch10Gu_q q (r+s+1) (r+1)
        = -((-1:ℂ)^r * q^(r*(r-1)/2) * q^r * (1 - q^(r+1)) /
            (ch10P q s * ch10P q (2*r+s+2))) := by
      have hlt : ¬ (r+s+1 < r+1) := by omega
      rw [ch10Gu_q, if_neg hlt, show r+s+1-(r+1) = s by omega,
        show r+s+1+(r+1) = 2*r+s+2 by omega, ch10_tri_succ, pow_add q (r*(r-1)/2) r]
      ring
    have eG0 : ch10Gu_q q (r+s+1) r
        = (-1:ℂ)^r * q^(r*(r-1)/2) * (1 - q^r) /
            (ch10P q (s+1) * ch10P q (2*r+s+1)) := by
      have hlt : ¬ (r+s+1 < r) := by omega
      rw [ch10Gu_q, if_neg hlt, show r+s+1-r = s+1 by omega,
        show r+s+1+r = 2*r+s+1 by omega]
    have eL : ch10P q (r+s+1-r) * ch10P q (r+s+1+r+1)
        = ch10P q (s+1) * ch10P q (2*r+s+2) := by
      rw [show r+s+1-r = s+1 by omega, show r+s+1+r+1 = 2*r+s+2 by omega]
    rw [eL, eG1, eG0, ch10au_q, hPsucc, hP2rs2succ]
    field_simp [hPs, hP2rs1, hfac1, hfac3]
    ring
  · have hP2n : ch10P q (2*r) ≠ 0 := hH (2*r) (by omega)
    have hfac : 1 - q^(2*r+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) le_rfl
    have hP0 : ch10P q (r - r) = 1 := by simp [ch10P, qPoch]
    have eG1 : ch10Gu_q q r (r+1) = 0 := by
      have hlt : r < r + 1 := by omega
      rw [ch10Gu_q, if_pos hlt]
    have eG0 : ch10Gu_q q r r
        = (-1:ℂ)^r * q^(r*(r-1)/2) * (1 - q^r) / (ch10P q (r-r) * ch10P q (2*r)) := by
      rw [ch10Gu_q, if_neg (lt_irrefl r), show r + r = 2*r by omega]
    rw [eG1, eG0, ch10au_q, hP0, show r + r + 1 = 2*r+1 by omega, ch10P_succ q (2*r)]
    field_simp [hP2n, hfac]
    ring

/-- The `a = q` unit-pair sum vanishes for `n ≥ 1`. -/
lemma ch10_U1b (q : ℂ) {n : ℕ} (hn : 1 ≤ n) (hH : ch10Hyp q (2*n+1)) :
    ∑ r ∈ Finset.range (n+1),
      ch10au_q q r / (ch10P q (n-r) * ch10P q (n+r+1)) = 0 := by
  have hqne : q^n - 1 ≠ 0 := by
    have h : 1 - q^n ≠ 0 := ch10_one_sub_ne q hH hn (by omega)
    intro hzero
    apply h
    linear_combination -hzero
  have hmain : (∑ r ∈ Finset.range (n+1),
      (q^n - 1) * (ch10au_q q r / (ch10P q (n-r) * ch10P q (n+r+1)))) = 0 := by
    have hcongr : (∑ r ∈ Finset.range (n+1),
        (q^n - 1) * (ch10au_q q r / (ch10P q (n-r) * ch10P q (n+r+1))))
        = ∑ r ∈ Finset.range (n+1), (ch10Gu_q q n (r+1) - ch10Gu_q q n r) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrn : r ≤ n := by have := Finset.mem_range.mp hr; omega
      rw [← mul_div_assoc]
      exact ch10_U1b_step q hH hrn
    rw [hcongr, ch10_sum_range_sub (ch10Gu_q q n) (n+1)]
    simp [ch10Gu_q]
  have hmul : (q^n - 1) * (∑ r ∈ Finset.range (n+1),
      ch10au_q q r / (ch10P q (n-r) * ch10P q (n+r+1))) = 0 := by
    rw [Finset.mul_sum]; exact hmain
  exact (mul_eq_zero.mp hmul).resolve_left hqne

/-- The `a = q` Rogers--Ramanujan pair. -/
lemma ch10_RR_pair_q (q : ℂ) {n : ℕ} (hH : ch10Hyp q (2*n+1)) :
    ∑ r ∈ Finset.range (n+1),
      q^(r*(r+1)) * ch10au_q q r / (ch10P q (n-r) * ch10P q (n+r+1))
        = 1 / ch10P q n := by
  have hU : ∀ k, 1 ≤ k → k ≤ n → ∑ r ∈ Finset.range (k+1),
      ch10au_q q r / (ch10P q (k-r) * ch10P q (k+r+1)) = 0 := by
    intro k hk1 hkn
    exact ch10_U1b q hk1 (ch10Hyp_mono (by omega) hH)
  have hstep1 : (∑ r ∈ Finset.range (n+1),
        q^(r*(r+1)) * ch10au_q q r / (ch10P q (n-r) * ch10P q (n+r+1)))
      = ∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1),
          ch10au_q q r * q^((r+i)*(r+i+1)) /
            (ch10P q i * ch10P q ((n-r)-i) * ch10P q ((2*r+1)+i)) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrn : r ≤ n := by have := Finset.mem_range.mp hr; omega
    have hHr : ch10Hyp q ((n-r)+(2*r+1)) := ch10Hyp_mono (by omega) hH
    have hBK := ch10_BK q (2*r+1) (n-r) hHr
    rw [show n-r+(2*r+1) = n+r+1 by omega] at hBK
    rw [div_eq_mul_one_div, ← hBK, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hexp : q^((r+i)*(r+i+1)) = q^(r*(r+1)) * q^(i^2 + (2*r+1)*i) := by
      rw [← pow_add]; congr 1; ring
    simp only [ch10sB]
    rw [hexp]
    ring
  have hstep2 : (∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1),
        ch10au_q q r * q^((r+i)*(r+i+1)) /
          (ch10P q i * ch10P q ((n-r)-i) * ch10P q ((2*r+1)+i)))
      = ∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1),
          ch10au_q q r * q^((r+i)*(r+i+1)) /
            (ch10P q ((r+i)-r) * ch10P q (n-(r+i)) * ch10P q ((r+i)+r+1)) := by
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro i hi
    rw [show r+i-r = i by omega, show n-(r+i) = (n-r)-i by omega,
        show r+i+r+1 = (2*r+1)+i by ring]
  have hstep3 : (∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1),
        ch10au_q q r * q^((r+i)*(r+i+1)) /
          (ch10P q ((r+i)-r) * ch10P q (n-(r+i)) * ch10P q ((r+i)+r+1)))
      = ∑ k ∈ Finset.range (n+1), ∑ r ∈ Finset.range (k+1),
          ch10au_q q r * q^(k*(k+1)) /
            (ch10P q (k-r) * ch10P q (n-k) * ch10P q (k+r+1)) := by
    rw [ch10_triangle_swap
      (fun k r => ch10au_q q r * q^(k*(k+1)) /
        (ch10P q (k-r) * ch10P q (n-k) * ch10P q (k+r+1))) n]
  have hstep4 : (∑ k ∈ Finset.range (n+1), ∑ r ∈ Finset.range (k+1),
        ch10au_q q r * q^(k*(k+1)) /
          (ch10P q (k-r) * ch10P q (n-k) * ch10P q (k+r+1)))
      = ∑ k ∈ Finset.range (n+1), q^(k*(k+1)) / ch10P q (n-k) *
          ∑ r ∈ Finset.range (k+1),
            ch10au_q q r / (ch10P q (k-r) * ch10P q (k+r+1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  have hstep5 : (∑ k ∈ Finset.range (n+1), q^(k*(k+1)) / ch10P q (n-k) *
        ∑ r ∈ Finset.range (k+1),
          ch10au_q q r / (ch10P q (k-r) * ch10P q (k+r+1))) = 1 / ch10P q n := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have ha0 : ch10au_q q 0 = 1 - q := by simp [ch10au_q]
      have hP0 : ch10P q (0 - 0) = 1 := by simp [ch10P, qPoch]
      have hP1 : ch10P q (0 + 0 + 1) = 1 - q := by simp [ch10P, qPoch]
      have hq1 : (1:ℂ) - q ≠ 0 := by rw [← hP1]; exact hH _ (by omega)
      rw [ha0, hP0, hP1, Nat.sub_zero, zero_mul, pow_zero, one_mul,
        div_self hq1, zero_add, mul_one]
    · intro k hk hk0
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [hU k (by omega) hkn, mul_zero]
  rw [hstep1, hstep2, hstep3, hstep4, hstep5]

end
end RamanujanLostNotebook.PartI


