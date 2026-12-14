-- Prove2me | Definitions.hex_c2.hex_f0.Def_RNotes_P2M_PartI_theorem_13_8_2
-- name    : RNotes_P2M_PartI_theorem_13_8_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:33:44.016525+00:00
-- url     : https://prove2.me/theorems/c2f075ba-b8d0-5684-8081-d8b6c1ccd683
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_8_2
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_8_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_8_2 of the rnote repository at d8d674d3.

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ce.hex_87.Def_RNotes_PartI_Chapter03_Entry_3_2_15
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_8_2`

Title: Positive grid values of p_n.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.8.2, p. 298.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (qPochR qPochR_multipliable qPochR_pos)

private theorem grid1382_hasProd (a b : ℝ) (hb : |b| < 1) :
    HasProd (fun n : ℕ => 1 - (a : ℂ) * (b : ℂ) ^ n)
      (qPochR a b : ℂ) := by
  have h : HasProd (fun n : ℕ => 1 - a * b ^ n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  have hc := h.map Complex.ofRealHom Complex.continuous_ofReal
  first
  | simpa only [Function.comp_def, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow] using hc
  | simpa [Function.comp_def] using hc

private theorem grid1382_cast (a b : ℝ) (hb : |b| < 1) :
    qPochInf (a : ℂ) (b : ℂ) = (qPochR a b : ℂ) := by
  exact (grid1382_hasProd a b hb).tprod_eq

private theorem grid1382_cast_pow (q : ℝ) (m n : ℕ)
    (hn : |q ^ n| < 1) :
    qPochInf ((q : ℂ) ^ m) ((q : ℂ) ^ n) =
      (qPochR (q ^ m) (q ^ n) : ℂ) := by
  have hc := grid1382_cast (q ^ m) (q ^ n) hn
  simp only [Complex.ofReal_pow] at hc
  exact hc

private theorem grid1382_gauss (q : ℝ) (hq : 0 ≤ q) (n j : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ ch13Gaussian (q : ℂ) n j = (r : ℂ) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨1, by norm_num, by simp [ch13Gaussian]⟩
    | succ j => exact ⟨0, le_rfl, by simp [ch13Gaussian]⟩
  | succ n ih =>
    cases j with
    | zero => exact ⟨1, by norm_num, by simp [ch13Gaussian]⟩
    | succ j =>
      obtain ⟨u, hu, he⟩ := ih j
      obtain ⟨v, hv, hf⟩ := ih (j+1)
      refine ⟨u+q^(j+1)*v, add_nonneg hu (mul_nonneg (pow_nonneg hq _) hv), ?_⟩
      simp only [ch13Gaussian, he, hf, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow]

private theorem grid1382_above (q : ℂ) (n j : ℕ) (h : n < j) :
    ch13Gaussian q n j = 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [ch13Gaussian]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [ch13Gaussian, ih j (by omega), ih (j+1) (by omega), mul_zero, add_zero]

private theorem grid1382_diag (q : ℂ) (n : ℕ) :
    ch13Gaussian q n n = 1 := by
  induction n with
  | zero => simp [ch13Gaussian]
  | succ n ih =>
    simp only [ch13Gaussian, ih, grid1382_above q n (n+1) (by omega),
      mul_zero, add_zero]

theorem theorem_13_8_2 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m n : ℕ) (hm : m < n) :
    0 < (ch13P (q : ℂ) n ((-(q ^ (2 * m + 1))⁻¹ : ℝ) : ℂ)).re := by
  have h2 : |q^2| < 1 := by
    rw [abs_pow, abs_of_pos hq0]
    exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hp := qPochR_pos (q^2) (q^2) h2 h2
  let a : ℝ := -(q^(2*m+1))⁻¹
  let f : ℕ → ℝ := fun j => (ch13Gaussian ((q : ℂ)^2) n j).re *
    q^(2*j) * ∏ h ∈ Finset.Ico j n, (1+a*q^(2*h+1))
  have hg (j : ℕ) : ch13Gaussian ((q : ℂ)^2) n j =
      ((ch13Gaussian ((q : ℂ)^2) n j).re : ℂ) := by
    obtain ⟨r, hr, he⟩ := grid1382_gauss (q^2) (sq_nonneg q) n j
    rw [Complex.ofReal_pow] at he
    rw [he, Complex.ofReal_re]
  have hn (j : ℕ) : 0 ≤ (ch13Gaussian ((q : ℂ)^2) n j).re := by
    obtain ⟨r, hr, he⟩ := grid1382_gauss (q^2) (sq_nonneg q) n j
    rw [Complex.ofReal_pow] at he
    simpa only [he, Complex.ofReal_re] using hr
  have hf (j : ℕ) : 0 ≤ f j := by
    unfold f
    apply mul_nonneg (mul_nonneg (hn j) (pow_nonneg hq0.le _))
    by_cases hj : j ≤ m
    · have hmem : m ∈ Finset.Ico j n := Finset.mem_Ico.mpr ⟨hj,hm⟩
      have hz : 1+a*q^(2*m+1) = 0 := by
        dsimp [a]
        field_simp [pow_ne_zero _ hq0.ne'] <;> ring
      rw [Finset.prod_eq_zero hmem hz]
    · apply Finset.prod_nonneg
      intro h hh
      have hmh : m < h := by
        have := (Finset.mem_Ico.mp hh).1
        omega
      have he : 2*h+1 = (2*m+1)+(2*(h-m)) := by omega
      rw [he, pow_add]
      have hz : q^(2*m+1) ≠ 0 := pow_ne_zero _ hq0.ne'
      have hc : 1+a*(q^(2*m+1)*q^(2*(h-m))) =
          1-q^(2*(h-m)) := by
        dsimp [a]
        field_simp [hz] <;> ring
      rw [hc]
      exact sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
  have hfn : f n = q^(2*n) := by
    simp [f, grid1382_diag]
  have hsum : 0 < ∑ j ∈ Finset.range (n+1), f j := by
    have hle : f n ≤ ∑ j ∈ Finset.range (n+1), f j :=
      Finset.single_le_sum (fun j _ => hf j) (Finset.mem_range.mpr (by omega))
    rw [hfn] at hle
    exact lt_of_lt_of_le (pow_pos hq0 _) hle
  have hcast : (∑ j ∈ Finset.range (n+1),
      ch13Gaussian ((q : ℂ)^2) n j * (q : ℂ)^(2*j) *
        ∏ h ∈ Finset.Ico j n, (1+(a : ℂ)*(q : ℂ)^(2*h+1))) =
      ((∑ j ∈ Finset.range (n+1), f j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [f, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
      Complex.ofReal_add, Complex.ofReal_one]
    rw [← hg j]
  change 0 < (ch13P (q : ℂ) n (a : ℂ)).re
  unfold ch13P
  rw [grid1382_cast_pow q 2 2 h2, hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos hp hsum
end RamanujanLostNotebook.PartI


