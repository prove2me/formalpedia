-- Prove2me | Definitions.hex_d4.hex_5b.Def_RNotes_PartIII_Chapter06_DedekindReciprocity
-- name    : RNotes_PartIII_Chapter06_DedekindReciprocity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:03:25.749318+00:00
-- url     : https://prove2.me/theorems/d45bde9a-d5f9-5341-9a96-a9b6adfba3e6
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.DedekindReciprocity
-- statement:
--   Support module `RNotes.PartIII.Chapter06.DedekindReciprocity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.DedekindReciprocity of the rnote repository at 70aab5fc.

import Definitions.hex_8c.hex_8e.Def_RNotes_PartIII_Chapter06_DedekindLattice

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.DedekindResidues
open scoped BigOperators
open ZuckermanFiniteMultipliers

/-- Exact source phase in terms of the weighted floor moment. -/
theorem dedekindPhase_eq_floor_moment (h k : ℕ) (hk : 0 < k) :
    dedekindPhase h k =
      (h : ℝ) * (∑ r ∈ Finset.range k, (r : ℝ) ^ 2) / (k : ℝ) ^ 2 -
        (∑ r ∈ Finset.range k, (r : ℝ) * (h * r / k : ℕ)) / (k : ℝ) -
          ((k : ℝ) - 1) / 4 := by
  rw [dedekindPhase_eq_correlation h k hk]
  have he : (∑ r ∈ Finset.range k, (r : ℝ) * (h * r % k : ℕ)) =
      (h : ℝ) * (∑ r ∈ Finset.range k, (r : ℝ) ^ 2) -
        (k : ℝ) * (∑ r ∈ Finset.range k, (r : ℝ) * (h * r / k : ℕ)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hd := div_mod_real h k r
    have hd' : (h * r % k : ℝ) = (h : ℝ) * r - (k : ℝ) * (h * r / k : ℕ) := by linarith
    rw [hd']
    ring
  rw [he]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp <;> ring

/-- Dedekind reciprocity for the actual floor sum, derived from finite
residue permutations and complementary weighted lattice triangles. -/
theorem dedekindPhase_reciprocity {h k : ℕ} (hh0 : 0 < h) (hk : 0 < k) (hh : h.Coprime k) :
    dedekindPhase h k + dedekindPhase k h =
      -1 / 4 + ((h : ℝ) / k + (k : ℝ) / h + 1 / ((h : ℝ) * k)) / 12 := by
  let A : ℝ := ∑ r ∈ Finset.range k, (r : ℝ) * (h * r / k : ℕ)
  let B : ℝ := ∑ s ∈ Finset.range h, (s : ℝ) * (k * s / h : ℕ)
  let D : ℝ := ∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℝ) ^ 2
  have hM := floor_second_moment_relation hk hh
  rw [sum_residue_sq] at hM
  change (h : ℝ) ^ 2 * ((k : ℝ) * (k - 1) * (2 * k - 1) / 6) -
    2 * (h : ℝ) * k * A + (k : ℝ) ^ 2 * D =
      (k : ℝ) * (k - 1) * (2 * k - 1) / 6 at hM
  have hL := weighted_lattice hh0 hk hh
  rw [sum_floor hk hh] at hL
  change D + ((h : ℝ) - 1) * ((k : ℝ) - 1) / 2 + 2 * B =
    ((k : ℝ) - 1) * h * (h - 1) at hL
  have hD : D = ((k : ℝ) - 1) * h * (h - 1) -
      ((h : ℝ) - 1) * ((k : ℝ) - 1) / 2 - 2 * B := by linarith only [hL]
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh0.ne'
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hA : A = ((h : ℝ) ^ 2 * ((k : ℝ) * (k - 1) * (2 * k - 1) / 6) +
      (k : ℝ) ^ 2 * D - (k : ℝ) * (k - 1) * (2 * k - 1) / 6) / (2 * h * k) := by
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hhR) hkR)).mpr
    linarith only [hM]
  rw [dedekindPhase_eq_floor_moment h k hk, dedekindPhase_eq_floor_moment k h hh0,
    sum_residue_sq, sum_residue_sq]
  change (h : ℝ) * ((k : ℝ) * (k - 1) * (2 * k - 1) / 6) / k ^ 2 - A / k - (k - 1) / 4 +
      ((k : ℝ) * ((h : ℝ) * (h - 1) * (2 * h - 1) / 6) / h ^ 2 - B / h - (h - 1) / 4) = _
  rw [hA, hD]
  field_simp <;> ring

/-- Exponentiated reciprocity: the exact phase correction needed in an S-step. -/
theorem omega_reciprocity {h k : ℕ} (hh0 : 0 < h) (hk : 0 < k) (hh : h.Coprime k) :
    omega h k * omega k h = Complex.exp ((Real.pi : ℂ) * Complex.I *
      ((-1 / 4 + ((h : ℝ) / k + (k : ℝ) / h + 1 / ((h : ℝ) * k)) / 12 : ℝ) : ℂ)) := by
  rw [omega, omega, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
    dedekindPhase_reciprocity hh0 hk hh]

end RNotes.PartIII.Chapter06.DedekindResidues


