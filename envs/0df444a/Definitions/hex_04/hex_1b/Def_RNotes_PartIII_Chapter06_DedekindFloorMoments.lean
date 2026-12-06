-- Prove2me | Definitions.hex_04.hex_1b.Def_RNotes_PartIII_Chapter06_DedekindFloorMoments
-- name    : RNotes_PartIII_Chapter06_DedekindFloorMoments
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:02:20.397717+00:00
-- url     : https://prove2.me/theorems/041b4cb2-c37b-5965-a97c-4fe94d46b6a1
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.DedekindFloorMoments
-- statement:
--   Support module `RNotes.PartIII.Chapter06.DedekindFloorMoments` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.DedekindFloorMoments of the rnote repository at 70aab5fc.

import Definitions.hex_14.hex_50.Def_RNotes_PartIII_Chapter06_DedekindResidues

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.DedekindResidues
open scoped BigOperators

/-- Coprime multiplication preserves every real residue moment. -/
theorem sum_mod_moment {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range k, f (h * r % k)) = ∑ r ∈ Finset.range k, f r := by
  have he := sum_mulResidue hk hh (fun r : Fin k => f r)
  change (∑ r : Fin k, f (h * r % k)) = ∑ r : Fin k, f r at he
  rw [Fin.sum_univ_eq_sum_range (fun r => f (h * r % k)), Fin.sum_univ_eq_sum_range f] at he
  exact he

/-- The quotient and least residue identity over the reals. -/
theorem div_mod_real (h k r : ℕ) :
    (h : ℝ) * r = (k : ℝ) * (h * r / k : ℕ) + (h * r % k : ℕ) := by
  have he := Nat.mod_add_div (h * r) k
  exact_mod_cast (by simpa [Nat.mul_comm, Nat.add_comm] using he.symm)

/-- The first floor moment used in Dedekind reciprocity, valid for all coprime numerators. -/
theorem sum_floor {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) :
    (∑ r ∈ Finset.range k, (h * r / k : ℕ) : ℝ) =
      ((h : ℝ) - 1) * ((k : ℝ) - 1) / 2 := by
  have he : (h : ℝ) * (∑ r ∈ Finset.range k, (r : ℝ)) =
      (k : ℝ) * (∑ r ∈ Finset.range k, (h * r / k : ℕ) : ℝ) +
        (∑ r ∈ Finset.range k, (h * r % k : ℕ) : ℝ) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    exact div_mod_real h k r
  rw [sum_mod_moment hk hh, sum_residue] at he
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  apply (mul_left_cancel₀ hk0)
  nlinarith only [he]

/-- Closed real second moment of the residue interval. -/
theorem sum_residue_sq (k : ℕ) :
    (∑ r ∈ Finset.range k, (r : ℝ) ^ 2) = (k : ℝ) * (k - 1) * (2 * k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The second-moment conservation identity before division. This is the
algebraic half of Dedekind reciprocity's weighted lattice count. -/
theorem floor_second_moment_relation {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) :
    (h : ℝ) ^ 2 * (∑ r ∈ Finset.range k, (r : ℝ) ^ 2) -
      2 * (h : ℝ) * k * (∑ r ∈ Finset.range k, (r : ℝ) * (h * r / k : ℕ)) +
        (k : ℝ) ^ 2 * (∑ r ∈ Finset.range k, ((h * r / k : ℕ) : ℝ) ^ 2) =
          ∑ r ∈ Finset.range k, (r : ℝ) ^ 2 := by
  conv_rhs => rw [← sum_mod_moment hk hh (fun r => (r : ℝ) ^ 2)]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have he := div_mod_real h k r
  have he' : (h : ℝ) * r - (k : ℝ) * (h * r / k : ℕ) = (h * r % k : ℕ) := by linarith
  calc
    _ = ((h : ℝ) * r - (k : ℝ) * (h * r / k : ℕ)) ^ 2 := by ring
    _ = _ := by rw [he']

end RNotes.PartIII.Chapter06.DedekindResidues


