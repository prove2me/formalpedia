-- Prove2me | Definitions.hex_14.hex_50.Def_RNotes_PartIII_Chapter06_DedekindResidues
-- name    : RNotes_PartIII_Chapter06_DedekindResidues
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:01:00.448403+00:00
-- url     : https://prove2.me/theorems/14505a3a-59a5-5030-987a-1863b5abeb98
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.DedekindResidues
-- statement:
--   Support module `RNotes.PartIII.Chapter06.DedekindResidues` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.DedekindResidues of the rnote repository at 70aab5fc.

import Definitions.hex_d1.hex_09.Def_RNotes_PartIII_Chapter06_ZuckermanFiniteMultipliers
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.DedekindResidues
open scoped BigOperators
open ZuckermanFiniteMultipliers

/-- Exact conversion of the source floor expression to a least nonnegative residue. -/
theorem frac_nat_div (a k : ℕ) (hk : 0 < k) :
    (a : ℝ) / k - (Int.floor ((a : ℝ) / k) : ℝ) = (a % k : ℕ) / (k : ℝ) := by
  have hfloor : Int.floor ((a : ℝ) / k) = (a / k : ℕ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast]
    simp
  rw [hfloor]
  have he : (a % k : ℝ) + (k : ℝ) * (a / k : ℕ) = a := by
    exact_mod_cast Nat.mod_add_div a k
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Int.cast_natCast]
  field_simp [hk0]
  linarith

/-- Multiplication by a coprime numerator permutes all residues, including zero. -/
def mulResidue {k : ℕ} (hk : 0 < k) (h : ℕ) (r : Fin k) : Fin k :=
  ⟨h * r % k, Nat.mod_lt _ hk⟩

theorem mulResidue_injective {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) :
    Function.Injective (mulResidue hk h) := by
  intro a b hab
  have hm : h * (a : ℕ) ≡ h * (b : ℕ) [MOD k] := congrArg Fin.val hab
  have hr := Nat.ModEq.cancel_left_of_coprime hh.symm hm
  apply Fin.ext
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hr

noncomputable def mulResidueEquiv {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) : Fin k ≃ Fin k :=
  Equiv.ofBijective (mulResidue hk h) ⟨mulResidue_injective hk hh, Finite.surjective_of_injective (mulResidue_injective hk hh)⟩

/-- Exact permutation identity used to reindex the Dedekind correlation. -/
theorem sum_mulResidue {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) (f : Fin k → ℝ) :
    (∑ r : Fin k, f (mulResidue hk h r)) = ∑ r : Fin k, f r :=
  Equiv.sum_comp (mulResidueEquiv hk hh) f

/-- The first moment of the unnormalized residue set, kept over the reals. -/
theorem sum_residue (k : ℕ) : (∑ r ∈ Finset.range k, (r : ℝ)) = (k : ℝ) * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The source phase is a normalized residue correlation plus a universal first-moment correction.
This identity does not yet require coprimality. -/
theorem dedekindPhase_eq_correlation (h k : ℕ) (hk : 0 < k) :
    dedekindPhase h k =
      (∑ r ∈ Finset.range k, (r : ℝ) * (h * r % k : ℕ)) / (k : ℝ) ^ 2 - ((k : ℝ) - 1) / 4 := by
  unfold dedekindPhase
  have hterm (r : ℕ) : (r : ℝ) / k *
      ((h : ℝ) * r / k - (Int.floor ((h : ℝ) * r / k) : ℝ) - 1 / 2) =
      (r : ℝ) * (h * r % k : ℕ) / (k : ℝ) ^ 2 - (r : ℝ) / (2 * k) := by
    have hfrac := frac_nat_div (h * r) k hk
    push_cast at hfrac
    rw [hfrac]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_residue]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

end RNotes.PartIII.Chapter06.DedekindResidues


