-- Prove2me | Definitions.hex_63.hex_26.Def_RNotes_PartII_Chapter06_Entry_6_4_2
-- name    : RNotes_PartII_Chapter06_Entry_6_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:58:01.970388+00:00
-- url     : https://prove2.me/theorems/63268eac-5791-548b-b9e8-41185fbf6e6d
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_4_2
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_4_2 of the rnote repository at ff7e780a.

import Definitions.hex_29.hex_13.Def_RNotes_PartII_Chapter06_Entry_6_4_1
import Mathlib.Analysis.SumOverResidueClass

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.4.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.4.2
(notebook page 38), is displayed and proved on printed page 130 / one-based
full-volume PDF page 138 in the sealed source used for this pass.

Source metadata:

* source ID: `AB-LN-P2-C06-ENTRY-06.04.02-P01`;
* source kind: identity statement selecting the residue class
  `n(n+1)/2 = 1 (mod 3)`;
* literal variables and ranges: `a, q` are complex, `omega = exp(2*pi*I/3)`,
  and every series index is `n >= 0` in the source definition of
  `psi(a,q)`;
* literal condition: the Chapter 6 convention `|q| < 1` is exposed by
  `printedDomain`, while the entry line itself only states the value of
  `omega`;
* ambiguity/correction/omission status: the displayed identity is recorded
  literally.  No correction is claimed, and no proof is supplied in this
  statement-layer file.

The `psi` and `omega` declarations are inherited from Entry 6.4.1 so that
the adjacent source statements remain distinct and in source order.
-/

namespace RNotes.PartII.Chapter06.Entry_6_4_2

open RNotes
open Entry_6_4_1
open Filter Topology
open scoped BigOperators

noncomputable section

def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.04.02-P01"

/-- The Chapter 6 disk condition, with `a` unrestricted as in the source. -/
def printedDomain (a q : ℂ) : Prop :=
  Entry_6_4_1.printedDomain a q

/-- Entry 6.4.2 exactly as displayed on the source pages. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  Entry_6_4_1.psi a q + Entry_6_4_1.omega ^ 2 *
        Entry_6_4_1.psi a (Entry_6_4_1.omega * q) +
      Entry_6_4_1.omega *
        Entry_6_4_1.psi a (Entry_6_4_1.omega ^ 2 * q) =
    3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9)

/-! ## Complementary cubic filter proof

The displayed identity keeps exactly the terms for which the triangular
exponent is congruent to `1` modulo three.  The source summand has no terms
in the other residue class `2`; the remaining class is reindexed as
`n = 1 + 3 m`, where the exponent is `1 + 9 T(m)`.
-/

def filteredTerm (a q : ℂ) (n : ℕ) : ℂ :=
  psiTerm a q n + omega ^ 2 * psiTerm a (omega * q) n +
    omega * psiTerm a (omega ^ 2 * q) n

theorem omega_complement_coefficient_mod_zero (t : ℕ) (ht : t % 3 = 0) :
    1 + omega ^ 2 * omega ^ t + omega * omega ^ (2 * t) = 0 := by
  have hrepr : t = 3 * (t / 3) := by omega
  have hfirst : omega ^ t = 1 := by
    rw [hrepr, omega_pow_three_mul]
  have hrepr2 : 2 * t = 3 * (2 * (t / 3)) := by omega
  have hsecond : omega ^ (2 * t) = 1 := by
    rw [hrepr2, omega_pow_three_mul]
  rw [hfirst, hsecond]
  linear_combination omega_quadratic

theorem omega_complement_coefficient_mod_one (t : ℕ) (ht : t % 3 = 1) :
    1 + omega ^ 2 * omega ^ t + omega * omega ^ (2 * t) = 3 := by
  have hrepr : t = 3 * (t / 3) + 1 := by omega
  have hfirst : omega ^ t = omega := by
    rw [hrepr, pow_add, omega_pow_three_mul]
    simp
  have hrepr2 : 2 * t = 3 * (2 * (t / 3)) + 2 := by omega
  have hsecond : omega ^ (2 * t) = omega ^ 2 := by
    rw [hrepr2, pow_add, omega_pow_three_mul]
    simp
  rw [hfirst, hsecond]
  calc
    1 + omega ^ 2 * omega + omega * omega ^ 2 =
        1 + omega ^ 3 + omega ^ 3 := by ring
    _ = 3 := by rw [omega_cube]; norm_num

theorem filteredTerm_eq_coefficient (a q : ℂ) (n : ℕ) :
    filteredTerm a q n =
      (1 + omega ^ 2 * omega ^ (triangularExponent n) +
          omega * omega ^ (2 * triangularExponent n)) * psiTerm a q n := by
  unfold filteredTerm
  rw [psiTerm_omega, psiTerm_omega_sq]
  ring

theorem triangularExponent_mod_three_mul (m : ℕ) :
    triangularExponent (3 * m) % 3 = 0 := by
  induction m with
  | zero => norm_num [triangularExponent]
  | succ m ih =>
      have harg : 3 * (Nat.succ m) = 3 * m + 3 := by omega
      rw [harg, triangularExponent_add_three]
      omega

theorem triangularExponent_mod_three_one_add (m : ℕ) :
    triangularExponent (1 + 3 * m) % 3 = 1 := by
  induction m with
  | zero => norm_num [triangularExponent]
  | succ m ih =>
      have harg : 1 + 3 * (Nat.succ m) = (1 + 3 * m) + 3 := by omega
      rw [harg, triangularExponent_add_three]
      omega

theorem triangularExponent_mod_three_two_add (m : ℕ) :
    triangularExponent (2 + 3 * m) % 3 = 0 := by
  induction m with
  | zero => norm_num [triangularExponent]
  | succ m ih =>
      have harg : 2 + 3 * (Nat.succ m) = (2 + 3 * m) + 3 := by omega
      rw [harg, triangularExponent_add_three]
      omega

theorem triangularExponent_one_add_three_mul (m : ℕ) :
    triangularExponent (1 + 3 * m) = 1 + 9 * triangularExponent m := by
  induction m with
  | zero => norm_num [triangularExponent]
  | succ m ih =>
      have harg : 1 + 3 * (Nat.succ m) = (1 + 3 * m) + 3 := by omega
      rw [harg, triangularExponent_add_three,
        triangularExponent_succ m, ih]
      omega

theorem filteredTerm_residue_zero (a q : ℂ) (m : ℕ) :
    filteredTerm a q (3 * m) = 0 := by
  rw [filteredTerm_eq_coefficient,
    omega_complement_coefficient_mod_zero
      (triangularExponent (3 * m))
      (triangularExponent_mod_three_mul m)]
  ring

theorem filteredTerm_residue_one (a q : ℂ) (m : ℕ) :
    filteredTerm a q (1 + 3 * m) =
      3 * psiTerm a q (1 + 3 * m) := by
  rw [filteredTerm_eq_coefficient,
    omega_complement_coefficient_mod_one
      (triangularExponent (1 + 3 * m))
      (triangularExponent_mod_three_one_add m)]

theorem filteredTerm_residue_two (a q : ℂ) (m : ℕ) :
    filteredTerm a q (2 + 3 * m) = 0 := by
  rw [filteredTerm_eq_coefficient,
    omega_complement_coefficient_mod_zero
      (triangularExponent (2 + 3 * m))
      (triangularExponent_mod_three_two_add m)]
  ring

theorem psiTerm_residue_one (a q : ℂ) (m : ℕ) :
    psiTerm a q (1 + 3 * m) =
      (a * q) * psiTerm (a ^ 3) (q ^ 9) m := by
  have hT :
      (1 + 3 * m) * ((1 + 3 * m) + 1) / 2 =
        1 + 9 * (m * (m + 1) / 2) := by
    simpa [triangularExponent] using triangularExponent_one_add_three_mul m
  simp only [psiTerm]
  rw [hT, pow_add, pow_add, pow_mul, pow_mul]
  simp
  ring

theorem filteredTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (filteredTerm a q) := by
  have h0 : Summable (psiTerm a q) := psiTerm_summable a q hq
  have h1 : Summable (psiTerm a (omega * q)) :=
    psiTerm_summable_omega a q hq
  have h2 : Summable (psiTerm a (omega ^ 2 * q)) :=
    psiTerm_summable_omega_sq a q hq
  first | exact (h0.add (h1.mul_left (omega ^ 2))).add (h2.mul_left omega) | (have hsimpa_aux := (h0.add (h1.mul_left (omega ^ 2))).add (h2.mul_left omega); simp [filteredTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (h0.add (h1.mul_left (omega ^ 2))).add (h2.mul_left omega); simp [filteredTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [filteredTerm] using (h0.add (h1.mul_left (omega ^ 2))).add (h2.mul_left omega)

theorem tsum_add_three_eq_tsum
    (f0 f1 f2 g : ℕ → ℂ)
    (h0 : Summable f0)
    (h1 : Summable f1)
    (h2 : Summable f2)
    (hterm : ∀ n, f0 n + f1 n + f2 n = g n) :
    (∑' n : ℕ, f0 n) + (∑' n : ℕ, f1 n) +
        ∑' n : ℕ, f2 n = ∑' n : ℕ, g n := by
  have h12 :
      (∑' n : ℕ, f1 n) + (∑' n : ℕ, f2 n) =
        ∑' n : ℕ, (f1 n + f2 n) :=
    (h1.tsum_add h2).symm
  have h012 :
      (∑' n : ℕ, f0 n) + (∑' n : ℕ, (f1 n + f2 n)) =
        ∑' n : ℕ, (f0 n + (f1 n + f2 n)) :=
    (h0.tsum_add (h1.add h2)).symm
  calc
    (∑' n : ℕ, f0 n) + (∑' n : ℕ, f1 n) +
        ∑' n : ℕ, f2 n =
      (∑' n : ℕ, f0 n) +
        ((∑' n : ℕ, f1 n) + (∑' n : ℕ, f2 n)) := by
          rw [add_assoc]
    _ = (∑' n : ℕ, f0 n) +
        (∑' n : ℕ, (f1 n + f2 n)) := by rw [h12]
    _ = ∑' n : ℕ, (f0 n + (f1 n + f2 n)) := h012
    _ = ∑' n : ℕ, g n := by
      apply tsum_congr
      intro n
      simpa [add_assoc] using hterm n

theorem tsum_filteredTerm_eq_residue_one
    (a q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, filteredTerm a q n) =
      ∑' m : ℕ, filteredTerm a q (1 + 3 * m) := by
  have hs : Summable (filteredTerm a q) := filteredTerm_summable a q hq
  rw [Nat.sumByResidueClasses hs 3]
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by
    decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num
  have hval1 : (1 : ZMod 3).val = 1 := by decide
  have hval2 : (2 : ZMod 3).val = 2 := by decide
  rw [hval1, hval2]
  rw [show (∑' m : ℕ, filteredTerm a q (3 * m)) = 0 by
      calc
        _ = ∑' m : ℕ, (0 : ℂ) := by
          apply tsum_congr
          intro m
          exact filteredTerm_residue_zero a q m
        _ = 0 := tsum_zero,
    show (∑' m : ℕ, filteredTerm a q (2 + 3 * m)) = 0 by
      calc
        _ = ∑' m : ℕ, (0 : ℂ) := by
          apply tsum_congr
          intro m
          exact filteredTerm_residue_two a q m
        _ = 0 := tsum_zero]
  simp

theorem filtered_tsum_eq_right (a q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, filteredTerm a q n) =
      3 * a * q * (∑' m : ℕ, psiTerm (a ^ 3) (q ^ 9) m) := by
  have hq9 : ‖q ^ 9‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hR : Summable (psiTerm (a ^ 3) (q ^ 9)) :=
    psiTerm_summable (a ^ 3) (q ^ 9) hq9
  rw [tsum_filteredTerm_eq_residue_one a q hq]
  have hmid :
      (∑' m : ℕ, filteredTerm a q (1 + 3 * m)) =
        ∑' m : ℕ, 3 * psiTerm a q (1 + 3 * m) := by
    apply tsum_congr
    intro m
    exact filteredTerm_residue_one a q m
  rw [hmid]
  rw [← hR.tsum_mul_left]
  apply tsum_congr
  intro m
  rw [psiTerm_residue_one]
  ring

/-- The complementary source root-of-unity filter, proved on the printed
open-disk domain without adding hypotheses on `a` or `q`. -/
theorem literalStatement_of_printedDomain
    (a q : ℂ) (hdom : printedDomain a q) :
    literalStatement a q := by
  change ‖q‖ < 1 at hdom
  have h0 : Summable (psiTerm a q) := psiTerm_summable a q hdom
  have h1 : Summable (psiTerm a (omega * q)) :=
    psiTerm_summable_omega a q hdom
  have h2 : Summable (psiTerm a (omega ^ 2 * q)) :=
    psiTerm_summable_omega_sq a q hdom
  unfold literalStatement Entry_6_4_1.psi
  rw [← h1.tsum_mul_left, ← h2.tsum_mul_left]
  calc
    (∑' n : ℕ, psiTerm a q n) +
        (∑' n : ℕ, omega ^ 2 * psiTerm a (omega * q) n) +
        ∑' n : ℕ, omega * psiTerm a (omega ^ 2 * q) n =
      ∑' n : ℕ, filteredTerm a q n := by
        apply tsum_add_three_eq_tsum
        · exact h0
        · exact h1.mul_left (omega ^ 2)
        · exact h2.mul_left omega
        · intro n
          rfl
    _ = 3 * a * q * (∑' m : ℕ, psiTerm (a ^ 3) (q ^ 9) m) :=
      filtered_tsum_eq_right a q hdom

end

end RNotes.PartII.Chapter06.Entry_6_4_2


