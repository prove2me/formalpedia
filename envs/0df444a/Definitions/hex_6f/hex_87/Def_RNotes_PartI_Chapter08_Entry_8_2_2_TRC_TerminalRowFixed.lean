-- Prove2me | Definitions.hex_6f.hex_87.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowFixed
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowFixed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:34:07.939093+00:00
-- url     : https://prove2.me/theorems/6f878081-b2f7-55a5-b5f3-89348d8343a0
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowFixed
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowFixed` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowFixed of the rnote repository at 10f18208.

import Definitions.hex_99.hex_fd.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRow
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow


open Filter Topology


/-- Polynomial version of the normalized terminal row. -/
noncomputable def tpPoly (q a : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.C q * Polynomial.X + Polynomial.C (1 + a)
  | k + 2 =>
      (Polynomial.C q * Polynomial.X + Polynomial.C 1) *
          (tpPoly q a (k + 1)).comp (Polynomial.C q * Polynomial.X) -
        (tpPoly q a k).comp (Polynomial.C (q ^ 2) * Polynomial.X)


/-- Evaluation of `tpPoly` is exactly `tp`. -/
lemma tpPoly_eval (q a : ℂ) : ∀ k x, (tpPoly q a k).eval x = tp q a k x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x
    match k with
    | 0 =>
      change (1 : Polynomial ℂ).eval x = 1
      simp
    | 1 =>
      change
        (Polynomial.C q * Polynomial.X + Polynomial.C (1 + a)).eval x =
          1 + x * q + a
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    | k + 2 =>
      change
        (((Polynomial.C q * Polynomial.X + Polynomial.C 1) *
              (tpPoly q a (k + 1)).comp (Polynomial.C q * Polynomial.X) -
            (tpPoly q a k).comp (Polynomial.C (q ^ 2) * Polynomial.X)).eval x =
          (1 + x * q) * tp q a (k + 1) (x * q) -
            tp q a k (x * q ^ 2))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
      rw [mul_comm q x, mul_comm (q ^ 2) x]
      rw [ih (k + 1) (by omega) (x * q), ih k (by omega) (x * q ^ 2)]
      ring


/-- Since `q ≠ 0`, the degree in `x` is exactly the gap. -/
lemma tpPoly_natDegree (q a : ℂ) (hq0 : q ≠ 0) :
    ∀ k, (tpPoly q a k).natDegree = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      change (1 : Polynomial ℂ).natDegree = 0
      simp
    | 1 =>
      change
        (Polynomial.C q * Polynomial.X + Polynomial.C (1 + a)).natDegree = 1
      exact Polynomial.natDegree_linear hq0
    | k + 2 =>
      have hq2 : q ^ 2 ≠ 0 := pow_ne_zero _ hq0
      have hPk1 : (tpPoly q a (k + 1)).natDegree = k + 1 :=
        ih (k + 1) (by omega)
      have hPk : (tpPoly q a k).natDegree = k :=
        ih k (by omega)
      have hlin :
          (Polynomial.C q * Polynomial.X + Polynomial.C 1 : Polynomial ℂ).natDegree = 1 :=
        Polynomial.natDegree_linear hq0
      have hcomp1 :
          ((tpPoly q a (k + 1)).comp
              (Polynomial.C q * Polynomial.X)).natDegree = k + 1 := by
        rw [Polynomial.natDegree_comp, hPk1,
          Polynomial.natDegree_C_mul_X q hq0]
        omega
      have hcomp0 :
          ((tpPoly q a k).comp
              (Polynomial.C (q ^ 2) * Polynomial.X)).natDegree = k := by
        rw [Polynomial.natDegree_comp, hPk,
          Polynomial.natDegree_C_mul_X (q ^ 2) hq2]
        omega
      have hlin0 :
          (Polynomial.C q * Polynomial.X + Polynomial.C 1 : Polynomial ℂ) ≠ 0 := by
        intro h
        rw [h, Polynomial.natDegree_zero] at hlin
        omega
      have hcomp10 :
          (tpPoly q a (k + 1)).comp
              (Polynomial.C q * Polynomial.X) ≠ 0 := by
        intro h
        rw [h, Polynomial.natDegree_zero] at hcomp1
        omega
      have hmul :
          ((Polynomial.C q * Polynomial.X + Polynomial.C 1) *
              (tpPoly q a (k + 1)).comp
                (Polynomial.C q * Polynomial.X)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul hlin0 hcomp10, hlin, hcomp1]
        omega
      have hlt :
          ((tpPoly q a k).comp
              (Polynomial.C (q ^ 2) * Polynomial.X)).natDegree <
            ((Polynomial.C q * Polynomial.X + Polynomial.C 1) *
              (tpPoly q a (k + 1)).comp
                (Polynomial.C q * Polynomial.X)).natDegree := by
        rw [hcomp0, hmul]
        omega
      change
        (((Polynomial.C q * Polynomial.X + Polynomial.C 1) *
              (tpPoly q a (k + 1)).comp
                (Polynomial.C q * Polynomial.X) -
            (tpPoly q a k).comp
              (Polynomial.C (q ^ 2) * Polynomial.X)).natDegree = k + 2)
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hmul]


lemma tpPoly_ne_zero (q a : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    tpPoly q a k ≠ 0 := by
  cases k with
  | zero =>
    simp [tpPoly]
  | succ k =>
    intro h
    have hd := tpPoly_natDegree q a hq0 (Nat.succ k)
    rw [h, Polynomial.natDegree_zero] at hd
    omega


/-- For each fixed gap, only finitely many powers `q^j` can be zeros of the terminal-row
polynomial. -/
theorem tp_eventually_ne_fixed (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, tp q a k (q ^ j) ≠ 0 := by
  have hroots :
      Set.Finite {z : ℂ | Polynomial.IsRoot (tpPoly q a k) z} :=
    Polynomial.finite_setOf_isRoot (tpPoly_ne_zero q a hq0 k)
  have hinjNorm : Function.Injective (fun j : ℕ => ‖q‖ ^ j) :=
    (pow_right_strictAnti₀ (norm_pos_iff.mpr hq0) hq).injective
  have hinj : Function.Injective (fun j : ℕ => q ^ j) := by
    intro i j hij
    apply hinjNorm
    simpa only [norm_pow] using congrArg (fun z : ℂ => ‖z‖) hij
  have hbad :
      Set.Finite {j : ℕ | Polynomial.IsRoot (tpPoly q a k) (q ^ j)} :=
    hroots.preimage hinj.injOn
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  simpa [Polynomial.IsRoot, tpPoly_eval] using hbad


end RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow


