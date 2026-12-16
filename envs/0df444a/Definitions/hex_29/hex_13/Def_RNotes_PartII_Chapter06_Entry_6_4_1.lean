-- Prove2me | Definitions.hex_29.hex_13.Def_RNotes_PartII_Chapter06_Entry_6_4_1
-- name    : RNotes_PartII_Chapter06_Entry_6_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:43:37.618438+00:00
-- url     : https://prove2.me/theorems/29134ca8-164d-5ff8-ae93-e9f2e7f12044
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_4_1
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 29 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_4_1 of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.4.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.4.1
(notebook page 38), is displayed and proved on printed page 130 / one-based
full-volume PDF page 138 in the sealed source used for this pass.

Source metadata:

* source ID: `AB-LN-P2-C06-ENTRY-06.04.01-P01`;
* source kind: identity statement obtained by a cubic-root-of-unity filter;
* literal variables and ranges: `a, q` are complex, `omega = exp(2*pi*I/3)`,
  and `psi(a,q) = sum n >= 0, a^n q^(n(n+1)/2)`;
* literal condition: the Chapter 6 convention `|q| < 1` is exposed by
  `printedDomain`; the entry line itself does not repeat that convention;
* ambiguity/correction/omission status: the displayed identity is recorded
  literally.  No correction is claimed.  The formal capstone below uses the
  same termwise cubic-root filter under the chapter's open-disk convention.

The source display and its root-of-unity parameter are kept separate from
any later analytic or proof interpretation.
-/

namespace RNotes.PartII.Chapter06.Entry_6_4_1

open RNotes
open Filter Topology
open scoped BigOperators

noncomputable section

def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.04.01-P01"

/-- The Chapter 6 open-disk convention used by the adjacent entries. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The entry's complex parameter domain, with no restriction on `a`. -/
def printedDomain (_a q : ℂ) : Prop :=
  chapterDomain q

/-- The primitive cube root written in the source display. -/
noncomputable def omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- The literal summand defining the two-parameter partial theta function. -/
noncomputable def psiTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n * (n + 1) / 2)

/-- The source's `psi(a,q)`, expanded as its unilateral series. -/
noncomputable def psi (a q : ℂ) : ℂ :=
  ∑' n : ℕ, psiTerm a q n

/-- Entry 6.4.1 exactly as displayed on the source pages. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  psi a q + omega * psi a (omega * q) +
      omega ^ 2 * psi a (omega ^ 2 * q) = 0

/-! ## Cubic filter proof

The proof keeps the source summand and its index unchanged.  The triangular
exponent is never congruent to `2` modulo three, so the coefficient of every
term in the cubic root-of-unity filter vanishes.  The three unilateral series
are summed only after this pointwise cancellation has been established.
-/

theorem omega_isPrimitiveRoot : IsPrimitiveRoot omega 3 := by
  simpa [omega] using
    (Complex.isPrimitiveRoot_exp 3 (by norm_num : (3 : ℕ) ≠ 0))

theorem omega_cube : omega ^ 3 = 1 :=
  omega_isPrimitiveRoot.pow_eq_one

theorem omega_ne_one : omega ≠ 1 :=
  omega_isPrimitiveRoot.ne_one (by norm_num)

theorem omega_quadratic : omega ^ 2 + omega + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr omega_ne_one)
  calc
    (omega - 1) * (omega ^ 2 + omega + 1) = omega ^ 3 - 1 := by ring
    _ = 0 := by rw [omega_cube]; ring
    _ = (omega - 1) * 0 := by ring

theorem omega_norm : ‖omega‖ = 1 := by
  have hnormcube : ‖omega‖ ^ 3 = (1 : ℝ) := by
    rw [← norm_pow, omega_cube, norm_one]
  have hfactor :
      (‖omega‖ - 1) * (‖omega‖ ^ 2 + ‖omega‖ + 1) = 0 := by
    calc
      (‖omega‖ - 1) * (‖omega‖ ^ 2 + ‖omega‖ + 1) =
          ‖omega‖ ^ 3 - 1 := by ring
      _ = 0 := by rw [hnormcube]; ring
  have hpositive : 0 < ‖omega‖ ^ 2 + ‖omega‖ + 1 := by
    nlinarith [sq_nonneg (‖omega‖), norm_nonneg omega]
  have hzero : ‖omega‖ - 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hpositive)
  linarith

theorem omega_pow_three_mul (k : ℕ) :
    omega ^ (3 * k) = 1 := by
  rw [pow_mul, omega_cube, one_pow]

/-- The triangular exponent used by the source summand, isolated for its
modulo-three recurrence. -/
def triangularExponent (n : ℕ) : ℕ :=
  n * (n + 1) / 2

theorem choose_two_succ (n : ℕ) :
    Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, Nat.add_comm]

theorem triangularExponent_choose (n : ℕ) :
    triangularExponent n = Nat.choose n 2 + n := by
  unfold triangularExponent
  calc
    n * (n + 1) / 2 = Nat.choose (n + 1) 2 := by
      rw [Nat.choose_two_right]
      simp [Nat.mul_comm]
    _ = Nat.choose n 2 + n := choose_two_succ n

theorem triangularExponent_succ (n : ℕ) :
    triangularExponent (n + 1) =
      triangularExponent n + (n + 1) := by
  calc
    triangularExponent (n + 1) =
        Nat.choose (n + 1) 2 + (n + 1) :=
      triangularExponent_choose (n + 1)
    _ = (Nat.choose n 2 + n) + (n + 1) := by
      rw [choose_two_succ]
    _ = triangularExponent n + (n + 1) := by
      rw [triangularExponent_choose]

theorem triangularExponent_add_three (n : ℕ) :
    triangularExponent (n + 3) =
      triangularExponent n + 3 * n + 6 := by
  have h1 :
      triangularExponent (n + 2) =
        triangularExponent (n + 1) + (n + 2) := by
    convert triangularExponent_succ (n + 1) using 1
  have h2 :
      triangularExponent (n + 1) =
        triangularExponent n + (n + 1) :=
    triangularExponent_succ n
  calc
    triangularExponent (n + 3) =
        triangularExponent (n + 2) + (n + 3) := by
      convert triangularExponent_succ (n + 2) using 1
    _ = (triangularExponent (n + 1) + (n + 2)) + (n + 3) := by
      rw [h1]
    _ = (triangularExponent n + (n + 1) + (n + 2)) + (n + 3) := by
      rw [h2]
    _ = triangularExponent n + 3 * n + 6 := by omega

theorem triangularExponent_mod_three (n : ℕ) :
    triangularExponent n % 3 ≠ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 3
      · have hsmall : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases hsmall with rfl | rfl | rfl <;>
          norm_num [triangularExponent]
      · have hn3 : 3 ≤ n := by omega
        let m : ℕ := n - 3
        have hm : m < n := by
          dsimp [m]
          omega
        have hrepr : m + 3 = n := by
          dsimp [m]
          omega
        rw [← hrepr, triangularExponent_add_three]
        have hmod :
            (triangularExponent m + 3 * m + 6) % 3 =
              triangularExponent m % 3 := by
          omega
        rw [hmod]
        exact ih m hm

theorem omega_filter_coefficient (t : ℕ)
    (ht : t % 3 ≠ 2) :
    1 + omega * omega ^ t + omega ^ 2 * omega ^ (2 * t) = 0 := by
  have hlt : t % 3 < 3 := Nat.mod_lt t (by norm_num)
  have hcases : t % 3 = 0 ∨ t % 3 = 1 := by
    omega
  rcases hcases with ht0 | ht1
  · have hrepr : t = 3 * (t / 3) := by
      omega
    have hfirst : omega ^ t = 1 := by
      rw [hrepr, omega_pow_three_mul]
    have hsecond : omega ^ (2 * t) = 1 := by
      have hrepr2 : 2 * t = 3 * (2 * (t / 3)) := by
        omega
      rw [hrepr2, omega_pow_three_mul]
    rw [hfirst, hsecond]
    linear_combination omega_quadratic
  · have hrepr : t = 3 * (t / 3) + 1 := by
      omega
    have hfirst : omega ^ t = omega := by
      rw [hrepr, pow_add, omega_pow_three_mul]
      simp
    have hsecond : omega ^ (2 * t) = omega ^ 2 := by
      have hrepr2 : 2 * t = 3 * (2 * (t / 3)) + 2 := by
        omega
      rw [hrepr2, pow_add, omega_pow_three_mul]
      simp
    rw [hfirst, hsecond]
    have hmul : omega ^ 2 * omega ^ 2 = omega := by
      calc
        omega ^ 2 * omega ^ 2 = omega ^ 4 := by ring
        _ = omega ^ 3 * omega := by ring
        _ = omega := by rw [omega_cube]; simp
    rw [show omega * omega = omega ^ 2 by ring, hmul]
    linear_combination omega_quadratic

theorem psiTerm_succ (a q : ℂ) (n : ℕ) :
    psiTerm a q (n + 1) =
      (a * q ^ (n + 1)) * psiTerm a q n := by
  have hexp :
      (n + 1) * ((n + 1) + 1) / 2 =
        triangularExponent n + (n + 1) := by
    calc
      (n + 1) * ((n + 1) + 1) / 2 =
          triangularExponent (n + 1) := by rfl
      _ = triangularExponent n + (n + 1) :=
        triangularExponent_succ n
      _ = n * (n + 1) / 2 + (n + 1) := by rfl
  rw [psiTerm, psiTerm, hexp, pow_succ, pow_add]
  simp only [triangularExponent]
  ring

theorem psiTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (psiTerm a q) := by
  refine summable_of_ratio_norm_eventually_le
    (by norm_num : (1 / 2 : ℝ) < 1) ?_
  have hqpow : Tendsto (fun n : ℕ => ‖q‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hscale :
      Tendsto (fun n : ℕ => ‖a * q‖ * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.mul hqpow :
        Tendsto (fun n : ℕ => ‖a * q‖ * ‖q‖ ^ n) atTop
          (𝓝 (‖a * q‖ * 0)))
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖a * q‖ * ‖q‖ ^ n ≤ (1 / 2 : ℝ) :=
    hscale.eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev] with n hn
  calc
    ‖psiTerm a q (n + 1)‖ =
        (‖a * q‖ * ‖q‖ ^ n) * ‖psiTerm a q n‖ := by
      rw [psiTerm_succ]
      simp only [norm_mul, norm_pow, pow_succ]
      ring
    _ ≤ (1 / 2 : ℝ) * ‖psiTerm a q n‖ :=
      mul_le_mul_of_nonneg_right hn (norm_nonneg _)

theorem psiTerm_summable_omega (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (psiTerm a (omega * q)) :=
  psiTerm_summable a (omega * q) (by
    simpa [norm_mul, omega_norm] using hq)

theorem psiTerm_summable_omega_sq (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (psiTerm a (omega ^ 2 * q)) :=
  psiTerm_summable a (omega ^ 2 * q) (by
    simpa [norm_mul, norm_pow, omega_norm] using hq)

theorem psiTerm_omega (a q : ℂ) (n : ℕ) :
    psiTerm a (omega * q) n =
      omega ^ (triangularExponent n) * psiTerm a q n := by
  simp only [psiTerm, triangularExponent, mul_pow]
  ring

theorem psiTerm_omega_sq (a q : ℂ) (n : ℕ) :
    psiTerm a (omega ^ 2 * q) n =
      omega ^ (2 * triangularExponent n) * psiTerm a q n := by
  simp only [psiTerm, triangularExponent, mul_pow]
  rw [(pow_mul omega 2 (n * (n + 1) / 2)).symm]
  ring

theorem psiTerm_filter (a q : ℂ) (n : ℕ) :
    psiTerm a q n + omega * psiTerm a (omega * q) n +
        omega ^ 2 * psiTerm a (omega ^ 2 * q) n = 0 := by
  have hcoeff :
      1 + omega * omega ^ (triangularExponent n) +
          omega ^ 2 * omega ^ (2 * triangularExponent n) = 0 :=
    omega_filter_coefficient (triangularExponent n)
      (triangularExponent_mod_three n)
  have hfirst :
      psiTerm a (omega * q) n =
        omega ^ (triangularExponent n) * psiTerm a q n :=
    psiTerm_omega a q n
  have hsecond :
      psiTerm a (omega ^ 2 * q) n =
        omega ^ (2 * triangularExponent n) * psiTerm a q n :=
    psiTerm_omega_sq a q n
  calc
    psiTerm a q n + omega * psiTerm a (omega * q) n +
          omega ^ 2 * psiTerm a (omega ^ 2 * q) n =
        (1 + omega * omega ^ (triangularExponent n) +
            omega ^ 2 * omega ^ (2 * triangularExponent n)) *
          psiTerm a q n := by
      rw [hfirst, hsecond]
      ring
    _ = 0 := by rw [hcoeff]; ring

theorem tsum_add_three_eq_zero
    (f0 f1 f2 : ℕ → ℂ)
    (h0 : Summable f0)
    (h1 : Summable f1)
    (h2 : Summable f2)
    (hterm : ∀ n, f0 n + f1 n + f2 n = 0) :
    (∑' n : ℕ, f0 n) + (∑' n : ℕ, f1 n) +
        ∑' n : ℕ, f2 n = 0 := by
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
    _ =
        ∑' n : ℕ, (0 : ℂ) := by
      apply tsum_congr
      intro n
      simpa [add_assoc] using hterm n
    _ = 0 := by simp

/-- The source root-of-unity filter identity, proved for every `a` on the
open unit disk in `q`. -/
theorem literalStatement_of_printedDomain
    (a q : ℂ) (hdom : printedDomain a q) :
    literalStatement a q := by
  change ‖q‖ < 1 at hdom
  have h0 : Summable (psiTerm a q) :=
    psiTerm_summable a q hdom
  have h1 : Summable (psiTerm a (omega * q)) :=
    psiTerm_summable_omega a q hdom
  have h2 : Summable (psiTerm a (omega ^ 2 * q)) :=
    psiTerm_summable_omega_sq a q hdom
  have h1w : Summable
      (fun n : ℕ => omega * psiTerm a (omega * q) n) :=
    h1.mul_left omega
  have h2w : Summable
      (fun n : ℕ => omega ^ 2 * psiTerm a (omega ^ 2 * q) n) :=
    h2.mul_left (omega ^ 2)
  unfold literalStatement psi
  rw [← h1.tsum_mul_left, ← h2.tsum_mul_left]
  simpa using
    (tsum_add_three_eq_zero
      (psiTerm a q)
      (fun n : ℕ => omega * psiTerm a (omega * q) n)
      (fun n : ℕ => omega ^ 2 * psiTerm a (omega ^ 2 * q) n)
      h0 h1w h2w
      (fun n : ℕ => psiTerm_filter a q n))

end

end RNotes.PartII.Chapter06.Entry_6_4_1


