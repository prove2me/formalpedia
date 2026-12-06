-- Prove2me | Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
-- name    : RNotes_Foundation_AnalyticQPochhammer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:40:23.432983+00:00
-- url     : https://prove2.me/theorems/3703ec8c-1b6f-5a9f-9053-60654dd3a49c
-- title:
--   Lost Notebook formalization support module Foundation.AnalyticQPochhammer
-- statement:
--   Support module `RNotes.Foundation.AnalyticQPochhammer` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.AnalyticQPochhammer of the rnote repository at 163a232e.

import Mathlib.Analysis.SpecialFunctions.Log.Summable

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Analytic q-Pochhammer interface

The raw value is Lean-total, as are Mathlib's `tprod` and division. Source
theorems must carry the `HasProd`, nonzero, and summability facts that give
these values their intended analytic meaning.
-/

namespace RNotes

/-- The factors in `(a;q)_∞`. -/
def qPochhammerFactor (a q : ℂ) (n : ℕ) : ℂ :=
  1 - a * q ^ n

/-- Raw infinite q-Pochhammer value. This definition alone asserts no convergence. -/
noncomputable def qPochhammerInfinity (a q : ℂ) : ℂ :=
  ∏' n : ℕ, qPochhammerFactor a q n

/-- Explicit convergence evidence for a chosen value of `(a;q)_∞`. -/
structure AnalyticQPochhammer (a q : ℂ) where
  value : ℂ
  hasProd : HasProd (qPochhammerFactor a q) value

/-- The raw `tprod` has the intended meaning at these parameters. -/
def QPochhammerConverges (a q : ℂ) : Prop :=
  HasProd (qPochhammerFactor a q) (qPochhammerInfinity a q)

/-- The product `(a;q)_∞` converges for every `a` when `‖q‖ < 1`. -/
theorem qPochhammer_converges (a q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammerConverges a q := by
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hnorm : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    convert hgeom.mul_left ‖a‖ using 1 <;> (try rfl)
    ext n
    simp [norm_pow]
  have hprod : Multipliable (fun n : ℕ => (1 : ℂ) + -(a * q ^ n)) :=
    multipliable_one_add_of_summable hnorm
  have hfac : qPochhammerFactor a q = fun n : ℕ => (1 : ℂ) + -(a * q ^ n) := by
    funext n
    simp [qPochhammerFactor, sub_eq_add_neg]
  unfold QPochhammerConverges qPochhammerInfinity
  rw [hfac]
  exact hprod.hasProd

/-- A convergent q-Pochhammer product is nonzero when none of its factors vanish. -/
theorem qPochhammerInfinity_ne_zero (a q : ℂ) (hq : ‖q‖ < 1)
    (hf : ∀ n : ℕ, qPochhammerFactor a q n ≠ 0) :
    qPochhammerInfinity a q ≠ 0 := by
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hnorm : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    convert hgeom.mul_left ‖a‖ using 1 <;> (try rfl)
    ext n
    simp [norm_pow]
  have hfactor : ∀ n : ℕ, (1 : ℂ) + -(a * q ^ n) ≠ 0 := by
    intro n
    simpa [qPochhammerFactor, sub_eq_add_neg] using hf n
  simpa [qPochhammerInfinity, qPochhammerFactor, sub_eq_add_neg] using
    (tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(a * q ^ n))
      hfactor hnorm)

/-! ## Elementary product algebra -/

/--
Multiplying the factors with parameters `a` and `-a` changes the base from
`q` to `q²`.
-/
theorem qPochhammerInfinity_mul_neg (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q * qPochhammerInfinity (-a) q =
      qPochhammerInfinity (a ^ 2) (q ^ 2) := by
  have ha : Multipliable (qPochhammerFactor a q) :=
    (qPochhammer_converges a q hq).multipliable
  have hnega : Multipliable (qPochhammerFactor (-a) q) :=
    (qPochhammer_converges (-a) q hq).multipliable
  rw [qPochhammerInfinity, qPochhammerInfinity, qPochhammerInfinity,
    ← ha.tprod_mul hnega]
  apply tprod_congr
  intro n
  simp only [qPochhammerFactor]
  ring

/--
Even and odd factors split `(a;q)∞` into two products with base `q²`.
-/
theorem qPochhammerInfinity_even_odd (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q =
      qPochhammerInfinity a (q ^ 2) *
        qPochhammerInfinity (a * q) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have he : Multipliable (fun k : ℕ => qPochhammerFactor a q (2 * k)) := by
    refine (qPochhammer_converges a (q ^ 2) hq2).multipliable.congr ?_
    intro k
    simp [qPochhammerFactor, pow_mul]
  have ho : Multipliable (fun k : ℕ => qPochhammerFactor a q (2 * k + 1)) := by
    refine (qPochhammer_converges (a * q) (q ^ 2) hq2).multipliable.congr ?_
    intro k
    simp [qPochhammerFactor, pow_add, pow_mul]
    ring
  rw [qPochhammerInfinity, qPochhammerInfinity, qPochhammerInfinity]
  have heq :
      (∏' k : ℕ, qPochhammerFactor a (q ^ 2) k) =
        ∏' k : ℕ, qPochhammerFactor a q (2 * k) := by
    apply tprod_congr
    intro k
    simp [qPochhammerFactor, pow_mul]
  have hoq :
      (∏' k : ℕ, qPochhammerFactor (a * q) (q ^ 2) k) =
        ∏' k : ℕ, qPochhammerFactor a q (2 * k + 1) := by
    apply tprod_congr
    intro k
    simp [qPochhammerFactor, pow_add, pow_mul]
    ring
  rw [heq, hoq, tprod_even_mul_odd he ho]

/-- Euler's one-variable notation `f(-q) = (q;q)_∞`. -/
noncomputable def eulerFunction (q : ℂ) : ℂ :=
  qPochhammerInfinity q q

/-- The Euler product has value one at the zero base. -/
@[simp] theorem eulerFunction_zero : eulerFunction 0 = 1 := by
  simp [eulerFunction, qPochhammerInfinity, qPochhammerFactor]

end RNotes


