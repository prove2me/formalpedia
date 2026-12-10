-- Prove2me | Definitions.hex_1a.hex_ee.Def_RNotes_P2M_PartI_entry_9_5_2_aux
-- name    : RNotes_P2M_PartI_entry_9_5_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T23:39:12.324982+00:00
-- url     : https://prove2.me/theorems/1aeee181-b147-5360-9502-dac045bc8370
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_5_2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_5_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_5_2_aux of the rnote repository at f14a0a90.

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_1c.hex_88.Def_RNotes_PartII_Chapter01_RogersFine
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Auxiliary lemmas for `entry_9_5_2`: the specialization of the Rogers--Fine identity
at `a = q`, `b = 0`, base `q^2`. The right-hand summand reduces to
`(-1)^n q^(3n^2+2n) (1 + q^(2n+1))` (the `H_n` product is `(-1)^n q^(n^2+3n)`).
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01

/-- The even powers of `q` stay in the open unit disk. -/
lemma e952_disk (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q^k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

/-- The factors `1 - q^(2k+1)` are nonzero. -/
lemma e952_arg_disk (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖q*(q^2)^k‖ < 1 := by
  rw [← pow_mul q 2 k, ← pow_succ' q (2*k)]
  exact e952_disk q hq (2*k+1) (by omega)

/-- The `n`-th right-hand summand of Entry 9.5.2. -/
noncomputable def e952Theta (q : ℂ) (n : ℕ) : ℂ :=
  (-1:ℂ)^n * q^(3*n^2+2*n) * (1 + q^(2*n+1))

/-- The Rogers--Fine right summand at `a = q`, `b = 0`, base `q^2`, is
`(1-q)` times the `n`-th right-hand summand of Entry 9.5.2. -/
lemma e952_RF_right (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RogersFine.rightTerm q 0 (q^2) q n = (1-q) * e952Theta q n := by
  let b : ℕ := Entry_1_6_1.backwardTriangular n
  have hback : b+n=RNotesQseries.triangular n :=
    Entry_1_6_1.backwardTriangular_add n
  have htri := RNotesQseries.two_mul_triangular n
  have hprod : n*(n-1)+n=n^2 := by
    cases n with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one]; ring
  have hexp : 4*n+2*b+n+2*(n*(n-1))=3*n^2+2*n := by
    nlinarith only [hback,htri,hprod]
  have hhom : RogersFine.homogeneousPochhammer q 0 (q^2) q n =
      (-1:ℂ)^n*q^(4*n+2*b) := by
    rw [RogersFine.homogeneousPochhammer, Entry_1_6_1.affinePochhammer_zero,
      show q*q*q^2=q^4 by ring]
    change (-1:ℂ)^n*(q^4)^n*(q^2)^b = _
    rw [← pow_mul q 4 n, ← pow_mul q 2 b]
    calc
      _ = (-1:ℂ)^n*(q^(4*n)*q^(2*b)) := by ring
      _ = _ := by rw [← pow_add]
  have hQ := e952_disk q hq 2 (by decide)
  have hden : Upstream.finiteQPoch (q*(q^2)) (q^2) n ≠ 0 := by
    simpa only [pow_one] using
      (finiteQPoch_ne_zero_of_norm_lt_one _ _ (e952_arg_disk q hq 1) hQ n)
  have hshift := finiteQPoch_parameter_shift q (q^2) n
  have hlin : 1-q*q*(q^2)^(2*n) =
      (1-q*(q^2)^n)*(1+q*(q^2)^n) := by
    rw [show 2*n=n+n by omega,pow_add]
    ring
  have hpower : (-1:ℂ)^n*q^(4*n+2*b)*q^n*(q^2)^(n*(n-1)) =
      (-1:ℂ)^n*q^(3*n^2+2*n) := by
    rw [← pow_mul q 2 (n*(n-1))]
    calc
      _ = (-1:ℂ)^n*((q^(4*n+2*b)*q^n)*q^(2*(n*(n-1)))) := by ring
      _ = _ := by rw [← pow_add q (4*n+2*b) n, ← pow_add, hexp]
  have harg : q*(q^2)^n=q^(2*n+1) := by
    rw [← pow_mul q 2 n, pow_succ' q (2*n)]
  rw [RogersFine.rightTerm, RogersFine.coreTerm, RogersFine.coreNumerator,
    RogersFine.coreDenominator, hhom, Entry_1_3_2.finiteQPoch_zero_parameter,
    one_mul, hlin]
  calc
    _ = (((-1:ℂ)^n*q^(4*n+2*b)*q^n*(q^2)^(n*(n-1)))*
        (1+q*(q^2)^n)*((1-q*(q^2)^n)*Upstream.finiteQPoch q (q^2) n)) /
          Upstream.finiteQPoch (q*(q^2)) (q^2) n := by ring
    _ = (((-1:ℂ)^n*q^(4*n+2*b)*q^n*(q^2)^(n*(n-1)))*
        (1+q*(q^2)^n)*(1-q)*Upstream.finiteQPoch (q*(q^2)) (q^2) n) /
          Upstream.finiteQPoch (q*(q^2)) (q^2) n := by
            change _ = _
            rw [← hshift]
            ring
    _ = _ := by
      rw [mul_div_cancel_right₀ _ hden, hpower, harg, e952Theta]
      ring

end RamanujanLostNotebook.PartI


