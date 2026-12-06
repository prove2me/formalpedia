-- Prove2me | Definitions.hex_85.hex_ab.Def_RNotes_PartI_Chapter01_Probe_class234
-- name    : RNotes_PartI_Chapter01_Probe_class234
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:30:18.088275+00:00
-- url     : https://prove2.me/theorems/85ab44cc-b04a-5ee2-b4bb-1a7eef80db45
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Probe_class234
-- statement:
--   Support module `RNotes.PartI.Chapter01.Probe_class234` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Probe_class234 of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_64.hex_89.Def_RNotes_Foundation_RamanujanThetaDissection
import Definitions.hex_95.hex_e7.Def_RNotes_PartI_Chapter01_Entry_1_2_2_Dissection

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Probe: exponent arithmetic for residue classes 0, 2, -2, -1 of
`T(λ,r) = f(-r,-λr²)`.

For a residue class `m = 5n + t` the term factors as a prefactor times the
`n`-th term of a re-scaled theta.  Using `thetaForwardInteger_dissect` /
`thetaBackwardInteger_dissect` at the given `t` and clearing denominators, the
λ- and (combined) r-exponents balance with the following *Integer* identities
(which the Nat forms below cast explicitly):

```text
class 0 (m = 5n)      :  Tb(5n)         = 10·Tf(n) + 15·Tb(n)
                          Tf(5n)+2·Tb(5n) = 35·Tf(n) + 40·Tb(n)
class 2 (m = 5n+2)    :  Tb(5n+2)        = 1 + 20·Tf(n) + 5·Tb(n)
                          Tf(5n+2)+2·Tb(5n+2) = 5 + 65·Tf(n) + 10·Tb(n)
class 3 (m = 5n-2)    :  Tb(5n-2)        = 3 + 25·Tb(n)
                          Tf(5n-2)+2·Tb(5n-2) = 7 + 5·Tf(n) + 70·Tb(n)
class 4 (m = 5n-1)    :  Tb(5n-1)        = 1 + 5·Tf(n) + 20·Tb(n)
                          Tf(5n-1)+2·Tb(5n-1) = 2 + 20·Tf(n) + 55·Tb(n)
```

The sign parities are analogous to class 1:  classes 0,2,3 have even
difference (so `(-1)`-powers agree), while class 4 has an odd difference
(so the extra prefactor `-` is absorbed).
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_2

open RNotes
open Filter Topology

/-! ## Class-0 exponent arithmetic (`m = 5n`) -/

/-- λ-exponent balance for the class-0 term. -/
theorem class0_exp_lambda (n : ℤ) :
    thetaBackwardInteger (5 * n) = 10 * thetaForwardInteger n + 15 * thetaBackwardInteger n := by
  rw [show (5 * n : ℤ) = 5 * n + 0 by omega]
  rw [thetaBackwardInteger_dissect (n := n) (t := 0)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 0, two_mul_thetaBackwardInteger 0]

/-- r-exponent balance for the class-0 term. -/
theorem class0_exp_r (n : ℤ) :
    thetaForwardInteger (5 * n) + 2 * thetaBackwardInteger (5 * n) =
      35 * thetaForwardInteger n + 40 * thetaBackwardInteger n := by
  rw [show (5 * n : ℤ) = 5 * n + 0 by omega]
  rw [thetaForwardInteger_dissect (n := n) (t := 0),
    thetaBackwardInteger_dissect (n := n) (t := 0)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 0, two_mul_thetaBackwardInteger 0]

/-- Sign parity for the class-0 term: `Tf(5n)+Tb(5n)` and `Tf(n)+Tb(n)` differ
by an even integer, so the associated `(-1)`-powers are equal. -/
theorem class0_sign_parity (n : ℤ) :
    ((thetaForwardInteger (5 * n) + thetaBackwardInteger (5 * n)).negOnePow : ℂ) =
      ((thetaForwardInteger n + thetaBackwardInteger n).negOnePow : ℂ) := by
  have hf0 : thetaForwardInteger 0 = 0 := by rfl
  have hb0 : thetaBackwardInteger 0 = 0 := by rfl
  let u : ℤ := thetaForwardInteger (5 * n) + thetaBackwardInteger (5 * n)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hv_eq : u = v + 2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n) := by
    dsimp [u, v]
    rw [show (5 * n : ℤ) = 5 * n + 0 by omega]
    rw [thetaForwardInteger_dissect (n := n) (t := 0),
      thetaBackwardInteger_dissect (n := n) (t := 0), hf0, hb0]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hint : u.negOnePow = v.negOnePow := by
    rw [hv_eq, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  have hcast : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := congrArg (fun (x : ℤˣ) => (x : ℂ)) hint
  simpa [u, v] using hcast

/-! ## Class-2 exponent arithmetic (`m = 5n + 2`) -/

/-- λ-exponent balance for the class-2 term. -/
theorem class2_exp_lambda (n : ℤ) :
    thetaBackwardInteger (5 * n + 2) = 1 + 20 * thetaForwardInteger n + 5 * thetaBackwardInteger n := by
  rw [thetaBackwardInteger_dissect (n := n) (t := 2)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 2, two_mul_thetaBackwardInteger 2]

/-- r-exponent balance for the class-2 term. -/
theorem class2_exp_r (n : ℤ) :
    thetaForwardInteger (5 * n + 2) + 2 * thetaBackwardInteger (5 * n + 2) =
      5 + 65 * thetaForwardInteger n + 10 * thetaBackwardInteger n := by
  rw [thetaForwardInteger_dissect (n := n) (t := 2),
    thetaBackwardInteger_dissect (n := n) (t := 2)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 2, two_mul_thetaBackwardInteger 2]

/-- Sign parity for the class-2 term. -/
theorem class2_sign_parity (n : ℤ) :
    ((thetaForwardInteger (5 * n + 2) + thetaBackwardInteger (5 * n + 2)).negOnePow : ℂ) =
      ((thetaForwardInteger n + thetaBackwardInteger n).negOnePow : ℂ) := by
  have hf2 : thetaForwardInteger 2 = 3 := by norm_num [thetaForwardInteger]
  have hb2 : thetaBackwardInteger 2 = 1 := by norm_num [thetaBackwardInteger]
  let u : ℤ := thetaForwardInteger (5 * n + 2) + thetaBackwardInteger (5 * n + 2)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hv_eq : u = v + 2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n + 10 * n + 2) := by
    dsimp [u, v]
    rw [thetaForwardInteger_dissect (n := n) (t := 2),
      thetaBackwardInteger_dissect (n := n) (t := 2), hf2, hb2]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hint : u.negOnePow = v.negOnePow := by
    rw [hv_eq, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  have hcast : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := congrArg (fun (x : ℤˣ) => (x : ℂ)) hint
  simpa [u, v] using hcast

/-! ## Class-3 exponent arithmetic (`m = 5n - 2`) -/

/-- λ-exponent balance for the class-3 term. -/
theorem class3_exp_lambda (n : ℤ) :
    thetaBackwardInteger (5 * n - 2) = 3 + 25 * thetaBackwardInteger n := by
  change thetaBackwardInteger (5 * n + -2) = 3 + 25 * thetaBackwardInteger n
  rw [thetaBackwardInteger_dissect (n := n) (t := -2)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger (-2), two_mul_thetaBackwardInteger (-2)]

/-- r-exponent balance for the class-3 term. -/
theorem class3_exp_r (n : ℤ) :
    thetaForwardInteger (5 * n - 2) + 2 * thetaBackwardInteger (5 * n - 2) =
      7 + 5 * thetaForwardInteger n + 70 * thetaBackwardInteger n := by
  change thetaForwardInteger (5 * n + -2) + 2 * thetaBackwardInteger (5 * n + -2) =
      7 + 5 * thetaForwardInteger n + 70 * thetaBackwardInteger n
  rw [thetaForwardInteger_dissect (n := n) (t := -2),
    thetaBackwardInteger_dissect (n := n) (t := -2)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger (-2), two_mul_thetaBackwardInteger (-2)]

/-- Sign parity for the class-3 term. -/
theorem class3_sign_parity (n : ℤ) :
    ((thetaForwardInteger (5 * n - 2) + thetaBackwardInteger (5 * n - 2)).negOnePow : ℂ) =
      ((thetaForwardInteger n + thetaBackwardInteger n).negOnePow : ℂ) := by
  have hfm2 : thetaForwardInteger (-2) = 1 := by norm_num [thetaForwardInteger]
  have hbm2 : thetaBackwardInteger (-2) = 3 := by norm_num [thetaBackwardInteger]
  let u : ℤ := thetaForwardInteger (5 * n - 2) + thetaBackwardInteger (5 * n - 2)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hv_eq : u = v + 2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n - 10 * n + 2) := by
    dsimp [u, v]
    change thetaForwardInteger (5 * n + -2) + thetaBackwardInteger (5 * n + -2) =
      thetaForwardInteger n + thetaBackwardInteger n +
        2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n - 10 * n + 2)
    rw [thetaForwardInteger_dissect (n := n) (t := -2),
      thetaBackwardInteger_dissect (n := n) (t := -2), hfm2, hbm2]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hint : u.negOnePow = v.negOnePow := by
    rw [hv_eq, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  have hcast : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := congrArg (fun (x : ℤˣ) => (x : ℂ)) hint
  simpa [u, v] using hcast

/-! ## Class-4 exponent arithmetic (`m = 5n - 1`) -/

/-- λ-exponent balance for the class-4 term. -/
theorem class4_exp_lambda (n : ℤ) :
    thetaBackwardInteger (5 * n - 1) = 1 + 5 * thetaForwardInteger n + 20 * thetaBackwardInteger n := by
  change thetaBackwardInteger (5 * n + -1) = 1 + 5 * thetaForwardInteger n + 20 * thetaBackwardInteger n
  rw [thetaBackwardInteger_dissect (n := n) (t := -1)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger (-1), two_mul_thetaBackwardInteger (-1)]

/-- r-exponent balance for the class-4 term. -/
theorem class4_exp_r (n : ℤ) :
    thetaForwardInteger (5 * n - 1) + 2 * thetaBackwardInteger (5 * n - 1) =
      2 + 20 * thetaForwardInteger n + 55 * thetaBackwardInteger n := by
  change thetaForwardInteger (5 * n + -1) + 2 * thetaBackwardInteger (5 * n + -1) =
      2 + 20 * thetaForwardInteger n + 55 * thetaBackwardInteger n
  rw [thetaForwardInteger_dissect (n := n) (t := -1),
    thetaBackwardInteger_dissect (n := n) (t := -1)]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger (-1), two_mul_thetaBackwardInteger (-1)]

/-- Sign parity for the class-4 term: the raw exponents differ by an *odd*
integer, so the LHS carries an extra `(-1)` relative to the residual theta
(which is exactly the prefactor `-` in `-λ r² · f(-λ^5 r^20, -λ^20 r^55)`). -/
theorem class4_sign_parity (n : ℤ) :
    ((thetaForwardInteger (5 * n - 1) + thetaBackwardInteger (5 * n - 1)).negOnePow : ℂ) =
      -((thetaForwardInteger n + thetaBackwardInteger n).negOnePow : ℂ) := by
  have hfm1 : thetaForwardInteger (-1) = 0 := by norm_num [thetaForwardInteger]
  have hbm1 : thetaBackwardInteger (-1) = 1 := by norm_num [thetaBackwardInteger]
  let u : ℤ := thetaForwardInteger (5 * n - 1) + thetaBackwardInteger (5 * n - 1)
  let v : ℤ := thetaForwardInteger n + thetaBackwardInteger n
  have hv_eq : u = v + (2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n - 5 * n) + 1) := by
    dsimp [u, v]
    change thetaForwardInteger (5 * n + -1) + thetaBackwardInteger (5 * n + -1) =
      thetaForwardInteger n + thetaBackwardInteger n +
        (2 * (12 * thetaForwardInteger n + 12 * thetaBackwardInteger n - 5 * n) + 1)
    rw [thetaForwardInteger_dissect (n := n) (t := -1),
      thetaBackwardInteger_dissect (n := n) (t := -1), hfm1, hbm1]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hint : u.negOnePow = -v.negOnePow := by
    rw [hv_eq]
    rw [Int.negOnePow_add]
    rw [Int.negOnePow_add]
    rw [Int.negOnePow_add]
    rw [Int.negOnePow_two_mul]
    rw [Int.negOnePow_one]
    rw [one_mul, mul_neg, mul_one]
  have hcast : (u.negOnePow : ℂ) = (-(v.negOnePow : ℂ)) := by
    simpa using (congrArg (fun (x : ℤˣ) => (x : ℂ)) hint)
  simpa [u, v] using hcast

end RNotes.PartI.Chapter01.Entry_1_2_2


