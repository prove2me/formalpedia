-- Prove2me | Definitions.hex_95.hex_e7.Def_RNotes_PartI_Chapter01_Entry_1_2_2_Dissection
-- name    : RNotes_PartI_Chapter01_Entry_1_2_2_Dissection
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:29:27.547675+00:00
-- url     : https://prove2.me/theorems/95e76c81-56f1-5dd1-a4df-5b9b6466f5b3
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Entry_1_2_2_Dissection
-- statement:
--   Support module `RNotes.PartI.Chapter01.Entry_1_2_2_Dissection` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Entry_1_2_2_Dissection of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_64.hex_89.Def_RNotes_Foundation_RamanujanThetaDissection

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 1.2.2, mod-5 dissection of `T(λ,r)` — verified exponent core

The cleared identity (1.2.1) is, after `q = r^5`,

```text
NP(λ,r^5) - r^2 · NQ(λ,r^5) = r · A(λ,r^5) + T(λ,r)
```

where `T(λ,r) = f(-r, -λ r^2)`.  Expanding `NP`, `NQ`, `A` at `q = r^5` makes
this equivalent (as an identity of bilateral power series) to the *mod-5
dissection of `T`* from Lemma 1.2.3 at `p = 5` (printed page 16,
one-based PDF page 27).
Splitting the bilateral index `m` into the residue classes `{0,1,2,-2,-1}`
(representatives of `ℤ/5`), the `t`-th class sum is a single re-scaled theta.

This file holds the *verified* class-1 exponent-arithmetic core.  The termwise
factorization and the summation-level assembly are in progress (see
`working_notes/entry_1_2_2_route.md`).
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_2

open RNotes
open Filter Topology

/-! ## Class-1 exponent arithmetic (verified)

For the class `m = 5n + 1` of `T(λ,r)` the two triangular exponents of the
shifted index decompose as (using `thetaForwardInteger_dissect` /
`thetaBackwardInteger_dissect` at `t = 1`):

```text
Tb(5n+1) = 15·Tf(n) + 10·Tb(n)                     (λ-exponent balance)
Tf(5n+1) + 2·Tb(5n+1) = 1 + 50·Tf(n) + 25·Tb(n)     (r-exponent balance)
```

and the sign exponent satisfies an *even-difference* relation (i.e. the two
`(-1)`-powers agree, though the raw exponents are not equal):

```text
Tf(5n+1) + Tb(5n+1) = (1 + Tf(n) + Tb(n)) + 2·(12n² + 5n).
```

These three are the exact equalities a termwise factorization
`term(-r,-λr², 5n+1) = (-r)·term(-λ^15 r^50, -λ^10 r^25, n)` reduces to after
expanding each side into a monomial in `λ`, `r`, and a `(-1)`-sign factor.
-/

/-- λ-exponent balance for the class-1 term. -/
theorem class1_exp_lambda (n : ℤ) :
    thetaBackwardInteger (5 * n + 1) = 15 * thetaForwardInteger n + 10 * thetaBackwardInteger n := by
  rw [thetaBackwardInteger_dissect]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 1, two_mul_thetaBackwardInteger 1]

/-- r-exponent balance for the class-1 term. -/
theorem class1_exp_r (n : ℤ) :
    thetaForwardInteger (5 * n + 1) + 2 * thetaBackwardInteger (5 * n + 1) =
      1 + 50 * thetaForwardInteger n + 25 * thetaBackwardInteger n := by
  rw [thetaForwardInteger_dissect, thetaBackwardInteger_dissect]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n,
    two_mul_thetaForwardInteger 1, two_mul_thetaBackwardInteger 1]

/-- The two sign exponents differ by an even integer, so the associated
`(-1)`-powers are equal. -/
theorem class1_sign_parity (n : ℤ) :
    ((thetaForwardInteger (5 * n + 1) + thetaBackwardInteger (5 * n + 1)).negOnePow : ℂ) =
      ((1 + thetaForwardInteger n + thetaBackwardInteger n).negOnePow : ℂ) := by
  have hf1 : thetaForwardInteger 1 = 1 := by
    rw [show thetaForwardInteger 1 = 1 * (1 + 1) / 2 by rfl]; norm_num
  have hb1 : thetaBackwardInteger 1 = 0 := by
    rw [show thetaBackwardInteger 1 = 1 * (1 - 1) / 2 by rfl]; norm_num
  let u : ℤ := thetaForwardInteger (5 * n + 1) + thetaBackwardInteger (5 * n + 1)
  let v : ℤ := 1 + thetaForwardInteger n + thetaBackwardInteger n
  have hv_eq : u = v + 2 * (12 * n * n + 5 * n) := by
    dsimp [u, v]
    rw [thetaForwardInteger_dissect, thetaBackwardInteger_dissect, hf1, hb1]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hint : u.negOnePow = v.negOnePow := by
    rw [hv_eq, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  have hcast : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := congrArg (fun (x : ℤˣ) => (x : ℂ)) hint
  simpa [u, v] using hcast

/-! ## Class-1 termwise factorization

With the Integer exponent identities above, the termwise identity
`term(-r,-λr², 5n+1) = (-r)·term(-λ^15 r^50, -λ^10 r^25, n)` reduces to the
λ- and r-exponent balances at the *Nat* level plus the sign parity, so that a
`ring`-level assembly in `Probe_class1.lean` closes.  These are the Nat-valued
forms of `class1_exp_lambda` / `class1_exp_r` (via `thetaForwardExponent_cast` /
`thetaBackwardExponent_cast`).
-/

/-- Nat form of the λ-exponent balance: the power of `λ` on the class-1 term. -/
theorem class1_exp_lambda_nat (n : ℤ) :
    thetaBackwardExponent (5 * n + 1) =
      15 * thetaForwardExponent n + 10 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change ((thetaBackwardExponent (5 * n + 1) : ℕ) : ℤ) =
      ((15 * thetaForwardExponent n + 10 * thetaBackwardExponent n : ℕ) : ℤ)
  norm_num
  rw [thetaBackwardExponent_cast, thetaForwardExponent_cast,
    thetaBackwardExponent_cast]
  exact class1_exp_lambda n

/-- Nat form of the r-exponent balance: the combined power of `r` on the
class-1 term. -/
theorem class1_exp_r_nat (n : ℤ) :
    thetaForwardExponent (5 * n + 1) + 2 * thetaBackwardExponent (5 * n + 1) =
      1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n := by
  apply Int.ofNat_inj.mp
  change (((thetaForwardExponent (5 * n + 1) : ℕ) + 2 * thetaBackwardExponent (5 * n + 1) : ℕ) : ℤ) =
      ((1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n : ℕ) : ℤ)
  push_cast
  rw [thetaForwardExponent_cast, thetaBackwardExponent_cast,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  exact class1_exp_r n

/-- Sign analogue of `neg_one_pow_thetaForwardExponent` for the backward
triangular exponent. -/
theorem neg_one_pow_thetaBackwardExponent (n : ℤ) :
    (-1 : ℂ) ^ thetaBackwardExponent n =
      ((thetaBackwardInteger n).negOnePow : ℂ) := by
  rw [← zpow_natCast, thetaBackwardExponent_cast]
  exact (Int.cast_negOnePow ℂ (thetaBackwardInteger n)).symm

/-- The two sign `(-1)`-powers (as full Nat-power-with-sum atoms) are equal.
This is the natural-power form of `class1_sign_parity`; it is used to close the
sign factor in the class-1 termwise factorization. -/
theorem class1_sign_nat (n : ℤ) :
    (-1 : ℂ) ^ (thetaForwardExponent (5 * n + 1) + thetaBackwardExponent (5 * n + 1)) =
      (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) := by
  let u : ℤ := thetaForwardInteger (5 * n + 1) + thetaBackwardInteger (5 * n + 1)
  let v : ℤ := 1 + thetaForwardInteger n + thetaBackwardInteger n
  have hu : ((thetaForwardExponent (5 * n + 1) + thetaBackwardExponent (5 * n + 1) : ℕ) : ℤ) = u := by
    dsimp [u]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hv : ((1 + thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) = v := by
    dsimp [v]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
  have hsign : (u.negOnePow : ℂ) = (v.negOnePow : ℂ) := by
    dsimp [u, v]
    exact class1_sign_parity n
  -- reduce both sides to their negOnePow form, then apply hsign
  rw [← zpow_natCast, ← zpow_natCast]
  rw [hu]
  rw [hv]
  rw [← (Int.cast_negOnePow ℂ u)]
  rw [← (Int.cast_negOnePow ℂ v)]
  exact hsign

end RNotes.PartI.Chapter01.Entry_1_2_2


