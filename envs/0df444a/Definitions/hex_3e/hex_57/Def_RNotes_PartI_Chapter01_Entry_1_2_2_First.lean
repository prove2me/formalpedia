-- Prove2me | Definitions.hex_3e.hex_57.Def_RNotes_PartI_Chapter01_Entry_1_2_2_First
-- name    : RNotes_PartI_Chapter01_Entry_1_2_2_First
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:32:08.254481+00:00
-- url     : https://prove2.me/theorems/3e57f7dd-1cc7-523d-afe2-d4639317355b
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Entry_1_2_2_First
-- statement:
--   Support module `RNotes.PartI.Chapter01.Entry_1_2_2_First` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Entry_1_2_2_First of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 1.2.2: definitions and the first identity

Andrews--Berndt, Part I, Entry 1.2.2 (lost notebook p. 207; printed
pp. 16--18, PDF pp. 27--29).  Ramanujan lists three identities relating two
functions `P` and `Q` in two variables.  In the book's notation with
Ramanujan's theta function `f(a,b)`,

```text
P = [ f(-λ^10 q^7, -λ^15 q^8) + λ q f(-λ^5 q^2, -λ^20 q^13) ]
    / [ q^(1/5) f(-λ^10 q^5, -λ^15 q^10) ]
Q = [ λ f(-λ^5 q^4, -λ^20 q^11) - λ^3 q f(-q, -λ^25 q^14) ]
    / [ q^(-1/5) f(-λ^10 q^5, -λ^15 q^10) ]
```

(equations (1.2.9),(1.2.10)), and

```text
P - Q = 1 + f(-q^(1/5), -λ q^(2/5)) / (q^(1/5) f(-λ^10 q^5, -λ^15 q^10))   (1.2.1)
P Q   = 1 - f(-λ, -λ^4 q^3) f(-λ^2 q, -λ^3 q^2)
            / f(-λ^10 q^5, -λ^15 q^10)^2                                     (1.2.2)
P^5 - Q^5 = 1 + 5 P Q + 5 P^2 Q^2
            + f(-q, -λ^5 q^2) f(-λ^2 q, -λ^3 q^2)^5
              / (q f(-λ^10 q^5, -λ^15 q^10)^6)                              (1.2.3)
```

# Modelling the fifth root

The book's `q^(1/5)` is a *chosen* fifth root, not a principal branch: the
proof repeatedly replaces `q^(1/5)` by `ζ^n q^(1/5)`.  We therefore introduce
an explicit fifth-root parameter `r` with `q = r^5`.  Writing `q := r^5` in
every theta argument leaves `q` as a notational shorthand for `r^5`, so no
`Complex.cpow` branch appears in the mathematical statements.

The natural convergence hypothesis is `‖λ * r^3‖ < 1`.  Every theta series in
this entry has the product of its two arguments equal to either `λ * r^3` or a
positive fifth power of it (and such fifth powers are `‖·‖ < 1` automatically).
The `r ≠ 0` and `A ≠ 0` conditions are regular-locus (denominator) conditions,
not extra hypotheses on the denominator-cleared identities below.
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_2

open RNotes

/-- The common `A(λ,q) := f(-λ^10 q^5, -λ^15 q^10)` appearing in both
denominators. -/
noncomputable def A (lambda q : ℂ) : ℂ :=
  ramanujanTheta (-(lambda ^ 10 * q ^ 5)) (-(lambda ^ 15 * q ^ 10))

/-- Numerator of `P`: `f(-λ^10 q^7, -λ^15 q^8) + λ q f(-λ^5 q^2, -λ^20 q^13)`. -/
noncomputable def NP (lambda q : ℂ) : ℂ :=
  ramanujanTheta (-(lambda ^ 10 * q ^ 7)) (-(lambda ^ 15 * q ^ 8)) +
    lambda * q * ramanujanTheta (-(lambda ^ 5 * q ^ 2)) (-(lambda ^ 20 * q ^ 13))

/-- Numerator of `Q`: `λ f(-λ^5 q^4, -λ^20 q^11) - λ^3 q f(-q, -λ^25 q^14)`. -/
noncomputable def NQ (lambda q : ℂ) : ℂ :=
  lambda * ramanujanTheta (-(lambda ^ 5 * q ^ 4)) (-(lambda ^ 20 * q ^ 11)) -
    lambda ^ 3 * q * ramanujanTheta (-q) (-(lambda ^ 25 * q ^ 14))

/-- The `T(λ,r) := f(-r, -λ r^2)` appearing as the right-hand numerator in the
cleared form of (1.2.1) (the `f(-q^(1/5), -λ q^(2/5))` term). -/
noncomputable def T (lambda r : ℂ) : ℂ :=
  ramanujanTheta (-r) (-(lambda * r ^ 2))

/-- `S(λ,q) := f(-λ, -λ^4 q^3) f(-λ^2 q, -λ^3 q^2)` (the left factor in (1.2.2)). -/
noncomputable def S (lambda q : ℂ) : ℂ :=
  ramanujanTheta (-lambda) (-(lambda ^ 4 * q ^ 3)) *
    ramanujanTheta (-(lambda ^ 2 * q)) (-(lambda ^ 3 * q ^ 2))

/-- `C(λ,q) := f(-q, -λ^5 q^2) f(-λ^2 q, -λ^3 q^2)^5` (the product in (1.2.3)). -/
noncomputable def C (lambda q : ℂ) : ℂ :=
  ramanujanTheta (-q) (-(lambda ^ 5 * q ^ 2)) *
    (ramanujanTheta (-(lambda ^ 2 * q)) (-(lambda ^ 3 * q ^ 2))) ^ 5

/-- Source domain: every theta series in the entry converges absolutely.  The
product of the two arguments of every theta factor equals `λ * r^3` or a
positive fifth power of it, so `‖λ * r^3‖ < 1` suffices. -/
def sourceDomain (lambda r : ℂ) : Prop :=
  ‖lambda * r ^ 3‖ < 1

/-- `P` on the regular locus, from (1.2.9).  The book's denominator
`q^(1/5) A(λ,q)` with `q = r^5` is `r * A`. -/
noncomputable def P (lambda r : ℂ) : ℂ :=
  NP lambda (r ^ 5) / (r * A lambda (r ^ 5))

/-- `Q` on the regular locus, from (1.2.10).  The book's denominator
`q^(-1/5) A(λ,q)` with `q = r^5` is `r^(-1) * A = A / r`. -/
noncomputable def Q (lambda r : ℂ) : ℂ :=
  NQ lambda (r ^ 5) / (A lambda (r ^ 5) / r)

/-- Regular locus: both displayed denominators are nonzero.  `r ≠ 0` is
required by the literal `q^(-1/5)`, and `A ≠ 0` by the common denominator. -/
def regularLocus (lambda r : ℂ) : Prop :=
  r ≠ 0 ∧ A lambda (r ^ 5) ≠ 0

/-! ## Denominator-cleared core statements -/
/-! The polynomial identities hold throughout the convergence disk, including
`r=0` and zeros of `A`. Only recovery of the printed quotients uses the
nonvanishing conditions in `regularLocus`. -/

/-- Cleared (1.2.1), the book's first identity.  After substituting `q = r^5`,
multiplying by `r * A`, and using `Q = r * NQ / A` (valid when `r ≠ 0`), the
printed `P - Q = 1 + f(-r,-λr²)/(r A)` becomes
`NP - r^2 NQ = r A + T`. -/
theorem firstCleared
    (lambda r : ℂ) (hdom : sourceDomain lambda r) :
    NP lambda (r ^ 5) - r ^ 2 * NQ lambda (r ^ 5) =
      r * A lambda (r ^ 5) + T lambda r := by
  have hprod : (-r : ℂ) * (-(lambda * r ^ 2)) = lambda * r ^ 3 := by
    ring
  have hdomθ : ‖(-r : ℂ) * (-(lambda * r ^ 2))‖ < 1 := by
    rw [hprod]
    exact hdom
  have hθ : ThetaSummable (-r) (-(lambda * r ^ 2)) :=
    thetaSummable_of_norm_mul_lt_one (-r) (-(lambda * r ^ 2)) hdomθ
  have hsum : Summable (Entry_1_2_2_Probe.Tterm lambda r) := by
    exact hθ
  have hT := Entry_1_2_2_Probe.Tterm_dissection lambda r hsum
  rw [T, A, NQ, NP]
  rw [hT]
  simp only [← pow_mul]
  norm_num
  ring

end RNotes.PartI.Chapter01.Entry_1_2_2


