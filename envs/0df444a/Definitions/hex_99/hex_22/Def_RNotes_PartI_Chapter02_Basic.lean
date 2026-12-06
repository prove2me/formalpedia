-- Prove2me | Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
-- name    : RNotes_PartI_Chapter02_Basic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:28:19.90109+00:00
-- url     : https://prove2.me/theorems/992244c0-33e4-5e7d-99bf-01e9e83e6bab
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Basic
-- statement:
--   Support module `RNotes.PartI.Chapter02.Basic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Basic of the rnote repository at 163a232e.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 2: shared notation

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Chapter 2
(printed pages 57, 59, 66; one-based PDF pages 67, 69, 76).

* (2.1.1)  `R(q) := q^{1/5}/(1 + q/(1 + q^2/(1 + q^3/(1 + ⋯))))`, `|q| < 1`.
* (2.1.2)  `S(q) := -R(-q)`.
* (2.2.2)  `f(-q) := (q;q)_∞`, where `(a;q)_∞ = ∏_{n ≥ 0} (1 - a q^n)`.
* (2.3.1)  `φ(q) := (-q;-q)_∞ / (q;-q)_∞`.
* (2.3.2)  `ψ(q) := (q^2;q^2)_∞ / (q;q^2)_∞`.
* (2.3.3)  `χ(-q) := (q;q^2)_∞`.

Every entry of the chapter that uses these functions is evaluated at a real
argument `0 < q < 1`, where all fractional powers are the positive real ones.
Accordingly everything here is real-valued.

The continued fraction is formalised through its finite approximants, read
from the last denominator backwards (the same device as
`RNotes.PartI.Chapter07.Entry_7_3_1`).  For `S(q) = -R(-q)` with `q > 0` the
real fifth root `(-q)^{1/5} = -q^{1/5}` is used, so
`S(q) = q^{1/5}/(1 - q/(1 + q^2/(1 - q^3/(1 + ⋯))))`, which is positive, as
the book uses it ("because `S(q) > 0`", proof of Entry 2.2.2).
-/

namespace RNotes.PartI.Chapter02

open Filter

/-- `cfTail x n k = 1 + x^(k+1)/(1 + x^(k+2)/(⋯/(1 + x^(k+n)/1)))`, the depth-`n`
tail of the Rogers--Ramanujan continued fraction beginning after the `k`-th
partial numerator. -/
noncomputable def cfTail (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k => 1 + x ^ (k + 1) / cfTail x n (k + 1)

/-- The `n`-th approximant `q^{1/5}/(1 + q/(1 + ⋯ + q^n))` of `R(q)`, (2.1.1). -/
noncomputable def rrApprox (q : ℝ) (n : ℕ) : ℝ :=
  q ^ ((1 : ℝ) / 5) / cfTail q n 0

/-- The `n`-th approximant of `S(q) = -R(-q)`, (2.1.2), for `q > 0`
(real fifth root of `-q`). -/
noncomputable def srApprox (q : ℝ) (n : ℕ) : ℝ :=
  q ^ ((1 : ℝ) / 5) / cfTail (-q) n 0

/-- The Rogers--Ramanujan continued fraction `R(q)`, (2.1.1), as the limit of
its approximants. -/
noncomputable def R (q : ℝ) : ℝ :=
  limUnder atTop (rrApprox q)

/-- `S(q) = -R(-q)`, (2.1.2), as the limit of its approximants. -/
noncomputable def S (q : ℝ) : ℝ :=
  limUnder atTop (srApprox q)

/-- The real infinite product `(a;q)_∞ = ∏_{n ≥ 0} (1 - a q^n)`. -/
noncomputable def qPochR (a q : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - a * q ^ n)

/-- Ramanujan's `f`, normalised by (2.2.2): `f(-q) = (q;q)_∞`. -/
noncomputable def f (x : ℝ) : ℝ :=
  qPochR (-x) (-x)

/-- `φ(q) = (-q;-q)_∞/(q;-q)_∞`, (2.3.1). -/
noncomputable def phi (x : ℝ) : ℝ :=
  qPochR (-x) (-x) / qPochR x (-x)

/-- `ψ(q) = (q^2;q^2)_∞/(q;q^2)_∞`, (2.3.2). -/
noncomputable def psi (x : ℝ) : ℝ :=
  qPochR (x ^ 2) (x ^ 2) / qPochR x (x ^ 2)

/-- Ramanujan's `χ`, normalised by (2.3.3): `χ(-q) = (q;q^2)_∞`. -/
noncomputable def chi (x : ℝ) : ℝ :=
  qPochR (-x) (x ^ 2)

/-- If the approximants of `S(q)` converge to `v`, then `S(q) = v`. -/
theorem S_eq_of_tendsto {q v : ℝ} (h : Tendsto (srApprox q) atTop (nhds v)) : S q = v :=
  h.limUnder_eq

/-- If the approximants of `R(q)` converge to `v`, then `R(q) = v`. -/
theorem R_eq_of_tendsto {q v : ℝ} (h : Tendsto (rrApprox q) atTop (nhds v)) : R q = v :=
  h.limUnder_eq

/-- Sanity check on the normalisation (2.2.2): `f(-q) = (q;q)_∞`. -/
theorem f_neg (q : ℝ) : f (-q) = qPochR q q := by
  simp [f]

/-- Sanity check on the normalisation (2.3.3): `χ(-q) = (q;q^2)_∞`. -/
theorem chi_neg (q : ℝ) : chi (-q) = qPochR q (q ^ 2) := by
  simp [chi]

end RNotes.PartI.Chapter02


