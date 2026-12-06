-- Prove2me | Definitions.hex_c2.hex_59.Def_RNotes_PartI_Chapter03_Basic
-- name    : RNotes_PartI_Chapter03_Basic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:35:26.488162+00:00
-- url     : https://prove2.me/theorems/c259ffb1-f109-5c40-b03f-b6ff015b2918
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Basic
-- statement:
--   Support module `RNotes.PartI.Chapter03.Basic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Basic of the rnote repository at 163a232e.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 3: shared notation (complex q-series side)

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Section 3.1,
printed pages 85--86 (one-based PDF pages 95--96).  Read from the rendered pages.

* (3.1.1) `R(q) := q^{1/5}/(1 + q/(1 + q^2/(1 + q^3/(1 + ⋯))))`, `|q| < 1`.
* (3.1.2) `F(q) := q^{-1/5} R(q)` and `C(q) := 1/F(q)`.
  Thus `F(q) = 1/(1 + q/(1 + q^2/(1 + ⋯)))` involves no fractional power, and is
  formalised here over `ℂ` through its finite approximants, read from the last
  denominator backwards (the device of `RNotes.PartI.Chapter02.Basic`, but complex).
* (3.1.3) `G(q) := ∑ q^{n^2}/(q;q)_n`, `H(q) := ∑ q^{n(n+1)}/(q;q)_n`.
* (3.1.4) `G₁(q) := ∑ q^{n^2}/(q^4;q^4)_n`, `H₁(q) := ∑ q^{n(n+2)}/(q^4;q^4)_n`.
* `(a;q)_n := ∏_{k=0}^{n-1} (1 - a q^k)`, `(a;q)_∞ := lim (a;q)_n`.
* (3.1.5) `f(-q) := (q;q)_∞`.

The real-variable entries of the chapter (those with radicals and fractional
powers, Entries 3.2.7--3.2.15) use the real `R` of `RNotes.PartI.Chapter02.Basic`,
whose definition (2.1.1) is literally the same as (3.1.1).
-/

namespace RNotes.PartI.Chapter03

open Filter

/-- `cfTail x n k = 1 + x^(k+1)/(1 + x^(k+2)/(⋯/(1 + x^(k+n)/1)))`. -/
noncomputable def cfTail (x : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | n + 1, k => 1 + x ^ (k + 1) / cfTail x n (k + 1)

/-- The `n`-th approximant `1/(1 + q/(1 + ⋯ + q^n))` of `F(q) = q^{-1/5} R(q)`. -/
noncomputable def Fapprox (q : ℂ) (n : ℕ) : ℂ :=
  1 / cfTail q n 0

/-- `F(q) = q^{-1/5} R(q)`, (3.1.2), as the limit of its approximants. -/
noncomputable def F (q : ℂ) : ℂ :=
  limUnder atTop (Fapprox q)

/-- `C(q) = 1/F(q)`, (3.1.2). -/
noncomputable def C (q : ℂ) : ℂ :=
  1 / F q

/-- Rogers--Ramanujan function `G(q) = ∑ q^{n^2}/(q;q)_n`, (3.1.3). -/
noncomputable def G (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * n) / RNotes.Upstream.finiteQPochhammer q n

/-- Rogers--Ramanujan function `H(q) = ∑ q^{n(n+1)}/(q;q)_n`, (3.1.3). -/
noncomputable def H (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1)) / RNotes.Upstream.finiteQPochhammer q n

/-- `G₁(q) = ∑ q^{n^2}/(q^4;q^4)_n`, (3.1.4). -/
noncomputable def G1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * n) / RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

/-- `H₁(q) = ∑ q^{n(n+2)}/(q^4;q^4)_n`, (3.1.4). -/
noncomputable def H1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 2)) / RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

/-- `(a;q)_∞`. -/
noncomputable abbrev poch (a q : ℂ) : ℂ :=
  RNotes.qPochhammerInfinity a q

/-- Ramanujan's `f(-q) = (q;q)_∞`, (3.1.5); `fm q` stands for `f(-q)`. -/
noncomputable abbrev fm (q : ℂ) : ℂ :=
  RNotes.qPochhammerInfinity q q

/-- The Lambert series `∑_{n ≥ 1} n x^n/(1 - x^n)`. -/
noncomputable def lambert (x : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * x ^ (n + 1) / (1 - x ^ (n + 1))

/-- If the approximants of `F(q)` converge to `v`, then `F(q) = v`. -/
theorem F_eq_of_tendsto {q v : ℂ} (h : Tendsto (Fapprox q) atTop (nhds v)) : F q = v :=
  h.limUnder_eq

/-- Sanity check: the first approximants are `1` and `1/(1+q)`. -/
theorem Fapprox_zero (q : ℂ) : Fapprox q 0 = 1 := by
  simp [Fapprox, cfTail]

theorem Fapprox_one (q : ℂ) : Fapprox q 1 = 1 / (1 + q) := by
  simp [Fapprox, cfTail]

theorem Fapprox_two (q : ℂ) : Fapprox q 2 = 1 / (1 + q / (1 + q ^ 2)) := by
  simp [Fapprox, cfTail]

end RNotes.PartI.Chapter03


