-- Prove2me | Definitions.hex_54.hex_cf.Def_RNotesQseries_Pending_Chapter13_RRCF_RForm
-- name    : RNotesQseries_Pending_Chapter13_RRCF_RForm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:36:16.228621+00:00
-- url     : https://prove2.me/theorems/54cfda8a-7729-59c4-b8b2-cf0f14b320db
-- title:
--   q-series library module Pending.Chapter13_RRCF_RForm (rnote support copy)
-- statement:
--   Support module `Pending.Chapter13_RRCF_RForm` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 2 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.Chapter13_RRCF_RForm of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_e9.hex_69.Def_RNotesQseries_Pending_Chapter16_MBI_Proof

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 13 / §11.5 — the Rogers–Ramanujan continued fraction in fractional-power-free form

Chan's "difficult and deep" identity (Theorem 11.5) relates `u = R(q)` and `v = R(q⁵)`:
`u⁵ = v · (1 − 2v + 4v² − 3v³ + v⁴) / (1 + 3v + 4v² + 2v³ + v⁴)`.

The repo's `Chapter11.R_trunc` is a DEGENERATE truncation (its recurrence
`R_{n+1} = 1/(1+q^{n+1}R_n)` has `q^{n+1}→0`, so it converges trivially to `1`, NOT to the RRCF).
This file builds the CORRECT, fractional-power-free object.

**Key device.** `R(q) = q^{1/5}·r(q)` where
`r(q) = (q;q⁵)∞(q⁴;q⁵)∞ / ((q²;q⁵)∞(q³;q⁵)∞)` has NO fractional power — it is a genuine formal
power series. Moreover `r(q) = H(q)/G(q)` where `G,H` are the two Rogers–Ramanujan products; in the
repo's keystone variables `r = pentagonal014SeriesPS / pentagonal023SeriesPS` (numerically confirmed:
`pentagonal014 = (q,q⁴,q⁵;q⁵)`, `pentagonal023 = (q²,q³,q⁵;q⁵)`, and the `(q⁵;q⁵)` factors cancel in the
ratio, leaving exactly `r`).

With `u = q^{1/5} r(q)`, `v = q·r(q⁵)` (note `(q⁵)^{1/5} = q`, so `v` is fractional-power-free too),
Theorem 11.5 becomes the FORMAL POWER SERIES identity (verified numerically to degree 60, residual 0):
```
r(q)⁵ · (1 + 3v + 4v² + 2v³ + v⁴)  =  r(q⁵) · (1 − 2v + 4v² − 3v³ + v⁴),    v := X · r(q⁵).
```
`r(q⁵) = PowerSeries.expand 5 r`.

**Proof strategy (next steps, deep — Hardy: "difficult and deep").** This `u⁵ = v·N(v)/D(v)` form is
NOT the same as the R(q)-only quintic already proved in `RamanujanQuinticJTP` (`core·E(q⁵)=E(q)¹¹`); it
ADDITIONALLY relates `R(q)` to `R(q⁵)`, and the standard route is the **Gugg telescoping** (Chan §13.1 /
Hirschhorn §9.2): a product `Q = ∏ₖ tₖ` of single-mode factors telescopes to `R(q)⁵/R(q⁵)`, while a
second evaluation gives the rational function in `R(q⁵)`. Formalizing that telescoping is the substantial
remaining work. This file lays the fractional-power-free foundation only.
-/

namespace RNotesQseries
namespace Pending
namespace Ch13RRCF

open RNotesQseries.Pending.JTPFormalPSPentagonal





/-! ## Well-definedness of `rrcf_r`

Section 13.1 of Chan (and §9.2 of Hirschhorn) treats `r(q)` as if it were a
genuine power series; that is justified here because the denominator
`pentagonal023SeriesPS ℚ` has constant term `1`, hence is a unit in `ℚ⟦X⟧`,
hence has the standard formal-PS inverse and `rrcf_r · pentagonal023 =
pentagonal014` as a formal equality.  None of this is the deep Chan §13
identity (that requires Gugg telescoping); these are the bookkeeping facts
that need to be in place before any closure attempt can begin.
-/

open RNotesQseries.Pending.JTPFormalPSPentagonal
open RNotesQseries.Pending.Ch16MBIProof

/-- The bilateral pentagonal series `(q²,q³,q⁵;q⁵)_∞ = ∑_{k∈ℤ}(-1)^k q^{k(5k-1)/2}`
has constant term `1` (its `k=0` term). -/
theorem coeff_zero_pentagonal023SeriesPS_rat :
    (pentagonal023SeriesPS ℚ).coeff 0 = 1 := by
  rw [← pentagonalProduct023PS_eq_pentagonal023SeriesPS_rat,
      coeff_pentagonalProduct023PS_eq_coeff_partial ℚ 0]
  simp [pentagonalTripleFactor023PS, apFactorPS]

/-- Likewise the bilateral pentagonal series `(q,q⁴,q⁵;q⁵)_∞ =
∑_{k∈ℤ}(-1)^k q^{k(5k-3)/2}` has constant term `1` (its `k=0` term). -/
theorem coeff_zero_pentagonal014SeriesPS_rat :
    (pentagonal014SeriesPS ℚ).coeff 0 = 1 := by
  rw [← pentagonalProduct014PS_eq_pentagonal014SeriesPS_rat,
      coeff_pentagonalProduct014PS_eq_coeff_partial ℚ 0]
  simp [pentagonalTripleFactor014PS, apFactorPS]











/-! ### Algebraic relations for `rrcf_v` (image of `r(q⁵)` under `X·expand 5`)

`rrcf_v` is intentionally chosen so that `rrcf_v.coeff 0 = 0` (no constant
term), which makes any polynomial `1 + c₁·rrcf_v + c₂·rrcf_v² + ⋯` a unit
in `ℚ⟦X⟧` (constant term `1`).  This is the technical reason Chan's
Theorem 11.5 can be stated as a clean formal-PS identity.
-/









/-! ### Constant-coefficient verification of Chan Theorem 11.5

A first step toward Chan's Theorem 11.5 (`Pending/Chapter13_DeepIdentity`):
both sides of the conjectured formal-PS identity have the same constant
coefficient (=1), so the *difference* of the two sides has constant
coefficient 0. This is the simplest nontrivial verification.

Verifying the full identity coefficient-by-coefficient up to all orders is
the open work (Gugg telescoping); this constant-coefficient match is the
first of infinitely many such matches.
-/





end Ch13RRCF
end Pending
end RNotesQseries


