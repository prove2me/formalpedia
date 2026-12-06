-- Prove2me | Definitions.hex_67.hex_da.Def_RNotesQseries_Chapter01_GenFun
-- name    : RNotesQseries_Chapter01_GenFun
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:56:14.208416+00:00
-- url     : https://prove2.me/theorems/67dab00e-eeac-5f2c-83ae-0470b11f3355
-- title:
--   q-series library module Chapter01_GenFun (rnote support copy)
-- statement:
--   Support module `Chapter01_GenFun` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 2 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter01_GenFun of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_82.hex_ec.Def_RNotesQseries_Chapter01
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 1 — Generating function for `partitionCount`

This companion file to `Chapter01.lean` exposes the chapter-main theorem
of Chan Ch 1, namely Euler's identity

    ∑_{n ≥ 0} p(n) X^n  =  ∏_{i ≥ 1} 1/(1 - X^i)            (1.1)

in the formal-power-series sense.  Both halves of (1.1) are proved in
`Chapter19.lean` (the formal-PS Ramanujan framework); this file re-exports
them under the `RNotesQseries.Ch01` namespace so that Ch 1's
chapter-main result is visible at the chapter where Chan states it.

The dependency direction is `Ch01 ← Ch19 ← Ch01_GenFun`, which is acyclic
because `Chapter19` already imports `Chapter01` for `partitionCount`.
-/

namespace RNotesQseries
namespace Ch01

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-- **Coefficient form of Chan (1.1)** (Euler's generating function for
partitions): the `n`-th coefficient of `partitionGenFun ℤ` is `p(n)`.

This is the heart of Ch 1, exposed in the `Ch01` namespace via the
`Chapter19` proof. -/
theorem coeff_partitionGenFun (n : Nat) :
    (PartIV.Ch19.partitionGenFun ℤ).coeff n = (partitionCount n : ℤ) :=
  PartIV.Ch19.coeff_partitionGenFun_int n



/-- **Product form of Chan (1.1)** (Euler's product expansion of the
partition generating function):
`∑ p(n) X^n = ∏' i, (1 + X^(i+1) + X^(2(i+1)) + …)` in `R⟦X⟧`, with each
factor being the formal geometric series for `1/(1 - X^(i+1))`.

This holds in any commutative semiring with a Hausdorff topology
(needed for the infinite product in the formal-series Pi-topology). -/
theorem partitionGenFun_eq_euler_product
    (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    PartIV.Ch19.partitionGenFun R =
      ∏' i, ((1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) :=
  PartIV.Ch19.partitionGenFun_eq_tprod R



end Ch01
end RNotesQseries


