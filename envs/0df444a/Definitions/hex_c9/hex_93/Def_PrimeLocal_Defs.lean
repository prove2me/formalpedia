-- Prove2me | Definitions.hex_c9.hex_93.Def_PrimeLocal_Defs
-- name    : PrimeLocal_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:55:58.423256+00:00
-- url     : https://prove2.me/theorems/c993eb77-168f-5aed-9184-ec02f59dc293
-- title:
--   Coprime-to-30 von Mangoldt coefficients
-- statement:
--   Define the complex-valued coefficient function that equals the von Mangoldt coefficient $\Lambda(n)$ when $n$ is coprime to $30$, and is zero otherwise. This is the coefficient restriction used by the corrected D40 prime-local Lambert series.
-- source:
--   Local proof package `results/prime-endings-analytic`, source module: PrimeLocal.lean. The exact declarations and proof terms were preserved in an aggregated source file and compiled locally against Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib
open Complex DirichletCharacter ArithmeticFunction Filter Function Metric Set Topology
open scoped BigOperators Interval ArithmeticFunction
noncomputable section
namespace PrimeLocal
/-- The von Mangoldt coefficients whose indices are coprime to `30`. -/
noncomputable def coprime30Lambda (n : ℕ) : ℂ :=
  if n.Coprime 30 then (Λ n : ℂ) else 0
end PrimeLocal


