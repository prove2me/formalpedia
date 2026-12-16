-- Prove2me | Definitions.hex_5a.hex_5a.Def_Sublemma_Defs_mo_125564
-- name    : Sublemma_Defs_mo_125564
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:43.283424+00:00
-- url     : https://prove2.me/theorems/5a5a9309-84dd-5d32-8e94-af0d7c805a95
-- title:
--   Definitions for Trigonometric Cauchy determinants of orders two and three
-- statement:
--   Supporting definitions for Trigonometric Cauchy determinants of orders two and three.
-- source:
--   https://mathoverflow.net/questions/125564

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.Defs.mo_125564
namespace Problem

def CauchyTrig (n : ℕ) : Prop :=
  ∀ μ ν : Fin n → ℝ, (∀ i j, Real.cos (μ i - ν j) ≠ 0) →
    (Matrix.of fun i j : Fin n => 1 / (2 * Real.cos (μ i - ν j))).det =
      (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          2 * Real.sin (μ p.2 - μ p.1)) *
        (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          2 * Real.sin (ν p.1 - ν p.2)) /
        ∏ p : Fin n × Fin n, 2 * Real.cos (μ p.1 - ν p.2)

end Problem

open Problem
end Sublemma.Defs.mo_125564


