-- Prove2me | Definitions.hex_01.hex_e0.Def_Sublemma_Defs_mo_353730
-- name    : Sublemma_Defs_mo_353730
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:20:06.808383+00:00
-- url     : https://prove2.me/theorems/01e051ad-97b1-5e29-871b-119155e4ca57
-- title:
--   Definitions for A diagonal Gaussian matrix with a fixed eigenbasis
-- statement:
--   Supporting definitions for A diagonal Gaussian matrix with a fixed eigenbasis.
-- source:
--   https://mathoverflow.net/questions/353730

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Sublemma.Defs.mo_353730
open MeasureTheory ProbabilityTheory

namespace Problem

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def X (ω : ℝ × ℝ) : Mat :=
  Matrix.diagonal ![(ω.1 : ℂ), (ω.2 : ℂ)]

noncomputable def Eigenvalues (ω : ℝ × ℝ) : Mat :=
  Matrix.diagonal ![((ω.1 : ℂ) ^ 2), ((ω.2 : ℂ) ^ 2)]

def Swap : Mat := !![0, 1; 1, 0]

end Problem

open Problem
end Sublemma.Defs.mo_353730


