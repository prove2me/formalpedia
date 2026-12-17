-- Prove2me | Definitions.hex_03.hex_90.Def_Sublemma_Rem_mo_475748
-- name    : Sublemma_Rem_mo_475748
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:34.6101+00:00
-- url     : https://prove2.me/theorems/039007f4-b767-520b-bed0-73c3316f7b5b
-- title:
--   Helpers for mo:475748
-- statement:
--   Lean definitions for Bounding the norm of a sum of fourth-order Gaussian vectors.
--
--   Source: https://mathoverflow.net/questions/475748
-- source:
--   https://mathoverflow.net/questions/475748

import Mathlib

set_option autoImplicit false

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.L2Operator

namespace Problem

noncomputable abbrev standard (n k : ℕ) :=
  Measure.pi (fun _ : Fin n × Fin k => gaussianReal 0 1)

noncomputable def samples {n k : ℕ} (v : Fin k → ℝ≥0) (z : Fin n × Fin k → ℝ) :
    Fin n → Fin k → ℝ := fun i j => Real.sqrt (v j : ℝ) * z (i,j)

noncomputable def weightedGram {n k : ℕ} (a : Fin n → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ i, (∑ j, (a i j)^2) • vecMulVec (a i) (a i)

def boundAt (n k : ℕ) (C p : ℝ) : Prop :=
  ∀ v : Fin (k+1) → ℝ≥0, Antitone v →
    ENNReal.ofReal p ≤ standard (n+1) (k+1)
      {z | ‖weightedGram (samples v z)‖ ≤ C * (n+1 : ℝ) * (v 0 : ℝ)}

end Problem


