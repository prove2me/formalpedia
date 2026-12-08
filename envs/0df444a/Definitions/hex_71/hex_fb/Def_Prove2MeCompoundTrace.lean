-- Prove2me | Definitions.hex_71.hex_fb.Def_Prove2MeCompoundTrace
-- name    : Prove2MeCompoundTrace
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:52:47.260483+00:00
-- url     : https://prove2.me/theorems/71fb0b3f-7d63-5634-986d-545b0f625f83
-- title:
--   A uniform trace bound for permanental compounds — definitions
-- statement:
--   The compound of degree k indexes rows and columns by k-element subsets. Its entries are permanents of the corresponding k-by-k submatrices in increasing order. The radius is the supremum of absolute values in the spectrum of the complexified matrix.
-- source:
--   Henryk Minc, Research problems: permanental compounds (1986), Problem 18; Solved Conjectures proof, equation (1), https://yair-lavi.com/mincs-list/problem-18/index.html

import Mathlib

namespace Prove2MeCompoundTrace

abbrev Index (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

noncomputable def compound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Index n k) (Index n k) ℝ :=
  fun s t => Matrix.permanent (fun (i j : Fin k) =>
    A (s.val.orderIsoOfFin s.property i) (t.val.orderIsoOfFin t.property j))

noncomputable def spectralRadius {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))

end Prove2MeCompoundTrace


