-- Prove2me | Definitions.hex_1e.hex_a3.Def_FoundationsML_Regression_RademacherComplexity
-- name    : FoundationsML_Regression_RademacherComplexity
-- status  : Definition
-- author  : @mikedeng1
-- created : 2026-09-20T04:06:51.693818+00:00
-- url     : https://prove2.me/theorems/1ea34bec-3fa1-46e2-86df-81cd1f0ed85d
-- title:
--   (Average) Rademacher complexity (Definition 3.2)
-- statement:
--   **Definition 3.2, p. 31, PDF p. 48.** $R_m(G) = \mathbb E_{S\sim D^m}[\hat R_S(G)]$.
--   Restated locally in this chunk's `Regression` namespace.
-- source:
--   Mohri, Rostamizadeh & Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 31, Definition 3.2 (PDF p. 48)

import Mathlib
import Definitions.hex_b3.hex_87.Def_FoundationsML_Regression_EmpiricalRademacherComplexity

open MeasureTheory

namespace FoundationsML.Regression

/-- The (average) Rademacher complexity of a family `G` of functions `Z → ℝ`, for samples of
size `m` drawn i.i.d. from a distribution `D` on `Z` (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., MIT Press 2018, Definition 3.2, p. 31, PDF p. 48,
restated locally for this chapter since drafts cannot import another chunk's draft module):
`R_m(G) = E_{S∼D^m}[R̂_S(G)]`. -/
noncomputable def RademacherComplexity {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) (G : Set (Z → ℝ)) (m : ℕ) : ℝ :=
  ∫ S, EmpiricalRademacherComplexity G S ∂(Measure.pi (fun _ : Fin m => D))

end FoundationsML.Regression


