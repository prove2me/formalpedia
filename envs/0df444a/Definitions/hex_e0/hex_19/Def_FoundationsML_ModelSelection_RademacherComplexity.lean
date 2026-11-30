-- Prove2me | Definitions.hex_e0.hex_19.Def_FoundationsML_ModelSelection_RademacherComplexity
-- name    : FoundationsML_ModelSelection_RademacherComplexity
-- status  : Definition
-- author  : @mikedeng1
-- created : 2026-09-19T21:17:59.709887+00:00
-- url     : https://prove2.me/theorems/e0198a55-2aed-4dd3-99b2-cc7b78a5fb85
-- title:
--   (Average) Rademacher complexity (Definition 3.2)
-- statement:
--   **Definition 3.2 (Rademacher complexity), p. 31, PDF p. 48.** For any integer $m\ge1$, the
--   Rademacher complexity of $G$ is $R_m(G) = \mathbb E_{S\sim D^m}[\hat R_S(G)]$. Restated
--   locally in this chunk's `ModelSelection` namespace; this is the `R_m(H_k)` appearing in
--   Theorem 4.2's SRM penalty term.
--
--   **Formalization Note.** `RademacherComplexity D G m` is the Bochner integral of
--   `EmpiricalRademacherComplexity G` over the product-measure space
--   `(Fin m → Z, Measure.pi (fun _ => D))`.
-- source:
--   Mohri, Rostamizadeh & Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 31, Definition 3.2 (PDF p. 48)

import Mathlib
import Definitions.hex_c7.hex_68.Def_FoundationsML_ModelSelection_EmpiricalRademacherComplexity

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The (average) Rademacher complexity of a family `G` of functions `Z → ℝ`, for samples of
size `m` drawn i.i.d. from a distribution `D` on `Z` (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., MIT Press 2018, Definition 3.2, p. 31, PDF p. 48,
restated locally for this chapter since drafts cannot import another chunk's draft module):
`R_m(G) = E_{S∼D^m}[R̂_S(G)]`, the expectation of the empirical Rademacher complexity over an
i.i.d. sample of size `m`. -/
noncomputable def RademacherComplexity {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) (G : Set (Z → ℝ)) (m : ℕ) : ℝ :=
  ∫ S, EmpiricalRademacherComplexity G S ∂(Measure.pi (fun _ : Fin m => D))

end FoundationsML.ModelSelection


