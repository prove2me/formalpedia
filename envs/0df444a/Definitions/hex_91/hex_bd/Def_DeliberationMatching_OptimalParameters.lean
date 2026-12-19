-- Prove2me | Definitions.hex_91.hex_bd.Def_DeliberationMatching_OptimalParameters
-- name    : DeliberationMatching_OptimalParameters
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:19.64551+00:00
-- url     : https://prove2.me/theorems/91bd620f-9773-5bc1-9f3d-f3c01d7019d9
-- title:
--   The parameters $\lambda^*=(3-\sqrt3)/2$ and $w^*=\sqrt3-1$
-- statement:
--   $\lambda^*=(3-\sqrt3)/2\approx0.634$ and $w^*=\sqrt3-1\approx0.732$, the parameters fixed in Section 5.5 for the distortion-3 bound and used by the sampling algorithm of Section 6.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 5.5, p. 20 (PDF 22)

import Mathlib

set_option autoImplicit false

namespace DeliberationMatching

/-- `λ* = (3 − √3) / 2 ≈ 0.634`.

arXiv:2511.00986v2, Section 5.5, p. 20 (PDF 22): "we fix λ∗ = (3 − √3)/2 ≈ 0.634 and
w∗ = √3 − 1 ≈ 0.732". -/
noncomputable def lamStar : ℝ := (3 - Real.sqrt 3) / 2

/-- `w* = √3 − 1 ≈ 0.732`.

arXiv:2511.00986v2, Section 5.5, p. 20 (PDF 22). -/
noncomputable def wStar : ℝ := Real.sqrt 3 - 1

end DeliberationMatching


