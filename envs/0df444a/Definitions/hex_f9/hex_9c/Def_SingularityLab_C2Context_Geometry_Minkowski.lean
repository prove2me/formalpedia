-- Prove2me | Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
-- name    : SingularityLab_C2Context_Geometry_Minkowski
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:03:17.584297+00:00
-- url     : https://prove2.me/theorems/f99c85ca-36fa-5b56-b7b2-12d420000fb2
-- title:
--   The real four-dimensional coordinate model and basis vectors
-- statement:
--   The coordinate model is $E_4=\{0,1,2,3\}\to\mathbb R$, with its real normed-vector-space structure. Its standard vector $e_i$ is $1$ in coordinate $i$ and $0$ elsewhere. The included dimension identity proves that its real vector-space dimension equals four.
--
--   The retained declarations here supply the coordinate type, basis vectors and dimension to the surrounding geometric interfaces.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/Minkowski.lean, retained declarations within lines 29–91. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/Minkowski.lean#L29-L91. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.Minkowski

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE LorentzMetric

/-- Model space `ℝ⁴`. -/
abbrev E4 := Fin 4 → ℝ























theorem finrank_E4 : Module.finrank ℝ E4 = 4 := by simp

/-- Unit basis vectors. -/
def ev (a : Fin 4) : E4 := Pi.single a 1































































































































end SingularityLab.Geometry.Minkowski


