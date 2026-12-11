-- Prove2me | Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
-- name    : SingularityLab_C2Context_Geometry_C2ExampleDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:03:59.655931+00:00
-- url     : https://prove2.me/theorems/97fbb98f-ee21-558c-af65-08a5e3d4f338
-- title:
--   Four-dimensional coordinate space and standard basis vectors
-- statement:
--   The real coordinate space is $E_4=\{0,1,2,3\}\to\mathbb R$. Its standard coordinate vector $e_i$ has value $1$ in coordinate $i$ and $0$ in every other coordinate.
--
--   These coordinate definitions provide a common finite-dimensional model for the retained chart constructions.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2ExampleDefs.lean, retained declarations within lines 31–35. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2ExampleDefs.lean#L31-L35. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs




set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace StrictC2

open ContinuousLinearMap Filter Topology Set Asymptotics

/-- The four-dimensional coordinate space. -/
abbrev E4 := Fin 4 → ℝ

/-- Standard basis vector. -/
def ev (i : Fin 4) : E4 := Pi.single i 1

























































end StrictC2

end SingularityLab.Geometry


