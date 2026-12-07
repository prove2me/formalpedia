-- Prove2me | Definitions.hex_b4.hex_23.Def_wcc_connD
-- name    : wcc_connD
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-06T12:48:32.046728+00:00
-- url     : https://prove2.me/theorems/b423189f-fe35-5708-9111-f0e564d84d08
-- title:
--   Covariant derivative of the Jacobian along a slice
-- statement:
--   For a Lorentzian manifold with chart Christoffel symbols $\Gamma^A{}_{BC}$, an embedding $\iota:\mathbb{R}^3\to\mathbb{R}^4$ with Jacobian $J^A{}_a=\partial_a\iota^A$, the covariant derivative of the Jacobian along the slice is
--   $$D_a J^A{}_b(x)=\partial_a J^A{}_b(x)+\sum_{C,D}\Gamma^A{}_{CD}(\iota x)\,J^C{}_a(x)\,J^D{}_b(x).$$
--   `connDMat` assembles these entries into a $4\times 3$ matrix.  The bundle only introduces the two definitions and their types; the symmetry and metric-compatibility lemmas are separate platform theorems.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open scoped Matrix
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The covariant derivative of the Jacobian along the slice: the slice derivative of the
Jacobian plus the ambient Christoffel correction. -/
noncomputable def connD (g : MetricField) (ι : Coords3 → Coords) (c a : Fin 3) (A : Fin 4)
    (x : Coords3) : ℝ :=
  pd3 c (fun y => jac34 ι y A a) x
    + ∑ C : Fin 4, ∑ D : Fin 4, christoffel g A C D (ι x) * jac34 ι x C c * jac34 ι x D a

/-- The covariant derivative of the Jacobian along the slice, as a `4 × 3` matrix. -/
noncomputable def connDMat (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun A a => connD g ι c a A x

end WeakCosmicCensorship


