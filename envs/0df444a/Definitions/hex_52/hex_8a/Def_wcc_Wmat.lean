-- Prove2me | Definitions.hex_52.hex_8a.Def_wcc_Wmat
-- name    : wcc_Wmat
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-06T18:38:26.60239+00:00
-- url     : https://prove2.me/theorems/528ac44a-2957-5a62-9fa6-feef81d483e1
-- title:
--   Covariant-derivative connection matrix of a slice
-- statement:
--   For a Lorentzian chart metric $g$, an embedding $\iota:\mathbb{R}^3\to M$ and a slice direction $c$, the matrix $W_c$ has entries $(W_c)^F{}_A=\sum_E \Gamma^F{}_{EA}(\iota(x))\,\partial_c\iota^E$. It is the matrix form of the ambient Christoffel correction that appears in the covariant derivative of the Jacobian along the slice, so that $D_c\partial_a\iota = \partial_c\partial_a\iota + W_c\,\partial_a\iota$.
-- source:
--   R. M. Wald, General Relativity (1984), ch. 3.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set Filter Topology StrongCosmicCensorship
open scoped Matrix

namespace WeakCosmicCensorship

/-- The covariant-derivative connection matrix of the slice: in row `F`, column `A`, the ambient
Christoffel symbol `Γ^F{}_{EA}` contracted with the `c`-th Jacobian column. -/
noncomputable def Wmat (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun F A => ∑ E : Fin 4, christoffel g F E A (ι x) * jac34 ι x E c

end WeakCosmicCensorship


