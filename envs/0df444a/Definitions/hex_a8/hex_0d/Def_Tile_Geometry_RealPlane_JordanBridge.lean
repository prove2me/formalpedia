-- Prove2me | Definitions.hex_a8.hex_0d.Def_Tile_Geometry_RealPlane_JordanBridge
-- name    : Tile_Geometry_RealPlane_JordanBridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:32:38.828688+00:00
-- url     : https://prove2.me/theorems/a80d0f6f-5268-41ea-9d0b-0f40e3c8b177
-- title:
--   Tile.Geometry.RealPlane.JordanBridge
-- statement:
--   Jordan bridge for the product real plane.
--
--   Definition layer of module `Tile.Geometry.RealPlane.JordanBridge` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission. Uses the Jordan-curve development of Álvaro Begué (`schoenflies-lean`, Apache-2.0), imported from its public `Def_Schoenflies_*` bundles.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/RealPlane/JordanBridge.lean

import Definitions.hex_a5.hex_a7.Def_Schoenflies_SquareCycle
import Definitions.hex_17.hex_e4.Def_Schoenflies_Concatenate
import Definitions.hex_b5.hex_ae.Def_Schoenflies_Subarc
import Definitions.hex_26.hex_ae.Def_Schoenflies_Topology
import Definitions.hex_e8.hex_1c.Def_Schoenflies_Polygonal
import Definitions.hex_39.hex_b4.Def_Schoenflies_Strip
import Definitions.hex_d8.hex_7c.Def_Schoenflies_StripLocal
import Definitions.hex_a8.hex_bd.Def_Schoenflies_CrosscutCells
import Definitions.hex_24.hex_3d.Def_Schoenflies_TwoArcs
import Definitions.hex_b3.hex_c5.Def_Schoenflies_Realization
import Definitions.hex_fe.hex_62.Def_Schoenflies_Jordan
import Definitions.hex_21.hex_78.Def_Tile_Geometry_RealPlane_PolyPath
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Homeomorph.Lemmas

namespace Tile

namespace Geometry

namespace RealPlane

open Function Set Topology unitInterval

/-- The canonical continuous linear equivalence

`(x,y) ↦ !₂[x,y]`.

It first identifies the pair with `Fin 2 → ℝ`, then equips that function with the `L²`
norm used by `EuclideanSpace`. -/
noncomputable def toJordanLinear : Plane ≃L[ℝ] Schoenflies.Plane :=
  (ContinuousLinearEquiv.piFinTwo ℝ (fun _ : Fin 2 => ℝ)).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

/-- The homeomorphism underlying `toJordanLinear`. -/
noncomputable def toJordan : Plane ≃ₜ Schoenflies.Plane :=
  toJordanLinear.toHomeomorph

end RealPlane

end Geometry

end Tile


