-- Prove2me | Definitions.hex_54.hex_49.Def_Tile_Construction_Platform_ExecutableScale_grp
-- name    : Tile_Construction_Platform_ExecutableScale_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:25:48.145726+00:00
-- url     : https://prove2.me/theorems/5449558c-2515-4f15-ac68-d72f33e7153e
-- title:
--   Platform.ExecutableScale and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Platform.Glue`, `Tile.Construction.Platform.ExecutableScale`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Platform/Glue.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Platform/ExecutableScale.lean

import Definitions.hex_2f.hex_cb.Def_Tile_Simulation_CanonicalTarget
import Definitions.hex_b2.hex_77.Def_Tile_Construction_Model_Scale
import Mathlib.Data.Nat.Basic
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

-- source: Tile.Construction.Platform.Glue
section

set_option autoImplicit false

namespace Tile.Construction.Platform.TileNumbering

open Tile.ATAM

/-- Unit-strength standard glue physics used by the R5 construction. -/
def glue : GluePhysics String where
  strength := fun _ => 1

end Tile.Construction.Platform.TileNumbering



end

-- source: Tile.Construction.Platform.ExecutableScale
section

set_option autoImplicit false

namespace Tile.Construction.Platform.ExecutableScale

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Model.Scale.maxCounter

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch

attribute [local irreducible] Tile.Construction.Model.Scale.scaleR5

/-- The predecessor of the existing native positive block scale. -/
def scalePred (code : CanonicalTargetCode 2) : ℕ :=
  Tile.Construction.Model.Scale.scaleR5 code.tiles.length - 1

end Tile.Construction.Platform.ExecutableScale



end


