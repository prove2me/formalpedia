-- Prove2me | Definitions.hex_1f.hex_c4.Def_Tile_Construction_Passes_Fup_G4Length
-- name    : Tile_Construction_Passes_Fup_G4Length
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:50:57.71728+00:00
-- url     : https://prove2.me/theorems/1fc4efa4-111a-4352-b5cc-2724814bc8d3
-- title:
--   Tile.Construction.Passes.Fup.G4Length
-- statement:
--   G4-c: the number of pass-`0` templates from the piece lengths.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.G4Length` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4Length.lean

import Definitions.hex_05.hex_35.Def_Tile_Construction_Passes_Fup_IdentityTiles
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Length

open Tile.Construction.Passes.Lift.Lift1J (Parity stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR)

open Tile.Construction.Passes.Fup.TypedFamily (templatesP templates0 stationTiles routeTiles tileBitDep)

open Tile.Construction.Passes.Fup.IdentityTiles (idStationTiles stationTiles_eq)

theorem stationTiles_length (p : Parity) (b : Bool) : (stationTiles p b).length =
    (stationL p b b).length := by
  unfold stationTiles
  rw [List.length_map]

/-- **The length of the pass-`0` templates of parity `p`**, as a sum of piece lengths (no
evaluation). -/
theorem templatesP_length (p : Parity) :
    (templatesP p).length = (stationL p false false).length +
      ((stationTiles p true).filter tileBitDep).length + (routeTiles p).length := by
  unfold templatesP
  rw [List.length_map, List.length_append, List.length_append, stationTiles_length]

theorem stationL_length_even : (stationL .even false false).length = 142 := by decide +kernel

theorem stationL_length_odd : (stationL .odd false false).length = 146 := by decide +kernel

/-- Station `1`'s bit-dependent tiles at the identity transition, even parity. -/
theorem idBitDep_length_even : ((idStationTiles .even true).filter tileBitDep).length = 66 := by
  decide +kernel

/-- Station `1`'s bit-dependent tiles at the identity transition, odd parity. -/
theorem idBitDep_length_odd : ((idStationTiles .odd true).filter tileBitDep).length = 72 := by
  decide +kernel

/-- Station `1`'s tiles kept by `templatesP` (a bit-dependent label), even parity. -/
theorem stationBitDep_length_even : ((stationTiles .even true).filter tileBitDep).length = 66 := by
  rw [stationTiles_eq]
  exact idBitDep_length_even

/-- Station `1`'s tiles kept by `templatesP` (a bit-dependent label), odd parity. -/
theorem stationBitDep_length_odd : ((stationTiles .odd true).filter tileBitDep).length = 72 := by
  rw [stationTiles_eq]
  exact idBitDep_length_odd

theorem routeMoves_length : (TR ++ LoR true ++ WR ++ LoR false ++ HR).length = 225 := by
    decide +kernel

theorem routeTiles_length (p : Parity) : (routeTiles p).length = 225 := by
  unfold routeTiles
  rw [List.length_map]
  exact routeMoves_length

/-- **G4-c: the number of pass-`0` templates**, `433 + 443 = 876`, from the piece lengths. -/
theorem templates0_length : templates0.length = 876 := by
  have he := templatesP_length .even
  have ho := templatesP_length .odd
  have h1 := stationL_length_even
  have h2 := stationL_length_odd
  have h3 := stationBitDep_length_even
  have h4 := stationBitDep_length_odd
  have h5 := routeTiles_length .even
  have h6 := routeTiles_length .odd
  show (templatesP .even ++ templatesP .odd).length = 876
  rw [List.length_append]
  omega

end Tile.Construction.Passes.Fup.G4Length


