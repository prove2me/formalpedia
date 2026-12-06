-- Prove2me | Definitions.hex_aa.hex_c6.Def_Tile_Construction_Passes_Fup_StepG
-- name    : Tile_Construction_Passes_Fup_StepG
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:57:21.659513+00:00
-- url     : https://prove2.me/theorems/aac61bb9-899c-41b8-91d2-15d639394096
-- title:
--   Tile.Construction.Passes.Fup.StepG
-- statement:
--   The receivers of a pass-`0` face, from the generator.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.StepG` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/StepG.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_be.hex_cf.Def_Tile_Construction_Passes_Fup_Base_grp
import Aesop.Search.Queue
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
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StepG

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lft1Control (written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag tag' Ent ents relabel inLab recvTile)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR tagR EntR allE inLabR recvR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL dirFL)

/-- The parity of a reader label. -/
def rdrPar : FLab → Option Parity
  | .inl (.rdr p _ _) => some p
  | _ => none

/-- A reset label (the station's output to its return route). -/
def isResetL : FLab → Bool
  | .inl (.rdr _ _ .reset) => true
  | _ => false

/-- No station tile receives a reset label (one check per station). -/
def noResetInB (p : Parity) (b : Bool) : Bool :=
  (ents p b (written idS b)).all fun g => !isResetL (stL p b (inLab g))

end Tile.Construction.Passes.Fup.StepG


