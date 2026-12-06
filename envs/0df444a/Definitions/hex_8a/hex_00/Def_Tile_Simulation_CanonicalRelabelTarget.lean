-- Prove2me | Definitions.hex_8a.hex_00.Def_Tile_Simulation_CanonicalRelabelTarget
-- name    : Tile_Simulation_CanonicalRelabelTarget
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:35:56.801555+00:00
-- url     : https://prove2.me/theorems/8a00f1ee-9c9b-43fc-b96d-ab77a48d7eb5
-- title:
--   Tile.Simulation.CanonicalRelabelTarget
-- statement:
--   Transporting canonical tail bases along a target relabeling.
--
--   Definition layer of module `Tile.Simulation.CanonicalRelabelTarget` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/CanonicalRelabelTarget.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_69.hex_07.Def_Tile_Simulation_RelabelTarget
import Definitions.hex_d1.hex_c3.Def_Tile_Simulation_FiniteSeedLift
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Tile

namespace Simulation

open ATAM

universe u u₁ u₂ v w₁ w₂

section Basis

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabelA : Type w₁} {TargetLabelB : Type w₂}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabelA]
  [DecidableEq TargetLabelB]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabelA))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {targetA : System targetDim TargetLabelA}
  {targetB : System targetDim TargetLabelB}

omit [DecidableEq SimulatorLabel] in
/-- A relabeled-target production from the relabeled root pulls back to the
original root and the inverse image of the endpoint. -/
theorem produces_relabelState_symm
    (rho : SystemRelabeling targetA targetB) {alpha : targetA.State}
    {beta : targetB.State} (h : targetB.Produces (rho.relabelState alpha) beta) :
    targetA.Produces alpha (rho.symm.relabelState beta) := by
  have hback := rho.symm.produces_relabelState h
  rwa [rho.symm_relabelState_relabelState] at hback

omit [DecidableEq SimulatorLabel] in
/-- A relabeled decoding equation converts to an original decoding equation
at the inverse image, by injectivity of the checked relabeling on the
inventory-legal represented images. -/
theorem represented_relabelTarget_eq_iff
    (rho : SystemRelabeling targetA targetB) (hrange : R.RangeIn targetA.tileSet)
    (config : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel)))
    (beta : targetB.State) :
    (R.relabelTarget rho.checkedTile).represented slice config = beta.1 ↔
      R.represented slice config = (rho.symm.relabelState beta).1 := by
  rw [represented_relabelTarget rho hrange config]
  constructor
  · intro h
    have himage := congrArg rho.symm.relabelAssembly h
    rw [rho.symm_relabelAssembly_relabelAssembly
      (usesOnly_represented_of_rangeIn hrange config)] at himage
    exact himage
  · intro h
    rw [h]
    exact congrArg Subtype.val (rho.relabelState_symm_relabelState beta)

/-- **Canonical tail bases transport along a target relabeling.**  The
simulator seed, the representative family, and every reachability fact are
reused verbatim; only the target index and the decoding equations move. -/
def CanonicalTailBasis.relabelTarget
    (rho : SystemRelabeling targetA targetB) (hrange : R.RangeIn targetA.tileSet)
    {alpha : targetA.State} {source : simulator.State}
    (basis : CanonicalTailBasis R slice simulator targetA alpha source) :
    CanonicalTailBasis (R.relabelTarget rho.checkedTile) slice simulator targetB
      (rho.relabelState alpha) source where
  source_producible := basis.source_producible
  source_decodes :=
    (represented_relabelTarget_eq_iff rho hrange source.1 _).mpr
      (by rw [rho.symm_relabelState_relabelState]; exact basis.source_decodes)
  reps := fun beta => basis.reps (rho.symm.relabelState beta)
  root_mem := by
    show source ∈ basis.reps (rho.symm.relabelState (rho.relabelState alpha))
    rw [rho.symm_relabelState_relabelState]
    exact basis.root_mem
  typed := by
    intro beta hbeta state hstate
    obtain ⟨hproduces, hdecode⟩ :=
      basis.typed (produces_relabelState_symm rho hbeta) state hstate
    exact ⟨hproduces, (represented_relabelTarget_eq_iff rho hrange state.1 beta).mpr hdecode⟩
  forward := by
    intro beta gamma hbeta hgamma state hstate
    exact basis.forward (produces_relabelState_symm rho hbeta)
      (rho.symm.produces_relabelState hgamma) state hstate
  cofinal := by
    intro beta realization hbeta hreal hdecode
    exact basis.cofinal (produces_relabelState_symm rho hbeta) hreal
      ((represented_relabelTarget_eq_iff rho hrange realization.1 beta).mp hdecode)

end Basis

section Package

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel} {temperature : ℕ}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}

/-- **Canonical pointwise simulations transport along a target relabeling.**
The ordinary package moves by `PointwiseSimulation.relabelTarget`; every
producible relabeled-target state is the image of a producible original
state, whose canonical tail basis transports. -/
def CanonicalPointwiseSimulation.relabelTarget
    {targetA : PackedSystem.{u₁} targetDim} {targetB : PackedSystem.{u₂} targetDim}
    (cp : CanonicalPointwiseSimulation platform temperature slice targetA)
    (rho : SystemRelabeling targetA.system targetB.system)
    (hrange : cp.pointwise.representation.RangeIn targetA.system.tileSet) :
    CanonicalPointwiseSimulation platform temperature slice targetB where
  pointwise := cp.pointwise.relabelTarget rho hrange
  canonicalTail := by
    intro alphaB halphaB
    obtain ⟨⟨source, basis⟩⟩ := cp.canonicalTail (rho.symm.relabelState alphaB)
      (rho.symm.producible_relabelState halphaB)
    have h := basis.relabelTarget rho hrange
    rw [rho.relabelState_symm_relabelState] at h
    exact ⟨⟨source, h⟩⟩

end Package

end Simulation

end Tile


