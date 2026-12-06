-- Prove2me | Definitions.hex_be.hex_92.Def_Tile_Simulation_CanonicalMinimalSeed
-- name    : Tile_Simulation_CanonicalMinimalSeed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:13:18.600848+00:00
-- url     : https://prove2.me/theorems/be92a8e9-7081-4d48-b30b-820def17d240
-- title:
--   Tile.Simulation.CanonicalMinimalSeed
-- statement:
--   Minimum finite realizations are canonical.
--
--   Definition layer of module `Tile.Simulation.CanonicalMinimalSeed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/CanonicalMinimalSeed.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_4e.hex_74.Def_Tile_ATAM_FiniteWindow
import Definitions.hex_1a.hex_2b.Def_Tile_Simulation_CanonicalReseed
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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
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

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace CanonicalMinimalSeed

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- A cardinality-minimal finite realization inside a finite envelope is a
member of the supplied canonical fiber. -/
theorem minimal_realization_mem
    (fibers : CanonicalFiberFamily R slice simulator target)
    {alpha : target.State} (halpha : target.Producible alpha)
    {G : simulator.State}
    (hG : simulator.FiniteProduces simulator.seedState G)
    (hdecode : R.represented slice G.1 = alpha.1)
    (E F : Finset (Geometry.Position simulatorDim))
    (hsupport :
      G.1.support = (F : Set (Geometry.Position simulatorDim)))
    (hFE : F ⊆ E)
    (hmin :
      ∀ (H : simulator.State)
        (K : Finset (Geometry.Position simulatorDim)),
        simulator.FiniteProduces simulator.seedState H →
        R.represented slice H.1 = alpha.1 →
        H.1.support = (K : Set (Geometry.Position simulatorDim)) →
        K ⊆ E →
        F.card ≤ K.card) :
    G ∈ fibers.reps alpha := by
  classical
  -- Cofinality provides a canonical core that grows to the chosen result.
  rcases fibers.cofinal halpha (hG.toProduces simulator) hdecode with
    ⟨H, hHmem, hHG⟩
  rcases fibers.typed halpha H hHmem with ⟨hHprod, hHdecode⟩
  have hsub : Configuration.IsSubconfiguration H.1 G.1 :=
    hHG.isSubconfiguration simulator
  -- Extract the core's exact support without an extra finiteness premise.
  let K : Finset (Geometry.Position simulatorDim) :=
    F.filter (fun p => p ∈ H.1.support)
  have hKF : K ⊆ F := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hKsupport :
      H.1.support = (K : Set (Geometry.Position simulatorDim)) := by
    ext p
    simp only [Finset.mem_coe, K, Finset.mem_filter]
    constructor
    · intro hp
      have hpG : p ∈ G.1.support := hsub.support_mono hp
      rw [hsupport] at hpG
      exact ⟨hpG, hp⟩
    · exact fun hp => hp.2
  -- A finite window containing the entire support recovers the exact core.
  have hHfinite : simulator.FiniteProduces simulator.seedState H := by
    rcases simulator.finite_window K hHprod with
      ⟨fin, hfin, hfinSub, hagree⟩
    have hfinEq : fin = H := by
      apply Subtype.ext
      apply hfinSub.antisymm
      intro p tile htile
      have hpH : p ∈ H.1.support := by
        simp only [Configuration.mem_support, htile, ne_eq,
          reduceCtorEq, not_false_eq_true]
      have hpK : p ∈ K := by
        rw [hKsupport] at hpH
        exact hpH
      exact (hagree p hpK).trans htile
    rw [hfinEq] at hfin
    exact hfin
  -- Minimality and containment force equality of the finite supports.
  have hK_eq : K = F :=
    Finset.eq_of_subset_of_card_le hKF
      (hmin H K hHfinite hHdecode hKsupport (hKF.trans hFE))
  have hGH : Configuration.IsSubconfiguration G.1 H.1 := by
    intro p tile htile
    have hpG : p ∈ G.1.support := by
      simp only [Configuration.mem_support, htile, ne_eq,
        reduceCtorEq, not_false_eq_true]
    have hpH : p ∈ H.1.support := by
      rw [hKsupport, hK_eq, ← hsupport]
      exact hpG
    cases hHp : H.1 p with
    | none => exact (hpH hHp).elim
    | some value =>
        have hvalue : value = tile :=
          Configuration.value_unique (hsub p value hHp) htile
        exact congrArg some hvalue
  have hH_eq : H = G := Subtype.ext (hsub.antisymm hGH)
  rw [hH_eq] at hHmem
  exact hHmem

/-- The corresponding hereditary tail basis, obtained from the same family's
reseeding invariant at the literal minimum selected by the search. -/
def tailBasis
    (fibers : CanonicalFiberFamily R slice simulator target)
    (invariant : CanonicalReseedInvariant R slice simulator target fibers)
    {alpha : target.State} (halpha : target.Producible alpha)
    {G : simulator.State}
    (hG : simulator.FiniteProduces simulator.seedState G)
    (hdecode : R.represented slice G.1 = alpha.1)
    (E F : Finset (Geometry.Position simulatorDim))
    (hsupport :
      G.1.support = (F : Set (Geometry.Position simulatorDim)))
    (hFE : F ⊆ E)
    (hmin :
      ∀ (H : simulator.State)
        (K : Finset (Geometry.Position simulatorDim)),
        simulator.FiniteProduces simulator.seedState H →
        R.represented slice H.1 = alpha.1 →
        H.1.support = (K : Set (Geometry.Position simulatorDim)) →
        K ⊆ E →
        F.card ≤ K.card) :
    CanonicalTailBasis R slice simulator target alpha G :=
  invariant.tailBasis halpha
    (minimal_realization_mem fibers halpha hG hdecode
      E F hsupport hFE hmin)

end CanonicalMinimalSeed

end Simulation

end Tile


