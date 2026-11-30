-- Prove2me | Definitions.hex_cb.hex_68.Def_MarkovScatteringPlanar_PlanarTrace
-- name    : MarkovScatteringPlanar_PlanarTrace
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:14:12.561855+00:00
-- url     : https://prove2.me/theorems/cb68b32b-b9dc-5fea-bf63-4714a578d645
-- title:
--   Planar scattering definitions and support in PlanarTrace
-- statement:
--   Constructs the rooted word chain and defines the mean return in trace steps at a positive interior point of the interval slice.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/PlanarTrace.lean

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn
import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn
import Definitions.hex_65.hex_11.Def_MarkovScatteringPlanar_GraphRecursion
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle
import Definitions.hex_eb.hex_08.Def_MarkovScatteringPlanar_TraceKernel
import Definitions.hex_02.hex_fa.Def_MarkovScatteringPlanar_WordChain
import Definitions.hex_59.hex_ca.Def_MarkovScatteringPlanar_WordGeometry
import Definitions.hex_45.hex_af.Def_MarkovScatteringPlanar_WordPlanarTrees

/-!
# The planar cubic tree formula from first-return probabilities

There are `m = n - 2` gap labels for `n` external legs. The left side of the main
theorem takes the first moment of the first-return distribution of the traced word
kernel. The right side enumerates independently defined planar binary trees, with
one reciprocal interval slack for each internal channel.
-/

namespace MarkovScattering

open WordChain WordGeometry FiniteReturn

noncomputable section

variable {m : ℕ}

def wordModel (hm : 0 < m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ C) : RootedChain (State m) where
  P := kernel D C
  mass := WordChain.mass D C
  root := root hm
  nonneg := kernel_nonneg D C hp.1 (fun S hS hs => (hp.2 S hS hs).le) hu
  rowSum := kernel_sum D C
  positive := mass_pos D C hp
  stationary := mass_stationary D C hp.1.ne' (fun S hS hs => (hp.2 S hS hs).ne')
  toRoot := reaches_root D C hp hm

/-- Take actual first-hit transitions between visible words and count their steps
until the next empty word. -/
def wordTraceReturn (hm : 0 < m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ C) : ℝ :=
  let M := wordModel hm D C hp hu
  expectedFirstReturn (M.traceKernel (window hm)) ⟨root hm, root_mem_window hm⟩

def planarReturn (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hy : ∑ a, y a = scale c) (hi : InInterior c y) : ℝ :=
  wordTraceReturn (by omega) (slack c y) (scale c) (positiveSlacks c y hm hc hi)
    (fun S _ _ => slack_upper_of_region c y hm (fun I hI => (hc I hI).le) hy hi.inRegion S)

end
end MarkovScattering


