-- Prove2me | Definitions.hex_98.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeBounds
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeBounds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T10:46:07.673894+00:00
-- url     : https://prove2.me/theorems/983ad852-2eb8-40c9-98dc-e3f08693b3d2
-- title:
--   Lattice Bounds
-- statement:
--   Definitions and structural lemmas for Lattice Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeBounds.lean

import Mathlib
import Definitions.hex_d0.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NormalRepresentationLattice
import Definitions.hex_0a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZpowMulMemPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.IndefiniteRowSideFullHecke.NormalRepresentationLattice
namespace GlobalTheory.LatClass
variable {k : Type} [Field k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
  {ϖ : kˣ} {ψ : AddChar k Circle} {ν : Measure k}
end GlobalTheory.LatClass


