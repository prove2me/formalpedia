-- Prove2me | Definitions.hex_a8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteTwistedInvariantLattice
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteTwistedInvariantLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:57:19.320804+00:00
-- url     : https://prove2.me/theorems/a80193ee-f6f0-5b95-9589-c53407a298bd
-- title:
--   Is Adic Complete Twisted Invariant Lattice
-- statement:
--   Definitions and structural lemmas for Is Adic Complete Twisted Invariant Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BK
open PowerSeries Filter Topology
section Lim
variable {K : Type} [NormedField K]
end Lim
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K]
variable [CompleteSpace K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
namespace BKDat
variable (D : BKDat O K l e a ι η H)
end BKDat
end GlobalTheory.BK


