-- Prove2me | Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:36.933442+00:00
-- url     : https://prove2.me/theorems/40f5e12d-dc9b-592b-8d20-1a8a21c5dc57
-- title:
--   Continuous At Inv Of Det
-- statement:
--   Definitions and structural lemmas for Continuous At Inv Of Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/ContinuousAtInvOfDet.lean

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology Set
open scoped ENNReal
noncomputable section
namespace PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
section Cut
variable (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μR : Measure (Mt k r)) (K : ℕ → Set (Mt k r))
def nInv (a : Mt k r) (y : PairSp k r) : Mt k r := (stabAct g (Matrix.of a)⁻¹ y).1.2
def Phi (m : ℕ) (y : PairSp k r) : ℝ≥0∞ := μR {a | nInv g a y ∈ K m}
def Eset (m : ℕ) : Set (PairSp k r) := {y | Phi g μR K m y ≠ 0 ∧ ∀ j < m, Phi g μR K j y = 0}
def theta (y : PairSp k r) : ℝ≥0∞ :=
  ∑' m, (Eset g μR K m).indicator (fun y => (K m).indicator 1 y.1.2 * (Phi g μR K m y)⁻¹) y
variable {g μR K}
end Cut
end PI.AmpOrbQuot


