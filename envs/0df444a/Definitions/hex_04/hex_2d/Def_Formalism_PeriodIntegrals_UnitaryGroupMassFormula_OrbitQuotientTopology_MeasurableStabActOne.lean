-- Prove2me | Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:24:54.883426+00:00
-- url     : https://prove2.me/theorems/042d7409-1c90-54f5-8fbc-c04a9f72c546
-- title:
--   Measurable Stab Act One
-- statement:
--   Definitions and structural lemmas for Measurable Stab Act One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/MeasurableStabActOne.lean

import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology
open scoped ENNReal
noncomputable section
namespace PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
instance instBorelMt2 : BorelSpace (Mt k r × Mt k r) := Prod.borelSpace
instance instBorelPair : BorelSpace (PairSp k r) := Prod.borelSpace
instance instBorelMtPair : BorelSpace (Mt k r × PairSp k r) := Prod.borelSpace
def minv (x : Mt k r) : Mt k r := fun i j => (Matrix.of x)⁻¹ i j
def NS (k r : ℕ) : Set (Mt k r) := {x | Matrix.of x ∈ Nset k r}
end PI.AmpOrbQuot


