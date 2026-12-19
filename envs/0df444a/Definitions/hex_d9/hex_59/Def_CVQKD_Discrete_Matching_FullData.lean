-- Prove2me | Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
-- name    : CVQKD_Discrete_Matching_FullData
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:04.769581+00:00
-- url     : https://prove2.me/theorems/d959acb2-083f-55c6-8536-0cbe70afffd1
-- title:
--   CVQKD definitions for Discrete / Matching / FullData
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Matching.FullData` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `fullData`, `fullData_positive`, `scoreEvent` (3 declarations in total).
--
--   Mathematically, these definitions belong to the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Matching.FullData` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/FullData.lean#L19-L27

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (C : Constellation m) (M : Mixing m) (N : BlockChannel n E)

/-- Physical field before all testing and reconciliation, with the Bob
volume factor in sampleMeasure. -/
def fullData (z : Sample n m) := (Real.pi^n) • prepareMeasure C N z.2 z.1

theorem fullData_positive (z : Sample n m) : Positive (fullData C N z) :=
  (prepareMeasure_positive C N _ _).smul (by positivity)

def scoreEvent {l : ℕ} (T : ScoreTest n m l) : Set (Sample n m) :=
  {z | z.1 ∈ T.accepted z.2}

end CVQKD.Discrete


