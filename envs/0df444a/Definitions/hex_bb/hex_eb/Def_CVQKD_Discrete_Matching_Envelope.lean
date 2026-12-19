-- Prove2me | Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
-- name    : CVQKD_Discrete_Matching_Envelope
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:15:44.260714+00:00
-- url     : https://prove2.me/theorems/bbebb384-8408-56d8-94b3-45a877e83448
-- title:
--   CVQKD definitions for Discrete / Matching / Envelope
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Matching.Envelope` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `CellBound`, `cellOutput`, `cellWeight`, `cell_measurable` (4 declarations in total).
--
--   Mathematically, these definitions belong to the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Matching.Envelope` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/Envelope.lean#L19-L35

import Definitions.hex_82.hex_10.Def_CVQKD_Discrete_Matching_Cells
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]

def cellWeight (hn : 4 ∣ n) (z : RawTargets n) (c : Announcement n q) (y : Outcome n) : ℝ :=
  if announce n hn q z y = c then 1 else 0

theorem cell_measurable (hn : 4 ∣ n) (z : RawTargets n) (c : Announcement n q) :
    Measurable (cellWeight hn z c) :=
  Measurable.ite ((measurableSet_singleton c).preimage (measurable_announce _ _ _ _))
    measurable_const measurable_const

def cellOutput (hn : 4 ∣ n) (f : Sample n m → HermitianTC E)
    (z : RawTargets n) (c : Announcement n q) :=
  densityIntegral (fun x => cellWeight hn z c x.1 • f x) (sampleMeasure n m)

/-- The reference is independent of Bob's private raw target. No decoder,
syndrome, verification or final hash appears in this condition. -/
def CellBound (hn : 4 ∣ n) (q : Quantization) (f : Sample n m → HermitianTC E) (A : ℝ) :=
  ∃ S : Announcement n q → HermitianTC E, (∀ c, Positive (S c)) ∧
    (∑ c, realTrace (S c)) ≤ 1 ∧ ∀ z c, operator (cellOutput hn f z c) ≤ A • operator (S c)

end CVQKD.Discrete


