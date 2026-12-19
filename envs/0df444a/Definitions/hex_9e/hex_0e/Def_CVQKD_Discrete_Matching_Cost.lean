-- Prove2me | Definitions.hex_9e.hex_0e.Def_CVQKD_Discrete_Matching_Cost
-- name    : CVQKD_Discrete_Matching_Cost
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:17:59.101109+00:00
-- url     : https://prove2.me/theorems/9e0e985f-1412-5cff-bd10-9bd27cb2c540
-- title:
--   CVQKD definitions for Discrete / Matching / Cost
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Matching.Cost` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `cellCost`, `cellCost_nonempty`, `cellCosts` (3 declarations in total).
--
--   Mathematically, these definitions belong to the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Matching.Cost` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/Cost.lean#L18-L35

import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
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

/-- Comparison on the full honest record before any decoding or release
of the syndrome. The reference condition is checked on Bob's actual cells. -/
def cellCosts (hn : 4 ∣ n) (q : Quantization) (g : Sample n m → HermitianTC E) (A : ℝ) :
    Set ℝ :=
  {d | ∃ f : Sample n m → HermitianTC E, Integrable f (sampleMeasure n m) ∧
    (∀ᵐ x ∂sampleMeasure n m, Positive (f x)) ∧
    (∫ x, realTrace (f x) ∂sampleMeasure n m) ≤ 1 ∧ CellBound hn q f A ∧
    d = ∫ x, ‖g x - f x‖ ∂sampleMeasure n m}

def cellCost (hn : 4 ∣ n) (q : Quantization) (g : Sample n m → HermitianTC E) (A : ℝ) :=
  sInf (cellCosts hn q g A)

theorem cellCost_nonempty (hn : 4 ∣ n) (q : Quantization) (g : Sample n m → HermitianTC E)
    (A : ℝ) : (cellCosts hn q g A).Nonempty := by
  refine ⟨_,fun _ => 0,integrable_zero _ _ _,Eventually.of_forall (fun _ => positive_zero),
    by simp,⟨fun _ => 0,fun _ => positive_zero,by simp,?_⟩,rfl⟩
  intro z c
  simp [cellOutput]

end CVQKD.Discrete


