-- Prove2me | Definitions.hex_f5.hex_2f.Def_CVQKD_Discrete_Abort_Flagged
-- name    : CVQKD_Discrete_Abort_Flagged
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:29:38.166571+00:00
-- url     : https://prove2.me/theorems/f52ff0f4-ecbb-5787-9558-eeff486e7d2d
-- title:
--   CVQKD definitions for Discrete / Abort / Flagged
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Abort.Flagged` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `idealOutput`, `realOutput` (2 declarations in total).
--
--   Mathematically, these definitions belong to the flagged real-versus-ideal protocol outputs incorporating abort branches and verification tags layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Abort.Flagged` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Abort/Flagged.lean#L29-L37

import Definitions.hex_04.hex_f9.Def_CVQKD_Discrete_Abort_Refusal
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}

variable (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

variable {Z A : Type*} [Fintype Z] [Fintype A]
  (B : FiniteClassicalKernel X ((Z × Z) × J)) (L : FiniteClassicalKernel X A)
  (p : F → ℝ) (h : F → Z → Key) (f : X → HermitianTC E) (ν : Measure X)

/-- The two keys are the hashes of the actual guesses. The sum type
distinguishes rejection, with its own public transcript, from acceptance. -/
def realOutput : HermitianTC (Blocks (A ⊕ ((F × Key × Key) × J)) E) :=
  withAbort (L.mapDensity f ν) fun i =>
    publicJointBlocks p h (fun ab => B.mapDensity f ν (ab,i.2)) i.1

def idealOutput : HermitianTC (Blocks (A ⊕ ((F × Key × Key) × J)) E) :=
  withAbort (L.mapDensity f ν) fun i =>
    publicJointIdealBlocks p h (fun ab => B.mapDensity f ν (ab,i.2)) i.1

end CVQKD.Discrete


