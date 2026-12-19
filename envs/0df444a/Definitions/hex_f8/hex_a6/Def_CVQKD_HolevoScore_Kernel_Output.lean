-- Prove2me | Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
-- name    : CVQKD_HolevoScore_Kernel_Output
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:06.146913+00:00
-- url     : https://prove2.me/theorems/f8a6801f-a7d0-5418-86a7-72c15be05829
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Kernel / Output
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Kernel.Output` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Literal finite classical outputs under the stipulated ideal authenticated delivery of the protocol messages. The accept flag and absent keys are explicit; the ideal retains the exact stage-specific abort transcript and Eve blocks. This is an output-state model, not an arbitrary interactive-resource theorem. Specifically, it provides `AcceptedKeyLabel`, `KeyOutputLabel`, `actualAcceptedKeyState`, `actualFlaggedKeyState`, `actualFlagged_distance_eq_accepted`, `actualKeyBlocks`, `actualOutputMismatchMass`, `idealAcceptedKeyState`, `idealFlaggedKeyState`, `idealKeyBlocks` (10 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Kernel.Output` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Output.lean#L25-L119

import Definitions.hex_c5.hex_fe.Def_CVQKD_HolevoScore_Kernel_Abort
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Literal finite classical outputs under the stipulated ideal authenticated
delivery of the protocol messages. The accept flag and absent keys are explicit;
the ideal retains the exact stage-specific abort transcript and Eve blocks.
This is an output-state model, not an arbitrary interactive-resource theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

abbrev AcceptedKeyLabel (F K : Type*) :=
  (F × (K × K)) × P.PublicTranscript

abbrev KeyOutputLabel (F K : Type*) :=
  P.AbortTranscript ⊕ P.AcceptedKeyLabel F K

/-- Alice hashes her actual decoded guess, Bob hashes his fresh raw target,
and both use the same independent public PA seed. All public messages remain. -/
def actualKeyBlocks (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : P.AcceptedKeyLabel F K → HermitianTC E :=
  fun j => publicJointBlocks p hash
    (fun zz => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,j.2))) j.1

/-- The ideal uses one correlated uniform pair and the actual accepted
public-transcript/Eve marginal, at its unchanged subnormalised mass. -/
def idealKeyBlocks (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : P.AcceptedKeyLabel F K → HermitianTC E :=
  fun j => publicJointIdealBlocks p hash
    (fun zz => P.decodedKernel.mapDensity w (recordMeasure n) (zz.1,(zz.2,j.2))) j.1

def actualAcceptedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    HermitianTC (CVQKD.TraceClass.Blocks (P.AcceptedKeyLabel F K) E) :=
  diagonalAssembly (P.actualKeyBlocks p hash w)

def idealAcceptedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    HermitianTC (CVQKD.TraceClass.Blocks (P.AcceptedKeyLabel F K) E) :=
  diagonalAssembly (P.idealKeyBlocks p hash w)

def actualFlaggedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    HermitianTC (CVQKD.TraceClass.Blocks (P.KeyOutputLabel F K) E) :=
  withAbort (P.abortKernel.mapDensity w (recordMeasure n)) (P.actualKeyBlocks p hash w)

def idealFlaggedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    HermitianTC (CVQKD.TraceClass.Blocks (P.KeyOutputLabel F K) E) :=
  withAbort (P.abortKernel.mapDensity w (recordMeasure n)) (P.idealKeyBlocks p hash w)

omit [SeparableSpace E] in
/-- Adding the identical actual abort branch leaves distinguishing distance
exactly unchanged. No conditional state or fixed replacement Eve state occurs. -/
theorem actualFlagged_distance_eq_accepted (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    ‖P.actualFlaggedKeyState p hash w - P.idealFlaggedKeyState p hash w‖ =
      ‖P.actualAcceptedKeyState p hash w - P.idealAcceptedKeyState p hash w‖ :=
  withAbort_distance _ _ _

/-- Probability of unequal final keys, summed from the actual output blocks. -/
def actualOutputMismatchMass (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : ℝ :=
  ∑ j : P.AcceptedKeyLabel F K,
    if j.1.2.1 = j.1.2.2 then 0 else realTrace (P.actualKeyBlocks p hash w j)

end CVQKD.HolevoScore.KernelProtocol


