-- Prove2me | Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
-- name    : CVQKD_Batched_Native
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:28.337862+00:00
-- url     : https://prove2.me/theorems/ecb3e076-6822-56b9-93e1-f733cb603d68
-- title:
--   CVQKD Gaussian definitions for Batched / Native
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Batched.Native` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Both keys and all abort transcripts in native preparation coordinates. The direct source transport is applied block by block to the exact v0.25 batched score-test kernels; it does not assume an output equivalence with a rectangle protocol. Specifically, it provides `nativeActualFlaggedState`, `nativeIdealFlaggedState` (2 declarations in total).
--
--   Mathematically, these definitions belong to the batched prepare-and-measure flagged real/ideal states, correctness, and joint-key abort bounds layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Batched.Native` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Batched/Native.lean#L22-L46

import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_6a.hex_fe.Def_CVQKD_Channels_Protocol
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Both keys and all abort transcripts in native preparation coordinates.
The direct source transport is applied block by block to the exact v0.25 batched score-test
kernels; it does not assume an output equivalence with a rectangle protocol. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Channels CVQKD.SecondSimplification CVQKD.Parallel.SourceReplacement CVQKD.Parallel.Reconciliation CVQKD.Security
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

/-- Both actual final keys, all actual messages and Eve, in native modulation
coordinates, with absent keys and exact two v0.25 transcript forms on abort. -/
def nativeActualFlaggedState (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    HermitianTC (CVQKD.TraceClass.Blocks (KeyOutputLabel P F K) E) :=
  withAbort
    ((nativeKernel sourceParameter (abortKernel P)).mapDensity
      (mixedModulationDensity n sourceParameter N) (recordMeasure n))
    (fun j => publicJointBlocks p hash (fun zz =>
      (nativeKernel sourceParameter (decodedKernel P)).mapDensity
        (mixedModulationDensity n sourceParameter N) (recordMeasure n)
          (zz.1, (zz.2, j.2))) j.1)

/-- The same actual abort output; on acceptance one correlated uniform pair
and the actual retained transcript/Eve marginal of the native output. -/
def nativeIdealFlaggedState (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    HermitianTC (CVQKD.TraceClass.Blocks (KeyOutputLabel P F K) E) :=
  withAbort
    ((nativeKernel sourceParameter (abortKernel P)).mapDensity
      (mixedModulationDensity n sourceParameter N) (recordMeasure n))
    (fun j => publicJointIdealBlocks p hash (fun zz =>
      (nativeKernel sourceParameter (decodedKernel P)).mapDensity
        (mixedModulationDensity n sourceParameter N) (recordMeasure n)
          (zz.1, (zz.2, j.2))) j.1)

end CVQKD.Batched


