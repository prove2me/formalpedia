-- Prove2me | Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
-- name    : CVQKD_HolevoScore_Kernel_Joint
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:48.69019+00:00
-- url     : https://prove2.me/theorems/d306e570-eb86-5676-9ed4-8d60144694f9
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Kernel / Joint
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Kernel.Joint` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The actual decoded raw string is retained before hashing. Every marginal and mismatch identity is derived from the existing accepted/bad kernels. Specifically, it provides `decodedBlocks`, `decodedBlocks_positive`, `decodedKernel` (3 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Kernel.Joint` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Joint.lean#L33-L80

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_42.hex_bf.Def_CVQKD_HolevoScore_Kernel_Correctness
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The actual decoded raw string is retained before hashing. Every marginal
and mismatch identity is derived from the existing accepted/bad kernels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)

/-- Retain Alice's actual successful Option-valued guess next to Bob's target
and the original public transcript. No default guess is manufactured. -/
def decodedKernel : FiniteClassicalKernel (Records n)
    (RawTargets n × (RawTargets n × P.PublicTranscript)) :=
  P.acceptedKernel.refineSome (fun i => P.guess i.1) (fun i => P.measurable_guess i.1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

/-- Raw Alice/Bob strings with all original finite public messages retained
as orthogonal Hilbert blocks alongside the arbitrary Eve system. -/
def decodedBlocks (w : Records n → HermitianTC E) :
    RawTargets n × RawTargets n → HermitianTC (CVQKD.TraceClass.Blocks P.PublicTranscript E) :=
  fun ab => diagonalAssembly (fun Q => P.decodedKernel.mapDensity w (recordMeasure n) (ab.1,(ab.2,Q)))

theorem decodedBlocks_positive {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n))
    (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) (ab : RawTargets n × RawTargets n) :
    Positive (P.decodedBlocks w ab) :=
  diagonalAssembly_positive _ (fun Q => P.decodedKernel.mapDensity_positive hi hp (ab.1,(ab.2,Q)))

end CVQKD.HolevoScore.KernelProtocol


