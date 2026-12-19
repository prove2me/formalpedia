-- Prove2me | Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
-- name    : CVQKD_Batched_Output
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:01.236636+00:00
-- url     : https://prove2.me/theorems/16799d5f-6298-5f6e-be90-0b297d7ffcbf
-- title:
--   CVQKD Gaussian definitions for Batched / Output
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Batched.Output` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Both actual final keys, the v0.25 transcripts, and arbitrary Eve. Accepted operator states transport exactly; the newly constructed abort blocks cancel only against the new ideal output. Specifically, it provides `AcceptedKeyLabel`, `KeyOutputLabel`, `actualAcceptedKeyState`, `actualFlaggedKeyState`, `actualFlagged_distance_eq_accepted`, `actualKeyBlocks`, `actualOutputMismatchMass`, `idealAcceptedKeyState`, `idealFlaggedKeyState`, `idealKeyBlocks`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the batched prepare-and-measure flagged real/ideal states, correctness, and joint-key abort bounds layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Batched.Output` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Batched/Output.lean#L22-L242

import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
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

/-! Both actual final keys, the v0.25 transcripts, and arbitrary Eve.
Accepted operator states transport exactly; the newly constructed abort blocks
cancel only against the new ideal output. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

abbrev AcceptedKeyLabel (F K : Type*) := (F × (K × K)) × Batch P
abbrev KeyOutputLabel (F K : Type*) := AbortTranscript P ⊕ AcceptedKeyLabel P F K

def keyEquiv (F K : Type*) : AcceptedKeyLabel P F K ≃ P.AcceptedKeyLabel F K :=
  Equiv.prodCongr (Equiv.refl _) (transcriptEquiv P)

/-- Hash Alice's actual decoded word and Bob's fresh target with the same
independent PA seed. The seed law is arbitrary finite and normalised. -/
def actualKeyBlocks (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : AcceptedKeyLabel P F K → HermitianTC E :=
  fun j => publicJointBlocks p hash
    (fun zz => (decodedKernel P).mapDensity w (recordMeasure n) (zz.1,(zz.2,j.2))) j.1

def idealKeyBlocks (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : AcceptedKeyLabel P F K → HermitianTC E :=
  fun j => publicJointIdealBlocks p hash
    (fun zz => (decodedKernel P).mapDensity w (recordMeasure n) (zz.1,(zz.2,j.2))) j.1

def actualAcceptedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : HermitianTC (Blocks (AcceptedKeyLabel P F K) E) :=
  diagonalAssembly (actualKeyBlocks P p hash w)

def idealAcceptedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : HermitianTC (Blocks (AcceptedKeyLabel P F K) E) :=
  diagonalAssembly (idealKeyBlocks P p hash w)

def actualFlaggedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : HermitianTC (Blocks (KeyOutputLabel P F K) E) :=
  withAbort ((abortKernel P).mapDensity w (recordMeasure n)) (actualKeyBlocks P p hash w)

def idealFlaggedKeyState (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : HermitianTC (Blocks (KeyOutputLabel P F K) E) :=
  withAbort ((abortKernel P).mapDensity w (recordMeasure n)) (idealKeyBlocks P p hash w)

omit [SeparableSpace E] in
theorem actualFlagged_distance_eq_accepted (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    ‖actualFlaggedKeyState P p hash w - idealFlaggedKeyState P p hash w‖ =
      ‖actualAcceptedKeyState P p hash w - idealAcceptedKeyState P p hash w‖ :=
  withAbort_distance _ _ _

def actualOutputMismatchMass (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) : ℝ :=
  ∑ j : AcceptedKeyLabel P F K,
    if j.1.2.1 = j.1.2.2 then 0 else realTrace (actualKeyBlocks P p hash w j)

/-- Read final disagreement directly from the complete quantum output. -/
def outputMismatchMass (ρ : HermitianTC (Blocks (KeyOutputLabel P F K) E)) : ℝ :=
  ∑ j : AcceptedKeyLabel P F K,
    if j.1.2.1 = j.1.2.2 then 0 else realTrace (diagonalBlock (Sum.inr j) ρ)

omit [SeparableSpace E] in
theorem outputMismatchMass_actual (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    outputMismatchMass P (actualFlaggedKeyState P p hash w) =
      actualOutputMismatchMass P p hash w := by
  simp only [outputMismatchMass, actualFlaggedKeyState, withAbort,
    diagonalBlock_diagonalAssembly, Sum.elim_inr, actualOutputMismatchMass]

end CVQKD.Batched


