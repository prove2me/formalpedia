-- Prove2me | Definitions.hex_36.hex_75.Def_QMAPerfectCompleteness_Proof_CyclicClockMetadata
-- name    : QMAPerfectCompleteness_Proof_CyclicClockMetadata
-- status  : Definition
-- author  : @Dorian Rudolph
-- created : 2026-11-14T15:02:53.087271+00:00
-- url     : https://prove2.me/theorems/367517cd-b3bb-472d-bccf-8453c8ef16bc
-- title:
--   Cyclic clock metadata encoding
-- statement:
--   Defines the six-field clock metadata stream containing clock width, cycle endpoint, proof and ancilla sizes, output address and paired-Hadamard count. The original gate body is retained as the payload for later compilation stages.
-- source:
--   Formalization auxiliary for ~/research/qma1z/main.tex, the uniform circuit implementation supporting Section 3.3 and the proof of Theorem 1.1. Original Lean source: commit bbe19efbde567e5c8f7fe21655fd0c4da3573e4d, Solutions/CyclicClockMetadata.lean, retained declaration span lines 11–24.

/- Generated from Solutions.CyclicClockMetadata by authoritative Stage-2 skeleton subtraction.
Original explanatory text, declaration names and scoped commands are retained.
Only selected proof cuts, import rewrites and fact-indexed platform edits are applied. -/
import Definitions.hex_21.hex_50.Def_QMAPerfectCompleteness_Main_Cyclic
import Definitions.hex_20.hex_fe.Def_QMAPerfectCompleteness_Main_Compiler
import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_df.hex_5a.Def_QMAPerfectCompleteness_Main_Gates
import Definitions.hex_f8.hex_35.Def_QMAPerfectCompleteness_Proof_BinaryComposition
import Definitions.hex_41.hex_22.Def_QMAPerfectCompleteness_Proof_BlockEncoding
import Definitions.hex_6a.hex_b3.Def_QMAPerfectCompleteness_Proof_CircuitUnitary
import Definitions.hex_67.hex_d5.Def_QMAPerfectCompleteness_Proof_ClassTransport
import Definitions.hex_b9.hex_b4.Def_QMAPerfectCompleteness_Proof_ConcreteUniformity
import Definitions.hex_ca.hex_8f.Def_QMAPerfectCompleteness_Proof_ControlCircuits
import Definitions.hex_28.hex_49.Def_QMAPerfectCompleteness_Proof_Cyclic
import Definitions.hex_3f.hex_2c.Def_QMAPerfectCompleteness_Proof_CyclicClockPrefixTM
import Definitions.hex_8d.hex_a5.Def_QMAPerfectCompleteness_Proof_CyclicMetadataTM
import Definitions.hex_73.hex_b1.Def_QMAPerfectCompleteness_Proof_DyadicCompiler
import Definitions.hex_0c.hex_96.Def_QMAPerfectCompleteness_Proof_DyadicEncoding
import Definitions.hex_48.hex_6e.Def_QMAPerfectCompleteness_Proof_DyadicPreservation
import Definitions.hex_80.hex_3d.Def_QMAPerfectCompleteness_Proof_EuclideanStates
import Definitions.hex_38.hex_57.Def_QMAPerfectCompleteness_Proof_FinitePlanCompilerTM
import Definitions.hex_b6.hex_38.Def_QMAPerfectCompleteness_Proof_GateCompilation
import Definitions.hex_3a.hex_1c.Def_QMAPerfectCompleteness_Proof_HTCompiler
import Definitions.hex_ec.hex_eb.Def_QMAPerfectCompleteness_Proof_HTCompilerTM
import Definitions.hex_a1.hex_0c.Def_QMAPerfectCompleteness_Proof_HTEncoding
import Definitions.hex_4f.hex_a7.Def_QMAPerfectCompleteness_Proof_HTPreservation
import Definitions.hex_e7.hex_6d.Def_QMAPerfectCompleteness_Proof_HadamardToffoli
import Definitions.hex_10.hex_31.Def_QMAPerfectCompleteness_Proof_PolyTimeComposition
import Definitions.hex_59.hex_ec.Def_QMAPerfectCompleteness_Proof_RawCircuitEncoding
import Definitions.hex_1c.hex_e1.Def_QMAPerfectCompleteness_Proof_RealSimulation
import Definitions.hex_ec.hex_91.Def_QMAPerfectCompleteness_Proof_Repetition
import Definitions.hex_34.hex_98.Def_QMAPerfectCompleteness_Proof_RepetitionCircuit
import Definitions.hex_76.hex_c3.Def_QMAPerfectCompleteness_Proof_RepetitionEncoding
import Definitions.hex_17.hex_44.Def_QMAPerfectCompleteness_Proof_ReversibleGadgets
import Definitions.hex_41.hex_68.Def_QMAPerfectCompleteness_Proof_UnaryNextPowerCorrectness
import Definitions.hex_48.hex_0f.Def_QMAPerfectCompleteness_Proof_UnaryNextPowerPhases
import Definitions.hex_91.hex_c4.Def_QMAPerfectCompleteness_Proof_UnaryNextPowerTM
import Definitions.hex_af.hex_fb.Def_QMAPerfectCompleteness_Proof_VerifierEncoding

/- Namespace registrations retained from original proof-only imports. -/
namespace QMAPerfectCompleteness.Main.DiagonalProof
end QMAPerfectCompleteness.Main.DiagonalProof
namespace QMAPerfectCompleteness.Uniformity.Expansion
end QMAPerfectCompleteness.Uniformity.Expansion
namespace QMAPerfectCompleteness.Uniformity.UnaryNatArithmetic
end QMAPerfectCompleteness.Uniformity.UnaryNatArithmetic



/-! Actual polynomial-time generation of c,ell,m,a,out,HH and the original source body. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace QMAPerfectCompleteness.Main.CyclicMetadataTM
open QAlgorithms.Complexity (Str encNat)
open Uniformity

noncomputable def payload (V : Verifier gatesG2) : Str :=
  encNat V.ancillaQubits++encNat V.output.val++encNat (hhCount V)++V.gates.flatMap Instr.encode



/-- Clock metadata is prepended to the retained four original metadata fields and source body. -/
noncomputable def clockCode (V : Verifier gatesG2) : Str :=
  encNat (clockQubits V.proofQubits)++encNat (ell V.proofQubits)++code V

noncomputable def clockExtract (s : Str) : Str :=
  match Encoding.decodeVerifier gatesG2 s with
  | none => []
  | some V => clockCode V





end QMAPerfectCompleteness.Main.CyclicMetadataTM


