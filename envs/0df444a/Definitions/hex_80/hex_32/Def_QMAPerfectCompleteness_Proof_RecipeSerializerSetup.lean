-- Prove2me | Definitions.hex_80.hex_32.Def_QMAPerfectCompleteness_Proof_RecipeSerializerSetup
-- name    : QMAPerfectCompleteness_Proof_RecipeSerializerSetup
-- status  : Definition
-- author  : @Dorian Rudolph
-- created : 2026-11-14T15:37:08.560201+00:00
-- url     : https://prove2.me/theorems/8032d844-35b4-4c64-bd38-d08337ee88f1
-- title:
--   Serializer registers and source-buffer setup
-- statement:
--   Defines the finite register bank, unary metadata parser and preparation program for a recipe serializer. Setup retains the source body in forward and reverse instruction order, initializes parameter registers and preserves unrelated stacks.
-- source:
--   Formalization auxiliary for ~/research/qma1z/main.tex, the uniform circuit implementation supporting Section 3.3 and the proof of Theorem 1.1. Original Lean source: commit bbe19efbde567e5c8f7fe21655fd0c4da3573e4d, Solutions/RecipeSerializerSetup.lean, retained declaration span lines 13–137.

/- Generated from Solutions.RecipeSerializerSetup by authoritative Stage-2 skeleton subtraction.
Original explanatory text, declaration names and scoped commands are retained.
Only selected proof cuts, import rewrites and fact-indexed platform edits are applied. -/
import Definitions.hex_21.hex_50.Def_QMAPerfectCompleteness_Main_Cyclic
import Definitions.hex_20.hex_fe.Def_QMAPerfectCompleteness_Main_Compiler
import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Mathlib.Tactic.DeriveFintype
import Init.Data.BitVec.Bitblast
import Definitions.hex_7f.hex_70.Def_QMAPerfectCompleteness_Main_BlockEncoding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_df.hex_5a.Def_QMAPerfectCompleteness_Main_Gates
import Definitions.hex_f8.hex_35.Def_QMAPerfectCompleteness_Proof_BinaryComposition
import Definitions.hex_d6.hex_39.Def_QMAPerfectCompleteness_Proof_BlockClockCoordinates
import Definitions.hex_5e.hex_f2.Def_QMAPerfectCompleteness_Proof_BlockCompiler
import Definitions.hex_e4.hex_e8.Def_QMAPerfectCompleteness_Proof_BlockCoordinates
import Definitions.hex_41.hex_22.Def_QMAPerfectCompleteness_Proof_BlockEncoding
import Definitions.hex_e5.hex_8e.Def_QMAPerfectCompleteness_Proof_BlockImplements
import Definitions.hex_9d.hex_a6.Def_QMAPerfectCompleteness_Proof_BlockLogicalActions
import Definitions.hex_8d.hex_19.Def_QMAPerfectCompleteness_Proof_BlockLogicalSelect
import Definitions.hex_77.hex_ee.Def_QMAPerfectCompleteness_Proof_BlockProgramPlacement
import Definitions.hex_87.hex_b7.Def_QMAPerfectCompleteness_Proof_BlockStateCoordinates
import Definitions.hex_cb.hex_c9.Def_QMAPerfectCompleteness_Proof_BlockTaggedActions
import Definitions.hex_ac.hex_e6.Def_QMAPerfectCompleteness_Proof_BlockVerifierCoordinates
import Definitions.hex_5a.hex_98.Def_QMAPerfectCompleteness_Proof_BooleanCircuits
import Definitions.hex_d1.hex_76.Def_QMAPerfectCompleteness_Proof_BooleanFraming
import Definitions.hex_95.hex_e1.Def_QMAPerfectCompleteness_Proof_BoundedWriterTM
import Definitions.hex_ce.hex_58.Def_QMAPerfectCompleteness_Proof_CertificateBlockCompilerCorrectness
import Definitions.hex_6c.hex_c6.Def_QMAPerfectCompleteness_Proof_CertificateBlockCorrectness
import Definitions.hex_e7.hex_74.Def_QMAPerfectCompleteness_Proof_CertificateClosingActions
import Definitions.hex_19.hex_4b.Def_QMAPerfectCompleteness_Proof_CertificateClosingCircuit
import Definitions.hex_d6.hex_cf.Def_QMAPerfectCompleteness_Proof_CertificateCoordinates
import Definitions.hex_1c.hex_77.Def_QMAPerfectCompleteness_Proof_CertificateEtaTransport
import Definitions.hex_06.hex_1d.Def_QMAPerfectCompleteness_Proof_CertificateHadamardCoordinates
import Definitions.hex_59.hex_44.Def_QMAPerfectCompleteness_Proof_CertificateHistoryCoordinates
import Definitions.hex_3f.hex_22.Def_QMAPerfectCompleteness_Proof_CertificateHistoryPrograms
import Definitions.hex_7d.hex_8f.Def_QMAPerfectCompleteness_Proof_CertificateInitialization
import Definitions.hex_bc.hex_b3.Def_QMAPerfectCompleteness_Proof_CertificateLogicalSelect
import Definitions.hex_1f.hex_32.Def_QMAPerfectCompleteness_Proof_CertificateMasterHistory
import Definitions.hex_5a.hex_79.Def_QMAPerfectCompleteness_Proof_CertificateMasterLayout
import Definitions.hex_ea.hex_e7.Def_QMAPerfectCompleteness_Proof_CertificateMasterReadout
import Definitions.hex_8d.hex_50.Def_QMAPerfectCompleteness_Proof_CertificateMixture
import Definitions.hex_25.hex_35.Def_QMAPerfectCompleteness_Proof_CertificateOldPrograms
import Definitions.hex_8e.hex_c1.Def_QMAPerfectCompleteness_Proof_CertificatePostCorrectness
import Definitions.hex_0f.hex_f4.Def_QMAPerfectCompleteness_Proof_CertificatePreparation
import Definitions.hex_d2.hex_bd.Def_QMAPerfectCompleteness_Proof_CertificateQuantumTransports
import Definitions.hex_d3.hex_8b.Def_QMAPerfectCompleteness_Proof_CertificateRangeCircuit
import Definitions.hex_dc.hex_95.Def_QMAPerfectCompleteness_Proof_CertificateReadout
import Definitions.hex_2f.hex_0c.Def_QMAPerfectCompleteness_Proof_CertificateStageActions
import Definitions.hex_9e.hex_78.Def_QMAPerfectCompleteness_Proof_CertificateThresholdLayout
import Definitions.hex_dd.hex_76.Def_QMAPerfectCompleteness_Proof_CertificateValidity
import Definitions.hex_22.hex_af.Def_QMAPerfectCompleteness_Proof_CertificateValidityCircuit
import Definitions.hex_c8.hex_97.Def_QMAPerfectCompleteness_Proof_CertificateValidityPreparation
import Definitions.hex_8c.hex_7f.Def_QMAPerfectCompleteness_Proof_CertificateVerifierCoordinates
import Definitions.hex_7b.hex_9b.Def_QMAPerfectCompleteness_Proof_CertificateVerifierLayout
import Definitions.hex_43.hex_da.Def_QMAPerfectCompleteness_Proof_CircuitExprTM
import Definitions.hex_be.hex_7c.Def_QMAPerfectCompleteness_Proof_CircuitRecipe
import Definitions.hex_6a.hex_b3.Def_QMAPerfectCompleteness_Proof_CircuitUnitary
import Definitions.hex_67.hex_d5.Def_QMAPerfectCompleteness_Proof_ClassTransport
import Definitions.hex_73.hex_42.Def_QMAPerfectCompleteness_Proof_ClockCircuits
import Definitions.hex_a1.hex_47.Def_QMAPerfectCompleteness_Proof_CoherentAcceptance
import Definitions.hex_e2.hex_59.Def_QMAPerfectCompleteness_Proof_CoherentCertificate
import Definitions.hex_51.hex_3f.Def_QMAPerfectCompleteness_Proof_CoherentReadout
import Definitions.hex_18.hex_3b.Def_QMAPerfectCompleteness_Proof_ComparisonCircuits
import Definitions.hex_b9.hex_b4.Def_QMAPerfectCompleteness_Proof_ConcreteUniformity
import Definitions.hex_f2.hex_f1.Def_QMAPerfectCompleteness_Proof_ConditionalWriterTM
import Definitions.hex_ca.hex_8f.Def_QMAPerfectCompleteness_Proof_ControlCircuits
import Definitions.hex_9e.hex_87.Def_QMAPerfectCompleteness_Proof_CountedWriterLoops
import Definitions.hex_28.hex_49.Def_QMAPerfectCompleteness_Proof_Cyclic
import Definitions.hex_36.hex_75.Def_QMAPerfectCompleteness_Proof_CyclicClockMetadata
import Definitions.hex_3f.hex_2c.Def_QMAPerfectCompleteness_Proof_CyclicClockPrefixTM
import Definitions.hex_e3.hex_85.Def_QMAPerfectCompleteness_Proof_CyclicFullMetadata
import Definitions.hex_90.hex_0e.Def_QMAPerfectCompleteness_Proof_CyclicIndexMetadataCorrectness
import Definitions.hex_d1.hex_d9.Def_QMAPerfectCompleteness_Proof_CyclicIndexMetadataIO
import Definitions.hex_87.hex_4c.Def_QMAPerfectCompleteness_Proof_CyclicIndexMetadataTM
import Definitions.hex_8d.hex_a5.Def_QMAPerfectCompleteness_Proof_CyclicMetadataTM
import Definitions.hex_8a.hex_74.Def_QMAPerfectCompleteness_Proof_CyclicRawLayout
import Definitions.hex_23.hex_8a.Def_QMAPerfectCompleteness_Proof_CyclicVerifier
import Definitions.hex_56.hex_11.Def_QMAPerfectCompleteness_Proof_Dyadic
import Definitions.hex_73.hex_b1.Def_QMAPerfectCompleteness_Proof_DyadicCompiler
import Definitions.hex_0c.hex_96.Def_QMAPerfectCompleteness_Proof_DyadicEncoding
import Definitions.hex_48.hex_6e.Def_QMAPerfectCompleteness_Proof_DyadicPreservation
import Definitions.hex_e9.hex_8d.Def_QMAPerfectCompleteness_Proof_DynamicBlockCompiler
import Definitions.hex_b9.hex_5f.Def_QMAPerfectCompleteness_Proof_DynamicRangeLayout
import Definitions.hex_ed.hex_77.Def_QMAPerfectCompleteness_Proof_EqualityCircuits
import Definitions.hex_80.hex_3d.Def_QMAPerfectCompleteness_Proof_EuclideanStates
import Definitions.hex_38.hex_57.Def_QMAPerfectCompleteness_Proof_FinitePlanCompilerTM
import Definitions.hex_b6.hex_38.Def_QMAPerfectCompleteness_Proof_GateCompilation
import Definitions.hex_3a.hex_1c.Def_QMAPerfectCompleteness_Proof_HTCompiler
import Definitions.hex_ec.hex_eb.Def_QMAPerfectCompleteness_Proof_HTCompilerTM
import Definitions.hex_a1.hex_0c.Def_QMAPerfectCompleteness_Proof_HTEncoding
import Definitions.hex_4f.hex_a7.Def_QMAPerfectCompleteness_Proof_HTPreservation
import Definitions.hex_e7.hex_6d.Def_QMAPerfectCompleteness_Proof_HadamardToffoli
import Definitions.hex_81.hex_c1.Def_QMAPerfectCompleteness_Proof_IndexHadamards
import Definitions.hex_af.hex_24.Def_QMAPerfectCompleteness_Proof_InstructionBuffersTM
import Definitions.hex_09.hex_a7.Def_QMAPerfectCompleteness_Proof_PointwiseSetup
import Definitions.hex_10.hex_31.Def_QMAPerfectCompleteness_Proof_PolyTimeComposition
import Definitions.hex_59.hex_ec.Def_QMAPerfectCompleteness_Proof_RawCircuitEncoding
import Definitions.hex_e1.hex_7a.Def_QMAPerfectCompleteness_Proof_RawG2Gadgets
import Definitions.hex_1c.hex_e1.Def_QMAPerfectCompleteness_Proof_RealSimulation
import Definitions.hex_fe.hex_51.Def_QMAPerfectCompleteness_Proof_RecipeNormalization
import Definitions.hex_c9.hex_80.Def_QMAPerfectCompleteness_Proof_RecipeVerifierContext
import Definitions.hex_b8.hex_af.Def_QMAPerfectCompleteness_Proof_RecipeWriterContext
import Definitions.hex_d8.hex_f4.Def_QMAPerfectCompleteness_Proof_RegisterCopies
import Definitions.hex_ec.hex_91.Def_QMAPerfectCompleteness_Proof_Repetition
import Definitions.hex_34.hex_98.Def_QMAPerfectCompleteness_Proof_RepetitionCircuit
import Definitions.hex_76.hex_c3.Def_QMAPerfectCompleteness_Proof_RepetitionEncoding
import Definitions.hex_17.hex_44.Def_QMAPerfectCompleteness_Proof_ReversibleGadgets
import Definitions.hex_2e.hex_42.Def_QMAPerfectCompleteness_Proof_SourceBuffersTM
import Definitions.hex_cd.hex_8a.Def_QMAPerfectCompleteness_Proof_StackEmbedding
import Definitions.hex_41.hex_5d.Def_QMAPerfectCompleteness_Proof_StackTransfers
import Definitions.hex_70.hex_6e.Def_QMAPerfectCompleteness_Proof_StreamWriterTM
import Definitions.hex_09.hex_03.Def_QMAPerfectCompleteness_Proof_StructuredStackCode
import Definitions.hex_93.hex_af.Def_QMAPerfectCompleteness_Proof_ThresholdLayout
import Definitions.hex_62.hex_63.Def_QMAPerfectCompleteness_Proof_ThresholdPreparation
import Definitions.hex_4d.hex_31.Def_QMAPerfectCompleteness_Proof_UnaryEvaluator
import Definitions.hex_8a.hex_5f.Def_QMAPerfectCompleteness_Proof_UnaryFieldCode
import Definitions.hex_27.hex_68.Def_QMAPerfectCompleteness_Proof_UnaryMetadataArithmetic
import Definitions.hex_41.hex_68.Def_QMAPerfectCompleteness_Proof_UnaryNextPowerCorrectness
import Definitions.hex_48.hex_0f.Def_QMAPerfectCompleteness_Proof_UnaryNextPowerPhases
import Definitions.hex_91.hex_c4.Def_QMAPerfectCompleteness_Proof_UnaryNextPowerTM
import Definitions.hex_38.hex_4c.Def_QMAPerfectCompleteness_Proof_UnaryStackOps
import Definitions.hex_67.hex_5f.Def_QMAPerfectCompleteness_Proof_VariableAddition
import Definitions.hex_eb.hex_45.Def_QMAPerfectCompleteness_Proof_VariableComparison
import Definitions.hex_33.hex_82.Def_QMAPerfectCompleteness_Proof_VariableEquality
import Definitions.hex_21.hex_cd.Def_QMAPerfectCompleteness_Proof_VariableHistoryEquality
import Definitions.hex_bb.hex_c9.Def_QMAPerfectCompleteness_Proof_VerifierAnalysis
import Definitions.hex_af.hex_fb.Def_QMAPerfectCompleteness_Proof_VerifierEncoding

/- Namespace registrations retained from original proof-only imports. -/
namespace QMAPerfectCompleteness.Main.DiagonalProof
end QMAPerfectCompleteness.Main.DiagonalProof
namespace QMAPerfectCompleteness.Uniformity.Expansion
end QMAPerfectCompleteness.Uniformity.Expansion
namespace QMAPerfectCompleteness.Main.Certificate
end QMAPerfectCompleteness.Main.Certificate
namespace QMAPerfectCompleteness.Main.BlockComposition
end QMAPerfectCompleteness.Main.BlockComposition
namespace QMAPerfectCompleteness.Main.BlockTransport
end QMAPerfectCompleteness.Main.BlockTransport
namespace QMAPerfectCompleteness.Main.BlockHistoryCoordinates
end QMAPerfectCompleteness.Main.BlockHistoryCoordinates
namespace QMAPerfectCompleteness.Main.BlockHadamardCoordinates
end QMAPerfectCompleteness.Main.BlockHadamardCoordinates
namespace QMAPerfectCompleteness.Main.CoordinateFibers
end QMAPerfectCompleteness.Main.CoordinateFibers
namespace QMAPerfectCompleteness.Main.CertificateClaimBits
end QMAPerfectCompleteness.Main.CertificateClaimBits
namespace QMAPerfectCompleteness.Main.CertificateReadoutEffect
end QMAPerfectCompleteness.Main.CertificateReadoutEffect
namespace QMAPerfectCompleteness.Main.CertificateVerifierEffect
end QMAPerfectCompleteness.Main.CertificateVerifierEffect
namespace QMAPerfectCompleteness.Uniformity.UnaryNatArithmetic
end QMAPerfectCompleteness.Uniformity.UnaryNatArithmetic


set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 2048
open Turing StateTransition
namespace QMAPerfectCompleteness.Main.CircuitRecipe.Serializer
open QAlgorithms.Complexity (Str encNat)
open QMAPerfectCompleteness.Uniformity.StructuredStack
open Code

abbrev Registers (n : ℕ) := WriterStacks (ReadOnly 0) n ⊕ Fin 2
instance (n : ℕ) : DecidableEq (Registers n) := by
  unfold Registers WriterStacks ReadOnly Inputs
  infer_instance
instance (n : ℕ) : Fintype (Registers n) := by
  unfold Registers WriterStacks ReadOnly Inputs
  infer_instance
abbrev source (n : ℕ) (j : Fin 2) : Registers n := .inl (.inl (.inr j))
abbrev param (n : ℕ) (p : Param) : Registers n := .inl (.inl (.inl (.inl p)))
abbrev extra (n : ℕ) (j : Fin 2) : Registers n := .inr j
abbrev output (n : ℕ) : Registers n := .inl writerOutput

def store (n : ℕ) (v : Environment) (body reverse out : Str) : Registers n → Str
  | .inl (.inl (.inl (.inl p))) => unary (v p)
  | .inl (.inl (.inl (.inr (.inl j)))) => j.elim0
  | .inl (.inl (.inl (.inr (.inr ())))) => []
  | .inl (.inl (.inr j)) => if j=0 then body else reverse
  | .inl (.inr (.inl ())) => out
  | .inl (.inr (.inr _)) => []
  | .inr _ => []

lemma update_source (n : ℕ) (v : Environment) (body reverse out s : Str) :
    Function.update (store n v body reverse out) (source n 0) s=store n v s reverse out := by
  funext r
  rcases r with ((((p|j|u)|a)|u|w)|t)
  · rfl
  · exact j.elim0
  · cases u; rfl
  · fin_cases a <;> rfl
  · cases u; rfl
  · rfl
  · rfl
lemma update_reverse (n : ℕ) (v : Environment) (body reverse out s : Str) :
    Function.update (store n v body reverse out) (source n 1) s=store n v body s out := by
  funext r
  rcases r with ((((p|j|u)|a)|u|w)|t)
  · rfl
  · exact j.elim0
  · cases u; rfl
  · fin_cases a <;> rfl
  · cases u; rfl
  · rfl
  · rfl
lemma update_param (n : ℕ) (v : Environment) (body reverse out : Str) (p : Param) (a : ℕ) :
    Function.update (store n v body reverse out) (param n p) (unary a)=
      store n (Function.update v p a) body reverse out := by
  funext r
  rcases r with ((((q|j|u)|a)|u|w)|t)
  · by_cases h : q=p <;> simp_all [store,param]
  · exact j.elim0
  · cases u; rfl
  · rfl
  · cases u; rfl
  · rfl
  · rfl

lemma read_param (n : ℕ) (v : Environment) (tail reverse out : Str) (p : Param) (a : ℕ)
    (q : Option Bool) (hp : v p=0) :
    (readField (source n 0) (param n p)).Exec (q,store n v (encNat a++tail) reverse out)
      (none,store n (Function.update v p a) tail reverse out) (2*a+3) := by
  have h := readField_exec (source n 0) (param n p) (by simp) a tail
    (store n v (encNat a++tail) reverse out) q rfl
  change (readField (source n 0) (param n p)).Exec _
    (none,Function.update (Function.update (store n v (encNat a++tail) reverse out) (source n 0) tail)
      (param n p) (unary a++unary (v p))) _ at h
  rw [hp,show unary 0=[] from rfl,List.append_nil,update_source,update_param] at h
  exact h

def metadata (P : CyclicRaw.Meta) (body : Str) : Str :=
  encNat P.k++encNat P.c++encNat P.ell++encNat P.m++encNat P.a++encNat P.out++encNat P.hh++body
def sum (P : CyclicRaw.Meta) : ℕ := P.k+P.c+P.ell+P.m+P.a+P.out+P.hh
abbrev parse (n : ℕ) : Code (Registers n) := seq (readField (source n 0) (param n .index)) (seq (readField (source n 0) (param n .clock)) (seq (readField (source n 0) (param n .ell)) (seq (readField (source n 0) (param n .proof)) (seq (readField (source n 0) (param n .ancilla)) (seq (readField (source n 0) (param n .output)) (seq (readField (source n 0) (param n .hadamards)) (load none)))))))

lemma parse_exec (n : ℕ) (P : CyclicRaw.Meta) (body : Str) :
    (parse n).Exec (none,store n (fun _=>0) (metadata P body) [] [])
      (none,store n P.env body [] []) (2*sum P+22) := by
  let v0 : Environment := fun _=>0
  let v1 : Environment := Function.update v0 .index P.k
  let v2 : Environment := Function.update v1 .clock P.c
  let v3 : Environment := Function.update v2 .ell P.ell
  let v4 : Environment := Function.update v3 .proof P.m
  let v5 : Environment := Function.update v4 .ancilla P.a
  let v6 : Environment := Function.update v5 .output P.out
  let v7 : Environment := Function.update v6 .hadamards P.hh
  have h0 := read_param n v0 (encNat P.c++(encNat P.ell++(encNat P.m++(encNat P.a++(encNat P.out++(encNat P.hh++(body))))))) [] [] .index P.k none (by simp [v0])
  have h1 := read_param n v1 (encNat P.ell++(encNat P.m++(encNat P.a++(encNat P.out++(encNat P.hh++(body)))))) [] [] .clock P.c none (by simp [v1,v0])
  have h2 := read_param n v2 (encNat P.m++(encNat P.a++(encNat P.out++(encNat P.hh++(body))))) [] [] .ell P.ell none (by simp [v2,v1,v0])
  have h3 := read_param n v3 (encNat P.a++(encNat P.out++(encNat P.hh++(body)))) [] [] .proof P.m none (by simp [v3,v2,v1,v0])
  have h4 := read_param n v4 (encNat P.out++(encNat P.hh++(body))) [] [] .ancilla P.a none (by simp [v4,v3,v2,v1,v0])
  have h5 := read_param n v5 (encNat P.hh++(body)) [] [] .output P.out none (by simp [v5,v4,v3,v2,v1,v0])
  have h6 := read_param n v6 (body) [] [] .hadamards P.hh none (by simp [v6,v5,v4,v3,v2,v1,v0])
  have hv : v7=P.env := by
    funext p
    cases p <;> simp [v7,v6,v5,v4,v3,v2,v1,v0,CyclicRaw.Meta.env]
  have h7 := load_exec none (none,store n v7 body [] [])
  have hh := (seq_exec _ _ h0 (seq_exec _ _ h1 (seq_exec _ _ h2 (seq_exec _ _ h3 (seq_exec _ _ h4 (seq_exec _ _ h5 (seq_exec _ _ h6 h7)))))))
  rw [hv] at hh
  simp only [Prod.snd] at hh
  simp only [metadata,List.append_assoc]
  convert hh using 1 <;> unfold sum <;> ring

abbrev bufferLayout (n : ℕ) : Fin 4 ↪ Registers n where
  toFun j := if j=0 then source n 0 else if j=1 then extra n 0 else if j=2 then extra n 1 else source n 1
  inj' := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [source,extra]
abbrev prepare (n : ℕ) : Code (Registers n) := prepareBuffers (bufferLayout n)
lemma prepare_exec (n : ℕ) (P : CyclicRaw.Meta) (src : List RawEncoding.Instruction)
    (hv : Context.SourceValid src) :
    (prepare n).Exec (none,store n P.env (src.flatMap RawEncoding.Instruction.encode) [] [])
      (none,store n P.env (src.flatMap RawEncoding.Instruction.encode)
        (src.reverse.flatMap RawEncoding.Instruction.encode) [])
      (6*(src.flatMap RawEncoding.Instruction.encode).length+3*src.length+2) := by
  have h := prepareBuffers_exec (bufferLayout n) src hv
    (store n P.env (src.flatMap RawEncoding.Instruction.encode) [] []) none rfl rfl rfl rfl
  rw [show bufferLayout n 3=source n 1 from rfl,update_reverse] at h
  exact h

abbrev setup (n : ℕ) : Code (Registers n) := seq (parse n) (prepare n)
lemma setup_exec (n : ℕ) (P : CyclicRaw.Meta) (src : List RawEncoding.Instruction)
    (hv : Context.SourceValid src) :
    (setup n).Exec (none,store n (fun _=>0) (metadata P (src.flatMap RawEncoding.Instruction.encode)) [] [])
      (none,store n P.env (src.flatMap RawEncoding.Instruction.encode)
        (src.reverse.flatMap RawEncoding.Instruction.encode) [])
      (2*sum P+6*(src.flatMap RawEncoding.Instruction.encode).length+3*src.length+24) := by
  have h := seq_exec _ _ (parse_exec n P _) (prepare_exec n P src hv)
  convert h using 1 <;> ring

end QMAPerfectCompleteness.Main.CircuitRecipe.Serializer


