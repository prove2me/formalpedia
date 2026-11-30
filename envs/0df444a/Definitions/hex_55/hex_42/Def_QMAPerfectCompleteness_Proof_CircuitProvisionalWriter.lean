-- Prove2me | Definitions.hex_55.hex_42.Def_QMAPerfectCompleteness_Proof_CircuitProvisionalWriter
-- name    : QMAPerfectCompleteness_Proof_CircuitProvisionalWriter
-- status  : Definition
-- author  : @Dorian Rudolph
-- created : 2026-11-14T15:21:44.535013+00:00
-- url     : https://prove2.me/theorems/5542c152-3695-4273-92a0-46bdcc1116f7
-- title:
--   Verifier serialization with a count placeholder
-- statement:
--   Defines the provisional verifier encoding and its finite writer: register sizes and output address precede the generated gate body, with a placeholder gate count. A separate recounting pass replaces that placeholder after the body has been emitted.
-- source:
--   Formalization auxiliary for ~/research/qma1z/main.tex, the uniform circuit implementation supporting Section 3.3 and the proof of Theorem 1.1. Original Lean source: commit bbe19efbde567e5c8f7fe21655fd0c4da3573e4d, Solutions/CircuitProvisionalWriter.lean, retained declaration span lines 10–24.

/- Generated from Solutions.CircuitProvisionalWriter by authoritative Stage-2 skeleton subtraction.
Original explanatory text, declaration names and scoped commands are retained.
Only selected proof cuts, import rewrites and fact-indexed platform edits are applied. -/
import Mathlib.Tactic.DeriveFintype
import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_21.hex_50.Def_QMAPerfectCompleteness_Main_Cyclic
import Definitions.hex_20.hex_fe.Def_QMAPerfectCompleteness_Main_Compiler
import Definitions.hex_f8.hex_35.Def_QMAPerfectCompleteness_Proof_BinaryComposition
import Definitions.hex_41.hex_22.Def_QMAPerfectCompleteness_Proof_BlockEncoding
import Definitions.hex_95.hex_e1.Def_QMAPerfectCompleteness_Proof_BoundedWriterTM
import Definitions.hex_43.hex_da.Def_QMAPerfectCompleteness_Proof_CircuitExprTM
import Definitions.hex_be.hex_7c.Def_QMAPerfectCompleteness_Proof_CircuitRecipe
import Definitions.hex_6a.hex_b3.Def_QMAPerfectCompleteness_Proof_CircuitUnitary
import Definitions.hex_b9.hex_b4.Def_QMAPerfectCompleteness_Proof_ConcreteUniformity
import Definitions.hex_f2.hex_f1.Def_QMAPerfectCompleteness_Proof_ConditionalWriterTM
import Definitions.hex_ca.hex_8f.Def_QMAPerfectCompleteness_Proof_ControlCircuits
import Definitions.hex_9e.hex_87.Def_QMAPerfectCompleteness_Proof_CountedWriterLoops
import Definitions.hex_28.hex_49.Def_QMAPerfectCompleteness_Proof_Cyclic
import Definitions.hex_80.hex_3d.Def_QMAPerfectCompleteness_Proof_EuclideanStates
import Definitions.hex_10.hex_31.Def_QMAPerfectCompleteness_Proof_PolyTimeComposition
import Definitions.hex_59.hex_ec.Def_QMAPerfectCompleteness_Proof_RawCircuitEncoding
import Definitions.hex_cf.hex_74.Def_QMAPerfectCompleteness_Proof_RecipeCompositeWriters
import Definitions.hex_e8.hex_86.Def_QMAPerfectCompleteness_Proof_RecipeLeafWriter
import Definitions.hex_fe.hex_51.Def_QMAPerfectCompleteness_Proof_RecipeNormalization
import Definitions.hex_b8.hex_af.Def_QMAPerfectCompleteness_Proof_RecipeWriterContext
import Definitions.hex_ec.hex_91.Def_QMAPerfectCompleteness_Proof_Repetition
import Definitions.hex_34.hex_98.Def_QMAPerfectCompleteness_Proof_RepetitionCircuit
import Definitions.hex_76.hex_c3.Def_QMAPerfectCompleteness_Proof_RepetitionEncoding
import Definitions.hex_17.hex_44.Def_QMAPerfectCompleteness_Proof_ReversibleGadgets
import Definitions.hex_cd.hex_8a.Def_QMAPerfectCompleteness_Proof_StackEmbedding
import Definitions.hex_41.hex_5d.Def_QMAPerfectCompleteness_Proof_StackTransfers
import Definitions.hex_70.hex_6e.Def_QMAPerfectCompleteness_Proof_StreamWriterTM
import Definitions.hex_09.hex_03.Def_QMAPerfectCompleteness_Proof_StructuredStackCode
import Definitions.hex_4d.hex_31.Def_QMAPerfectCompleteness_Proof_UnaryEvaluator
import Definitions.hex_38.hex_4c.Def_QMAPerfectCompleteness_Proof_UnaryStackOps
import Definitions.hex_af.hex_fb.Def_QMAPerfectCompleteness_Proof_VerifierEncoding

/- Namespace registrations retained from original proof-only imports. -/
namespace QMAPerfectCompleteness.Main.DiagonalProof
end QMAPerfectCompleteness.Main.DiagonalProof
namespace QMAPerfectCompleteness.Uniformity.Expansion
end QMAPerfectCompleteness.Uniformity.Expansion



/-! Generate the complete verifier header and body with a zero count placeholder. A final
finite parser counts the emitted gates and replaces this one field. -/
set_option backward.isDefEq.respectTransparency false
namespace QMAPerfectCompleteness.Main.CircuitRecipe
open QMAPerfectCompleteness.Uniformity.StructuredStack
open QAlgorithms.Complexity (encNat)

abbrev Circuit.provisionalCode (C : Circuit) (x : Context 0) : List Bool :=
  encNat (C.proofQubits.eval (inputEnvironment x.values) []) ++
  encNat (C.ancillaQubits.eval (inputEnvironment x.values) []) ++
  encNat (C.output.eval (inputEnvironment x.values) []) ++ encNat 0 ++ C.gates.codeAt x

/-- A literal finite writer for the entire provisional circuit encoding, including all headers. -/
noncomputable def Circuit.provisionalWriter (source : SourceWriters) (C : Circuit) :
    RecipeWriter 0 C.provisionalCode := by
  let H := Writer.append (fieldWriter 0 C.proofQubits)
    (Writer.append (fieldWriter 0 C.ancillaQubits)
      (Writer.append (fieldWriter 0 C.output) (Writer.literal (encNat 0))))
  let W := Writer.append H (C.gates.compiledWriter source 0)
  apply W.congr
  intro x B hx
  simp only [Circuit.provisionalCode,inputContext,List.ofFn_zero,List.append_assoc]

end QMAPerfectCompleteness.Main.CircuitRecipe


