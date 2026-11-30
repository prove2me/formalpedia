-- Prove2me | Definitions.hex_e8.hex_86.Def_QMAPerfectCompleteness_Proof_RecipeLeafWriter
-- name    : QMAPerfectCompleteness_Proof_RecipeLeafWriter
-- status  : Definition
-- author  : @Dorian Rudolph
-- created : 2026-11-14T15:16:17.056952+00:00
-- url     : https://prove2.me/theorems/e886fd03-d83f-4ccf-910a-f5d9fe94bafb
-- title:
--   Serialization of literal recipe instructions
-- statement:
--   Defines writer primitives for expression-valued unary wire fields and literal gate templates. The evaluated tag and address fields are appended to the reversed output buffer using the shared recipe context.
-- source:
--   Formalization auxiliary for ~/research/qma1z/main.tex, the uniform circuit implementation supporting Section 3.3 and the proof of Theorem 1.1. Original Lean source: commit bbe19efbde567e5c8f7fe21655fd0c4da3573e4d, Solutions/RecipeLeafWriter.lean, retained declaration span lines 8–30.

/- Generated from Solutions.RecipeLeafWriter by authoritative Stage-2 skeleton subtraction.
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



/-! Serialize the literal gate templates in a circuit recipe using checked unary evaluators. -/
set_option backward.isDefEq.respectTransparency false
namespace QMAPerfectCompleteness.Main.CircuitRecipe
open QMAPerfectCompleteness.Uniformity.StructuredStack

abbrev readInputs {d : ℕ} : Inputs d ↪ ReadOnly d := Function.Embedding.inl

noncomputable def fieldWriter (d : ℕ) (e : Expr) :
    RecipeWriter d (fun x=>QAlgorithms.Complexity.encNat (e.eval (inputEnvironment x.values) (inputContext x.values))) := by
  let W := (Writer.field (e.evaluator d)).adapt Context.encode Context.Valid readInputs
    Context.values Polynomial.X (by intro x a; rfl)
    (by intro x B hx; simpa using hx.1)
  apply W.congr
  intro x B hx
  simp only [Expr.value,inputAddress,hx.2.1]

noncomputable def wireFieldsWriter (d : ℕ) (wires : List Expr) :
    RecipeWriter d (fun x=>wires.flatMap (fun e=>QAlgorithms.Complexity.encNat
      (e.eval (inputEnvironment x.values) (inputContext x.values)))) :=
  match wires with
  | [] => Writer.empty
  | e::es => (fieldWriter d e).append (wireFieldsWriter d es)

noncomputable def gateWriter (d : ℕ) (tag : ℕ) (wires : List Expr) :
    RecipeWriter d (fun x=>((Recipe.emit tag wires).eval (inputEnvironment x.values)
      (inputContext x.values) x.source).flatMap RawEncoding.Instruction.encode) := by
  simpa [Recipe.eval,RawEncoding.Instruction.encode,List.flatMap_map,Function.comp_def] using
    (Writer.literal (QAlgorithms.Complexity.encNat tag)).append (wireFieldsWriter d wires)

end QMAPerfectCompleteness.Main.CircuitRecipe


