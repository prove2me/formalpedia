-- Prove2me | Definitions.hex_a6.hex_55.Def_NCTBatch229
-- name    : NCTBatch229
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:52:55.711684+00:00
-- url     : https://prove2.me/theorems/a655638b-6915-58d6-bf60-e3fb5a8b3805
-- title:
--   The decision rule for the binary game
-- statement:
--   The finite decision rule reads the canonical answers, Pauli labels and auxiliary data. Its cases identify the binary game used by the executable verifier.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Introspection/DecisionKernelAnswers.lean
--   Companion modules in the same revision include MIPRE.Background.Introspection.DecisionKernelInput, MIPRE.Background.Introspection.BinaryGame, MIPRE.Background.Introspection.DecisionKernel, MIPRE.Background.Introspection.DecisionKernelCanonical, MIPRE.Background.Introspection.DecisionKernelPauli.

import Definitions.hex_32.hex_3c.Def_NCTBatch220
import Definitions.hex_ce.hex_12.Def_NCTBatch208
import Definitions.hex_c3.hex_75.Def_NCTBatch051
import Definitions.hex_4e.hex_6c.Def_NCTBatch053
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_8c.hex_a1.Def_NCTBatch213
import Definitions.hex_44.hex_a4.Def_NCTBatch157
import Definitions.hex_a0.hex_b5.Def_NCTBatch225
import Definitions.hex_ef.hex_f1.Def_NCTBatch209

/- MIPRE.Background.Introspection.DecisionKernelInput -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Canonical raw input parsing for the introspection decision kernel

Only the fixed finite question labels are decoded by a lookup table. The
source programs arrive as typed compiler metadata, never through a claimed
polynomial-time decoder for arbitrary program syntax.
-/

noncomputable section
namespace MIPRE.Introspection.DecisionKernel
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram

abbrev Label := QuestionType QLD.Ty 7
abbrev Fields := ℕ × Label × BitStr × Label × BitStr × BitStr × BitStr
abbrev Input := DecisionPreparation.KernelInput

def labelKeys : List Data := (Finset.univ.image (encode : Label → Data)).toList
def labelOption (d : Data) : Option Label := if d ∈ labelKeys then decode d else none

theorem table_not_mem (f : Data → Data) (xs : List Data) (d : Data)
    (h : d ∉ xs) : finiteTable f xs d = .nil := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [finiteTable, PolyTimeFun.ite_apply, ap₂_apply, treeEq_apply, id_apply, const_apply,
      h.1, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

def labelDecoder : PolyTimeFun Data (Option Label) := by
  let table := finiteTable (fun d => encode (labelOption d)) labelKeys
  exact {
    toFun := labelOption
    code := table.code
    closed := table.closed
    timeBound := table.timeBound
    computes := fun d => by
      obtain ⟨t, ht, hr⟩ := table.computes d
      have he : table d = encode (labelOption d) := by
        by_cases h : d ∈ labelKeys
        · exact finiteTable_apply_of_mem _ _ _ h
        · rw [table_not_mem _ _ _ h]
          simp only [labelOption, if_neg h]
          rfl
      rw [he] at hr
      exact ⟨t, ht, hr⟩ }

def labelReader : PolyTimeFun Data Label :=
  (finiteFunction (fun t : Option Label => t.getD (.inl (.pauli .X)))).comp labelDecoder

@[simp] theorem labelReader_encode (t : Label) : labelReader (encode t) = t := by
  have ht : encode t ∈ labelKeys := by simp [labelKeys]
  simp [labelReader, labelDecoder, labelOption, ht, SizedEncoding.decode_encode]

def tailN : ℕ → PolyTimeFun Data Data
  | 0 => PolyTimeFun.id Data
  | n + 1 => treeTail.comp (tailN n)

def indexField : PolyTimeFun Data ℕ := readNat.comp treeHead
def leftLabelField : PolyTimeFun Data Label := labelReader.comp (treeHead.comp (tailN 1))
def leftQuestionField : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp (tailN 2))
def rightLabelField : PolyTimeFun Data Label := labelReader.comp (treeHead.comp (tailN 3))
def rightQuestionField : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp (tailN 4))
def leftAnswerField : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp (tailN 5))
def rightAnswerField : PolyTimeFun Data BitStr := readBits.comp (tailN 6)

def readFields : PolyTimeFun Data Fields :=
  indexField.pair (leftLabelField.pair (leftQuestionField.pair
    (rightLabelField.pair (rightQuestionField.pair (leftAnswerField.pair rightAnswerField)))))

@[simp] theorem readFields_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    readFields (encode (n,T,x,U,y,a,b)) = (n,T,x,U,y,a,b) := by
  simp [readFields, indexField, leftLabelField, leftQuestionField, rightLabelField,
    rightQuestionField, leftAnswerField, rightAnswerField, tailN,
    encode_prod, readBits_encode, readNat_encode]

@[simp] theorem leftLabelField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    leftLabelField (encode (n,T,x,U,y,a,b)) = T :=
  congrArg (fun z : Fields => z.2.1) (readFields_encode n T U x y a b)

@[simp] theorem leftQuestionField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    leftQuestionField (encode (n,T,x,U,y,a,b)) = x :=
  congrArg (fun z : Fields => z.2.2.1) (readFields_encode n T U x y a b)

@[simp] theorem rightLabelField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    rightLabelField (encode (n,T,x,U,y,a,b)) = U :=
  congrArg (fun z : Fields => z.2.2.2.1) (readFields_encode n T U x y a b)

@[simp] theorem rightQuestionField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    rightQuestionField (encode (n,T,x,U,y,a,b)) = y :=
  congrArg (fun z : Fields => z.2.2.2.2.1) (readFields_encode n T U x y a b)

@[simp] theorem leftAnswerField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    leftAnswerField (encode (n,T,x,U,y,a,b)) = a :=
  congrArg (fun z : Fields => z.2.2.2.2.2.1) (readFields_encode n T U x y a b)

@[simp] theorem rightAnswerField_encode (n : ℕ) (T U : Label) (x y a b : BitStr) :
    rightAnswerField (encode (n,T,x,U,y,a,b)) = b :=
  congrArg (fun z : Fields => z.2.2.2.2.2.2) (readFields_encode n T U x y a b)

def raw : PolyTimeFun Input Data := fst
def metadata : PolyTimeFun Input DecisionPreparation.Metadata := fst.comp snd
def resourceTail : PolyTimeFun Input (Unary × ℕ × PauliSamplerParameters.Parameters × ℕ × ℕ) :=
  snd.comp snd
def budget : PolyTimeFun Input Unary := fst.comp resourceTail
def sourceIndex : PolyTimeFun Input ℕ := fst.comp (snd.comp resourceTail)
def parameters : PolyTimeFun Input PauliSamplerParameters.Parameters :=
  fst.comp (snd.comp (snd.comp resourceTail))
def registerWidth : PolyTimeFun Input ℕ := fst.comp (snd.comp (snd.comp (snd.comp resourceTail)))
def originalCutoff : PolyTimeFun Input ℕ := snd.comp (snd.comp (snd.comp (snd.comp resourceTail)))
def sourceSampler : PolyTimeFun Input Prog := fst.comp (fst.comp metadata)
def sourceDecider : PolyTimeFun Input Prog := snd.comp (fst.comp metadata)

def leftType : PolyTimeFun Input Label := leftLabelField.comp raw
def rightType : PolyTimeFun Input Label := rightLabelField.comp raw
def leftQuestion : PolyTimeFun Input BitStr := leftQuestionField.comp raw
def rightQuestion : PolyTimeFun Input BitStr := rightQuestionField.comp raw
def leftBits : PolyTimeFun Input BitStr := leftAnswerField.comp raw
def rightBits : PolyTimeFun Input BitStr := rightAnswerField.comp raw

def canonical : PolyTimeFun Input Bool := equal raw (encoded.comp (readFields.comp raw))

theorem canonical_encode (M : DecisionPreparation.Metadata) (clock : Unary) (N Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (n : ℕ) (T U : Label) (x y a b : BitStr) :
    canonical (encode (n,T,x,U,y,a,b),M,clock,N,p,Q,R) = true := by
  simp [canonical, raw, readFields_encode, equal_iff]

end MIPRE.Introspection.DecisionKernel
end

end

/- MIPRE.Background.Introspection.BinaryGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Perfect PCC completeness of the concrete full typed introspection game

The sampler is the twenty-six-type Pauli CL presentation, with all auxiliary
vertices, and the predicate is the actual parsed introspection predicate with
the QLD decider. A perfect original PCC strategy gives a perfect PCC strategy
on the common seed register tensor the original auxiliary space tensor one
qubit. Original CL seeds are arbitrary binary CL functions on the full qubit register; no executable
compiler or arbitrary seed-padding claim is made here.
-/

noncomputable section
namespace MIPRE.Introspection.BinaryComplete
open Matrix Finset Classical
set_option linter.unusedSectionVars false

variable {F A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] {m d ℓ t : ℕ} [NeZero m]
  (L : Bool → CL.CLFun (ZMod 2) (Coord m t) ℓ)
  (D : Seed m t → Seed m t → A → A → Bool)

abbrev Question (m t ℓ : ℕ) :=
  CL.Detyping.Question (QuestionType QLD.Ty ℓ) (Fin ((3*m+3)*t))

def pauliCheck (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (p q : QLD.Ty) (x y : Fin ((3*m+3)*t) → ZMod 2) :
    QLD.Answer F m d → QLD.Answer F m d → Bool :=
  QLD.accepts hm (QLD.PauliCL.binaryQuestion b p x) (QLD.PauliCL.binaryQuestion b q y)

def game (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F) :=
  TypedEstimates.parsedGame QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.binaryPresentation hm b) L (project (d := d) b) D (pauliCheck hm b)

def query (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (p : QuestionType QLD.Ty ℓ) (c : QLD.Content F m) : Question m t ℓ :=
  (p, (TypedPresentation.family (QLD.PauliCL.binaryPresentation hm b) p).eval
    (QLD.PauliCL.binaryVectorEquiv b (QLD.PauliCL.contentVector c)))

variable (R : SyncStrategy (Honest.sourceGame L D).doubled)

def op (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hL : ∀ w, (L w).SupportedOn univ) (q : Question m t ℓ) :
    Answer F A m t d → Matrix (Space L D R) (Space L D R) ℂ :=
  match q.1 with
  | .inl p => pauliOp b L D R hm (QLD.PauliCL.binaryQuestion b p q.2)
  | .inr p => auxOp L D R hL p

theorem op_isPVM (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hL : ∀ w, (L w).SupportedOn univ) (q : Question m t ℓ) :
    IsPVM (op (d := d) L D R hm b hL q) := by
  rcases q with ⟨q,x⟩
  cases q with
  | inl p => exact pauliOp_isPVM b L D R hm _
  | inr p => exact auxOp_isPVM L D R hL p

theorem op_query (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hL : ∀ w, (L w).SupportedOn univ) (p : QuestionType QLD.Ty ℓ)
    (c : QLD.Content F m) (a : Answer F A m t d) :
    op L D R hm b hL (query hm b p c) a = sampleOp b L D R hm hL c p a := by
  cases p with
  | inl p =>
    change pauliOp b L D R hm (QLD.PauliCL.binaryQuestion b p
      ((QLD.PauliCL.binaryPresentation hm b p).eval _)) a = _
    rw [QLD.PauliCL.binaryQuestion_presentation]
    rfl
  | inr p => rfl

set_option backward.isDefEq.respectTransparency false in
theorem check_query (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (p q : QuestionType QLD.Ty ℓ) (c : QLD.Content F m) (a a' : Answer F A m t d) :
    (game L D hm b).D (query hm b p c) (query hm b q c) a a' =
      sampleCheck b L D hm c p q a a' := by
  change TypedEstimates.questionCheck L (.pauli .X) (.pauli .Z) (project b) D (pauliCheck hm b)
    (query hm b p c) (query hm b q c) a a' = _
  cases p <;> cases q <;> cases a <;> cases a' <;>
    simp only [TypedEstimates.questionCheck, sampleCheck, TypedPredicate.check,
      query, TypedPresentation.family, pauliCheck, QLD.PauliCL.binaryQuestion_presentation]

/-- A positive-probability question pair retains an actual common content
witness and an edge of the full introspection graph. -/
theorem game_positive_content (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (q r : Question m t ℓ)
    (h : 0 < (game (d := d) L D hm b).μ q r) :
    ∃ (c : QLD.Content F m) (p s : QuestionType QLD.Ty ℓ),
      TypeGraph.Adj QLD.adj (.pauli .X) (.pauli .Z) p s ∧
      q = query hm b p c ∧ r = query hm b s c := by
  let E := TypeGraph.Adj (ℓ := ℓ) QLD.adj (.pauli .X) (.pauli .Z)
  let P := fun _ : Bool => TypedPresentation.family (ℓ := ℓ) (QLD.PauliCL.binaryPresentation hm b)
  have hex : ∃ z : CL.Detyping.TypedSeed E (Fin ((3*m+3)*t)),
      (CL.Detyping.typedQuestion P false z, CL.Detyping.typedQuestion P true z) = (q,r) := by
    by_contra hn
    push Not at hn
    have hz : (game (d := d) L D hm b).μ q r = 0 := by
      change SampledGame.dist (CL.Detyping.typedQuestion P false)
        (CL.Detyping.typedQuestion P true) q r = 0
      simp only [SampledGame.dist, if_neg (hn _), sum_const_zero, mul_zero]
    rw [hz] at h
    exact (lt_irrefl 0 h).elim
  obtain ⟨⟨e,x⟩,he⟩ := hex
  obtain ⟨c,hc⟩ := (QLD.PauliCL.contentEquiv.trans
    (QLD.PauliCL.binaryVectorEquiv (m := m) b).toEquiv).surjective x
  change QLD.PauliCL.binaryVectorEquiv b (QLD.PauliCL.contentVector c) = x at hc
  subst x
  refine ⟨c,e.val.1,e.val.2,?_,?_,?_⟩
  · simpa only [CL.Graph.edges, mem_filter, mem_univ, true_and] using e.property
  · exact (congrArg Prod.fst he).symm
  · exact (congrArg Prod.snd he).symm

theorem op_commute (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F) (hb : LowDegree.IsSelfDualBasis b)
    (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC)
    (q r : Question m t ℓ) (h : 0 < (game (d := d) L D hm b).μ q r)
    (a a' : Answer F A m t d) :
    Commute (op L D R hm b hL q a) (op L D R hm b hL r a') := by
  obtain ⟨c,p,s,he,rfl,rfl⟩ := game_positive_content L D hm b q r h
  rw [op_query, op_query]
  exact sampleOp_commute b L D R hb hm hL hR c p s he a a'

theorem op_reject (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F) (hb : LowDegree.IsSelfDualBasis b)
    (hd : 1 ≤ d) (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) (hv : R.value = 1)
    (q r : Question m t ℓ) (h : 0 < (game (d := d) L D hm b).μ q r)
    (a a' : Answer F A m t d) (hr : (game L D hm b).D q r a a' = false) :
    op L D R hm b hL q a * op L D R hm b hL r a' = 0 := by
  obtain ⟨c,p,s,he,rfl,rfl⟩ := game_positive_content L D hm b q r h
  rw [op_query, op_query]
  rw [check_query] at hr
  exact sampleOp_reject b L D R hb hm hd hL hR hv c p s he a a' hr

/-- The actual common-carrier strategy for the complete typed game. -/
def strategy (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hL : ∀ w, (L w).SupportedOn univ) : SyncStrategy (game (d := d) L D hm b).doubled where
  d := Fintype.card (Space L D R)
  d_pos := by
    let : Nonempty (Fin R.d) := Fin.pos_iff_nonempty.mp R.d_pos
    exact Fintype.card_pos
  P :=
    { M := fun q a => registerOp (Fintype.equivFin (Space L D R)).symm (op L D R hm b hL q.2 a)
      selfAdjoint := fun q a => by
        rw [Matrix.star_eq_conjTranspose]
        exact (registerOp_isPVM _ (op_isPVM L D R hm b hL q.2)).isSelfAdjoint a
      projective := fun q a => (registerOp_isPVM _ (op_isPVM L D R hm b hL q.2)).idem a
      normalized := fun q => (registerOp_isPVM _ (op_isPVM L D R hm b hL q.2)).sum_eq_one }

theorem doubled_positive (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (p q : Bool × Question m t ℓ)
    (h : 0 < (game (d := d) L D hm b).doubled.μ p q) :
    (p.1 = false ∧ q.1 = true) ∧ 0 < (game (d := d) L D hm b).μ p.2 q.2 := by
  have ht : p.1 = false ∧ q.1 = true := by
    by_contra hn
    simp only [Game.doubled_μ, if_neg hn] at h
    exact (lt_irrefl 0 h).elim
  exact ⟨ht,by simpa only [Game.doubled_μ, if_pos ht] using h⟩

set_option backward.isDefEq.respectTransparency false in
theorem strategy_isPCC (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F) (hb : LowDegree.IsSelfDualBasis b)
    (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) :
    (strategy (d := d) L D R hm b hL).IsPCC := by
  intro p q h a a'
  have hh := congrArg (registerOp (Fintype.equivFin (Space L D R)).symm)
    (op_commute L D R hm b hb hL hR p.2 q.2 (doubled_positive L D hm b p q h).2 a a').eq
  simpa only [strategy, registerOp_mul] using hh

set_option backward.isDefEq.respectTransparency false in
theorem strategy_value (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F) (hb : LowDegree.IsSelfDualBasis b)
    (hd : 1 ≤ d) (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) (hv : R.value = 1) :
    (strategy (d := d) L D R hm b hL).value = 1 := by
  rw [SyncStrategy.value_eq_tracialValue]
  apply tracialValue_eq_one_of_re_eq_zero
  intro p q h a a' hr
  obtain ⟨ht,hμ⟩ := doubled_positive L D hm b p q h
  have hd' : (game L D hm b).D p.2 q.2 a a' = false := by
    change (if p.1 = false ∧ q.1 = true then (game L D hm b).D p.2 q.2 a a' else false) = false at hr
    simpa only [if_pos ht] using hr
  have hh := congrArg (registerOp (Fintype.equivFin (Space L D R)).symm)
    (op_reject L D R hm b hb hd hL hR hv p.2 q.2 hμ a a' hd')
  rw [show registerOp (Fintype.equivFin (Space L D R)).symm
    (0 : Matrix (Space L D R) (Space L D R) ℂ) = 0 from rfl] at hh
  have hz : (strategy (d := d) L D R hm b hL).P.M p a * (strategy L D R hm b hL).P.M q a' = 0 := by
    simpa only [strategy, registerOp_mul] using hh
  rw [hz, normalizedTrace_apply, Matrix.trace_zero, mul_zero, Complex.zero_re]

/-- Full typed-game completeness with explicit register and source dimension. -/
theorem exists_perfectPCC (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F) (hb : LowDegree.IsSelfDualBasis b)
    (hd : 1 ≤ d) (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) (hv : R.value = 1) :
    ∃ Q : SyncStrategy (game (d := d) L D hm b).doubled,
      Q.IsPCC ∧ Q.value = 1 ∧ Q.d = 2 * Fintype.card (Seed m t) * R.d := by
  refine ⟨strategy L D R hm b hL, strategy_isPCC L D R hm b hb hL hR,
    strategy_value L D R hm b hb hd hL hR hv, ?_⟩
  simp [strategy, Space, Fintype.card_prod]
  ring

end MIPRE.Introspection.BinaryComplete
end

end

/- MIPRE.Background.Introspection.DecisionKernel -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual introspection decision kernel

The preparer supplies one shared clock, the source programs, the exponential
index, and the canonical Pauli parameters. This kernel parses the raw typed
input, runs the actual Pauli predicate and endpoint parsers, and composes them
with both orientations of the guarded auxiliary predicate.
-/

noncomputable section
namespace MIPRE.Introspection.DecisionKernel
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)

/-- The ambient question dimension is polynomial in the explicit unary parameters. -/
def questionDimension : PolyTimeFun Input ℕ :=
  ap₂ addUnary (const 0) ((LowDegree.DegreeArithmetic.mulUnaryProg).comp
    ((QLD.PauliBinaryProgram.coordinateCount.comp parameters).pair (fst.comp parameters)))

theorem questionDimension_apply (z : Input) :
    questionDimension z = (3 * (parameters z).2.2.length + 3) * (parameters z).1.length := by
  have he := QLD.PauliBinaryProgram.coordinateCount_apply
    (parameters z).1 (parameters z).2.1 (parameters z).2.2
  simp only [questionDimension, ap₂_apply, comp_apply, pair_apply, fst_apply, const_apply,
    LowDegree.DegreeArithmetic.mulUnaryProg_apply, addUnary_apply, length_unary, Nat.zero_add]
  rw [he, length_unary]

def questionLengths : PolyTimeFun Input Bool :=
  andCheck (equal (lengthNat.comp leftQuestion) questionDimension)
    (equal (lengthNat.comp rightQuestion) questionDimension)

/-- Allocate only as many dummy prefix bits as the input already supplies.
Every formatted auxiliary endpoint supplies at least one full register. -/
def zeroPrefix : PolyTimeFun Input BitStr :=
  (map (const false)).comp
    (DynamicParser.takeBits.comp ((ap₂ append leftBits rightBits).pair registerWidth))

theorem zeroPrefix_apply (z : Input) :
    zeroPrefix z = List.replicate (min (registerWidth z) ((leftBits z).length + (rightBits z).length))
      false := by
  simp only [zeroPrefix, comp_apply, map_apply, pair_apply, ap₂_apply, append_apply,
    DynamicParser.takeBits_apply]
  change (((leftBits z) ++ (rightBits z)).take (registerWidth z)).map
    (fun _ : Bool => false) = _
  have he (l : List Bool) : l.map (fun _ => false) = List.replicate l.length false := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simpa only [List.map_cons, List.length_cons, List.replicate_succ] using
        (congrArg (List.cons false) ih)
  rw [he, List.length_take, List.length_append]

theorem zeroPrefix_of_length (z : Input)
    (h : registerWidth z ≤ (leftBits z).length + (rightBits z).length) :
    zeroPrefix z = List.replicate (registerWidth z) false := by
  rw [zeroPrefix_apply, Nat.min_eq_left h]

def sourceContext : PolyTimeFun Input AuxiliarySource.Context :=
  budget.pair (sourceSampler.pair (sourceIndex.pair
    ((const false).pair ((const 1).pair zeroPrefix))))

def sourceDimension (U : ClockedUniversalMachine) : PolyTimeFun Input ℕ :=
  (SourcePadding.Program.dimension U).comp sourceContext

def auxiliaryInput (U : ClockedUniversalMachine) :
    PolyTimeFun Input (AuxiliaryDecision.Input QLD.Ty 7) :=
  (sourceContext.pair
    ((registerWidth.pair (originalCutoff.pair ((sourceDimension U).pair sourceDecider))).pair
      parameters)).pair ((leftType.pair leftBits).pair (rightType.pair rightBits))

/-- Full Pauli answer bytes are converted to the same self-dual register
coordinates used by the source checks. -/
def project : PolyTimeFun (AuxiliaryDecision.Input QLD.Ty 7) BitStr :=
  (snd.comp QLD.PauliBinaryProgram.fullAnswer).comp
    (AuxiliaryDecision.pauliParameters.pair AuxiliaryDecision.leftBits)

def auxiliary (U : ClockedUniversalMachine) : PolyTimeFun Input Bool :=
  (AuxiliaryDecision.guarded U (.pauli .X) (.pauli .Z) project).comp (auxiliaryInput U)

def isPauli : Label → Bool
  | .inl _ => true
  | .inr _ => false

def pauliLabel : Label → QLD.Ty
  | .inl t => t
  | .inr _ => .pauli .X

def leftIsPauli : PolyTimeFun Input Bool := (finiteFunction isPauli).comp leftType
def rightIsPauli : PolyTimeFun Input Bool := (finiteFunction isPauli).comp rightType
def leftPauliPayload : PolyTimeFun Input QLD.PauliBinaryProgram.Payload :=
  ((finiteFunction pauliLabel).comp leftType).pair (leftQuestion.pair leftBits)
def rightPauliPayload : PolyTimeFun Input QLD.PauliBinaryProgram.Payload :=
  ((finiteFunction pauliLabel).comp rightType).pair (rightQuestion.pair rightBits)

def leftPauliFormat : PolyTimeFun Input Bool :=
  ite leftIsPauli (QLD.PauliBinaryProgram.endpointValid.comp (parameters.pair leftPauliPayload))
    (const true)
def rightPauliFormat : PolyTimeFun Input Bool :=
  ite rightIsPauli (QLD.PauliBinaryProgram.endpointValid.comp (parameters.pair rightPauliPayload))
    (const true)

def pauli : PolyTimeFun Input Bool :=
  ite (andCheck leftIsPauli rightIsPauli)
    (QLD.PauliBinaryProgram.program.comp
      (parameters.pair (leftPauliPayload.pair rightPauliPayload))) (const true)

/-- One polynomial-time kernel handles every raw input. -/
def program (U : ClockedUniversalMachine) : PolyTimeFun Input Bool :=
  andCheck canonical (andCheck questionLengths
    (andCheck leftPauliFormat (andCheck rightPauliFormat (andCheck pauli (auxiliary U)))))

theorem program_iff (U : ClockedUniversalMachine) (z : Input) :
    program U z = true ↔ canonical z = true ∧ questionLengths z = true ∧
      leftPauliFormat z = true ∧ rightPauliFormat z = true ∧
      pauli z = true ∧ auxiliary U z = true := by
  simp only [program, andCheck_iff]

theorem auxiliaryInput_apply (U : ClockedUniversalMachine) (z : Input) :
    auxiliaryInput U z =
      ((sourceContext z,
        ((registerWidth z, originalCutoff z, sourceDimension U z, sourceDecider z), parameters z)),
        (leftType z, leftBits z), (rightType z, rightBits z)) := rfl

theorem sourceContext_apply (z : Input) :
    sourceContext z = (budget z, sourceSampler z, sourceIndex z, false, 1, zeroPrefix z) := rfl

set_option maxRecDepth 4096 in
theorem pauli_apply (z : Input) :
    pauli z = if andCheck leftIsPauli rightIsPauli z then
      QLD.PauliBinaryProgram.program
        (parameters z, leftPauliPayload z, rightPauliPayload z) else true := rfl

end MIPRE.Introspection.DecisionKernel
end

end

/- MIPRE.Background.Introspection.DecisionKernelCanonical -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The decision kernel on canonical verifier inputs

The resource tuple supplied by preparation is identified with the canonical
bounded-source context used in the auxiliary correctness proofs.
-/

noncomputable section
namespace MIPRE.Introspection.DecisionKernel
open Cost Cost.PolyTimeFun SourcePadding.Program
set_option backward.isDefEq.respectTransparency false

/-- Canonical prepared input with explicit register parameters. -/
def canonicalInput (V : Verifier 7) (lam n Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (T U : Label) (x y a b : BitStr) : Input :=
  (encode (n,T,x,U,y,a,b),((V.sampler.prog,V.decider.prog),lam),
    unary (ansBound 5 lam n),2 ^ n,p,Q,R)

theorem canonicalInput_fields (V : Verifier 7) (lam n Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (T U : Label) (x y a b : BitStr) :
    leftType (canonicalInput V lam n Q R p T U x y a b) = T ∧
      rightType (canonicalInput V lam n Q R p T U x y a b) = U ∧
      leftBits (canonicalInput V lam n Q R p T U x y a b) = a ∧
      rightBits (canonicalInput V lam n Q R p T U x y a b) = b := by
  simp only [canonicalInput, leftType, rightType, leftBits, rightBits, raw, comp_apply,
    fst_apply, leftLabelField_encode, rightLabelField_encode,
    leftAnswerField_encode, rightAnswerField_encode, and_self]

theorem sourceContext_canonical (V : Verifier 7) (lam n Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (T U : Label) (x y a b : BitStr)
    (hab : Q ≤ a.length + b.length) :
    sourceContext (canonicalInput V lam n Q R p T U x y a b) =
      queryContext V lam n false 0 (0 : Fin Q → CL.𝔽₂) := by
  have hz := zeroPrefix_of_length (canonicalInput V lam n Q R p T U x y a b)
    (by simpa only [canonicalInput_fields, registerWidth, resourceTail, canonicalInput,
      comp_apply, fst_apply, snd_apply, leftBits, rightBits, raw,
      leftAnswerField_encode, rightAnswerField_encode] using hab)
  rw [sourceContext_apply,hz]
  simp only [budget, sourceSampler, sourceIndex, resourceTail, metadata, registerWidth,
    canonicalInput, comp_apply, fst_apply, snd_apply, queryContext,
    CL.Detyping.toBits_zero, Nat.zero_add]

theorem auxiliaryInput_canonical (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n) (Q R : ℕ)
    (p : PauliSamplerParameters.Parameters) (T U : Label) (x y a b : BitStr)
    (hab : Q ≤ a.length + b.length) :
    auxiliaryInput W (canonicalInput V lam n Q R p T U x y a b) =
      AuxiliaryDecision.canonical V lam n Q R p T U a b := by
  have hc := sourceContext_canonical V lam n Q R p T U x y a b hab
  have hd : sourceDimension W (canonicalInput V lam n Q R p T U x y a b) =
      V.sampler.dim (2 ^ n) := by
    rw [sourceDimension, comp_apply, hc]
    exact queryContext_dimension W V hV hn false 0 0
  rw [auxiliaryInput_apply,hc,hd]
  simp only [AuxiliaryDecision.canonical, registerWidth, originalCutoff, sourceDecider,
    metadata, parameters, resourceTail, canonicalInput, leftType, rightType, leftBits,
    rightBits, raw, comp_apply, fst_apply, snd_apply, leftLabelField_encode,
    rightLabelField_encode, leftAnswerField_encode, rightAnswerField_encode]

end MIPRE.Introspection.DecisionKernel
end

end

/- MIPRE.Background.Introspection.DecisionKernelPauli -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Pauli semantics of the actual prepared decision kernel -/

noncomputable section
namespace MIPRE.Introspection.DecisionKernel
open Cost Cost.PolyTimeFun AuxiliaryProgram SAT
set_option backward.isDefEq.respectTransparency false

variable (V : Verifier 7) (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters)
  (T U : Label) (x y a b : BitStr)

theorem canonical_canonicalInput :
    canonical (canonicalInput V lam n Q R p T U x y a b) = true :=
  canonical_encode _ _ _ _ _ _ _ _ _ _ _ _ _

theorem questionLengths_canonicalInput :
    questionLengths (canonicalInput V lam n Q R p T U x y a b) = true ↔
      x.length = (3 * p.2.2.length + 3) * p.1.length ∧
      y.length = (3 * p.2.2.length + 3) * p.1.length := by
  rw [questionLengths, andCheck_iff]
  simp only [equal_iff, comp_apply, CL.Detyping.DeciderProgram.lengthNat_apply,
    questionDimension_apply, parameters, resourceTail, canonicalInput, fst_apply,
    snd_apply, leftQuestion, rightQuestion, raw, leftQuestionField_encode,
    rightQuestionField_encode]

theorem leftPauliFormat_canonicalInput (t : QLD.Ty) :
    leftPauliFormat (canonicalInput V lam n Q R p (.inl t) U x y a b) =
      QLD.PauliBinaryProgram.endpointValid (p,t,x,a) := by
  simp only [leftPauliFormat, PolyTimeFun.ite_apply, leftIsPauli, comp_apply,
    finiteFunction_apply, leftType, raw, canonicalInput, fst_apply, leftLabelField_encode,
    isPauli, ↓reduceIte, pair_apply, leftPauliPayload, pauliLabel, leftQuestion,
    leftQuestionField_encode, leftBits, leftAnswerField_encode,
    parameters, resourceTail, snd_apply]

theorem rightPauliFormat_canonicalInput (u : QLD.Ty) :
    rightPauliFormat (canonicalInput V lam n Q R p T (.inl u) x y a b) =
      QLD.PauliBinaryProgram.endpointValid (p,u,y,b) := by
  simp only [rightPauliFormat, PolyTimeFun.ite_apply, rightIsPauli, comp_apply,
    finiteFunction_apply, rightType, raw, canonicalInput, fst_apply, rightLabelField_encode,
    isPauli, ↓reduceIte, pair_apply, rightPauliPayload, pauliLabel, rightQuestion,
    rightQuestionField_encode, rightBits, rightAnswerField_encode,
    parameters, resourceTail, snd_apply]

theorem pauli_canonicalInput (t u : QLD.Ty) :
    pauli (canonicalInput V lam n Q R p (.inl t) (.inl u) x y a b) =
      QLD.PauliBinaryProgram.program (p,(t,x,a),(u,y,b)) := by
  rw [pauli_apply]
  simp only [andCheck, PolyTimeFun.ite_apply, leftIsPauli, rightIsPauli, comp_apply,
    finiteFunction_apply, leftType, rightType, raw, canonicalInput, fst_apply,
    leftLabelField_encode, rightLabelField_encode, isPauli, ↓reduceIte,
    leftPauliPayload, rightPauliPayload, pair_apply, pauliLabel, leftQuestion,
    rightQuestion, leftQuestionField_encode, rightQuestionField_encode, leftBits,
    rightBits, leftAnswerField_encode, rightAnswerField_encode, parameters, resourceTail,
    snd_apply]

omit p T U in
/-- Every actual Pauli-pair computation agrees with QLD on the decoded raw bytes. -/
theorem program_pauli_iff (W : ClockedUniversalMachine)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (t u : QLD.Ty)
    (hx : x.length = (3 * 2 ^ j + 3) * k)
    (hy : y.length = (3 * 2 ^ j + 3) * k) :
    let p : PauliSamplerParameters.Parameters := (unary k,unary j,unary (2 ^ j))
    program W (canonicalInput V lam n Q R p (.inl t) (.inl u) x y a b) = true ↔
      QLD.PauliBinaryProgram.endpointValid (p,t,x,a) = true ∧
      QLD.PauliBinaryProgram.endpointValid (p,u,y,b) = true ∧
      QLD.accepts hm (QLD.PauliBinaryProgram.questionOfBits k hk hodd j t x)
        (QLD.PauliBinaryProgram.questionOfBits k hk hodd j u y)
        (QLD.PauliAnswerProgram.decodeBits (shoupBinField k hk) (2 ^ j) 1 t a)
        (QLD.PauliAnswerProgram.decodeBits (shoupBinField k hk) (2 ^ j) 1 u b) = true ∧
      auxiliary W (canonicalInput V lam n Q R p (.inl t) (.inl u) x y a b) = true := by
  dsimp only
  rw [program_iff, canonical_canonicalInput, questionLengths_canonicalInput,
    leftPauliFormat_canonicalInput, rightPauliFormat_canonicalInput, pauli_canonicalInput,
    QLD.PauliBinaryProgram.program_ofBits_iff k hk hodd j hj hm t u x y a b hx hy]
  simp only [length_unary, hx, hy, true_and]
  tauto

omit p T U x y in
/-- The callback uses the same explicit full-register numbering as the semantic Pauli outcome. -/
theorem project_canonicalInput (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j m : ℕ) (W : QLD.Bas) (u : Label)
    (ha : (QLD.PauliAnswerProgram.parser (.pauli W,unary m,unary k,unary 1,a)).1 = true) :
    project (AuxiliaryDecision.canonical V lam n Q R (unary k,unary j,unary m)
      (.inl (.pauli W)) u a b) =
      CL.toBits (QLD.PauliFullAnswerProgram.registerVector (shoupSelfDualNormalBasis k hk hodd)
        (QLD.PauliFullAnswerProgram.decodedOutcome (shoupBinField k hk) m W a)) := by
  change (QLD.PauliBinaryProgram.fullAnswer ((unary k,unary j,unary m),a)).2 = _
  rw [QLD.PauliBinaryProgram.fullAnswer_apply,
    QLD.PauliFullAnswerProgram.program_raw k hk hodd m W a ha]

end MIPRE.Introspection.DecisionKernel
end

end

/- MIPRE.Background.Introspection.DecisionKernelAnswers -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The finite answer decoder for the actual decision kernel -/

noncomputable section
namespace MIPRE.Introspection.DecisionKernel
open Cost SAT
set_option backward.isDefEq.respectTransparency false

namespace Answer

def pauliDecode {k : ℕ} (E : BinField k) (m : ℕ) (t : Label) (bs : BitStr) :
    QLD.Answer E.carrier m 1 := QLD.PauliAnswerProgram.decodeBits E m 1 (pauliLabel t) bs

/-- The codomain is finite: both the source answer and the Pauli answer have
their actual bounded semantic alphabets. -/
def decode {k : ℕ} (E : BinField k) (m Q R : ℕ) (t : Label) (bs : BitStr) :
    ParsedAnswer (Fin Q → CL.𝔽₂) (Verifier.Answers R) (QLD.Answer E.carrier m 1) :=
  ParsedAnswer.mapPauli (pauliDecode E m) t
    (ParsedAnswer.mapAnswer (AuxiliaryAnswer.bounded R) (AuxiliaryAnswer.decode Q t bs))

@[simp] theorem decode_pauli {k : ℕ} (E : BinField k) (m Q R : ℕ)
    (T : QLD.Ty) (bs : BitStr) :
    decode E m Q R (.inl T) bs = .pauli (QLD.PauliAnswerProgram.decodeBits E m 1 T bs) := rfl

theorem questionOfBits_ty (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j : ℕ) (T : QLD.Ty) (q : BitStr) :
    (QLD.PauliBinaryProgram.questionOfBits k hk hodd j T q).ty = T := by
  cases T <;> rfl

/-- Every decoded Pauli outcome is legal even when its raw input was malformed. -/
theorem pauliDecode_format (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j : ℕ) (T : QLD.Ty) (q a : BitStr) :
    (QLD.PauliBinaryProgram.questionOfBits k hk hodd j T q).fmtOk
      (pauliDecode (shoupBinField k hk) (2 ^ j) (.inl T) a) = true := by
  have h := QLD.PauliAnswerProgram.decodeBits_format (d := 1) (shoupBinField k hk)
    (QLD.PauliBinaryProgram.questionOfBits k hk hodd j T q) a
  rw [questionOfBits_ty] at h
  exact h

def pauliProject {F : Type*} [Field F] [Algebra (ZMod 2) F] {m k : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) F) : QLD.Answer F m 1 → Fin (2 ^ m * k) → CL.𝔽₂
  | .pauliAns h => QLD.PauliFullAnswerProgram.registerVector basis h
  | _ => 0

/-- Read the executable projection at a fixed finite register size. -/
def rawProject (p : PauliSamplerParameters.Parameters) (Q : ℕ) (bs : BitStr) : Fin Q → CL.𝔽₂ :=
  CL.ofBits Q (QLD.PauliBinaryProgram.fullAnswer (p,bs)).2

theorem rawProject_pauliDecode (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j m : ℕ) (W : QLD.Bas) (a : BitStr)
    (ha : (QLD.PauliAnswerProgram.parser (.pauli W,unary m,unary k,unary 1,a)).1 = true) :
    rawProject (unary k,unary j,unary m) (2 ^ m * k) a =
      pauliProject (shoupSelfDualNormalBasis k hk hodd)
        (pauliDecode (shoupBinField k hk) m (.inl (.pauli W)) a) := by
  rw [rawProject, QLD.PauliBinaryProgram.fullAnswer_apply,
    QLD.PauliFullAnswerProgram.program_raw k hk hodd m W a ha]
  simp only [CL.ofBits_toBits, pauliDecode, pauliLabel,
    QLD.PauliFullAnswerProgram.decodeBits_pauli, pauliProject]

end Answer

theorem program_leftPauli_valid (W : ClockedUniversalMachine) (V : Verifier 7)
    (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters) (T : QLD.Ty) (U : Label)
    (x y a b : BitStr)
    (h : program W (canonicalInput V lam n Q R p (.inl T) U x y a b) = true) :
    QLD.PauliBinaryProgram.endpointValid (p,T,x,a) = true := by
  have hf := ((program_iff W _).mp h).2.2.1
  rwa [leftPauliFormat_canonicalInput] at hf

theorem program_rightPauli_valid (W : ClockedUniversalMachine) (V : Verifier 7)
    (lam n Q R : ℕ) (p : PauliSamplerParameters.Parameters) (T : Label) (U : QLD.Ty)
    (x y a b : BitStr)
    (h : program W (canonicalInput V lam n Q R p T (.inl U) x y a b) = true) :
    QLD.PauliBinaryProgram.endpointValid (p,U,y,b) = true := by
  have hf := ((program_iff W _).mp h).2.2.2.1
  rwa [rightPauliFormat_canonicalInput] at hf

end MIPRE.Introspection.DecisionKernel
end

end


