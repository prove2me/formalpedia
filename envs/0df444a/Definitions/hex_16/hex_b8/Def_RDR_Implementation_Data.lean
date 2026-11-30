-- Prove2me | Definitions.hex_16.hex_b8.Def_RDR_Implementation_Data
-- name    : RDR_Implementation_Data
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:53:12.292651+00:00
-- url     : https://prove2.me/theorems/16b8672d-3bce-55da-a910-89de00362235
-- title:
--   Concrete registers, Young coordinates, and unitary constructors for dimension reduction
-- statement:
--   This bundle fixes the finite computational data used in a concrete implementation of random dimension reduction: binary words and wire embeddings, the labelled Young orthogonal Specht model shared across physical dimensions, tableau-coordinate encodings, controlled and lifted unitaries, coherent seed registers, and the associated matrix-valued channel expressions and integer cost functions.
--
--   For a positive tensor length $n$, the chosen Young model is independent of the physical dimension. For the nonnegative dimension, register-width, and seed parameters, the combined register unitary is the product
--
--   $$J=\operatorname{Lift}(U_{\mathrm{seed}})\operatorname{Lift}(U_{\mathrm{Schur}}),\qquad U_{\mathrm{seed}}=\operatorname{Lift}(U_{\mathrm{data}})P_{\mathrm{decode}}H_{\mathrm{seed}}.$$
--
--   Here $H_{\mathrm{seed}}$ prepares balanced seed amplitudes, $P_{\mathrm{decode}}$ computes the bounded-rejection choices reversibly, and $U_{\mathrm{data}}$ performs the controlled output-register operations. The wire inclusions specify each input, output, and auxiliary register. These interfaces let channel-action and resource theorems use the same concrete coordinates and register layouts.
--
--   **Formalization Note** The bundle preserves the constructor declarations and the certificates required by their bodies, following the project-transplant rule for definition material and embedded constructor lemmas. The separately stated correctness and cost bounds use these data.
-- source:
--   Lowe–Tan, Random dimension reduction and learning symmetric properties of quantum states, STOC 2027 submission #994, §5.1–5.2, Eq. (13), Algorithm 5.2, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/994.pdf; concrete tableau sampler: Krattenthaler, arXiv:math/9807068, Definition JT and Algorithms HC/HC*, pp. 4–5. Constructor packaging follows https://github.com/prove2me/prove2me_workspace/blob/main/references/upload_full_project.md, Phase 2 (Def-material and Def-embedded theorem).

import Lean
-- Self-contained proof of RandomDimReduction.Channel.RTP_efficient.
import Definitions.hex_02.hex_d8.Def_GTAlternating_Bases_Model
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_25.hex_20.Def_QAlgorithms_Defs_TensorPermutationRepresentations
import Definitions.hex_8a.hex_1e.Def_RDR_HookContent_Forward
import Definitions.hex_02.hex_e2.Def_RandomDimReduction_Channel_Algorithm
import Definitions.hex_25.hex_26.Def_RandomDimReduction_Channel_Circuits
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_5e.hex_b9.Def_RandomDimReduction_Channel_Moment
import Definitions.hex_3a.hex_04.Def_RandomDimReduction_Channel_Representations
import Definitions.hex_52.hex_05.Def_RandomDimReduction_Channel_Schur
import Definitions.hex_32.hex_60.Def_RandomDimReduction_Channel_Tensor
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Lean.Elab.Tactic.Omega
import Mathlib
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Iterate
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.WithBot
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_46.hex_77.Thm_OAI_Saxl_irreducible_equiv_specht
import Theorems.hex_29.hex_c3.Thm_OAI_Saxl_pieri_strip_restriction
import Theorems.hex_23.hex_9b.Thm_OAI_Saxl_polytabloid_rowWord
import Theorems.hex_5b.hex_bd.Thm_OAI_Saxl_specht_irreducible
import Theorems.hex_65.hex_af.Thm_OAI_Saxl_specht_rows_of_hom
import Theorems.hex_2b.hex_95.Thm_QAlgorithms_Papers_Independent_Extend50_P31_irreducible_twirl
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_49.hex_81.Thm_QAlgorithms_Papers_Independent_Next46_P26_hookLengthFormula
import Theorems.hex_32.hex_3f.Thm_QAlgorithms_Papers_Independent_Renew46_P26_lemma_5_4
import Theorems.hex_24.hex_be.Thm_QAlgorithms_Papers_Independent_Renew46_P26_local_yjm_relations
import Theorems.hex_bd.hex_33.Thm_RandomDimReduction_Channel_lemma_B_1
import Theorems.hex_80.hex_37.Thm_RandomDimReduction_Channel_lemma_B_2
import Theorems.hex_ac.hex_11.Thm_RandomDimReduction_Channel_spechtModel_properties
import Theorems.hex_32.hex_47.Thm_RandomDimReduction_Channel_theorem_5_3

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.defProp false


-- BEGIN Solutions.BooleanPrograms
section p2mFlat_Solutions_BooleanPrograms

/- Adapted from the accepted proof of QAlgorithms.gf2_nullvector_circuit,
submission 63bb1527-8a3c-4873-a725-6590f479b916. -/
set_option autoImplicit false
noncomputable section
open QAlgorithms Classical
open scoped BigOperators
namespace RandomDimReduction.Channel.BooleanPrograms
@[simp] lemma bool_false : false = (0 : Bool) := rfl
@[simp] lemma bool_true : true = (1 : Bool) := rfl
inductive Program : Type → Type → Type 1
  | wire {ι κ : Type} (f : κ → ι) : Program ι κ
  | gate {ι : Type} (op : BoolOp) (a b : ι) : Program ι Unit
  | pair {ι κ τ : Type} : Program ι κ → Program ι τ → Program ι (Sum κ τ)
  | comp {ι κ τ : Type} : Program ι κ → Program κ τ → Program ι τ

def opValue (op : BoolOp) (a b : Bool) : Bool :=
  match op with | .and => a && b | .or => a || b | .not => !a

def Program.value {ι κ : Type} : Program ι κ → (ι → Bool) → κ → Bool
  | .wire f, x => x ∘ f
  | .gate op a b, x => fun _ => opValue op (x a) (x b)
  | .pair p q, x => Sum.elim (p.value x) (q.value x)
  | .comp p q, x => q.value (p.value x)

def Program.cost {ι κ : Type} : Program ι κ → ℕ
  | .wire _ => 0
  | .gate _ _ _ => 1
  | .pair p q => p.cost + q.cost
  | .comp p q => p.cost + q.cost

def values (xs : List Bool) (gs : List BoolGate) : List Bool :=
  gs.foldl (fun vs g => vs ++ [g.value vs]) xs

def Program.compile {ι κ : Type} : Program ι κ → ℕ → (ι → ℕ) → List BoolGate × (κ → ℕ)
  | .wire f, _, env => ([], env ∘ f)
  | .gate op a b, N, env => ([⟨op, env a, env b⟩], fun _ => N)
  | .pair p q, N, env =>
    let gs := (p.compile N env).1
    let out := (p.compile N env).2
    let hs := (q.compile (N + gs.length) env).1
    let out' := (q.compile (N + gs.length) env).2
    (gs ++ hs, Sum.elim out out')
  | .comp p q, N, env =>
    let gs := (p.compile N env).1
    let out := (p.compile N env).2
    let hs := (q.compile (N + gs.length) out).1
    let out' := (q.compile (N + gs.length) out).2
    (gs ++ hs, out')

def Good (N : ℕ) (gs : List BoolGate) : Prop :=
  ∀ k : Fin gs.length, (gs.get k).a < N + k ∧
    ((gs.get k).op = BoolOp.not ∨ (gs.get k).b < N + k)

def HasProgram {ι κ : Type} (f : (ι → Bool) → κ → Bool) (s : ℕ) : Prop :=
  ∃ p : Program ι κ, p.value = f ∧ p.cost ≤ s

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanPrograms
-- END Solutions.BooleanPrograms
attribute [-simp] RandomDimReduction.Channel.BooleanPrograms.bool_false RandomDimReduction.Channel.BooleanPrograms.bool_true

-- BEGIN Solutions.BooleanComparators
section p2mFlat_Solutions_BooleanComparators

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def binaryValue : {q : ℕ} → (Fin q → Bool) → ℕ
  | 0,_ => 0
  | q+1,x => (if x (Fin.last q) then 2^q else 0)+binaryValue (fun i => x i.castSucc)

def binaryLess : {q : ℕ} → (Fin q → Bool) → (Fin q → Bool) → Bool
  | 0,_,_ => false
  | q+1,x,y => ((!x (Fin.last q)) && y (Fin.last q)) ||
      ((!(Bool.xor (x (Fin.last q)) (y (Fin.last q)))) &&
        binaryLess (fun i => x i.castSucc) (fun i => y i.castSucc))

lemma binaryValue_lt {q : ℕ} (x : Fin q → Bool) : binaryValue x < 2^q := by
  induction q with
  | zero => simp [binaryValue]
  | succ q ih =>
    have hb := ih (fun i => x i.castSucc)
    simp only [binaryValue,pow_succ]
    cases x (Fin.last q) <;> dsimp <;> omega

lemma binaryValue_testBit {q : ℕ} (x : Fin q → Bool) (i : Fin q) :
    Nat.testBit (binaryValue x) i.val=x i := by
  induction q with
  | zero => exact i.elim0
  | succ q ih =>
    by_cases hi : i.val=q
    · have he : i=Fin.last q := Fin.ext hi
      subst i
      change Nat.testBit ((if x (Fin.last q) then 2^q else 0)+binaryValue (fun j => x j.castSucc)) q=x (Fin.last q)
      have hb := Nat.testBit_eq_false_of_lt (binaryValue_lt (fun j => x j.castSucc))
      cases hx : x (Fin.last q) <;> simp [hx,Nat.testBit_two_pow_add_eq,hb]
    · have hiq : i.val < q := by have := i.isLt;omega
      let j : Fin q := ⟨i.val,hiq⟩
      have he : j.castSucc=i := Fin.ext rfl
      have hh := ih (fun k => x k.castSucc) j
      simp only [he] at hh
      change Nat.testBit ((if x (Fin.last q) then 2^q else 0)+binaryValue (fun j => x j.castSucc)) i.val=x i
      cases hx : x (Fin.last q)
      · simpa only [if_neg Bool.false_ne_true,Nat.zero_add] using hh
      · simpa [Nat.testBit_two_pow_add_gt hiq] using hh

lemma binaryValue_natBits {q a : ℕ} (ha : a < 2^q) :
    binaryValue (fun i : Fin q => Nat.testBit a i.val)=a := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < q
  · exact binaryValue_testBit _ ⟨j,hj⟩
  · have hp : 2^q ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((binaryValue_lt _).trans_le hp),Nat.testBit_eq_false_of_lt (ha.trans_le hp)]

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanComparators
-- END Solutions.BooleanComparators

-- BEGIN Solutions.BooleanAddition
section p2mFlat_Solutions_BooleanAddition

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def fullCarry (a b c : Bool) : Bool := (a&&b)||((a||b)&&c)
def fullSum (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c
def bitValue (b : Bool) : ℕ := if b then 1 else 0

def carryOut : {q : ℕ} → (Fin q → Bool) → (Fin q → Bool) → Bool → Bool
  | 0,_,_,c => c
  | q+1,a,b,c => fullCarry (a (Fin.last q)) (b (Fin.last q))
      (carryOut (fun j => a j.castSucc) (fun j => b j.castSucc) c)

def addWord : {q : ℕ} → (Fin q → Bool) → (Fin q → Bool) → Bool → Fin q → Bool
  | 0,_,_,_ => Fin.elim0
  | q+1,a,b,c => Fin.snoc
      (addWord (fun j => a j.castSucc) (fun j => b j.castSucc) c)
      (fullSum (a (Fin.last q)) (b (Fin.last q))
        (carryOut (fun j => a j.castSucc) (fun j => b j.castSucc) c))

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanAddition
-- END Solutions.BooleanAddition

-- BEGIN Solutions.BooleanMultiplication
section p2mFlat_Solutions_BooleanMultiplication

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def partialProduct {q : ℕ} (r : ℕ) (a : Fin q → Bool) (b : Bool) (k : ℕ) : Fin r → Bool :=
  fun j => if b then Nat.testBit (binaryValue a*2^k) j.val else false

def multiplyWord {q : ℕ} (r : ℕ) (a : Fin q → Bool) : {p : ℕ} → (Fin p → Bool) → Fin r → Bool
  | 0,_ => fun _ => false
  | p+1,b => addWord (multiplyWord r a (fun j => b j.castSucc))
      (partialProduct r a (b (Fin.last p)) p) false

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanMultiplication
-- END Solutions.BooleanMultiplication

-- BEGIN Solutions.BooleanArithmeticWords
section p2mFlat_Solutions_BooleanArithmeticWords

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def padWord {q : ℕ} (r : ℕ) (a : Fin q → Bool) : Fin r → Bool :=
  fun j => Nat.testBit (binaryValue a) j.val

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanArithmeticWords
-- END Solutions.BooleanArithmeticWords


-- BEGIN Solutions.BooleanThresholdSearch
section p2mFlat_Solutions_BooleanThresholdSearch

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def thresholdCandidate {q : ℕ} (b : ℕ) (x : Fin q → Bool) : Fin q → Bool :=
  addWord x (fun j => Nat.testBit (2^b) j.val) false

def thresholdWord {q : ℕ} : ℕ → ((Fin q → Bool) → Bool) → (Fin q → Bool) → Fin q → Bool
  | 0,_,x => x
  | b+1,P,x => thresholdWord b P (if P (thresholdCandidate b x) then thresholdCandidate b x else x)

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanThresholdSearch
-- END Solutions.BooleanThresholdSearch

-- BEGIN Solutions.BooleanThresholdPrograms
section p2mFlat_Solutions_BooleanThresholdPrograms

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

abbrev ThresholdFrame (ι : Type) (q : ℕ) := Sum ι (Fin q)

def thresholdCandidateFrame {ι : Type} {q : ℕ} (b : ℕ) (z : ThresholdFrame ι q → Bool) :
    ThresholdFrame ι q → Bool :=
  Sum.elim (fun i => z (Sum.inl i)) (thresholdCandidate b (fun j => z (Sum.inr j)))

def thresholdStage {ι : Type} {q : ℕ} (b : ℕ) (P : (ThresholdFrame ι q → Bool) → Bool)
    (z : ThresholdFrame ι q → Bool) : ThresholdFrame ι q → Bool :=
  Sum.elim (fun i => z (Sum.inl i)) (fun j =>
    if P (thresholdCandidateFrame b z) then thresholdCandidate b (fun k => z (Sum.inr k)) j
    else z (Sum.inr j))

def thresholdJoint {ι : Type} {q : ℕ} : ℕ → ((ThresholdFrame ι q → Bool) → Bool) →
    (ThresholdFrame ι q → Bool) → ThresholdFrame ι q → Bool
  | 0,_,z => z
  | b+1,P,z => thresholdJoint b P (thresholdStage b P z)

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanThresholdPrograms
-- END Solutions.BooleanThresholdPrograms

-- BEGIN Solutions.BooleanDivision
section p2mFlat_Solutions_BooleanDivision

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def numeratorWord {q : ℕ} (x : Fin (2*q) → Bool) : Fin q → Bool :=
  fun j => x ⟨j.val,by have := j.isLt;omega⟩

def denominatorWord {q : ℕ} (x : Fin (2*q) → Bool) : Fin q → Bool :=
  fun j => x ⟨q+j.val,by have := j.isLt;omega⟩

def divisionPredicate {q : ℕ} (z : ThresholdFrame (Fin (2*q)) q → Bool) : Bool :=
  !binaryLess (padWord (2*q) (numeratorWord (fun i => z (Sum.inl i))))
    (multiplyWord (2*q) (fun j => z (Sum.inr j)) (denominatorWord (fun i => z (Sum.inl i))))

def divisionOracleCost (q : ℕ) : ℕ :=
  q*(2*(2*q)^2+9*(2*q)+3)+3*(2*q)+3*(2*q)+11*(2*q)+4

def divideWord {q : ℕ} (x : Fin (2*q) → Bool) : Fin q → Bool :=
  fun j => thresholdJoint q divisionPredicate (Sum.elim x (fun _ => false)) (Sum.inr j)

def divisionWordCost (q : ℕ) : ℕ :=
  3*q+q*(2*q^2+9*q+3+divisionOracleCost q+4*(2*q+q))

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanDivision
-- END Solutions.BooleanDivision

-- BEGIN Solutions.BooleanSquareRoot
section p2mFlat_Solutions_BooleanSquareRoot

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def sqrtPredicate {q : ℕ} (z : ThresholdFrame (Fin (2*q)) q → Bool) : Bool :=
  !binaryLess (fun i => z (Sum.inl i))
    (multiplyWord (2*q) (fun j => z (Sum.inr j)) (fun j => z (Sum.inr j)))

def sqrtOracleCost (q : ℕ) : ℕ :=
  q*(2*(2*q)^2+9*(2*q)+3)+3*(2*q)+11*(2*q)+4

def sqrtWord {q : ℕ} (x : Fin (2*q) → Bool) : Fin q → Bool :=
  fun j => thresholdJoint q sqrtPredicate (Sum.elim x (fun _ => false)) (Sum.inr j)

def sqrtWordCost (q : ℕ) : ℕ :=
  3*q+q*(2*q^2+9*q+3+sqrtOracleCost q+4*(2*q+q))

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanSquareRoot
-- END Solutions.BooleanSquareRoot

-- BEGIN Solutions.BooleanSubtraction
section p2mFlat_Solutions_BooleanSubtraction

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def complementWord {q : ℕ} (b : Fin q → Bool) : Fin q → Bool := fun i => !(b i)

def subtractWord {q : ℕ} (a b : Fin q → Bool) : Fin q → Bool := addWord a (complementWord b) true
def subtractCarry {q : ℕ} (a b : Fin q → Bool) : Bool := carryOut a (complementWord b) true

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanSubtraction
-- END Solutions.BooleanSubtraction

-- BEGIN Solutions.BooleanWordOperations
section p2mFlat_Solutions_BooleanWordOperations

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def pairWordInput {ι : Type} {q : ℕ} (a b : Fin q → ι) (j : Fin (2*q)) : ι :=
  if h : j.val < q then a ⟨j.val,h⟩ else b ⟨j.val-q,by have := j.isLt;omega⟩

def minWord {q : ℕ} (a b : Fin q → Bool) : Fin q → Bool :=
  fun j => if binaryLess a b then a j else b j

inductive WordOp where
  | constant (value : ℕ)
  | add | multiply | subtract | divide | squareRoot | minimum

def WordOp.natValue : WordOp → ℕ → ℕ → ℕ
  | .constant n,_,_ => n
  | .add,a,b => a+b
  | .multiply,a,b => a*b
  | .subtract,a,b => a-b
  | .divide,a,b => a/b
  | .squareRoot,a,_ => Nat.sqrt a
  | .minimum,a,b => min a b

def WordOp.valid : WordOp → ℕ → ℕ → Prop
  | .subtract,a,b => b ≤ a
  | .divide,_,b => 0 < b
  | _,_,_ => True

def WordOp.wordValue {q : ℕ} : WordOp → (Fin q → Bool) → (Fin q → Bool) → Fin q → Bool
  | .constant n,_,_ => fun j => Nat.testBit n j.val
  | .add,a,b => addWord a b false
  | .multiply,a,b => multiplyWord q a b
  | .subtract,a,b => subtractWord a b
  | .divide,a,b => divideWord (pairWordInput a b)
  | .squareRoot,a,_ => sqrtWord (padWord (2*q) a)
  | .minimum,a,b => minWord a b

def WordOp.cost (q : ℕ) : WordOp → ℕ
  | .constant _ => 3*q
  | .add => 2*q^2+6*q+3
  | .multiply => q*(2*q^2+9*q+3)+3*q
  | .subtract => 2*q^2+7*q+3
  | .divide => divisionWordCost q
  | .squareRoot => 6*q+sqrtWordCost q
  | .minimum => q*(11*q+7)

def wordOperationCost (q : ℕ) : ℕ :=
  3*q+(2*q^2+6*q+3)+(q*(2*q^2+9*q+3)+3*q)+(2*q^2+7*q+3)+
    divisionWordCost q+(6*q+sqrtWordCost q)+q*(11*q+7)

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanWordOperations
-- END Solutions.BooleanWordOperations

-- BEGIN Solutions.BoundedArithmeticPrograms
section p2mFlat_Solutions_BoundedArithmeticPrograms

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

structure ArithmeticInstruction (R : ℕ) where
  operation : WordOp
  first : Fin R
  second : Fin R
  destination : Fin R

def ArithmeticInstruction.natStep {R : ℕ} (I : ArithmeticInstruction R) (x : Fin R → ℕ) : Fin R → ℕ :=
  Function.update x I.destination (I.operation.natValue (x I.first) (x I.second))

def ArithmeticInstruction.wordStep {R q : ℕ} (I : ArithmeticInstruction R)
    (x : (Fin R×Fin q) → Bool) : (Fin R×Fin q) → Bool := fun p =>
  if p.1=I.destination then I.operation.wordValue (fun j => x (I.first,j))
    (fun j => x (I.second,j)) p.2 else x p

def registerValues {R q : ℕ} (x : (Fin R×Fin q) → Bool) : Fin R → ℕ :=
  fun i => binaryValue (fun j => x (i,j))

def ArithmeticInstruction.Safe {R : ℕ} (q : ℕ) (I : ArithmeticInstruction R) (x : Fin R → ℕ) : Prop :=
  I.operation.valid (x I.first) (x I.second) ∧ I.operation.natValue (x I.first) (x I.second) < 2^q

def arithmeticNatRun {R : ℕ} (ops : List (ArithmeticInstruction R)) (x : Fin R → ℕ) : Fin R → ℕ :=
  ops.foldl (fun x I => I.natStep x) x

def arithmeticWordRun {R q : ℕ} (ops : List (ArithmeticInstruction R))
    (x : (Fin R×Fin q) → Bool) : (Fin R×Fin q) → Bool :=
  ops.foldl (fun x I => I.wordStep x) x

def ArithmeticSafe {R : ℕ} (q : ℕ) : List (ArithmeticInstruction R) → (Fin R → ℕ) → Prop
  | [],_ => True
  | I::ops,x => I.Safe q x ∧ ArithmeticSafe q ops (I.natStep x)

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BoundedArithmeticPrograms
-- END Solutions.BoundedArithmeticPrograms

-- BEGIN Solutions.ArithmeticEnvelope
section p2mFlat_Solutions_ArithmeticEnvelope

set_option autoImplicit false
namespace RandomDimReduction.Channel.BooleanPrograms

def ArithmeticValid {R : ℕ} : List (ArithmeticInstruction R) → (Fin R → ℕ) → Prop
  | [],_ => True
  | I::ops,x => I.operation.valid (x I.first) (x I.second) ∧
      ArithmeticValid ops (I.natStep x)

def WordOp.ConstantBound (q : ℕ) : WordOp → Prop
  | .constant n => n < 2^q
  | _ => True

end RandomDimReduction.Channel.BooleanPrograms
end p2mFlat_Solutions_ArithmeticEnvelope
-- END Solutions.ArithmeticEnvelope

-- BEGIN Solutions.DyadicSquareRoot
section p2mFlat_Solutions_DyadicSquareRoot

set_option autoImplicit false
namespace RandomDimReduction.Channel

def rationalSqrtFloor (p q b : ℕ) : ℕ := Nat.sqrt ((p*2^(2*b))/q)

end RandomDimReduction.Channel
end p2mFlat_Solutions_DyadicSquareRoot
-- END Solutions.DyadicSquareRoot

-- BEGIN Solutions.ArctanApproximation
section p2mFlat_Solutions_ArctanApproximation

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace RandomDimReduction.Channel

def arctanPolynomial (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,(-1:ℝ)^j*x^(2*j+1)/((2*j+1:ℕ):ℝ)

def halfAngleParameter (t : ℝ) : ℝ := t/(1+Real.sqrt (1+t^2))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ArctanApproximation
-- END Solutions.ArctanApproximation

-- BEGIN Solutions.DyadicDivision
section p2mFlat_Solutions_DyadicDivision

set_option autoImplicit false
namespace RandomDimReduction.Channel

def rationalFloor (p q b : ℕ) : ℕ := (p*2^b)/q

end RandomDimReduction.Channel
end p2mFlat_Solutions_DyadicDivision
-- END Solutions.DyadicDivision


-- BEGIN Solutions.DyadicRotationParameters
section p2mFlat_Solutions_DyadicRotationParameters

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

def dyadicValue (b N : ℕ) : ℝ := (N:ℝ)/(2:ℝ)^b
def rotationCosFloor (p q b : ℕ) : ℕ := rationalSqrtFloor p q b
def rotationSinFloor (p q b : ℕ) : ℕ := rationalSqrtFloor (q-p) q b
def rotationTangentFloor (p q b : ℕ) : ℕ :=
  rationalFloor (rotationSinFloor p q b) (2^b+rotationCosFloor p q b) b
def dyadicHypotenuseFloor (T b : ℕ) : ℕ := Nat.sqrt ((2^b)^2+T^2)
def rotationHalfPreFloor (p q b : ℕ) : ℕ :=
  rationalFloor (rotationTangentFloor p q b) (2^b+dyadicHypotenuseFloor (rotationTangentFloor p q b) b) b
def rotationHalfFloor (p q b : ℕ) : ℕ := min (rotationHalfPreFloor p q b) (2^b/2)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DyadicRotationParameters
-- END Solutions.DyadicRotationParameters

-- BEGIN Solutions.RotationParameterProgram
section p2mFlat_Solutions_RotationParameterProgram

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def parameterInstruction (op : WordOp) (a b d : Fin 32) : ArithmeticInstruction 32 :=
  ⟨op,a,b,d⟩

/-  The arithmetic half-angle preparation, before the arctangent polynomial.
Registers 0 and 1 contain the probability numerator and denominator. -/
def rotationParameterProgram (b : ℕ) : List (ArithmeticInstruction 32) :=
  [parameterInstruction (.constant (2^b)) 0 0 2,
   parameterInstruction .multiply 2 2 3,
   parameterInstruction .multiply 0 3 4,
   parameterInstruction .divide 4 1 5,
   parameterInstruction .squareRoot 5 0 6,
   parameterInstruction .subtract 1 0 7,
   parameterInstruction .multiply 7 3 8,
   parameterInstruction .divide 8 1 9,
   parameterInstruction .squareRoot 9 0 10,
   parameterInstruction .multiply 10 2 11,
   parameterInstruction .add 2 6 12,
   parameterInstruction .divide 11 12 13,
   parameterInstruction .multiply 13 13 14,
   parameterInstruction .add 3 14 15,
   parameterInstruction .squareRoot 15 0 16,
   parameterInstruction .multiply 13 2 17,
   parameterInstruction .add 2 16 18,
   parameterInstruction .divide 17 18 19,
   parameterInstruction (.constant 2) 0 0 20,
   parameterInstruction .divide 2 20 21,
   parameterInstruction .minimum 19 21 22]

def rotationParameterInput (p q : ℕ) : Fin 32 → ℕ :=
  fun i => if i=0 then p else if i=1 then q else 0

def rotationParameterRun (p q b : ℕ) : Fin 32 → ℕ :=
  arithmeticNatRun (rotationParameterProgram b) (rotationParameterInput p q)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RotationParameterProgram
-- END Solutions.RotationParameterProgram

-- BEGIN Solutions.RotationParameterCircuit
section p2mFlat_Solutions_RotationParameterCircuit

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def rotationInputBits {q : ℕ} (p d : Fin q → Bool) : (Fin 32×Fin q) → Bool :=
  fun x => if x.1=0 then p x.2 else if x.1=1 then d x.2 else false

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RotationParameterCircuit
-- END Solutions.RotationParameterCircuit

-- BEGIN Solutions.ArctanHorner
section p2mFlat_Solutions_ArctanHorner

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

def arctanHorner (x : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => 1/((2*j+1:ℕ):ℝ)-x^2*arctanHorner x (j+1) m

def dyadicArctanHorner (U b j : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 2^b/(2*j+1)-U^2*dyadicArctanHorner U b (j+1) m/(2^b)^2

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ArctanHorner
-- END Solutions.ArctanHorner

-- BEGIN Solutions.RotationAngleApproximation
section p2mFlat_Solutions_RotationAngleApproximation

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

def clampAngle (x : ℝ) : ℝ := min (max x 0) 2

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RotationAngleApproximation
-- END Solutions.RotationAngleApproximation

-- BEGIN Solutions.DyadicRotationAngle
section p2mFlat_Solutions_DyadicRotationAngle

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

def dyadicRotationAngle (U b m : ℕ) : ℕ :=
  min (4*U*dyadicArctanHorner U b 0 m/2^b) (2*2^b)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DyadicRotationAngle
-- END Solutions.DyadicRotationAngle

-- BEGIN Solutions.ArctanHornerProgram
section p2mFlat_Solutions_ArctanHornerProgram

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def hornerStepProgram (j : ℕ) : List (ArithmeticInstruction 32) :=
  [parameterInstruction (.constant (2*j+1)) 0 0 24,
   parameterInstruction .divide 2 24 25,
   parameterInstruction .multiply 26 23 27,
   parameterInstruction .divide 27 3 28,
   parameterInstruction .subtract 25 28 23]

def hornerLoopProgram (j : ℕ) : ℕ → List (ArithmeticInstruction 32)
  | 0 => []
  | m+1 => hornerLoopProgram (j+1) m++hornerStepProgram j

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ArctanHornerProgram
-- END Solutions.ArctanHornerProgram

-- BEGIN Solutions.ArithmeticProducts
section p2mFlat_Solutions_ArithmeticProducts

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def multiplyRegisterInstruction {R : ℕ} (destination source : Fin R) : ArithmeticInstruction R :=
  ⟨.multiply,destination,source,destination⟩

def multiplyRegisterProgram {R : ℕ} (destination : Fin R) (sources : List (Fin R)) :
    List (ArithmeticInstruction R) := sources.map (multiplyRegisterInstruction destination)

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_ArithmeticProducts
-- END Solutions.ArithmeticProducts

-- BEGIN Solutions.ArithmeticProductBits
section p2mFlat_Solutions_ArithmeticProductBits

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def productInputBits {N L : ℕ} (x : (Fin N×Fin L) → Bool) : (Fin (N+1)×Fin L) → Bool :=
  fun p => Fin.cases (Nat.testBit 1 p.2.val) (fun i => x (i,p.2)) p.1

def productBitProgram (N : ℕ) : List (ArithmeticInstruction (N+1)) :=
  multiplyRegisterProgram 0 (List.ofFn (fun i : Fin N => i.succ))

def productWord {N L : ℕ} (x : (Fin N×Fin L) → Bool) : Fin L → Bool :=
  fun j => arithmeticWordRun (productBitProgram N) (productInputBits x) (0,j)

def productWordCost (N L : ℕ) : ℕ := 3*L+N*((N+1)*L*wordOperationCost L)

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_ArithmeticProductBits
-- END Solutions.ArithmeticProductBits

-- BEGIN Solutions.BooleanCounting
section p2mFlat_Solutions_BooleanCounting

set_option autoImplicit false
noncomputable section
open QAlgorithms
open scoped BigOperators
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def countBits {q : ℕ} (b : Fin q → Bool) : ℕ := ∑ i,(b i).toNat

def unaryCount {q : ℕ} (b : Fin q → Bool) : Fin (q+1) → Bool :=
  fun j => decide (countBits b=j.val)

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanCounting
-- END Solutions.BooleanCounting

-- BEGIN Solutions.BooleanCountEncoding
section p2mFlat_Solutions_BooleanCountEncoding

set_option autoImplicit false
noncomputable section
open QAlgorithms
open scoped BigOperators
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def decodeOneHot {q r : ℕ} (u : Fin (q+1) → Bool) : Fin r → Bool :=
  fun t => ∑ j,if Nat.testBit j.val t.val then u j else false

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanCountEncoding
-- END Solutions.BooleanCountEncoding

-- BEGIN Solutions.ProjectorAlgebra
section p2mFlat_Solutions_ProjectorAlgebra
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma toEuclideanLin_subspaceProjector {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    Matrix.toEuclideanLin (subspaceProjector S) = S.starProjection.toLinearMap := by
  apply (EuclideanSpace.basisFun ι ℂ).toBasis.ext
  intro i
  ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, subspaceProjector,
    EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ProjectorAlgebra
-- END Solutions.ProjectorAlgebra

-- BEGIN Solutions.SpechtTrace
section p2mFlat_Solutions_SpechtTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma spechtProjection_eq {n : ℕ} (lam : Shape n) :
    QAlgorithms.Schur.spechtProjection lam = subspaceProjector (QAlgorithms.Schur.spechtSpace lam) := by
  ext i j
  simp [QAlgorithms.Schur.spechtProjection, subspaceProjector, QAlgorithms.ket,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

lemma standardSpecht_trace {n : ℕ} (lam : Shape n) (π : Equiv.Perm (Fin n)) :
    (standardSpecht lam π).trace = QAlgorithms.Schur.spechtCharacter lam π := by
  let E := QAlgorithms.Schur.spechtSpace lam
  let b := stdOrthonormalBasis ℂ E
  have hm : standardSpecht lam π = LinearMap.toMatrix b.toBasis b.toBasis
      (QAlgorithms.Schur.spechtRepresentation lam π) := by
    ext i j
    simp only [standardSpecht, LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  have htr : (standardSpecht lam π).trace =
      LinearMap.trace ℂ E (QAlgorithms.Schur.spechtRepresentation lam π) := by
    calc
      _ = ((LinearMap.toMatrix b.toBasis b.toBasis) (QAlgorithms.Schur.spechtRepresentation lam π)).trace :=
        congrArg Matrix.trace hm
      _ = _ := (LinearMap.trace_eq_matrix_trace ℂ b.toBasis _).symm
  rw [htr]
  unfold QAlgorithms.Schur.spechtCharacter
  rw [spechtProjection_eq]
  rw [← Matrix.trace_toLin_eq _ (EuclideanSpace.basisFun (Equiv.Perm (Fin n)) ℂ).toBasis]
  change LinearMap.trace ℂ E (E.orthogonalProjectionOnto.toLinearMap.comp
    ((Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular π)).comp E.subtype)) =
    LinearMap.trace ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin n)))
      (Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular π * subspaceProjector E))
  rw [show Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular π * subspaceProjector E) =
    (Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular π)).comp E.starProjection.toLinearMap by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, toEuclideanLin_subspaceProjector]]
  exact LinearMap.trace_comp_comm' _ _

lemma SpechtModel_trace {n : ℕ} (κ : SpechtModel n) (lam : Shape n) (π : Equiv.Perm (Fin n)) :
    (κ.action lam π : Op (Fin (spechtDim lam))).trace = QAlgorithms.Schur.spechtCharacter lam π := by
  obtain ⟨U, hU⟩ := κ.labelled lam
  rw [← standardSpecht_trace lam π, ← hU π]
  have hu : (U : Op (Fin (spechtDim lam)))ᴴ * (U : Op (Fin (spechtDim lam))) = 1 :=
    Unitary.coe_star_mul_self U
  rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SpechtTrace
-- END Solutions.SpechtTrace

-- BEGIN Solutions.SpechtModelExistence
section p2mFlat_Solutions_SpechtModelExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma leftRegular_one (n : ℕ) : QAlgorithms.Schur.leftRegular (1 : Equiv.Perm (Fin n)) = 1 := by
  ext g h
  simp [QAlgorithms.Schur.leftRegular,Matrix.one_apply]

lemma leftRegular_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.leftRegular (p*q) = QAlgorithms.Schur.leftRegular p * QAlgorithms.Schur.leftRegular q := by
  ext g h
  simp only [QAlgorithms.Schur.leftRegular,Matrix.mul_apply,Matrix.of_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_assoc]

lemma leftRegular_mul_matrix {n : ℕ} (p : Equiv.Perm (Fin n))
    (B : Op (Equiv.Perm (Fin n))) (g h : Equiv.Perm (Fin n)) :
    (QAlgorithms.Schur.leftRegular p * B) g h = B (p⁻¹*g) h := by
  have he (t : Equiv.Perm (Fin n)) : (g = p*t) ↔ t = p⁻¹*g := by
    constructor
    · intro hg
      rw [hg,inv_mul_cancel_left]
    · rintro rfl
      simp
  simp only [Matrix.mul_apply,QAlgorithms.Schur.leftRegular,Matrix.of_apply,he,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma matrix_mul_leftRegular {n : ℕ} (p : Equiv.Perm (Fin n))
    (B : Op (Equiv.Perm (Fin n))) (g h : Equiv.Perm (Fin n)) :
    (B * QAlgorithms.Schur.leftRegular p) g h = B g (p*h) := by
  simp only [Matrix.mul_apply,QAlgorithms.Schur.leftRegular,Matrix.of_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma leftRegular_youngRight_commute {n : ℕ} (lam : Shape n) (p : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.leftRegular p * QAlgorithms.Schur.youngRightOperator lam =
      QAlgorithms.Schur.youngRightOperator lam * QAlgorithms.Schur.leftRegular p := by
  ext g h
  rw [leftRegular_mul_matrix,matrix_mul_leftRegular]
  simp only [QAlgorithms.Schur.youngRightOperator,Matrix.of_apply,inv_mul_eq_iff_eq_mul,mul_assoc]

lemma leftRegular_preserves_specht {n : ℕ} (lam : Shape n) (p : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) (hx : x ∈ QAlgorithms.Schur.spechtSpace lam) :
    Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x ∈ QAlgorithms.Schur.spechtSpace lam := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) y, ?_⟩
  have h := congrArg (fun A : Op (Equiv.Perm (Fin n)) => Matrix.toEuclideanLin A y)
    (leftRegular_youngRight_commute lam p)
  simpa only [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same,LinearMap.comp_apply] using h.symm

lemma spechtRepresentation_coe {n : ℕ} (lam : Shape n) (p : Equiv.Perm (Fin n))
    (x : QAlgorithms.Schur.spechtSpace lam) :
    (QAlgorithms.Schur.spechtRepresentation lam p x).val =
      Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x.val := by
  change (QAlgorithms.Schur.spechtSpace lam).starProjection
    (Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x.val) = _
  exact (QAlgorithms.Schur.spechtSpace lam).starProjection_eq_self_iff.mpr
    (leftRegular_preserves_specht lam p x.val x.property)

lemma leftRegular_toEuclideanLin {n : ℕ} (p : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft p) x := by
  ext g
  have he (t : Equiv.Perm (Fin n)) : (g = p*t) ↔ t = p⁻¹*g := by
    constructor
    · intro hg
      rw [hg,inv_mul_cancel_left]
    · rintro rfl
      simp
  simp [Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,
    QAlgorithms.Schur.leftRegular,he,LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft']

lemma spechtRepresentation_one {n : ℕ} (lam : Shape n) :
    QAlgorithms.Schur.spechtRepresentation lam 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [spechtRepresentation_coe,leftRegular_one]
  simp [Matrix.toEuclideanLin]

lemma spechtRepresentation_mul {n : ℕ} (lam : Shape n) (p q : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.spechtRepresentation lam (p*q) =
      (QAlgorithms.Schur.spechtRepresentation lam p).comp (QAlgorithms.Schur.spechtRepresentation lam q) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply,spechtRepresentation_coe,leftRegular_mul,
    Matrix.toEuclideanLin,Matrix.toLpLin_mul_same]

noncomputable def spechtIsometry {n : ℕ} (lam : Shape n) (p : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.spechtSpace lam ≃ₗᵢ[ℂ] QAlgorithms.Schur.spechtSpace lam where
  toLinearEquiv :=
    { toLinearMap := QAlgorithms.Schur.spechtRepresentation lam p
      invFun := QAlgorithms.Schur.spechtRepresentation lam p⁻¹
      left_inv x := by
        change QAlgorithms.Schur.spechtRepresentation lam p⁻¹ (QAlgorithms.Schur.spechtRepresentation lam p x) = x
        have h := congrArg (fun L => L x) (spechtRepresentation_mul lam p⁻¹ p)
        simpa only [inv_mul_cancel,spechtRepresentation_one,LinearMap.id_apply,LinearMap.comp_apply] using h.symm
      right_inv x := by
        change QAlgorithms.Schur.spechtRepresentation lam p (QAlgorithms.Schur.spechtRepresentation lam p⁻¹ x) = x
        have h := congrArg (fun L => L x) (spechtRepresentation_mul lam p p⁻¹)
        simpa only [mul_inv_cancel,spechtRepresentation_one,LinearMap.id_apply,LinearMap.comp_apply] using h.symm }
  norm_map' x := by
    change ‖(QAlgorithms.Schur.spechtRepresentation lam p x).val‖ = ‖x.val‖
    rw [spechtRepresentation_coe,leftRegular_toEuclideanLin]
    exact LinearIsometryEquiv.norm_map _ _

lemma standardSpecht_toMatrix {n : ℕ} (lam : Shape n) (p : Equiv.Perm (Fin n)) :
    standardSpecht lam p = LinearMap.toMatrix (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (QAlgorithms.Schur.spechtRepresentation lam p) := by
  ext i j
  simp only [standardSpecht,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]

noncomputable def standardSpechtHom {n : ℕ} (lam : Shape n) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin (spechtDim lam)) ℂ where
  toFun p := ⟨standardSpecht lam p, by
    have h := (spechtIsometry lam p).toMatrix_mem_unitaryGroup
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam))
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam))
    change LinearMap.toMatrix
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (QAlgorithms.Schur.spechtRepresentation lam p) ∈ _ at h
    rw [← standardSpecht_toMatrix] at h
    exact h⟩
  map_one' := by
    apply Subtype.ext
    change standardSpecht lam 1 = 1
    simp only [standardSpecht_toMatrix,spechtRepresentation_one,LinearMap.toMatrix_id]
    rfl
  map_mul' p q := by
    apply Subtype.ext
    change standardSpecht lam (p*q) = standardSpecht lam p * standardSpecht lam q
    simp only [standardSpecht_toMatrix,spechtRepresentation_mul]
    exact LinearMap.toMatrix_comp
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis _ _

noncomputable def canonicalSpechtModel (n : ℕ) : SpechtModel n where
  action lam := standardSpechtHom lam
  labelled lam := ⟨1,by
    intro p
    change (1 : Op (Fin (spechtDim lam))) * standardSpecht lam p *
      (1 : Op (Fin (spechtDim lam)))ᴴ = standardSpecht lam p
    simp⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SpechtModelExistence
-- END Solutions.SpechtModelExistence

-- BEGIN Solutions.RegularWordOrbit
section p2mFlat_Solutions_RegularWordOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def regularWordOrbitMap {n d : ℕ} (w : Fin n → Fin d) :
    EuclideanSpace ℂ (Equiv.Perm (Fin n)) →ₗ[ℂ] OAI.Saxl.WordSpace n d where
  toFun x := ∑ g : Equiv.Perm (Fin n),(x g) • OAI.Saxl.wordRep n d g (Pi.single w 1)
  map_add' x y := by
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z x := by
    simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

def regularKet {n : ℕ} (g : Equiv.Perm (Fin n)) : EuclideanSpace ℂ (Equiv.Perm (Fin n)) :=
  WithLp.toLp 2 (Pi.single g 1)

lemma leftRegular_apply_vector {n : ℕ} (p : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)) :
    Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x g=x (p⁻¹*g) := by
  have he (h : Equiv.Perm (Fin n)) : (g=p*h) ↔ h=p⁻¹*g := by
    constructor
    · intro hg;rw [hg,inv_mul_cancel_left]
    · rintro rfl;simp
  simp [Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,QAlgorithms.Schur.leftRegular,he]

lemma regularWordOrbitMap_intertwines {n d : ℕ} (w : Fin n → Fin d) (p : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    regularWordOrbitMap w (Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x)=
      OAI.Saxl.wordRep n d p (regularWordOrbitMap w x) := by
  change (∑ g : Equiv.Perm (Fin n),
    (Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x g) • OAI.Saxl.wordRep n d g (Pi.single w 1))=_
  simp only [leftRegular_apply_vector]
  calc
    _ = ∑ g : Equiv.Perm (Fin n),(x g) • OAI.Saxl.wordRep n d (p*g) (Pi.single w 1) := by
      have he := (Equiv.sum_comp (Equiv.mulLeft p)
        (fun g => (x (p⁻¹*g)) • OAI.Saxl.wordRep n d g (Pi.single w 1))).symm
      change (∑ g : Equiv.Perm (Fin n),(x (p⁻¹*g)) • OAI.Saxl.wordRep n d g (Pi.single w 1))=
        ∑ g : Equiv.Perm (Fin n),(x (p⁻¹*(p*g))) • OAI.Saxl.wordRep n d (p*g) (Pi.single w 1) at he
      simpa only [inv_mul_cancel_left] using he
    _ = _ := by
      change _=OAI.Saxl.wordRep n d p (∑ g : Equiv.Perm (Fin n),(x g) • OAI.Saxl.wordRep n d g (Pi.single w 1))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro g hg
      rw [map_smul,map_mul,Module.End.mul_apply]

lemma regularKet_expansion {n : ℕ} (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    x=∑ g : Equiv.Perm (Fin n),(x g) • regularKet g := by
  ext h
  simp [regularKet,Pi.single_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RegularWordOrbit
-- END Solutions.RegularWordOrbit

-- BEGIN Solutions.QuantumSpechtTableau
section p2mFlat_Solutions_QuantumSpechtTableau

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def quantumSpechtTableau {n : ℕ} (lam : Shape n) : OAI.Saxl.Tableau n lam.val :=
  (QAlgorithms.Schur.cellNumbering lam).symm

lemma quantumSpecht_rowPermutations {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    g ∈ QAlgorithms.Schur.rowPermutations lam ↔
      ∀ i,(quantumSpechtTableau lam (g i)).val.1=(quantumSpechtTableau lam i).val.1 := by
  simp only [QAlgorithms.Schur.rowPermutations,Finset.mem_filter,Finset.mem_univ,true_and,quantumSpechtTableau]

lemma quantumSpecht_columnPermutations {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    g ∈ QAlgorithms.Schur.columnPermutations lam ↔
      g ∈ OAI.Saxl.columnGroup (quantumSpechtTableau lam) := by
  simp only [QAlgorithms.Schur.columnPermutations,Finset.mem_filter,Finset.mem_univ,true_and,
    quantumSpechtTableau,OAI.Saxl.columnGroup,Subgroup.mem_mk,Set.mem_setOf_eq]
  rfl

lemma quantumSpecht_rowWord_comp {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n))
    (hg : g ∈ QAlgorithms.Schur.rowPermutations lam) :
    OAI.Saxl.rowWord (quantumSpechtTableau lam) ∘ g=OAI.Saxl.rowWord (quantumSpechtTableau lam) := by
  funext i
  apply Fin.ext
  exact (quantumSpecht_rowPermutations lam g).mp hg i

lemma quantumSpecht_sum_columnPermutations {n : ℕ} (lam : Shape n)
    {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin n) → M) :
    ∑ g ∈ QAlgorithms.Schur.columnPermutations lam,f g=
      ∑ g : OAI.Saxl.columnGroup (quantumSpechtTableau lam),f g.val := by
  apply Finset.sum_bij (fun g hg => (⟨g,(quantumSpecht_columnPermutations lam g).mp hg⟩ :
    OAI.Saxl.columnGroup (quantumSpechtTableau lam)))
  · intro g hg;exact Finset.mem_univ _
  · intro g hg h hh he;exact congrArg Subtype.val he
  · intro g hg;exact ⟨g.val,(quantumSpecht_columnPermutations lam g.val).mpr g.property,rfl⟩
  · intro g hg;rfl

lemma quantumSpecht_rowPermutations_nonempty {n : ℕ} (lam : Shape n) :
    (QAlgorithms.Schur.rowPermutations lam).Nonempty := by
  refine ⟨1,?_⟩
  rw [quantumSpecht_rowPermutations]
  intro i
  rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_QuantumSpechtTableau
-- END Solutions.QuantumSpechtTableau

-- BEGIN Solutions.WeightedRightOrbit
section p2mFlat_Solutions_WeightedRightOrbit

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma sum_weighted_right_orbit {G V : Type*} [Monoid G] [Fintype G] [DecidableEq G]
    [AddCommGroup V] [Module ℂ V] (R C : Finset G) (s : G → ℂ) (v : G → V) (h : G) :
    (∑ g : G,(∑ a ∈ R,∑ b ∈ C,if g=h*a*b then s b else 0) • v g)=
      ∑ a ∈ R,∑ b ∈ C,s b • v (h*a*b) := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [ite_smul,zero_smul]
  simp

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WeightedRightOrbit
-- END Solutions.WeightedRightOrbit

-- BEGIN Solutions.YoungRightOrbit
section p2mFlat_Solutions_YoungRightOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma toEuclideanLin_regularKet {n : ℕ} (A : Op (Equiv.Perm (Fin n))) (h g : Equiv.Perm (Fin n)) :
    Matrix.toEuclideanLin A (regularKet h) g=A g h := by
  change (A *ᵥ Pi.single h 1) g=A g h
  rw [Matrix.mulVec_single_one]
  rfl

lemma youngRight_orbit_ket {n : ℕ} (lam : Shape n) (h : Equiv.Perm (Fin n)) :
    regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam))
      (Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) (regularKet h))=
      ∑ a ∈ QAlgorithms.Schur.rowPermutations lam,
        OAI.Saxl.wordRep n (lam.val.colLen 0) (h*a) (OAI.Saxl.polytabloid (quantumSpechtTableau lam)) := by
  let t := quantumSpechtTableau lam
  change (∑ g : Equiv.Perm (Fin n),
    (Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) (regularKet h) g) •
      OAI.Saxl.wordRep n (lam.val.colLen 0) g (Pi.single (OAI.Saxl.rowWord t) 1))=_
  simp only [toEuclideanLin_regularKet,QAlgorithms.Schur.youngRightOperator,Matrix.of_apply]
  rw [sum_weighted_right_orbit]
  apply Finset.sum_congr rfl
  intro a ha
  rw [quantumSpecht_sum_columnPermutations]
  simp only [OAI.Saxl.polytabloid,map_sum,map_smul,map_mul,Module.End.mul_apply,t]
  apply Finset.sum_congr
  · ext g;simp
  · intro g hg;rfl

lemma youngRight_orbit_mem {n : ℕ} (lam : Shape n)
    (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam))
      (Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) x) ∈
      OAI.Saxl.spechtSub (quantumSpechtTableau lam) := by
  rw [regularKet_expansion x]
  simp only [map_sum,map_smul]
  apply Submodule.sum_mem
  intro g hg
  apply Submodule.smul_mem
  rw [youngRight_orbit_ket]
  apply Submodule.sum_mem
  intro a ha
  exact (OAI.Saxl.spechtSub (quantumSpechtTableau lam)).apply_mem_toSubmodule _ (OAI.Saxl.mem_cyclic _ _)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRightOrbit
-- END Solutions.YoungRightOrbit

-- BEGIN Solutions.PermutationCharacters
section p2mFlat_Solutions_PermutationCharacters

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma perm_entry_reversed (d n : ℕ) (g : Equiv.Perm (Fin n)) (y x : Word n d) :
    QAlgorithms.Schur.tensorPermutation d n g y x = if x = y ∘ g then 1 else 0 := by
  simp only [QAlgorithms.Schur.tensorPermutation, Matrix.of_apply]
  have h : (y = x ∘ g.symm) ↔ (x = y ∘ g) := by
    constructor <;> rintro rfl <;> funext i <;> simp
  by_cases hx : x = y ∘ g
  · rw [if_pos (h.mpr hx), if_pos hx]
  · rw [if_neg (fun h' => hx (h.mp h')), if_neg hx]

lemma tensorPermutation_mul (d n : ℕ) (g h : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.tensorPermutation d n g * QAlgorithms.Schur.tensorPermutation d n h =
      QAlgorithms.Schur.tensorPermutation d n (g * h) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ g)]
  · rw [perm_entry_reversed, perm_entry_reversed, perm_entry_reversed, if_pos rfl,
      one_mul, Equiv.Perm.coe_mul]
    rfl
  · intro b _ hb
    rw [perm_entry_reversed, if_neg (fun e => hb e), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma perm_entry_identity (n : ℕ) (g : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.tensorPermutation n n g id id = if g = 1 then 1 else 0 := by
  rw [perm_entry_reversed]
  have he : ((id : Fin n → Fin n) = id ∘ g) ↔ g = 1 := by
    constructor
    · intro h
      apply Equiv.ext
      intro i
      exact (congrFun h i).symm
    · rintro rfl
      rfl
  simp only [he]

lemma isotypic_identity_entry (n : ℕ) (lam : Shape n) :
    QAlgorithms.Schur.isotypicProjector lam id id =
      ((spechtDim lam : ℂ) / (n.factorial : ℂ)) * QAlgorithms.Schur.spechtCharacter lam 1 := by
  simp [QAlgorithms.Schur.isotypicProjector, Matrix.smul_apply, Matrix.sum_apply,
    perm_entry_identity, mul_ite, spechtDim]

lemma isotypic_product_identity_entry (n : ℕ) (lam mu : Shape n) :
    (QAlgorithms.Schur.isotypicProjector lam * QAlgorithms.Schur.isotypicProjector mu) id id =
      (((spechtDim lam : ℂ) / (n.factorial : ℂ)) * ((spechtDim mu : ℂ) / (n.factorial : ℂ))) *
        ∑ g : Equiv.Perm (Fin n),
          QAlgorithms.Schur.spechtCharacter lam g * QAlgorithms.Schur.spechtCharacter mu g⁻¹ := by
  simp only [QAlgorithms.Schur.isotypicProjector, smul_mul_smul_comm,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    tensorPermutation_mul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    perm_entry_identity]
  rw [Finset.sum_comm]
  simp_rw [mul_eq_one_iff_eq_inv, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, inv_inv]
  simp only [← Finset.mul_sum, spechtDim]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationCharacters
-- END Solutions.PermutationCharacters

-- BEGIN Solutions.RepresentationSchur
section p2mFlat_Solutions_RepresentationSchur

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def matrixRepresentation {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) :
    Representation ℂ G (EuclideanSpace ℂ (Fin d)) where
  toFun g := Matrix.toEuclideanLin (r g : Op (Fin d))
  map_one' := by
    change Matrix.toEuclideanLin ((r 1 : Matrix.unitaryGroup (Fin d) ℂ) : Op (Fin d)) = 1
    simp [Matrix.toEuclideanLin]
    rfl
  map_mul' g h := by
    change Matrix.toEuclideanLin ((r (g*h) : Matrix.unitaryGroup (Fin d) ℂ) : Op (Fin d)) =
      Matrix.toEuclideanLin (r g : Op (Fin d)) * Matrix.toEuclideanLin (r h : Op (Fin d))
    simp [Matrix.toEuclideanLin, map_mul, Matrix.toLpLin_mul_same]
    rfl

lemma matrixRepresentation_irreducible {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (hr : Irreducible r) :
    (matrixRepresentation r).IsIrreducible := by
  haveI : NeZero d := ⟨Nat.ne_of_gt hr.1⟩
  haveI : Nontrivial (Subrepresentation (matrixRepresentation r)) :=
    ⟨⟨⊥, ⊤, by
      intro h
      have he : (0 : EuclideanSpace ℂ (Fin d)) = EuclideanSpace.basisFun (Fin d) ℂ 0 := by
        have hmem : EuclideanSpace.basisFun (Fin d) ℂ 0 ∈ (⊤ : Subrepresentation (matrixRepresentation r)) := trivial
        rw [← h] at hmem
        exact hmem.symm
      exact (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.ne_zero 0 he.symm⟩⟩
  refine ⟨?_⟩
  intro S
  have h := hr.2 S.toSubmodule (fun g x hx => S.apply_mem_toSubmodule g hx)
  rcases h with h | h
  · left
    apply Subrepresentation.toSubmodule_injective
    exact h
  · right
    apply Subrepresentation.toSubmodule_injective
    exact h

lemma matrix_schur_scalar {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (hr : Irreducible r)
    (M : Op (Fin d)) (hM : ∀ g, M * (r g : Op (Fin d)) = (r g : Op (Fin d)) * M) :
    ∃ c : ℂ, M = c • 1 := by
  let rho := matrixRepresentation r
  haveI : rho.IsIrreducible := matrixRepresentation_irreducible r hr
  let f : Representation.IntertwiningMap rho rho :=
    { toLinearMap := Matrix.toEuclideanLin M
      isIntertwining' g := by
        change Matrix.toLpLin 2 2 M ∘ₗ Matrix.toLpLin 2 2 (r g : Op (Fin d)) =
          Matrix.toLpLin 2 2 (r g : Op (Fin d)) ∘ₗ Matrix.toLpLin 2 2 M
        rw [← Matrix.toLpLin_mul 2 2 2, ← Matrix.toLpLin_mul 2 2 2, hM g] }
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := rho)).surjective f
  refine ⟨c, ?_⟩
  apply Matrix.toEuclideanLin.injective
  have h := congrArg Representation.IntertwiningMap.toLinearMap hc
  change c • LinearMap.id = Matrix.toEuclideanLin M at h
  simpa [Matrix.toEuclideanLin] using h.symm

def matrixIntertwiner {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ)
    (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (M : Matrix (Fin b) (Fin a) ℂ)
    (hM : ∀ g, (M * (rA g : Op (Fin a)) : Matrix (Fin b) (Fin a) ℂ) = (rB g : Op (Fin b)) * M) :
    Representation.IntertwiningMap (matrixRepresentation rA) (matrixRepresentation rB) where
  toLinearMap := Matrix.toEuclideanLin M
  isIntertwining' g := by
    change Matrix.toLpLin 2 2 M ∘ₗ Matrix.toLpLin 2 2 (rA g : Op (Fin a)) =
      Matrix.toLpLin 2 2 (rB g : Op (Fin b)) ∘ₗ Matrix.toLpLin 2 2 M
    rw [← Matrix.toLpLin_mul 2 2 2, ← Matrix.toLpLin_mul 2 2 2]
    exact congrArg (Matrix.toLpLin 2 2) (hM g)

lemma adjoint_intertwiner {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ)
    (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (M : Matrix (Fin b) (Fin a) ℂ)
    (hM : ∀ g, (M * (rA g : Op (Fin a)) : Matrix (Fin b) (Fin a) ℂ) = (rB g : Op (Fin b)) * M) (g : G) :
    (Mᴴ * (rB g : Op (Fin b)) : Matrix (Fin a) (Fin b) ℂ) = (rA g : Op (Fin a)) * Mᴴ := by
  have hinv {e : ℕ} (r : G →* Matrix.unitaryGroup (Fin e) ℂ) :
      (r g⁻¹ : Op (Fin e))ᴴ = (r g : Op (Fin e)) := by
    change star (((r g⁻¹) : Matrix.unitaryGroup (Fin e) ℂ) : Op (Fin e)) = _
    rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
  have h := congrArg (fun X : Matrix (Fin b) (Fin a) ℂ => Xᴴ) (hM g⁻¹)
  simp only [Matrix.conjTranspose_mul] at h
  rw [hinv rA, hinv rB] at h
  exact h.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationSchur
-- END Solutions.RepresentationSchur

-- BEGIN Solutions.CharacterIrreducible
section p2mFlat_Solutions_CharacterIrreducible

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise MonoidAlgebra
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma matrix_character_trace {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) :
    (matrixRepresentation r).character g = (r g : Op (Fin d)).trace := by
  exact Matrix.trace_toLin_eq _ (EuclideanSpace.basisFun (Fin d) ℂ).toBasis

lemma matrix_irreducible_of_end_finrank {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 0 < d)
    (he : Module.finrank ℂ (Representation.IntertwiningMap (matrixRepresentation r) (matrixRepresentation r)) = 1) :
    Irreducible r := by
  let rho := matrixRepresentation r
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  haveI : NeZero (Nat.card G : ℂ) := ⟨by simp [Nat.card_eq_fintype_card]⟩
  haveI : Nontrivial rho.asModule := by
    change Nontrivial (EuclideanSpace ℂ (Fin d))
    infer_instance
  haveI : Nontrivial (Submodule ℂ[G] rho.asModule) := by
    let x : rho.asModule := EuclideanSpace.basisFun (Fin d) ℂ 0
    have hx : x ≠ 0 := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.ne_zero 0
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have hmem : x ∈ (⊥ : Submodule ℂ[G] rho.asModule) := by rw [h]; trivial
    exact hx hmem
  have hid : (1 : Module.End ℂ[G] rho.asModule) ≠ 0 := by
    intro h
    have := congrArg (fun f : Module.End ℂ[G] rho.asModule => f (EuclideanSpace.basisFun (Fin d) ℂ 0)) h
    exact (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.ne_zero 0 this
  have hEnd : Module.finrank ℂ (Module.End ℂ[G] rho.asModule) = 1 := by
    rw [← (Representation.IntertwiningMap.equivAlgEnd (ρ := rho)).toLinearEquiv.finrank_eq]
    exact he
  haveI : IsSimpleModule ℂ[G] rho.asModule := by
    apply (isSimpleModule_iff ℂ[G] rho.asModule).mpr
    refine { toNontrivial := inferInstance, eq_bot_or_eq_top := ?_ }
    intro S
    obtain ⟨T, hST⟩ := exists_isCompl S
    let P := S.projection T hST
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
      (1 : Module.End ℂ[G] rho.asModule) hid).mp hEnd P
    by_cases hcz : c = 0
    · left
      have hp : P = 0 := by simpa [hcz] using hc.symm
      have hh := S.range_projection hST
      rw [show S.projection T hST = 0 from hp, LinearMap.range_zero] at hh
      exact hh.symm
    · right
      rw [← S.range_projection hST]
      apply LinearMap.range_eq_top.mpr
      intro x
      refine ⟨c⁻¹ • x, ?_⟩
      change P (c⁻¹ • x) = x
      rw [← hc]
      simp [smul_smul, hcz]
  haveI : rho.IsIrreducible :=
    (Representation.irreducible_iff_isSimpleModule_asModule rho).mpr inferInstance
  refine ⟨hd, ?_⟩
  intro S hS
  let S' : Subrepresentation rho := ⟨S, fun g x hx => hS g x hx⟩
  rcases eq_bot_or_eq_top S' with hb | ht
  · left
    exact congrArg Subrepresentation.toSubmodule hb
  · right
    exact congrArg Subrepresentation.toSubmodule ht

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CharacterIrreducible
-- END Solutions.CharacterIrreducible

-- BEGIN Solutions.SpechtProperties
section p2mFlat_Solutions_SpechtProperties

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma spechtDim_pos {n : ℕ} (lam : Shape n) : 0 < spechtDim lam := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hp := (KWSpectrum.Estimator.eq_2_4_projections lam).1
  apply hp
  have hz' : Module.finrank ℂ (QAlgorithms.Schur.spechtSpace lam) = 0 := hz
  simp [QAlgorithms.Schur.isotypicProjector, hz']

lemma specht_char_one {n : ℕ} (κ : SpechtModel n) (lam : Shape n) :
    QAlgorithms.Schur.spechtCharacter lam 1 = (spechtDim lam : ℂ) := by
  rw [← SpechtModel_trace κ lam 1, map_one]
  simp

lemma specht_char_inner {n : ℕ} (κ : SpechtModel n) (lam mu : Shape n) :
    (n.factorial : ℂ)⁻¹ * ∑ g : Equiv.Perm (Fin n),
      QAlgorithms.Schur.spechtCharacter lam g * QAlgorithms.Schur.spechtCharacter mu g⁻¹ =
      if lam = mu then 1 else 0 := by
  have hN : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hl : (spechtDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (spechtDim_pos lam))
  have hm : (spechtDim mu : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (spechtDim_pos mu))
  by_cases h : lam = mu
  · subst mu
    rw [if_pos rfl]
    have hp := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.1
    have he := congrArg (fun A : Op (Word n n) => A id id) hp
    rw [isotypic_product_identity_entry, isotypic_identity_entry, specht_char_one κ] at he
    have hs : (∑ g : Equiv.Perm (Fin n), QAlgorithms.Schur.spechtCharacter lam g *
        QAlgorithms.Schur.spechtCharacter lam g⁻¹) = (n.factorial : ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero (div_ne_zero hl hN) (div_ne_zero hl hN))
      rw [he]
      field_simp
    rw [hs, inv_mul_cancel₀ hN]
  · rw [if_neg h]
    have hp := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.2.1 mu (Ne.symm h)
    have he := congrArg (fun A : Op (Word n n) => A id id) hp
    rw [isotypic_product_identity_entry, Matrix.zero_apply] at he
    have hs := (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (div_ne_zero hl hN) (div_ne_zero hm hN))
    rw [hs, mul_zero]

lemma SpechtModel_irreducible {n : ℕ} (κ : SpechtModel n) (lam : Shape n) :
    Irreducible (κ.action lam) := by
  apply matrix_irreducible_of_end_finrank _ (spechtDim_pos lam)
  haveI : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (matrixRepresentation (κ.action lam)) (matrixRepresentation (κ.action lam))
  simp only [matrix_character_trace, SpechtModel_trace, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin] at h
  rw [specht_char_inner κ lam lam, if_pos rfl] at h
  exact_mod_cast h.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SpechtProperties
-- END Solutions.SpechtProperties

-- BEGIN Solutions.RepresentationEquivIrreducible
section p2mFlat_Solutions_RepresentationEquivIrreducible

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma representationEquiv_irreducible_iff {A G V W : Type*} [Field A] [Monoid G]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    {rho : Representation A G V} {sig : Representation A G W} (e : rho.Equiv sig) :
    rho.IsIrreducible ↔ sig.IsIrreducible := by
  let f := Representation.IntertwiningMap.equivLinearMapAsModule rho sig e.toIntertwiningMap
  have hf : Function.Bijective f := e.toLinearEquiv.bijective
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    Representation.irreducible_iff_isSimpleModule_asModule]
  exact LinearMap.isSimpleModule_iff_of_bijective f hf

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationEquivIrreducible
-- END Solutions.RepresentationEquivIrreducible

-- BEGIN Solutions.QuantumSpechtRepresentation
section p2mFlat_Solutions_QuantumSpechtRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def quantumSpechtRep {n : ℕ} (lam : Shape n) :
    Representation ℂ (Equiv.Perm (Fin n)) (QAlgorithms.Schur.spechtSpace lam) where
  toFun g := QAlgorithms.Schur.spechtRepresentation lam g
  map_one' := spechtRepresentation_one lam
  map_mul' p q := spechtRepresentation_mul lam p q

def quantumSpechtCoordinates {n : ℕ} (lam : Shape n) :
    (quantumSpechtRep lam).Equiv (matrixRepresentation (standardSpechtHom lam)) :=
  {toLinearEquiv := (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).repr.toLinearEquiv
   isIntertwining' g := by
    apply LinearMap.ext
    intro x
    ext i
    let b : OrthonormalBasis (Fin (spechtDim lam)) ℂ (QAlgorithms.Schur.spechtSpace lam) :=
      stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)
    change b.repr (QAlgorithms.Schur.spechtRepresentation lam g x) i=
      (standardSpecht lam g *ᵥ (fun j => b.repr x j)) i
    rw [OrthonormalBasis.repr_apply_apply]
    change inner ℂ (b i) (QAlgorithms.Schur.spechtRepresentation lam g x)=
      ∑ j : Fin (spechtDim lam),inner ℂ (b i) (QAlgorithms.Schur.spechtRepresentation lam g (b j))*b.repr x j
    conv_lhs => rw [← b.sum_repr x,map_sum,CStarModule.inner_sum_right]
    simp only [map_smul,CStarModule.inner_smul_right_complex,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring}


lemma quantumSpechtRep_irreducible {n : ℕ} (lam : Shape n) : (quantumSpechtRep lam).IsIrreducible := by
  have hm : (matrixRepresentation (standardSpechtHom lam)).IsIrreducible :=
    matrixRepresentation_irreducible _ (SpechtModel_irreducible (canonicalSpechtModel n) lam)
  exact (representationEquiv_irreducible_iff (quantumSpechtCoordinates lam)).mpr hm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_QuantumSpechtRepresentation
-- END Solutions.QuantumSpechtRepresentation

-- BEGIN Solutions.QuantumSpechtSaxl
section p2mFlat_Solutions_QuantumSpechtSaxl

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def quantumSpechtToSaxl {n : ℕ} (lam : Shape n) :
    QAlgorithms.Schur.spechtSpace lam →ₗ[ℂ] OAI.Saxl.Specht (quantumSpechtTableau lam) :=
  {toFun := fun x => ⟨regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam)) x.val,by
      obtain ⟨y,hy⟩ := x.property
      rw [← hy]
      exact youngRight_orbit_mem lam y⟩
   map_add' x y := by apply Subtype.ext;exact map_add _ x.val y.val
   map_smul' z x := by apply Subtype.ext;exact map_smul _ z x.val}

def quantumSpechtSaxlIntertwiner {n : ℕ} (lam : Shape n) :
    Representation.IntertwiningMap (quantumSpechtRep lam) (OAI.Saxl.spechtRep (quantumSpechtTableau lam)) :=
  {toLinearMap := quantumSpechtToSaxl lam
   isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam))
      (QAlgorithms.Schur.spechtRepresentation lam g x).val=
      OAI.Saxl.wordRep n (lam.val.colLen 0) g
        (regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam)) x.val)
    rw [spechtRepresentation_coe]
    exact regularWordOrbitMap_intertwines _ g x.val}

lemma youngRight_orbit_rowWord {n : ℕ} (lam : Shape n) :
    regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam))
      (Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) (regularKet 1))
      (OAI.Saxl.rowWord (quantumSpechtTableau lam))=
        ((QAlgorithms.Schur.rowPermutations lam).card:ℂ) := by
  have he := congrFun (youngRight_orbit_ket lam 1) (OAI.Saxl.rowWord (quantumSpechtTableau lam))
  rw [he]
  simp only [Finset.sum_apply,one_mul]
  calc
    _ = ∑ a ∈ QAlgorithms.Schur.rowPermutations lam,(1:ℂ) := by
      apply Finset.sum_congr rfl
      intro a ha
      change OAI.Saxl.polytabloid (quantumSpechtTableau lam)
        (OAI.Saxl.rowWord (quantumSpechtTableau lam) ∘ a)=1
      rw [quantumSpecht_rowWord_comp lam a ha,OAI.Saxl.polytabloid_rowWord]
    _ = _ := by simp

lemma quantumSpechtSaxlIntertwiner_ne_zero {n : ℕ} (lam : Shape n) : quantumSpechtSaxlIntertwiner lam≠0 := by
  intro he
  let y := Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) (regularKet 1)
  let x : QAlgorithms.Schur.spechtSpace lam := ⟨y,⟨regularKet 1,rfl⟩⟩
  have hz := congrArg (fun f : Representation.IntertwiningMap (quantumSpechtRep lam)
      (OAI.Saxl.spechtRep (quantumSpechtTableau lam)) => (f x).val (OAI.Saxl.rowWord (quantumSpechtTableau lam))) he
  change regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam)) y
    (OAI.Saxl.rowWord (quantumSpechtTableau lam))=0 at hz
  rw [show y=Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) (regularKet 1) from rfl,
    youngRight_orbit_rowWord] at hz
  exact (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (quantumSpecht_rowPermutations_nonempty lam))) hz

def quantumSpechtSaxlEquiv {n : ℕ} (lam : Shape n) :
    (quantumSpechtRep lam).Equiv (OAI.Saxl.spechtRep (quantumSpechtTableau lam)) := by
  haveI := quantumSpechtRep_irreducible lam
  haveI := OAI.Saxl.specht_irreducible (quantumSpechtTableau lam)
  exact (quantumSpechtSaxlIntertwiner lam).ofBijective
    ((Representation.IsIrreducible.bijective_or_eq_zero (quantumSpechtSaxlIntertwiner lam)).resolve_right
      (quantumSpechtSaxlIntertwiner_ne_zero lam))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_QuantumSpechtSaxl
-- END Solutions.QuantumSpechtSaxl

-- BEGIN Solutions.WeightedBraid
section p2mFlat_Solutions_WeightedBraid

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma weighted_braid {V : Type} [AddCommGroup V] [Module ℂ V]
    (P Q : V →ₗ[ℂ] V) (v0 v1 v2 v12 v21 v121 : V) (a b c x y z : ℂ)
    (hP0 : P v0=a • v0+x • v1) (hQ0 : Q v0=b • v0+y • v2)
    (hP1 : P v1=(-a) • v1+x • v0) (hQ1 : Q v1=c • v1+z • v21)
    (hP2 : P v2=c • v2+z • v12) (hQ2 : Q v2=(-b) • v2+y • v0)
    (hP21 : P v21=b • v21+y • v121) (hQ12 : Q v12=a • v12+x • v121)
    (hx : x^2=1-a^2) (hy : y^2=1-b^2) (hc : a*b=(a+b)*c) :
    P (Q (P v0))=Q (P (Q v0)) := by
  have h0 : a^2*b+x^2*c=b^2*a+y^2*c := by
    rw [hx,hy]
    linear_combination (a-b)*hc
  have h1 : a*x*(b-c)=b*x*c := by linear_combination x*hc
  have h2 : a*y*c=b*y*(a-c) := by linear_combination -y*hc
  calc
    _ = (a^2*b+x^2*c) • v0+(a*x*(b-c)) • v1+(a*y*c) • v2+
        (a*y*z) • v12+(x*z*b) • v21+(x*z*y) • v121 := by
      simp only [hP0,hQ0,hQ1,hP1,hP2,hP21,map_add,map_smul]
      module
    _ = (b^2*a+y^2*c) • v0+(b*x*c) • v1+(b*y*(a-c)) • v2+
        (a*y*z) • v12+(x*z*b) • v21+(x*z*y) • v121 := by rw [h0,h1,h2]
    _ = _ := by
      simp only [hQ0,hP0,hP2,hQ1,hQ2,hQ12,map_add,map_smul]
      module

lemma inverse_difference_identity (r s : ℝ) (hr : r≠0) (hs : s≠0) (ht : r+s≠0) :
    r⁻¹*s⁻¹=(r⁻¹+s⁻¹)*(r+s)⁻¹ := by field_simp;ring

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WeightedBraid
-- END Solutions.WeightedBraid

-- BEGIN Solutions.YoungTableauOrder
section p2mFlat_Solutions_YoungTableauOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tableauShape_card {n : ℕ} (T : YoungTableau n) : (tableauShape T).cells.card=n := by
  change (Finset.univ.image T.val).card=n
  rw [Finset.card_image_of_injective _ T.property.1,Finset.card_fin]

lemma tableau_box_le_index {n : ℕ} (T : YoungTableau n) (i j : Fin n)
    (h : T.val i ≤ T.val j) : i ≤ j := by
  have hj : j.val+1 ≤ n := by omega
  obtain ⟨k,hk,he⟩ := T.property.2 (j.val+1) hj h ⟨j,by omega,rfl⟩
  have hki : k=i := T.property.1 he
  subst k
  exact Fin.le_iff_val_le_val.mpr (by omega)

lemma tableau_box_lt_index {n : ℕ} (T : YoungTableau n) (i j : Fin n)
    (h : T.val i < T.val j) : i < j := by
  have hle := tableau_box_le_index T i j h.le
  have hne : i≠j := by intro he;subst j;exact (lt_irrefl _) h
  exact lt_of_le_of_ne hle hne

lemma tableau_cell_index {n : ℕ} (T : YoungTableau n) (j : Fin n) (c : ℕ×ℕ)
    (hc : c ≤ T.val j) : ∃ i : Fin n,i ≤ j ∧ T.val i=c := by
  obtain ⟨i,hi,he⟩ := T.property.2 (j.val+1) (by omega) hc ⟨j,by omega,rfl⟩
  exact ⟨i,by exact Fin.le_iff_val_le_val.mpr (by omega),he⟩

lemma tableau_no_cell_between_adjacent {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (c : ℕ×ℕ) (hleft : T.val i.val < c) (hright : c < T.val (nextPosition i)) : False := by
  obtain ⟨j,hj,he⟩ := tableau_cell_index T (nextPosition i) c hright.le
  have hil : i.val < j := tableau_box_lt_index T i.val j (he ▸ hleft)
  have hjl : j < nextPosition i := tableau_box_lt_index T j (nextPosition i) (he ▸ hright)
  have hival : i.val.val < j.val := hil
  have hjval : j.val < i.val.val+1 := hjl
  omega

lemma tableau_adjacent_incomparable {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hrow : (T.val i.val).1≠(T.val (nextPosition i)).1)
    (hcol : (T.val i.val).2≠(T.val (nextPosition i)).2) :
    ¬ T.val i.val ≤ T.val (nextPosition i) ∧ ¬ T.val (nextPosition i) ≤ T.val i.val := by
  constructor
  · intro h
    have h1 : (T.val i.val).1 < (T.val (nextPosition i)).1 := lt_of_le_of_ne h.1 hrow
    have h2 : (T.val i.val).2 < (T.val (nextPosition i)).2 := lt_of_le_of_ne h.2 hcol
    let c : ℕ×ℕ := ((T.val i.val).1,(T.val (nextPosition i)).2)
    apply tableau_no_cell_between_adjacent T i c
    · change T.val i.val < ((T.val i.val).1,(T.val (nextPosition i)).2)
      exact lt_of_le_of_ne ⟨le_rfl,h.2⟩ (by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.2) he;exact hcol hv)
    · change ((T.val i.val).1,(T.val (nextPosition i)).2) < T.val (nextPosition i)
      exact lt_of_le_of_ne ⟨h.1,le_rfl⟩ (by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.1) he;exact hrow hv)
  · intro h
    have he := tableau_box_le_index T (nextPosition i) i.val h
    change i.val.val+1 ≤ i.val.val at he
    omega

def tableauCellsFunction {lam : YoungDiagram} (T : GTAlternating.Bases.SYT lam) :
    Fin lam.cells.card → {c : ℕ×ℕ // c ∈ lam.cells} := fun i =>
  ⟨T.val.val i,by
    have hm : T.val.val i ∈ (tableauShape T.val).cells := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simpa only [T.property] using hm⟩

instance standardTableauFinite (lam : YoungDiagram) : Finite (GTAlternating.Bases.SYT lam) :=
  Finite.of_injective tableauCellsFunction (by
    intro T U he
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i))

instance standardTableauFintype (lam : YoungDiagram) : Fintype (GTAlternating.Bases.SYT lam) := Fintype.ofFinite _

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauOrder
-- END Solutions.YoungTableauOrder

-- BEGIN Solutions.YoungTableauAdjacent
section p2mFlat_Solutions_YoungTableauAdjacent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma adjacent_positions_ne {n : ℕ} (i : Adjacent n) : i.val≠nextPosition i := by
  intro h
  have he := congrArg Fin.val h
  change i.val.val=i.val.val+1 at he
  omega

lemma tableau_adjacent_same_row {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hrow : (T.val i.val).1=(T.val (nextPosition i)).1) :
    (T.val (nextPosition i)).2=(T.val i.val).2+1 := by
  have hlt : (T.val i.val).2 < (T.val (nextPosition i)).2 := by
    by_contra hh
    have he := tableau_box_le_index T (nextPosition i) i.val ⟨le_of_eq hrow.symm,by omega⟩
    change i.val.val+1 ≤ i.val.val at he
    omega
  by_contra hne
  have hgap : (T.val i.val).2+1 < (T.val (nextPosition i)).2 := by omega
  let c : ℕ×ℕ := ((T.val i.val).1,(T.val i.val).2+1)
  apply tableau_no_cell_between_adjacent T i c
  · dsimp only [c]
    apply lt_of_le_of_ne
    · exact ⟨le_rfl,by omega⟩
    · intro he
      have hv := congrArg (fun c : ℕ×ℕ => c.2) he
      dsimp [c] at hv
      omega
  · dsimp only [c]
    apply lt_of_le_of_ne
    · exact ⟨le_of_eq hrow,by omega⟩
    · intro he
      have hv := congrArg (fun c : ℕ×ℕ => c.2) he
      dsimp [c] at hv
      omega

lemma tableau_adjacent_same_column {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hcol : (T.val i.val).2=(T.val (nextPosition i)).2) :
    (T.val (nextPosition i)).1=(T.val i.val).1+1 := by
  have hlt : (T.val i.val).1 < (T.val (nextPosition i)).1 := by
    by_contra hh
    have he := tableau_box_le_index T (nextPosition i) i.val ⟨by omega,le_of_eq hcol.symm⟩
    change i.val.val+1 ≤ i.val.val at he
    omega
  by_contra hne
  have hgap : (T.val i.val).1+1 < (T.val (nextPosition i)).1 := by omega
  let c : ℕ×ℕ := ((T.val i.val).1+1,(T.val i.val).2)
  apply tableau_no_cell_between_adjacent T i c
  · dsimp only [c]
    apply lt_of_le_of_ne
    · exact ⟨by omega,le_rfl⟩
    · intro he
      have hv := congrArg (fun c : ℕ×ℕ => c.1) he
      dsimp [c] at hv
      omega
  · dsimp only [c]
    apply lt_of_le_of_ne
    · exact ⟨by omega,le_of_eq hcol⟩
    · intro he
      have hv := congrArg (fun c : ℕ×ℕ => c.1) he
      dsimp [c] at hv
      omega

lemma tableau_adjacent_content_ne {n : ℕ} (T : YoungTableau n) (i : Adjacent n) :
    boxContent (T.val i.val)≠boxContent (T.val (nextPosition i)) := by
  intro hcontent
  have hinc : (T.val i.val).1 < (T.val (nextPosition i)).1 := by
    by_contra hh
    have hrow : (T.val (nextPosition i)).1 ≤ (T.val i.val).1 := by omega
    have hcol : (T.val (nextPosition i)).2 ≤ (T.val i.val).2 := by dsimp [boxContent] at hcontent;omega
    have he := tableau_box_le_index T (nextPosition i) i.val ⟨hrow,hcol⟩
    change i.val.val+1 ≤ i.val.val at he
    omega
  have hcol : (T.val i.val).2 < (T.val (nextPosition i)).2 := by dsimp [boxContent] at hcontent;omega
  have hrne : (T.val i.val).1≠(T.val (nextPosition i)).1 := ne_of_lt hinc
  have hcne : (T.val i.val).2≠(T.val (nextPosition i)).2 := ne_of_lt hcol
  exact (tableau_adjacent_incomparable T i hrne hcne).1 ⟨hinc.le,hcol.le⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauAdjacent
-- END Solutions.YoungTableauAdjacent

-- BEGIN Solutions.YoungTableauSwap
section p2mFlat_Solutions_YoungTableauSwap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma adjacent_swap_prefix_index {n m : ℕ} (i : Adjacent n) (k j : Fin n)
    (hk : k.val < m) (hj : j ≤ adjacentPerm i k) (hbad : ¬(k=i.val ∧ j=i.val)) :
    (adjacentPerm i j).val < m := by
  by_cases hj0 : j=i.val
  · subst j
    rw [adjacentPerm,Equiv.swap_apply_left]
    by_cases hk1 : k=nextPosition i
    · subst k;exact hk
    · have hk0 : k≠i.val := by intro he;exact hbad ⟨he,rfl⟩
      rw [show adjacentPerm i k=k from Equiv.swap_apply_of_ne_of_ne hk0 hk1] at hj
      have hlt : i.val < k := lt_of_le_of_ne hj (Ne.symm hk0)
      have hv : i.val.val < k.val := hlt
      change i.val.val+1 < m
      omega
  · by_cases hj1 : j=nextPosition i
    · subst j
      rw [adjacentPerm,Equiv.swap_apply_right]
      by_cases hk0 : k=i.val
      · subst k;exact hk
      · by_cases hk1 : k=nextPosition i
        · subst k
          rw [adjacentPerm,Equiv.swap_apply_right] at hj
          have hv : i.val.val+1 ≤ i.val.val := hj
          omega
        · rw [show adjacentPerm i k=k from Equiv.swap_apply_of_ne_of_ne hk0 hk1] at hj
          have hv : i.val.val+1 ≤ k.val := hj
          change i.val.val < m
          omega
    · rw [show adjacentPerm i j=j from Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      by_cases hk0 : k=i.val
      · subst k
        rw [adjacentPerm,Equiv.swap_apply_left] at hj
        have hlt : j < nextPosition i := lt_of_le_of_ne hj hj1
        have hv : j.val < i.val.val+1 := hlt
        omega
      · by_cases hk1 : k=nextPosition i
        · subst k
          rw [adjacentPerm,Equiv.swap_apply_right] at hj
          have hv : j.val ≤ i.val.val := hj
          change i.val.val+1 < m at hk
          omega
        · rw [show adjacentPerm i k=k from Equiv.swap_apply_of_ne_of_ne hk0 hk1] at hj
          exact lt_of_le_of_lt (show j.val ≤ k.val from hj) hk

def swapYoungTableau {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hrow : (T.val i.val).1≠(T.val (nextPosition i)).1)
    (hcol : (T.val i.val).2≠(T.val (nextPosition i)).2) : YoungTableau n :=
  ⟨T.val ∘ adjacentPerm i,⟨T.property.1.comp (adjacentPerm i).injective,by
    intro m hm b a hab hb
    obtain ⟨k,hk,hkb⟩ := hb
    change T.val (adjacentPerm i k)=b at hkb
    obtain ⟨j,hj,hja⟩ := tableau_cell_index T (adjacentPerm i k) a (by rw [hkb];exact hab)
    have hbad : ¬(k=i.val ∧ j=i.val) := by
      rintro ⟨rfl,rfl⟩
      apply (tableau_adjacent_incomparable T i hrow hcol).1
      have hcell : T.val i.val ≤ T.val (adjacentPerm i i.val) := by rw [hja,hkb];exact hab
      simpa only [adjacentPerm,Equiv.swap_apply_left] using hcell
    refine ⟨adjacentPerm i j,adjacent_swap_prefix_index i k j hk hj hbad,?_⟩
    change T.val (adjacentPerm i (adjacentPerm i j))=a
    simpa only [adjacentPerm,Equiv.swap_apply_self] using hja⟩⟩

lemma swapYoungTableau_shape {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hrow : (T.val i.val).1≠(T.val (nextPosition i)).1)
    (hcol : (T.val i.val).2≠(T.val (nextPosition i)).2) :
    tableauShape (swapYoungTableau T i hrow hcol)=tableauShape T := by
  apply YoungDiagram.ext
  ext a
  simp only [tableauShape,swapYoungTableau,Finset.mem_image,Function.comp_apply]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨adjacentPerm i j,Finset.mem_univ _,he⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨adjacentPerm i j,Finset.mem_univ _,by simpa only [adjacentPerm,Equiv.swap_apply_self] using he⟩

def swapStandardTableau {lam : YoungDiagram} (T : GTAlternating.Bases.SYT lam)
    (i : Adjacent lam.cells.card)
    (hrow : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hcol : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) : GTAlternating.Bases.SYT lam :=
  ⟨swapYoungTableau T.val i hrow hcol,(swapYoungTableau_shape T.val i hrow hcol).trans T.property⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauSwap
-- END Solutions.YoungTableauSwap

-- BEGIN Solutions.YoungStandardSwap
section p2mFlat_Solutions_YoungStandardSwap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma swapStandardTableau_apply {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) (j : Fin lam.cells.card) :
    (swapStandardTableau T i hr hc).val.val j=T.val.val (adjacentPerm i j) := rfl

lemma swapStandardTableau_lower {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) :
    (swapStandardTableau T i hr hc).val.val i.val=T.val.val (nextPosition i) := by
  simp only [swapStandardTableau_apply,adjacentPerm,Equiv.swap_apply_left]

lemma swapStandardTableau_upper {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) :
    (swapStandardTableau T i hr hc).val.val (nextPosition i)=T.val.val i.val := by
  simp only [swapStandardTableau_apply,adjacentPerm,Equiv.swap_apply_right]

lemma swapStandardTableau_ne {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) : swapStandardTableau T i hr hc≠T := by
  intro he
  have h := congrArg (fun U : SYT lam => U.val.val i.val) he
  rw [swapStandardTableau_lower] at h
  exact (adjacent_positions_ne i).symm (T.val.property.1 h)

lemma standardTableau_boxOf_injective {lam : YoungDiagram} (T U : SYT lam)
    (h : ∀ k : ℕ,boxOf T.val k=boxOf U.val k) : T=U := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  simpa only [boxOf,dif_pos k.isLt] using h k.val

lemma swapStandardTableau_boxOf {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) (k : ℕ) :
    boxOf (swapStandardTableau T i hr hc).val k=
      boxOf T.val (if k=i.val.val then i.val.val+1 else if k=i.val.val+1 then i.val.val else k) := by
  by_cases hk0 : k=i.val.val
  · subst k
    simp [boxOf,swapStandardTableau,swapYoungTableau,adjacentPerm,nextPosition,i.property,i.val.isLt]
  · by_cases hk1 : k=i.val.val+1
    · subst k
      simp [boxOf,swapStandardTableau,swapYoungTableau,adjacentPerm,nextPosition,i.property,i.val.isLt]
    · simp only [if_neg hk0,if_neg hk1]
      by_cases hk : k < lam.cells.card
      · rw [boxOf,boxOf,dif_pos hk,dif_pos hk,swapStandardTableau_apply]
        have h0 : (⟨k,hk⟩:Fin lam.cells.card)≠i.val := by intro he;exact hk0 (congrArg Fin.val he)
        have h1 : (⟨k,hk⟩:Fin lam.cells.card)≠nextPosition i := by intro he;exact hk1 (congrArg Fin.val he)
        rw [adjacentPerm,Equiv.swap_apply_of_ne_of_ne h0 h1]
      · rw [boxOf,boxOf,dif_neg hk,dif_neg hk]

lemma swapVec_eq_standardSwap {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) :
    swapVec T i.val.val=Finsupp.single (swapStandardTableau T i hr hc) 1 := by
  let U := swapStandardTableau T i hr hc
  have he : ∃ V : SYT lam,∀ k,boxOf V.val k=
      boxOf T.val (if k=i.val.val then i.val.val+1 else if k=i.val.val+1 then i.val.val else k) :=
    ⟨U,swapStandardTableau_boxOf T i hr hc⟩
  unfold swapVec
  rw [dif_pos he]
  congr 1
  apply standardTableau_boxOf_injective
  intro k
  exact (he.choose_spec k).trans (swapStandardTableau_boxOf T i hr hc k).symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungStandardSwap
-- END Solutions.YoungStandardSwap

-- BEGIN Solutions.YoungTableauContents
section p2mFlat_Solutions_YoungTableauContents

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tableau_strict_cell_index {n : ℕ} (T : YoungTableau n) (i j : Fin n) (c : ℕ×ℕ)
    (hl : T.val i < c) (hr : c < T.val j) : ∃ k : Fin n,i < k ∧ k < j ∧ T.val k=c := by
  obtain ⟨k,hk,he⟩ := tableau_cell_index T j c hr.le
  refine ⟨k,?_,?_,he⟩
  · apply tableau_box_lt_index T i k
    rw [he]
    exact hl
  · apply tableau_box_lt_index T k j
    rw [he]
    exact hr

lemma tableau_two_step_content_ne {n : ℕ} (T : YoungTableau n) (i j : Fin n)
    (hij : j.val=i.val+2) : boxContent (T.val i)≠boxContent (T.val j) := by
  intro he
  have hr : (T.val i).1 < (T.val j).1 := by
    by_contra hh
    have hrow : (T.val j).1 ≤ (T.val i).1 := by omega
    have hcol : (T.val j).2 ≤ (T.val i).2 := by dsimp [boxContent] at he;omega
    have hindex := tableau_box_le_index T j i ⟨hrow,hcol⟩
    have hv : j.val ≤ i.val := hindex
    omega
  have hc : (T.val i).2 < (T.val j).2 := by dsimp [boxContent] at he;omega
  let u : ℕ×ℕ := ((T.val i).1,(T.val i).2+1)
  let v : ℕ×ℕ := ((T.val i).1+1,(T.val i).2)
  have hul : T.val i < u := by
    dsimp only [u]
    apply lt_of_le_of_ne (show T.val i ≤ u from ⟨le_rfl,by dsimp [u];omega⟩)
    intro h
    have hv := congrArg (fun c : ℕ×ℕ => c.2) h
    try dsimp only [u,v] at hv
    omega
  have hur : u < T.val j := by
    dsimp only [u]
    apply lt_of_le_of_ne (show u ≤ T.val j from ⟨hr.le,by dsimp [u];omega⟩)
    intro h
    have hv := congrArg (fun c : ℕ×ℕ => c.1) h
    try dsimp only [u,v] at hv
    omega
  have hvl : T.val i < v := by
    dsimp only [v]
    apply lt_of_le_of_ne (show T.val i ≤ v from ⟨by dsimp [v];omega,le_rfl⟩)
    intro h
    have hv := congrArg (fun c : ℕ×ℕ => c.1) h
    try dsimp only [u,v] at hv
    omega
  have hvr : v < T.val j := by
    dsimp only [v]
    apply lt_of_le_of_ne (show v ≤ T.val j from ⟨by dsimp [v];omega,hc.le⟩)
    intro h
    have hv := congrArg (fun c : ℕ×ℕ => c.2) h
    try dsimp only [u,v] at hv
    omega
  obtain ⟨k,hik,hkj,hku⟩ := tableau_strict_cell_index T i j u hul hur
  obtain ⟨l,hil,hlj,hlv⟩ := tableau_strict_cell_index T i j v hvl hvr
  have hkl : k=l := by apply Fin.ext;have hik' : i.val < k.val := hik;have hkj' : k.val < j.val := hkj;have hil' : i.val < l.val := hil;have hlj' : l.val < j.val := hlj;omega
  have huv : u=v := hku.symm.trans ((congrArg T.val hkl).trans hlv)
  have hbad := congrArg (fun c : ℕ×ℕ => c.1) huv
  dsimp [u,v] at hbad
  omega

lemma tableau_adjacent_row_content {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hr : (T.val i.val).1=(T.val (nextPosition i)).1) :
    boxContent (T.val (nextPosition i))-boxContent (T.val i.val)=1 := by
  have hc := tableau_adjacent_same_row T i hr
  dsimp [boxContent]
  omega

lemma tableau_adjacent_column_content {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hc : (T.val i.val).2=(T.val (nextPosition i)).2) :
    boxContent (T.val (nextPosition i))-boxContent (T.val i.val)=-1 := by
  have hr := tableau_adjacent_same_column T i hc
  dsimp [boxContent]
  omega

lemma tableau_adjacent_other_content {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hr : (T.val i.val).1≠(T.val (nextPosition i)).1)
    (hc : (T.val i.val).2≠(T.val (nextPosition i)).2) :
    (2:ℤ) ≤ boxContent (T.val (nextPosition i))-boxContent (T.val i.val) ∨
      boxContent (T.val (nextPosition i))-boxContent (T.val i.val) ≤ -2 := by
  have hinc := tableau_adjacent_incomparable T i hr hc
  rcases lt_or_gt_of_ne hr with hr'|hr'
  · right
    have hc' : (T.val (nextPosition i)).2 < (T.val i.val).2 := by
      by_contra hh
      exact hinc.1 ⟨hr'.le,by omega⟩
    dsimp [boxContent]
    omega
  · left
    have hc' : (T.val i.val).2 < (T.val (nextPosition i)).2 := by
      by_contra hh
      exact hinc.2 ⟨hr'.le,by omega⟩
    dsimp [boxContent]
    omega

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauContents
-- END Solutions.YoungTableauContents

-- BEGIN Solutions.RepresentationReindex
section p2mFlat_Solutions_RepresentationReindex

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma reindex_mul {a b c a' b' c' : Type} [Fintype b] [Fintype b']
    (ea : a ≃ a') (eb : b ≃ b') (ec : c ≃ c') (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (Matrix.reindex ea eb A * Matrix.reindex eb ec B : Matrix a' c' ℂ) = Matrix.reindex ea ec (A * B) :=
  Matrix.reindexLinearEquiv_mul ℂ ℂ ea eb ec A B

lemma reindex_one {a b : Type} [DecidableEq a] [DecidableEq b] (e : a ≃ b) :
    Matrix.reindex e e (1 : Op a) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

def reindexStarAlgEquiv {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) : Op a ≃⋆ₐ[ℂ] Op b :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_star' := by intro M; rfl
    map_smul' := by intro c M; rfl }

def reindexUnitaryHom {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) : Matrix.unitaryGroup a ℂ →* Matrix.unitaryGroup b ℂ where
  toFun U := ⟨Matrix.reindex e e (U : Op a), Unitary.map_mem (reindexStarAlgEquiv e) U.property⟩
  map_one' := by apply Subtype.ext; exact reindex_one e
  map_mul' U V := by apply Subtype.ext; exact (reindex_mul e e e _ _).symm

def finiteRepDecomposition {G L a : Type} [Group G] [Fintype L] [DecidableEq L]
    [Fintype a] [DecidableEq a] (m dim : L → ℕ)
    (r : G →* Matrix.unitaryGroup a ℂ)
    (rho : ∀ l, G →* Matrix.unitaryGroup (Fin (dim l)) ℂ)
    (T : Matrix (RepIndex m dim) a ℂ) (hL : T * Tᴴ = 1) (hR : Tᴴ * T = 1)
    (hI : ∀ g, T * (r g : Op a) * Tᴴ = Matrix.blockDiagonal'
      (fun l => Matrix.kronecker (1 : Op (Fin (m l))) (rho l g : Op (Fin (dim l))))) :
    RepDecomposition m dim ((reindexUnitaryHom (Fintype.equivFin a)).comp r) rho where
  T := Matrix.reindex (Equiv.refl _) (Fintype.equivFin a) T
  left_unitary := by
    rw [show Classical.decEq L = (inferInstance : DecidableEq L) from Subsingleton.elim _ _]
    rw [Matrix.conjTranspose_reindex, reindex_mul, hL]
    exact reindex_one _
  right_unitary := by
    rw [Matrix.conjTranspose_reindex, reindex_mul, hR]
    exact reindex_one _
  intertwines g := by
    rw [show Classical.decEq L = (inferInstance : DecidableEq L) from Subsingleton.elim _ _]
    change Matrix.reindex (Equiv.refl _) (Fintype.equivFin a) T *
      Matrix.reindex (Fintype.equivFin a) (Fintype.equivFin a) (r g : Op a) *
      (Matrix.reindex (Equiv.refl _) (Fintype.equivFin a) T)ᴴ = _
    rw [Matrix.conjTranspose_reindex, reindex_mul, reindex_mul, hI g]
    rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationReindex
-- END Solutions.RepresentationReindex

-- BEGIN Solutions.GateUnitaries
section p2mFlat_Solutions_GateUnitaries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma gateMatrix_one_reindex {w : ℕ} (i : Fin w) (U : Matrix.unitaryGroup Bool ℂ) :
    gateMatrix (.one i U) = Matrix.reindex (Equiv.funSplitAt i Bool).symm (Equiv.funSplitAt i Bool).symm
      (Matrix.kronecker (U : Op Bool) (1 : Op ({t : Fin w // t ≠ i} → Bool))) := by
  ext x y
  simp only [gateMatrix,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Equiv.funSplitAt_apply,
    Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply]
  have he : (fun t : {t : Fin w // t ≠ i} => x t.val) = (fun t : {t : Fin w // t ≠ i} => y t.val) ↔
      ∀ t : Fin w, t ≠ i → x t = y t := by
    simp [funext_iff,Subtype.forall]
  simp only [he]
  split_ifs <;> simp

lemma gateMatrix_one_unitary {w : ℕ} (i : Fin w) (U : Matrix.unitaryGroup Bool ℂ) :
    gateMatrix (.one i U) ∈ Matrix.unitaryGroup (Bits w) ℂ := by
  rw [gateMatrix_one_reindex]
  have h := Matrix.kronecker_mem_unitary U.property
    (show (1 : Op ({t : Fin w // t ≠ i} → Bool)) ∈ unitary _ from one_mem _)
  exact Unitary.map_mem (reindexStarAlgEquiv (Equiv.funSplitAt i Bool).symm) h

def splitBitsTwo {w : ℕ} (i j : Fin w) (hij : i ≠ j) :
    Bits w ≃ (Bool × Bool) × ({t : {t : Fin w // t ≠ i} // t ≠ ⟨j,Ne.symm hij⟩} → Bool) :=
  ((Equiv.funSplitAt i Bool).trans (Equiv.prodCongr (Equiv.refl Bool)
    (Equiv.funSplitAt (⟨j,Ne.symm hij⟩ : {t : Fin w // t ≠ i}) Bool))).trans
      (Equiv.prodAssoc Bool Bool _).symm

lemma splitBitsTwo_apply {w : ℕ} (i j : Fin w) (hij : i ≠ j) (x : Bits w) :
    splitBitsTwo i j hij x = ((x i,x j),fun t => x t.val.val) := rfl

lemma gateMatrix_two_reindex {w : ℕ} (i j : Fin w) (hij : i ≠ j)
    (U : Matrix.unitaryGroup (Bool × Bool) ℂ) :
    gateMatrix (.two i j hij U) = Matrix.reindex (splitBitsTwo i j hij).symm (splitBitsTwo i j hij).symm
      (Matrix.kronecker (U : Op (Bool × Bool))
        (1 : Op ({t : {t : Fin w // t ≠ i} // t ≠ ⟨j,Ne.symm hij⟩} → Bool))) := by
  ext x y
  simp only [gateMatrix,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,splitBitsTwo_apply,
    Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply]
  have he : (fun t : {t : {t : Fin w // t ≠ i} // t ≠ ⟨j,Ne.symm hij⟩} => x t.val.val) =
      (fun t : {t : {t : Fin w // t ≠ i} // t ≠ ⟨j,Ne.symm hij⟩} => y t.val.val) ↔
      ∀ t : Fin w, t ≠ i → t ≠ j → x t = y t := by
    constructor
    · intro h t hti htj
      exact congrFun h ⟨⟨t,hti⟩,fun h => htj (congrArg Subtype.val h)⟩
    · intro h
      funext t
      exact h t.val.val t.val.property (fun he => t.property (Subtype.ext he))
  simp only [he]
  split_ifs <;> simp

lemma gateMatrix_two_unitary {w : ℕ} (i j : Fin w) (hij : i ≠ j)
    (U : Matrix.unitaryGroup (Bool × Bool) ℂ) :
    gateMatrix (.two i j hij U) ∈ Matrix.unitaryGroup (Bits w) ℂ := by
  rw [gateMatrix_two_reindex]
  have h := Matrix.kronecker_mem_unitary U.property
    (show (1 : Op ({t : {t : Fin w // t ≠ i} // t ≠ ⟨j,Ne.symm hij⟩} → Bool)) ∈ unitary _ from one_mem _)
  exact Unitary.map_mem (reindexStarAlgEquiv (splitBitsTwo i j hij).symm) h

lemma gateMatrix_unitary {w : ℕ} (g : Gate w) : gateMatrix g ∈ Matrix.unitaryGroup (Bits w) ℂ := by
  cases g with
  | one i U => exact gateMatrix_one_unitary i U
  | two i j hij U => exact gateMatrix_two_unitary i j hij U

lemma circuitUnitary_unitary {a b : ℕ} (C : Circuit a b) :
    circuitUnitary C ∈ Matrix.unitaryGroup (Bits C.wires) ℂ := by
  unfold circuitUnitary
  generalize C.gates = gs
  suffices ∀ V : Op (Bits C.wires), V ∈ Matrix.unitaryGroup (Bits C.wires) ℂ →
      gs.foldl (fun U g => gateMatrix g * U) V ∈ Matrix.unitaryGroup (Bits C.wires) ℂ from this 1 (one_mem _)
  induction gs with
  | nil => intro V hV; exact hV
  | cons g gs ih => intro V hV; exact ih _ (mul_mem (gateMatrix_unitary g) hV)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GateUnitaries
-- END Solutions.GateUnitaries

-- BEGIN Solutions.Encoding
section p2mFlat_Solutions_Encoding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma qubits_zero_dim_le_one {d : ℕ} (h : qubits d = 0) : d ≤ 1 := by
  have hd := Nat.le_pow_clog (by decide : 1 < 2) d
  change d ≤ 2 ^ qubits d at hd
  simpa only [h,pow_zero] using hd

lemma encodedWord_injective (n d : ℕ) : Function.Injective (@encodedWord n d) := by
  intro x y hxy
  by_cases hq : qubits d = 0
  · have hd := qubits_zero_dim_le_one hq
    funext i
    exact Fin.ext (by have hx := (x i).isLt;have hy := (y i).isLt;omega)
  · have hqpos : 0 < qubits d := Nat.pos_of_ne_zero hq
    funext i
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < qubits d
    · have ht : i.val * qubits d + j < inputQubits n d := by
        calc
          _ < i.val * qubits d + qubits d := Nat.add_lt_add_left hj _
          _ = (i.val+1) * qubits d := by rw [add_mul,one_mul]
          _ ≤ n * qubits d := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
      let t : Fin (inputQubits n d) := ⟨i.val * qubits d+j,ht⟩
      have hdv : (i.val * qubits d + j) / qubits d = i.val := by
        simpa [Nat.mul_comm,Nat.div_eq_of_lt hj] using Nat.mul_add_div hqpos i.val j
      have hmd : (i.val * qubits d + j) % qubits d = j := by
        simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
      have he := congrFun hxy t
      simpa only [encodedWord,dif_neg hq,t,hdv,hmd] using he
    · have hd := Nat.le_pow_clog (by decide : 1 < 2) d
      have hp : 2 ^ qubits d ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj)
      have hx : (x i).val < 2^j := (x i).isLt.trans_le (hd.trans hp)
      have hy : (y i).val < 2^j := (y i).isLt.trans_le (hd.trans hp)
      rw [Nat.testBit_eq_false_of_lt hx,Nat.testBit_eq_false_of_lt hy]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_Encoding
-- END Solutions.Encoding

-- BEGIN Solutions.CircuitSemantics
section p2mFlat_Solutions_CircuitSemantics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev Environment {a b : ℕ} (C : Circuit a b) :=
  {t : Fin C.wires // ∀ i, C.output i ≠ t}

def splitOutput {a b : ℕ} (C : Circuit a b) : Bits C.wires ≃ Bits b × (Environment C → Bool) :=
  Equiv.ofBijective (fun x => (fun i => x (C.output i),fun t => x t.val)) (by
    constructor
    · intro x y h
      funext t
      by_cases ht : ∃ i, C.output i = t
      · obtain ⟨i,rfl⟩ := ht
        exact congrFun (congrArg Prod.fst h) i
      · exact congrFun (congrArg Prod.snd h) ⟨t,by simpa only [not_exists] using ht⟩
    · rintro ⟨z,e⟩
      let x : Bits C.wires := fun t => if ht : ∃ i, C.output i = t then z ht.choose else
        e ⟨t,by simpa only [not_exists] using ht⟩
      refine ⟨x,?_⟩
      apply Prod.ext
      · funext i
        have hi : ∃ j, C.output j = C.output i := ⟨i,rfl⟩
        change x (C.output i) = z i
        simp only [x,dif_pos hi]
        congr 1
        exact C.output.injective hi.choose_spec
      · funext t
        have ht : ¬∃ i, C.output i = t.val := by simpa only [not_exists] using t.property
        change x t.val = e t
        simp only [x,dif_neg ht])

def padInput {a b : ℕ} (C : Circuit a b) (y : Bits a) : Bits C.wires :=
  fun t => if ht : t.val < a then y ⟨t.val,ht⟩ else false

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CircuitSemantics
-- END Solutions.CircuitSemantics



-- BEGIN Solutions.TraceNormMaps
section p2mFlat_Solutions_TraceNormMaps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def isometryConjugation {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) : Op a →⋆ₙₐ[ℂ] Op b where
  toFun X := V * X * Vᴴ
  map_zero' := by simp
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul,Matrix.smul_mul,MonoidHom.id_apply]
  map_mul' X Y := by
    calc
      _ = V * X * (Vᴴ * V) * Y * Vᴴ := by rw [hV];simp only [Matrix.mul_one,Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_star' X := by simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TraceNormMaps
-- END Solutions.TraceNormMaps

-- BEGIN Solutions.DiamondAlgebra
section p2mFlat_Solutions_DiamondAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def stabilizedLinearMap {a b r : Type} [Fintype a] [Fintype b]
    (T : Op a →ₗ[ℂ] Op b) : Op (r×a) →ₗ[ℂ] Op (r×b) where
  toFun := stabilize T
  map_add' X Y := by ext i j;exact congrFun (congrFun (T.map_add _ _) i.2) j.2
  map_smul' c X := by ext i j;exact congrFun (congrFun (T.map_smul c _) i.2) j.2

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DiamondAlgebra
-- END Solutions.DiamondAlgebra

-- BEGIN Solutions.KrausChannels
section p2mFlat_Solutions_KrausChannels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def sandwichLinearMap {a b : Type} [Fintype a] (V : Matrix b a ℂ) : Op a →ₗ[ℂ] Op b where
  toFun X := V*X*Vᴴ
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

def krausLinearMap {a b e : Type} [Fintype a] [Fintype b] [Fintype e]
    (V : e → Matrix b a ℂ) : Op a →ₗ[ℂ] Op b := ∑ i, sandwichLinearMap (V i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_KrausChannels
-- END Solutions.KrausChannels

-- BEGIN Solutions.CircuitChannels
section p2mFlat_Solutions_CircuitChannels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def circuitKraus {a b : ℕ} (C : Circuit a b) (e : Environment C → Bool) :
    Matrix (Bits b) (Bits a) ℂ :=
  (circuitUnitary C * inputEmbedding C).submatrix (fun z => (splitOutput C).symm (z,e)) id

def circuitLinearMap {a b : ℕ} (C : Circuit a b) : Op (Bits a) →ₗ[ℂ] Op (Bits b) :=
  krausLinearMap (circuitKraus C)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CircuitChannels
-- END Solutions.CircuitChannels

-- BEGIN Solutions.CircuitComposition
section p2mFlat_Solutions_CircuitComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def mapGate {w v : ℕ} (e : Fin w ↪ Fin v) : Gate w → Gate v
  | .one i U => .one (e i) U
  | .two i j hij U => .two (e i) (e j) (fun h => hij (e.injective h)) U

def firstCircuitWire {a b c : ℕ} (C : Circuit a b) (D : Circuit b c) :
    Fin C.wires ↪ Fin (C.wires+D.wires) :=
  ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (fun x : Fin (C.wires+D.wires) => x.val) h)⟩

def secondCircuitWire {a b c : ℕ} (C : Circuit a b) (D : Circuit b c) :
    Fin D.wires ↪ Fin (C.wires+D.wires) where
  toFun i := if hi : i.val < b then
      ⟨(C.output ⟨i.val,hi⟩).val,by have h := (C.output ⟨i.val,hi⟩).isLt;omega⟩
    else ⟨C.wires+i.val,by omega⟩
  inj' := by
    intro i j h
    by_cases hi : i.val < b <;> by_cases hj : j.val < b
    · simp only [dif_pos hi,dif_pos hj] at h
      have he : C.output ⟨i.val,hi⟩ = C.output ⟨j.val,hj⟩ := Fin.ext (congrArg (fun x : Fin (C.wires+D.wires) => x.val) h)
      exact Fin.ext (congrArg (fun x : Fin b => x.val) (C.output.injective he))
    · simp only [dif_pos hi,dif_neg hj] at h
      have he := congrArg Fin.val h
      have ht := (C.output ⟨i.val,hi⟩).isLt
      simp only at he
      omega
    · simp only [dif_neg hi,dif_pos hj] at h
      have he := congrArg Fin.val h
      have ht := (C.output ⟨j.val,hj⟩).isLt
      simp only at he
      omega
    · simp only [dif_neg hi,dif_neg hj] at h
      apply Fin.ext
      have he := congrArg Fin.val h
      simp only at he
      omega

/-  Run C, retaining its environment, and then D on C's output plus fresh ancillas. -/
def composeCircuit {a b c : ℕ} (C : Circuit a b) (D : Circuit b c) : Circuit a c where
  wires := C.wires+D.wires
  input_fits := by have h := C.input_fits;omega
  output := D.output.trans (secondCircuitWire C D)
  gates := C.gates.map (mapGate (firstCircuitWire C D)) ++
    D.gates.map (mapGate (secondCircuitWire C D))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CircuitComposition
-- END Solutions.CircuitComposition

-- BEGIN Solutions.CircuitLifting
section p2mFlat_Solutions_CircuitLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def embeddingCircuit {w v : ℕ} (e : Fin w ↪ Fin v) : Circuit 0 w where
  wires := v
  input_fits := Nat.zero_le v
  output := e
  gates := []

abbrev Unselected {w v : ℕ} (e : Fin w ↪ Fin v) := {t : Fin v // ∀ i, e i ≠ t}

def splitSelected {w v : ℕ} (e : Fin w ↪ Fin v) :
    Bits v ≃ Bits w × (Unselected e → Bool) := splitOutput (embeddingCircuit e)

lemma splitSelected_apply {w v : ℕ} (e : Fin w ↪ Fin v) (x : Bits v) :
    splitSelected e x = (fun i => x (e i),fun t => x t.val) := rfl

def liftWireMatrix {w v : ℕ} (e : Fin w ↪ Fin v) (A : Op (Bits w)) : Op (Bits v) :=
  Matrix.reindex (splitSelected e).symm (splitSelected e).symm
    (Matrix.kronecker A (1 : Op (Unselected e → Bool)))

lemma liftWireMatrix_apply {w v : ℕ} (e : Fin w ↪ Fin v) (A : Op (Bits w)) (x y : Bits v) :
    liftWireMatrix e A x y =
      if (fun t : Unselected e => x t.val) = (fun t : Unselected e => y t.val)
        then A (fun i => x (e i)) (fun i => y (e i)) else 0 := by
  simp only [liftWireMatrix,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,
    splitSelected_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply]
  split_ifs <;> simp

lemma liftWireMatrix_one {w v : ℕ} (e : Fin w ↪ Fin v) :
    liftWireMatrix e (1 : Op (Bits w)) = 1 := by
  unfold liftWireMatrix
  simp only [Matrix.kronecker]
  rw [Matrix.one_kronecker_one]
  exact reindex_one _

lemma liftWireMatrix_mul {w v : ℕ} (e : Fin w ↪ Fin v) (A B : Op (Bits w)) :
    liftWireMatrix e (A*B) = liftWireMatrix e A * liftWireMatrix e B := by
  unfold liftWireMatrix
  rw [reindex_mul]
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]

lemma liftWireMatrix_one_gate {w v : ℕ} (e : Fin w ↪ Fin v) (i : Fin w)
    (U : Matrix.unitaryGroup Bool ℂ) :
    gateMatrix (mapGate e (.one i U)) = liftWireMatrix e (gateMatrix (.one i U)) := by
  ext x y
  have he : (∀ t, t ≠ e i → x t = y t) ↔
      (∀ j, j ≠ i → x (e j) = y (e j)) ∧
      (fun t : Unselected e => x t.val) = (fun t : Unselected e => y t.val) := by
    constructor
    · intro h
      refine ⟨fun j hji => h (e j) (fun hj => hji (e.injective hj)),?_⟩
      funext t
      exact h t.val (Ne.symm (t.property i))
    · rintro ⟨hs,hu⟩ t ht
      by_cases h : ∃ j, e j = t
      · obtain ⟨j,rfl⟩ := h
        exact hs j (fun hji => ht (congrArg e hji))
      · exact congrFun hu ⟨t,by simpa only [not_exists] using h⟩
  simp only [mapGate,gateMatrix,liftWireMatrix_apply,he]
  split_ifs <;> simp_all

lemma liftWireMatrix_two_gate {w v : ℕ} (e : Fin w ↪ Fin v) (i j : Fin w) (hij : i ≠ j)
    (U : Matrix.unitaryGroup (Bool×Bool) ℂ) :
    gateMatrix (mapGate e (.two i j hij U)) = liftWireMatrix e (gateMatrix (.two i j hij U)) := by
  ext x y
  have he : (∀ t, t ≠ e i → t ≠ e j → x t = y t) ↔
      (∀ l, l ≠ i → l ≠ j → x (e l) = y (e l)) ∧
      (fun t : Unselected e => x t.val) = (fun t : Unselected e => y t.val) := by
    constructor
    · intro h
      refine ⟨fun l hli hlj => h (e l) (fun hl => hli (e.injective hl)) (fun hl => hlj (e.injective hl)),?_⟩
      funext t
      exact h t.val (Ne.symm (t.property i)) (Ne.symm (t.property j))
    · rintro ⟨hs,hu⟩ t hti htj
      by_cases h : ∃ l, e l = t
      · obtain ⟨l,rfl⟩ := h
        exact hs l (fun hli => hti (congrArg e hli)) (fun hlj => htj (congrArg e hlj))
      · exact congrFun hu ⟨t,by simpa only [not_exists] using h⟩
  simp only [mapGate,gateMatrix,liftWireMatrix_apply,he]
  split_ifs <;> simp_all

lemma liftWireMatrix_gate {w v : ℕ} (e : Fin w ↪ Fin v) (g : Gate w) :
    gateMatrix (mapGate e g) = liftWireMatrix e (gateMatrix g) := by
  cases g with
  | one i U => exact liftWireMatrix_one_gate e i U
  | two i j hij U => exact liftWireMatrix_two_gate e i j hij U

lemma foldl_gateMatrix_mul {w : ℕ} (gs : List (Gate w)) (V : Op (Bits w)) :
    gs.foldl (fun U g => gateMatrix g * U) V =
      gs.foldl (fun U g => gateMatrix g * U) 1 * V := by
  induction gs generalizing V with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons]
    calc
      _ = gs.foldl (fun U g => gateMatrix g * U) 1 * (gateMatrix g * V) := ih _
      _ = (gs.foldl (fun U g => gateMatrix g * U) 1 * (gateMatrix g * 1)) * V := by
        simp only [Matrix.mul_one,Matrix.mul_assoc]
      _ = _ := congrArg (fun A : Op (Bits w) => A*V) (ih (gateMatrix g*1)).symm

lemma foldl_mapGate_lift {w v : ℕ} (e : Fin w ↪ Fin v) (gs : List (Gate w)) (V : Op (Bits w)) :
    (gs.map (mapGate e)).foldl (fun U g => gateMatrix g * U) (liftWireMatrix e V) =
      liftWireMatrix e (gs.foldl (fun U g => gateMatrix g * U) V) := by
  induction gs generalizing V with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,List.foldl_cons,liftWireMatrix_gate,← liftWireMatrix_mul]
    exact ih _

lemma foldl_mapGate_one {w v : ℕ} (e : Fin w ↪ Fin v) (gs : List (Gate w)) :
    (gs.map (mapGate e)).foldl (fun U g => gateMatrix g * U) 1 =
      liftWireMatrix e (gs.foldl (fun U g => gateMatrix g * U) 1) := by
  have h := foldl_mapGate_lift e gs 1
  simpa only [liftWireMatrix_one] using h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CircuitLifting
-- END Solutions.CircuitLifting

-- BEGIN Solutions.TraceNormBounds
section p2mFlat_Solutions_TraceNormBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def inclusionMatrix {a b : Type} (e : a ↪ b) : Matrix b a ℂ :=
  fun y x => if y=e x then 1 else 0

lemma inclusionMatrix_isometry {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (e : a ↪ b) : (inclusionMatrix e)ᴴ * inclusionMatrix e = 1 := by
  ext x y
  simp [inclusionMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,e.injective.eq_iff,eq_comm]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TraceNormBounds
-- END Solutions.TraceNormBounds

-- BEGIN Solutions.ClassicalGatePrimitives
section p2mFlat_Solutions_ClassicalGatePrimitives

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def basisPermutationUnitary {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) :
    Matrix.unitaryGroup a ℂ := by
  let P : Op a := inclusionMatrix e.toEmbedding
  have hP : Pᴴ*P=1 := inclusionMatrix_isometry e.toEmbedding
  exact ⟨P,hP,mul_eq_one_comm.mp hP⟩

lemma basisPermutationUnitary_apply {a : Type} [Fintype a] [DecidableEq a]
    (e : a ≃ a) (x y : a) :
    (basisPermutationUnitary e : Op a) x y = if x=e y then 1 else 0 := by
  simp [basisPermutationUnitary,inclusionMatrix]

def controlledMatrix (U : Op Bool) : Op (Bool×Bool) :=
  fun p q => if p.1=q.1 then if p.1 then U p.2 q.2 else (1 : Op Bool) p.2 q.2 else 0

lemma controlledMatrix_unitary (U : Matrix.unitaryGroup Bool ℂ) :
    (controlledMatrix U)ᴴ * controlledMatrix U = 1 := by
  ext p q
  rcases p with ⟨c,x⟩
  rcases q with ⟨c',y⟩
  have hU := congrArg (fun A : Op Bool => A x y) U.property.1
  change ∑ z, star ((U : Op Bool) z x)*(U : Op Bool) z y = (1 : Op Bool) x y at hU
  cases c <;> cases c' <;> cases x <;> cases y
  <;> simp [controlledMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Fintype.sum_bool,Matrix.one_apply] at hU ⊢
  <;> exact hU

def controlledUnitary (U : Matrix.unitaryGroup Bool ℂ) : Matrix.unitaryGroup (Bool×Bool) ℂ :=
  ⟨controlledMatrix U,controlledMatrix_unitary U,mul_eq_one_comm.mp (controlledMatrix_unitary U)⟩

/-  NOT is an allowed one-qubit elementary gate. -/
def notUnitary : Matrix.unitaryGroup Bool ℂ := basisPermutationUnitary Equiv.boolNot

/-  CNOT is an allowed two-qubit elementary gate. -/
def cnotUnitary : Matrix.unitaryGroup (Bool×Bool) ℂ := controlledUnitary notUnitary

/-  SWAP is an allowed two-qubit elementary gate. -/
lemma notUnitary_apply (x y : Bool) : (notUnitary : Op Bool) x y = if x=(!y) then 1 else 0 := by
  simp [notUnitary,basisPermutationUnitary_apply,Equiv.boolNot]

lemma cnotUnitary_apply (p q : Bool×Bool) :
    (cnotUnitary : Op (Bool×Bool)) p q = if p=(q.1,Bool.xor q.1 q.2) then 1 else 0 := by
  rcases p with ⟨c,x⟩
  rcases q with ⟨c',y⟩
  cases c <;> cases c' <;> cases x <;> cases y <;>
    simp [cnotUnitary,controlledUnitary,controlledMatrix,notUnitary,Matrix.one_apply,
      basisPermutationUnitary_apply,Equiv.boolNot]

def sqrtNotMatrix : Op Bool :=
  fun x y => if x=y then (1+Complex.I)/2 else (1-Complex.I)/2

lemma sqrtNotMatrix_unitary : sqrtNotMatrixᴴ*sqrtNotMatrix=1 := by
  ext x y
  cases x <;> cases y <;>
    norm_num [sqrtNotMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_bool,Matrix.one_apply]
  <;> ring_nf <;> norm_num [Complex.I_sq,starRingEnd_apply,star_ofNat]

lemma sqrtNotMatrix_square : sqrtNotMatrix*sqrtNotMatrix=(notUnitary : Op Bool) := by
  ext x y
  cases x <;> cases y <;>
    norm_num [sqrtNotMatrix,Matrix.mul_apply,Fintype.sum_bool,notUnitary_apply]
  <;> ring_nf <;> norm_num [Complex.I_sq,starRingEnd_apply,star_ofNat]

def sqrtNotUnitary : Matrix.unitaryGroup Bool ℂ :=
  ⟨sqrtNotMatrix,sqrtNotMatrix_unitary,mul_eq_one_comm.mp sqrtNotMatrix_unitary⟩


end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ClassicalGatePrimitives
-- END Solutions.ClassicalGatePrimitives

-- BEGIN Solutions.PermutationMatrixAlgebra
section p2mFlat_Solutions_PermutationMatrixAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma basisPermutation_mul {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) (A : Op a) :
    (basisPermutationUnitary e : Op a)*A = A.submatrix e.symm id := by
  ext x y
  simp only [Matrix.mul_apply,basisPermutationUnitary_apply,ite_mul,one_mul,zero_mul,
    ← e.symm_apply_eq,Matrix.submatrix_apply,id_eq]
  simp

lemma mul_basisPermutation {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) (A : Op a) :
    A*(basisPermutationUnitary e : Op a) = A.submatrix id e := by
  ext x y
  simp [Matrix.mul_apply,basisPermutationUnitary_apply,mul_ite]

lemma basisPermutation_conjTranspose {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) :
    (basisPermutationUnitary e : Op a)ᴴ = (basisPermutationUnitary e.symm : Op a) := by
  ext x y
  simp only [Matrix.conjTranspose_apply,basisPermutationUnitary_apply]
  by_cases h : x=e.symm y
  · have hy : y=e x := by rw [h,e.apply_symm_apply]
    simp only [if_pos h,if_pos hy,star_one]
  · have hy : ¬y=e x := by intro hy;apply h;rw [hy,e.symm_apply_apply]
    simp only [if_neg h,if_neg hy,star_zero]

lemma basisPermutation_conjugation {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) (A : Op a) :
    (basisPermutationUnitary e : Op a)*A*(basisPermutationUnitary e : Op a)ᴴ =
      Matrix.reindex e e A := by
  rw [basisPermutation_conjTranspose,basisPermutation_mul,mul_basisPermutation]
  rfl

lemma blockDiagonal_basisPermutation {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (e : b ≃ b) (F : b → Op a) :
    (basisPermutationUnitary (Equiv.prodCongr (Equiv.refl a) e) : Op (a×b))*
      Matrix.blockDiagonal F *
      (basisPermutationUnitary (Equiv.prodCongr (Equiv.refl a) e) : Op (a×b))ᴴ =
      Matrix.blockDiagonal (fun c => F (e.symm c)) := by
  rw [basisPermutation_conjugation]
  ext p q
  simp [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.blockDiagonal_apply]

lemma basisPermutation_mul_basis {a : Type} [Fintype a] [DecidableEq a] (e f : a ≃ a) :
    (basisPermutationUnitary e : Op a)*(basisPermutationUnitary f : Op a) =
      (basisPermutationUnitary (f.trans e) : Op a) := by
  rw [basisPermutation_mul]
  ext x y
  simp only [Matrix.submatrix_apply,id_eq,basisPermutationUnitary_apply,Equiv.trans_apply,e.symm_apply_eq]
  split_ifs <;> rfl

lemma basisPermutation_refl {a : Type} [Fintype a] [DecidableEq a] :
    (basisPermutationUnitary (Equiv.refl a) : Op a)=1 := by
  ext x y
  simp [basisPermutationUnitary_apply,Matrix.one_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationMatrixAlgebra
-- END Solutions.PermutationMatrixAlgebra

-- BEGIN Solutions.InvolutionReflection
section p2mFlat_Solutions_InvolutionReflection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma permutation_mul_diagonal {a : Type} [Fintype a] [DecidableEq a] (p : a ≃ a) (f : a → ℂ) :
    (basisPermutationUnitary p : Op a)*Matrix.diagonal f=
      Matrix.diagonal (fun i => f (p.symm i))*(basisPermutationUnitary p : Op a) := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : i=p j
  · subst i
    simp [basisPermutationUnitary_apply]
  · simp only [basisPermutationUnitary_apply,if_neg hi,zero_mul,mul_zero]

lemma involution_equiv_symm {a : Type} (p : a ≃ a) (hp : Function.Involutive p) : p.symm=p := by
  apply Equiv.ext
  intro i
  apply p.injective
  rw [p.apply_symm_apply,hp i]

def involutionReflectionMatrix {a : Type} [Fintype a] [DecidableEq a]
    (p : a ≃ a) (c b : a → ℝ) : Op a :=
  Matrix.diagonal (fun i => (c i:ℂ))+
    Matrix.diagonal (fun i => (b i:ℂ))*(basisPermutationUnitary p : Op a)

lemma involutionReflectionMatrix_unitary {a : Type} [Fintype a] [DecidableEq a]
    (p : a ≃ a) (hp : Function.Involutive p) (c b : a → ℝ)
    (hnorm : ∀ i,c i^2+b i^2=1) (hb : ∀ i,b (p i)=b i)
    (hcross : ∀ i,b i*(c i+c (p i))=0) :
    (involutionReflectionMatrix p c b)ᴴ*involutionReflectionMatrix p c b=1 := by
  let D : Op a := Matrix.diagonal (fun i => (c i:ℂ))
  let B : Op a := Matrix.diagonal (fun i => (b i:ℂ))
  let E : Op a := Matrix.diagonal (fun i => (c (p i):ℂ))
  let P : Op a := basisPermutationUnitary p
  let Y : Op a := B*P
  have hinv := involution_equiv_symm p hp
  have hPD : P*D=E*P := by
    simpa only [D,E,P,hinv] using permutation_mul_diagonal p (fun i => (c i:ℂ))
  have hPB : P*B=B*P := by
    simpa only [B,P,hinv,hb] using permutation_mul_diagonal p (fun i => (b i:ℂ))
  have hPP : P*P=1 := by
    have he : p.trans p=Equiv.refl _ := by apply Equiv.ext;exact hp
    rw [show P=(basisPermutationUnitary p : Op a) from rfl,basisPermutation_mul_basis,he,basisPermutation_refl]
  have hPstar : Pᴴ=P := by
    change (basisPermutationUnitary p : Op a)ᴴ=(basisPermutationUnitary p : Op a)
    rw [basisPermutation_conjTranspose,hinv]
  have hDstar : Dᴴ=D := by simp [D,Matrix.diagonal_conjTranspose]
  have hBstar : Bᴴ=B := by simp [B,Matrix.diagonal_conjTranspose]
  have hYstar : Yᴴ=Y := by
    change (B*P)ᴴ=B*P
    rw [Matrix.conjTranspose_mul,hPstar,hBstar,hPB]
  have hYsq : Y*Y=B*B := by
    change (B*P)*(B*P)=B*B
    rw [Matrix.mul_assoc,← Matrix.mul_assoc P B P,hPB,Matrix.mul_assoc,hPP,Matrix.mul_one]
  have hsum : D*D+B*B=1 := by
    dsimp only [D,B]
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext i
    have hi : (c i:ℂ)^2+(b i:ℂ)^2=1 := by exact_mod_cast hnorm i
    simpa only [pow_two] using hi
  have hzero : D*B+B*E=0 := by
    dsimp only [D,B,E]
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,Matrix.diagonal_add]
    apply Matrix.diagonal_eq_zero.mpr
    funext i
    have hi : (b i:ℂ)*((c i:ℂ)+(c (p i):ℂ))=0 := by exact_mod_cast hcross i
    change (c i:ℂ)*(b i:ℂ)+(b i:ℂ)*(c (p i):ℂ)=0
    linear_combination hi
  have hXY : D*Y+Y*D=0 := by
    change D*(B*P)+(B*P)*D=0
    rw [Matrix.mul_assoc B P D,hPD,← Matrix.mul_assoc B E P,← Matrix.mul_assoc D B P,
      ← Matrix.add_mul,hzero,Matrix.zero_mul]
  have hHerm : (D+Y)ᴴ=D+Y := by rw [Matrix.conjTranspose_add,hDstar,hYstar]
  change (D+Y)ᴴ*(D+Y)=1
  rw [hHerm]
  calc
    _ = (D*D+Y*Y)+(D*Y+Y*D) := by noncomm_ring
    _ = 1 := by rw [hYsq,hsum,hXY,add_zero]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InvolutionReflection
-- END Solutions.InvolutionReflection

-- BEGIN Solutions.YoungTableauPartner
section p2mFlat_Solutions_YoungTableauPartner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def tableauCanSwap {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card) : Prop :=
  (T.val.val i.val).1≠(T.val.val (nextPosition i)).1 ∧
  (T.val.val i.val).2≠(T.val.val (nextPosition i)).2

def tableauPartner {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) : SYT lam :=
  if h : tableauCanSwap T i then swapStandardTableau T i h.1 h.2 else T

lemma tableauPartner_of_canSwap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : tableauCanSwap T i) : tableauPartner i T=swapStandardTableau T i h.1 h.2 := dif_pos h

lemma tableauPartner_of_not_canSwap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : ¬tableauCanSwap T i) : tableauPartner i T=T := dif_neg h

lemma tableauCanSwap_partner {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : tableauCanSwap T i) : tableauCanSwap (tableauPartner i T) i := by
  rw [tableauPartner_of_canSwap i T h]
  exact ⟨by simpa only [swapStandardTableau_lower,swapStandardTableau_upper] using h.1.symm,
    by simpa only [swapStandardTableau_lower,swapStandardTableau_upper] using h.2.symm⟩

lemma tableauPartner_involutive {lam : YoungDiagram} (i : Adjacent lam.cells.card) :
    Function.Involutive (tableauPartner i) := by
  intro T
  by_cases h : tableauCanSwap T i
  · have h' := tableauCanSwap_partner i T h
    rw [tableauPartner_of_canSwap i _ h']
    apply Subtype.ext
    apply Subtype.ext
    funext j
    simp only [swapStandardTableau_apply,tableauPartner_of_canSwap i T h,
      adjacentPerm,Equiv.swap_apply_self]
  · rw [tableauPartner_of_not_canSwap i T h,tableauPartner_of_not_canSwap i T h]

def tableauPartnerEquiv {lam : YoungDiagram} (i : Adjacent lam.cells.card) : SYT lam ≃ SYT lam :=
  ⟨tableauPartner i,tableauPartner i,tableauPartner_involutive i,tableauPartner_involutive i⟩

def tableauContentDifference {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) : ℤ :=
  boxContent (T.val.val (nextPosition i))-boxContent (T.val.val i.val)

def tableauCosine {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) : ℝ :=
  (tableauContentDifference i T : ℝ)⁻¹

def tableauSine {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) : ℝ :=
  Real.sqrt (1-tableauCosine i T^2)

lemma tableauContentDifference_ne_zero {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    tableauContentDifference i T≠0 := by
  exact sub_ne_zero.mpr (tableau_adjacent_content_ne T.val i).symm

lemma tableauCosine_abs_le_one {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    |tableauCosine i T|≤1 := by
  have hi := Int.one_le_abs (tableauContentDifference_ne_zero i T)
  have hr : (1:ℝ)≤|(tableauContentDifference i T:ℝ)| := by exact_mod_cast hi
  simpa only [tableauCosine,abs_inv] using inv_le_one_of_one_le₀ hr

lemma tableauCosine_sq_le_one {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    tableauCosine i T^2≤1 := by
  have h := tableauCosine_abs_le_one i T
  have hp := (abs_le.mp h).1
  have hq := (abs_le.mp h).2
  nlinarith

lemma tableauCosine_sine_norm {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    tableauCosine i T^2+tableauSine i T^2=1 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr (tableauCosine_sq_le_one i T))
  dsimp only [tableauSine]
  linarith

lemma tableauContentDifference_partner {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : tableauCanSwap T i) : tableauContentDifference i (tableauPartner i T)=-tableauContentDifference i T := by
  rw [tableauPartner_of_canSwap i T h]
  simp only [tableauContentDifference,swapStandardTableau_lower,swapStandardTableau_upper]
  ring

lemma tableauCosine_partner {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : tableauCanSwap T i) : tableauCosine i (tableauPartner i T)=-tableauCosine i T := by
  simp only [tableauCosine,tableauContentDifference_partner i T h,Int.cast_neg,inv_neg]

lemma tableauSine_partner {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    tableauSine i (tableauPartner i T)=tableauSine i T := by
  by_cases h : tableauCanSwap T i
  · simp only [tableauSine,tableauCosine_partner i T h,neg_sq]
  · rw [tableauPartner_of_not_canSwap i T h]

lemma tableauCosine_sq_of_not_canSwap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : ¬tableauCanSwap T i) : tableauCosine i T^2=1 := by
  simp only [tableauCanSwap,not_and_or,not_not] at h
  rcases h with hr|hc
  · have he := tableau_adjacent_row_content T.val i hr
    simp only [tableauCosine,tableauContentDifference,he,Int.cast_one,inv_one,one_pow]
  · have he := tableau_adjacent_column_content T.val i hc
    simp only [tableauCosine,tableauContentDifference,he,Int.cast_neg,Int.cast_one,inv_neg,inv_one,neg_one_sq]

lemma tableauSine_of_not_canSwap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : ¬tableauCanSwap T i) : tableauSine i T=0 := by
  simp only [tableauSine,tableauCosine_sq_of_not_canSwap i T h,sub_self,Real.sqrt_zero]

lemma tableauSine_cosine_cross {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    tableauSine i T*(tableauCosine i T+tableauCosine i (tableauPartner i T))=0 := by
  by_cases h : tableauCanSwap T i
  · rw [tableauCosine_partner i T h,add_neg_cancel,mul_zero]
  · rw [tableauSine_of_not_canSwap i T h,zero_mul]

def youngOrthogonalMatrix {lam : YoungDiagram} (i : Adjacent lam.cells.card) : Op (SYT lam) :=
  involutionReflectionMatrix (tableauPartnerEquiv i) (tableauCosine i) (tableauSine i)

lemma youngOrthogonalMatrix_unitary {lam : YoungDiagram} (i : Adjacent lam.cells.card) :
    (youngOrthogonalMatrix i)ᴴ*youngOrthogonalMatrix i=1 :=
  involutionReflectionMatrix_unitary _ (tableauPartner_involutive i) _ _
    (tableauCosine_sine_norm i) (tableauSine_partner i) (tableauSine_cosine_cross i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauPartner
-- END Solutions.YoungTableauPartner

-- BEGIN Solutions.YoungOrthogonalAction
section p2mFlat_Solutions_YoungOrthogonalAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngOrthogonalMatrix_apply {lam : YoungDiagram} (i : Adjacent lam.cells.card) (U T : SYT lam) :
    youngOrthogonalMatrix i U T=
      (if U=T then (tableauCosine i T:ℂ) else 0)+
      (if U=tableauPartner i T then (tableauSine i T:ℂ) else 0) := by
  unfold youngOrthogonalMatrix involutionReflectionMatrix
  rw [Matrix.add_apply,Matrix.diagonal_mul]
  simp only [Matrix.diagonal_apply,basisPermutationUnitary_apply,tableauPartnerEquiv,Equiv.coe_fn_mk]
  by_cases h : U=T
  · subst U
    by_cases h' : T=tableauPartner i T
    · simp only [if_true,if_pos h',mul_one]
    · simp only [if_true,if_neg h',mul_zero]
  · simp only [if_neg h]
    by_cases h' : U=tableauPartner i T
    · subst U
      simp [tableauSine_partner]
    · simp only [if_true,if_neg h',mul_zero]

lemma youngOrthogonalMatrix_single {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    youngOrthogonalMatrix i *ᵥ Pi.single T 1=
      (tableauCosine i T:ℂ) • Pi.single T 1+
      (tableauSine i T:ℂ) • Pi.single (tableauPartner i T) 1 := by
  ext U
  change (youngOrthogonalMatrix i *ᵥ Pi.single T 1) U=_
  rw [Matrix.mulVec_single]
  change youngOrthogonalMatrix i U T * 1=_
  rw [mul_one,youngOrthogonalMatrix_apply]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  split_ifs <;> simp_all

lemma sigma_single_orthogonal {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    sigma lam i.val.val (vT T)=
      (tableauCosine i T:ℂ) • vT T+
      (tableauSine i T:ℂ) • vT (tableauPartner i T) := by
  simp only [sigma,vT,Finsupp.linearCombination_single,one_smul,dif_pos i.property]
  have hnext : i.val.val+1 < lam.cells.card := i.property
  simp only [if_pos hnext,boxOf,dif_pos i.val.isLt,dif_pos hnext]
  by_cases hr : (T.val.val i.val).1=(T.val.val (nextPosition i)).1
  · have hc : tableauCosine i T=1 := by
      have h := tableau_adjacent_row_content T.val i hr
      simp only [tableauCosine,tableauContentDifference,h,Int.cast_one,inv_one]
    have hn : ¬tableauCanSwap T i := by intro h;exact h.1 hr
    rw [tableauSine_of_not_canSwap i T hn,hc]
    simp only [Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul,add_zero]
    simp only [nextPosition] at hr
    simp only [if_pos hr]
  · by_cases hcol : (T.val.val i.val).2=(T.val.val (nextPosition i)).2
    · have hc : tableauCosine i T = -1 := by
        have h := tableau_adjacent_column_content T.val i hcol
        simp only [tableauCosine,tableauContentDifference,h,Int.cast_neg,Int.cast_one,inv_neg,inv_one]
      have hn : ¬tableauCanSwap T i := by intro h;exact h.2 hcol
      rw [tableauSine_of_not_canSwap i T hn,hc]
      simp only [nextPosition] at hr hcol
      simp [hr,hcol]
    · have hs : tableauCanSwap T i := ⟨hr,hcol⟩
      have he : (Real.sqrt (1-1/(tableauContentDifference i T:ℝ)^2):ℂ)=
          (tableauSine i T:ℂ) := by
        congr 1
        simp only [tableauSine,tableauCosine,inv_pow,one_div]
      have hcast : (tableauContentDifference i T:ℂ)⁻¹=(tableauCosine i T:ℂ) := by
        simp only [tableauCosine,Complex.ofReal_inv,Int.cast_ofNat,Complex.ofReal_intCast]
      simp only [nextPosition] at hr hcol
      simp only [if_neg hr,if_neg hcol]
      change (tableauContentDifference i T:ℂ)⁻¹ • Finsupp.single T 1+
        (Real.sqrt (1-1/(tableauContentDifference i T:ℝ)^2):ℂ) • swapVec T i.val.val=_
      rw [hcast,he,swapVec_eq_standardSwap T i hs.1 hs.2,tableauPartner_of_canSwap i T hs]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungOrthogonalAction
-- END Solutions.YoungOrthogonalAction

-- BEGIN Solutions.YoungFormalWords
section p2mFlat_Solutions_YoungFormalWords

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev YoungWord (lam : YoungDiagram) := Fin lam.cells.card → ℕ×ℕ

def swapYoungWord {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) : YoungWord lam :=
  w ∘ adjacentPerm i

lemma swapYoungWord_involutive {lam : YoungDiagram} (i : Adjacent lam.cells.card) :
    Function.Involutive (swapYoungWord i) := by
  intro w
  funext j
  simp only [swapYoungWord,Function.comp_apply,adjacentPerm,Equiv.swap_apply_self]

def IsStandardWord {lam : YoungDiagram} (w : YoungWord lam) : Prop := ∃ T : SYT lam,T.val.val=w

def formalYoungVector {lam : YoungDiagram} (w : YoungWord lam) : V lam :=
  if h : IsStandardWord w then vT h.choose else 0

lemma standardWord_unique {lam : YoungDiagram} {T U : SYT lam} (h : T.val.val=U.val.val) : T=U := by
  apply Subtype.ext
  exact Subtype.ext h

lemma formalYoungVector_standard {lam : YoungDiagram} (T : SYT lam) :
    formalYoungVector T.val.val=vT T := by
  have h : IsStandardWord T.val.val := ⟨T,rfl⟩
  rw [formalYoungVector,dif_pos h]
  congr 1
  exact standardWord_unique h.choose_spec

lemma formalYoungVector_not_standard {lam : YoungDiagram} (w : YoungWord lam) (h : ¬IsStandardWord w) :
    formalYoungVector w=0 := dif_neg h

lemma tableauCanSwap_of_standard_swap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T U : SYT lam)
    (h : U.val.val=swapYoungWord i T.val.val) : tableauCanSwap T i := by
  have h0 : U.val.val i.val=T.val.val (nextPosition i) := by
    rw [h];simp only [swapYoungWord,Function.comp_apply,adjacentPerm,Equiv.swap_apply_left]
  have h1 : U.val.val (nextPosition i)=T.val.val i.val := by
    rw [h];simp only [swapYoungWord,Function.comp_apply,adjacentPerm,Equiv.swap_apply_right]
  constructor
  · intro hr
    have hc := tableau_adjacent_same_row T.val i hr
    have hle : U.val.val (nextPosition i)≤U.val.val i.val := by
      rw [h0,h1]
      exact ⟨hr.le,by omega⟩
    have he := tableau_box_le_index U.val (nextPosition i) i.val hle
    have hv : i.val.val+1 ≤ i.val.val := he
    omega
  · intro hc
    have hr := tableau_adjacent_same_column T.val i hc
    have hle : U.val.val (nextPosition i)≤U.val.val i.val := by
      rw [h0,h1]
      exact ⟨by omega,hc.le⟩
    have he := tableau_box_le_index U.val (nextPosition i) i.val hle
    have hv : i.val.val+1 ≤ i.val.val := he
    omega

lemma formalYoungVector_swap_standard {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : tableauCanSwap T i) : formalYoungVector (swapYoungWord i T.val.val)=vT (tableauPartner i T) := by
  rw [tableauPartner_of_canSwap i T h]
  exact formalYoungVector_standard (swapStandardTableau T i h.1 h.2)

lemma formalYoungVector_swap_not_standard {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : ¬tableauCanSwap T i) : formalYoungVector (swapYoungWord i T.val.val)=0 := by
  apply formalYoungVector_not_standard
  rintro ⟨U,hU⟩
  exact h (tableauCanSwap_of_standard_swap i T U hU)

def wordContentDifference {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) : ℤ :=
  boxContent (w (nextPosition i))-boxContent (w i.val)

def wordCosine {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) : ℝ :=
  (wordContentDifference i w:ℝ)⁻¹

def wordSine {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) : ℝ :=
  Real.sqrt (1-wordCosine i w^2)

lemma wordCosine_swap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) :
    wordCosine i (swapYoungWord i w)=-wordCosine i w := by
  simp only [wordCosine,wordContentDifference,swapYoungWord,Function.comp_apply,
    adjacentPerm,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [← neg_sub,Int.cast_neg,inv_neg]

lemma wordSine_swap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) :
    wordSine i (swapYoungWord i w)=wordSine i w := by
  simp only [wordSine,wordCosine_swap,neg_sq]

lemma sigma_formalYoungVector {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) :
    sigma lam i.val.val (formalYoungVector w)=
      (wordCosine i w:ℂ) • formalYoungVector w+
      (wordSine i w:ℂ) • formalYoungVector (swapYoungWord i w) := by
  by_cases hw : IsStandardWord w
  · obtain ⟨T,rfl⟩ := hw
    rw [formalYoungVector_standard,sigma_single_orthogonal]
    by_cases h : tableauCanSwap T i
    · rw [formalYoungVector_swap_standard i T h]
      rfl
    · rw [formalYoungVector_swap_not_standard i T h,smul_zero,add_zero,
        tableauSine_of_not_canSwap i T h,Complex.ofReal_zero,zero_smul,add_zero]
      rfl
  · rw [formalYoungVector_not_standard w hw,map_zero,smul_zero,zero_add]
    by_cases hs : IsStandardWord (swapYoungWord i w)
    · obtain ⟨T,hT⟩ := hs
      have he : w=swapYoungWord i T.val.val := by
        rw [hT,swapYoungWord_involutive i w]
      have hn : ¬tableauCanSwap T i := by
        intro h
        apply hw
        rw [he]
        exact ⟨swapStandardTableau T i h.1 h.2,rfl⟩
      have hb : wordSine i w=0 := by
        rw [he,wordSine_swap]
        exact tableauSine_of_not_canSwap i T hn
      rw [hb,Complex.ofReal_zero,zero_smul]
    · rw [formalYoungVector_not_standard _ hs,smul_zero]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFormalWords
-- END Solutions.YoungFormalWords

-- BEGIN Solutions.YoungWordBraidCoordinates
section p2mFlat_Solutions_YoungWordBraidCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma nextPosition_eq_adjacent {n : ℕ} (i j : Adjacent n) (h : j.val.val=i.val.val+1) :
    nextPosition i=j.val := Fin.ext h.symm

lemma adjacent_triple_ne {n : ℕ} (i j : Adjacent n) (h : j.val.val=i.val.val+1) :
    i.val≠j.val ∧ i.val≠nextPosition j ∧ j.val≠nextPosition j := by
  have hv : (nextPosition j).val=j.val.val+1 := rfl
  constructor
  · intro he;have he' := congrArg Fin.val he;omega
  constructor <;> intro he <;> have he' := congrArg Fin.val he <;> omega

lemma adjacentPerm_braid {n : ℕ} (i j : Adjacent n) (h : j.val.val=i.val.val+1) :
    ∀ k,adjacentPerm i (adjacentPerm j (adjacentPerm i k))=
      adjacentPerm j (adjacentPerm i (adjacentPerm j k)) := by
  have hn := adjacent_triple_ne i j h
  have he := nextPosition_eq_adjacent i j h
  intro k
  simp only [adjacentPerm,he]
  by_cases hk0 : k=i.val
  · subst k
    simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hn.2.1.symm hn.2.2.symm,
      Equiv.swap_apply_of_ne_of_ne hn.1 hn.2.1]
  · by_cases hk1 : k=j.val
    · subst k
      simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hn.2.1.symm hn.2.2.symm,
        Equiv.swap_apply_of_ne_of_ne hn.1 hn.2.1]
    · by_cases hk2 : k=nextPosition j
      · subst k
        simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hn.2.1.symm hn.2.2.symm,
          Equiv.swap_apply_of_ne_of_ne hn.1 hn.2.1]
      · simp only [Equiv.swap_apply_of_ne_of_ne hk0 hk1,Equiv.swap_apply_of_ne_of_ne hk1 hk2]

lemma swapYoungWord_braid {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : j.val.val=i.val.val+1) (w : YoungWord lam) :
    swapYoungWord i (swapYoungWord j (swapYoungWord i w))=
      swapYoungWord j (swapYoungWord i (swapYoungWord j w)) := by
  funext k
  simp only [swapYoungWord,Function.comp_apply,adjacentPerm_braid i j h]

lemma wordDifference_adjacent_cross {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : j.val.val=i.val.val+1) (w : YoungWord lam) :
    wordContentDifference j (swapYoungWord i w)=wordContentDifference i w+wordContentDifference j w ∧
    wordContentDifference i (swapYoungWord j w)=wordContentDifference i w+wordContentDifference j w := by
  have hn := adjacent_triple_ne i j h
  have he := nextPosition_eq_adjacent i j h
  simp only [wordContentDifference,swapYoungWord,Function.comp_apply,adjacentPerm,he,
    Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hn.2.1.symm hn.2.2.symm,
    Equiv.swap_apply_of_ne_of_ne hn.1 hn.2.1]
  constructor <;> ring

lemma wordContentDifference_swap_self {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) :
    wordContentDifference i (swapYoungWord i w)=-wordContentDifference i w := by
  simp only [wordContentDifference,swapYoungWord,Function.comp_apply,adjacentPerm,
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

lemma wordDifference_adjacent_double {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : j.val.val=i.val.val+1) (w : YoungWord lam) :
    wordContentDifference i (swapYoungWord j (swapYoungWord i w))=wordContentDifference j w ∧
    wordContentDifference j (swapYoungWord i (swapYoungWord j w))=wordContentDifference i w := by
  constructor
  · rw [(wordDifference_adjacent_cross i j h _).2,wordContentDifference_swap_self,
      (wordDifference_adjacent_cross i j h w).1]
    ring
  · rw [(wordDifference_adjacent_cross i j h _).1,wordContentDifference_swap_self,
      (wordDifference_adjacent_cross i j h w).2]
    ring

lemma wordSine_sq {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam)
    (h : wordContentDifference i w≠0) : wordSine i w^2=1-wordCosine i w^2 := by
  have hint := Int.one_le_abs h
  have hr : (1:ℝ)≤|(wordContentDifference i w:ℝ)| := by exact_mod_cast hint
  have hc : |wordCosine i w|≤1 := by
    simpa only [wordCosine,abs_inv] using inv_le_one_of_one_le₀ hr
  have hs : wordCosine i w^2≤1 := by
    have h0 := (abs_le.mp hc).1
    have h1 := (abs_le.mp hc).2
    nlinarith
  exact Real.sq_sqrt (sub_nonneg.mpr hs)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungWordBraidCoordinates
-- END Solutions.YoungWordBraidCoordinates

-- BEGIN Solutions.YoungOrthogonalBraid
section p2mFlat_Solutions_YoungOrthogonalBraid

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma sigma_braid_formal {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (hij : j.val.val=i.val.val+1) (w : YoungWord lam)
    (hi : wordContentDifference i w≠0) (hj : wordContentDifference j w≠0)
    (ht : wordContentDifference i w+wordContentDifference j w≠0) :
    sigma lam i.val.val (sigma lam j.val.val (sigma lam i.val.val (formalYoungVector w)))=
      sigma lam j.val.val (sigma lam i.val.val (sigma lam j.val.val (formalYoungVector w))) := by
  let c := wordCosine j (swapYoungWord i w)
  let z := wordSine j (swapYoungWord i w)
  have hd := wordDifference_adjacent_cross i j hij w
  have hdd := wordDifference_adjacent_double i j hij w
  have hc0 : wordCosine i (swapYoungWord j w)=c := by
    dsimp only [wordCosine,c]
    rw [hd.1,hd.2]
  have hz0 : wordSine i (swapYoungWord j w)=z := by
    dsimp only [wordSine,z]
    rw [hc0]
  have hc1 : wordCosine i (swapYoungWord j (swapYoungWord i w))=wordCosine j w := by
    simp only [wordCosine,hdd.1]
  have hz1 : wordSine i (swapYoungWord j (swapYoungWord i w))=wordSine j w := by
    simp only [wordSine,hc1]
  have hc2 : wordCosine j (swapYoungWord i (swapYoungWord j w))=wordCosine i w := by
    simp only [wordCosine,hdd.2]
  have hz2 : wordSine j (swapYoungWord i (swapYoungWord j w))=wordSine i w := by
    simp only [wordSine,hc2]
  apply weighted_braid (sigma lam i.val.val) (sigma lam j.val.val)
    (formalYoungVector w) (formalYoungVector (swapYoungWord i w))
    (formalYoungVector (swapYoungWord j w))
    (formalYoungVector (swapYoungWord i (swapYoungWord j w)))
    (formalYoungVector (swapYoungWord j (swapYoungWord i w)))
    (formalYoungVector (swapYoungWord i (swapYoungWord j (swapYoungWord i w))))
    (wordCosine i w:ℂ) (wordCosine j w:ℂ) (c:ℂ)
    (wordSine i w:ℂ) (wordSine j w:ℂ) (z:ℂ)
  · exact sigma_formalYoungVector i w
  · exact sigma_formalYoungVector j w
  · simpa only [wordCosine_swap,wordSine_swap,swapYoungWord_involutive i w,swapYoungWord_involutive j w,Complex.ofReal_neg] using
      sigma_formalYoungVector i (swapYoungWord i w)
  · exact sigma_formalYoungVector j (swapYoungWord i w)
  · simpa only [hc0,hz0] using sigma_formalYoungVector i (swapYoungWord j w)
  · simpa only [wordCosine_swap,wordSine_swap,swapYoungWord_involutive i w,swapYoungWord_involutive j w,Complex.ofReal_neg] using
      sigma_formalYoungVector j (swapYoungWord j w)
  · simpa only [hc1,hz1] using sigma_formalYoungVector i (swapYoungWord j (swapYoungWord i w))
  · simpa only [hc2,hz2,swapYoungWord_braid i j hij w] using
      sigma_formalYoungVector j (swapYoungWord i (swapYoungWord j w))
  · exact_mod_cast wordSine_sq i w hi
  · exact_mod_cast wordSine_sq j w hj
  · have hr : (wordContentDifference i w:ℝ)≠0 := by exact_mod_cast hi
    have hs : (wordContentDifference j w:ℝ)≠0 := by exact_mod_cast hj
    have hsum : (wordContentDifference i w:ℝ)+(wordContentDifference j w:ℝ)≠0 := by exact_mod_cast ht
    have he := inverse_difference_identity (wordContentDifference i w:ℝ) (wordContentDifference j w:ℝ)
      hr hs hsum
    have hre : wordCosine i w*wordCosine j w=(wordCosine i w+wordCosine j w)*c := by
      dsimp only [wordCosine,c]
      rw [hd.1,Int.cast_add]
      exact he
    exact_mod_cast hre

lemma sigma_braid_single {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (hij : j.val.val=i.val.val+1) (T : SYT lam) :
    sigma lam i.val.val (sigma lam j.val.val (sigma lam i.val.val (vT T)))=
      sigma lam j.val.val (sigma lam i.val.val (sigma lam j.val.val (vT T))) := by
  have hi : wordContentDifference i T.val.val≠0 := tableauContentDifference_ne_zero i T
  have hj : wordContentDifference j T.val.val≠0 := tableauContentDifference_ne_zero j T
  have ht : wordContentDifference i T.val.val+wordContentDifference j T.val.val≠0 := by
    have he := nextPosition_eq_adjacent i j hij
    have hn := tableau_two_step_content_ne T.val i.val (nextPosition j) (by dsimp [nextPosition];omega)
    dsimp only [wordContentDifference]
    rw [he]
    intro h
    apply hn
    omega
  simpa only [formalYoungVector_standard] using sigma_braid_formal i j hij T.val.val hi hj ht

lemma sigma_braid {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (hij : j.val.val=i.val.val+1) :
    sigma lam i.val.val* sigma lam j.val.val* sigma lam i.val.val=
      sigma lam j.val.val* sigma lam i.val.val* sigma lam j.val.val := by
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext
  intro z
  have h := sigma_braid_single i j hij T
  have he : Finsupp.single T z=z • vT T := by simp [vT]
  simpa only [LinearMap.comp_apply,Module.End.mul_apply,Finsupp.lsingle_apply,he,map_smul] using congrArg (fun x => z • x) h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungOrthogonalBraid
-- END Solutions.YoungOrthogonalBraid

-- BEGIN Solutions.YoungTableauFar
section p2mFlat_Solutions_YoungTableauFar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma adjacentPerm_far_fixed {n : ℕ} (i j : Adjacent n)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) :
    adjacentPerm j i.val=i.val ∧ adjacentPerm j (nextPosition i)=nextPosition i := by
  constructor
  · apply Equiv.swap_apply_of_ne_of_ne <;> intro he <;>
      have hv := congrArg Fin.val he <;> (try simp only [nextPosition] at hv) <;> omega
  · apply Equiv.swap_apply_of_ne_of_ne <;> intro he <;>
      have hv := congrArg Fin.val he <;> (try simp only [nextPosition] at hv) <;> omega

lemma adjacentPerm_far_commute {n : ℕ} (i j : Adjacent n)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) :
    ∀ k,adjacentPerm j (adjacentPerm i k)=adjacentPerm i (adjacentPerm j k) := by
  have hi := adjacentPerm_far_fixed i j h
  have hj := adjacentPerm_far_fixed j i h.symm
  intro k
  by_cases hk0 : k=i.val
  · subst k
    simp only [adjacentPerm,Equiv.swap_apply_left] at hi ⊢
    rw [hi.2,hi.1,Equiv.swap_apply_left]
  · by_cases hk1 : k=nextPosition i
    · subst k
      simp only [adjacentPerm,Equiv.swap_apply_right] at hi ⊢
      rw [hi.1,hi.2,Equiv.swap_apply_right]
    · by_cases hk2 : k=j.val
      · subst k
        simp only [adjacentPerm,Equiv.swap_apply_left] at hj ⊢
        rw [hj.1,hj.2,Equiv.swap_apply_left]
      · by_cases hk3 : k=nextPosition j
        · subst k
          simp only [adjacentPerm,Equiv.swap_apply_right] at hj ⊢
          rw [hj.2,hj.1,Equiv.swap_apply_right]
        · simp only [adjacentPerm,Equiv.swap_apply_of_ne_of_ne hk0 hk1,
            Equiv.swap_apply_of_ne_of_ne hk2 hk3]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauFar
-- END Solutions.YoungTableauFar

-- BEGIN Solutions.YoungOrthogonalRelations
section p2mFlat_Solutions_YoungOrthogonalRelations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma sigma_involution_single {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    sigma lam i.val.val (sigma lam i.val.val (vT T))=vT T := by
  have hs : (wordCosine i T.val.val:ℂ)^2+(wordSine i T.val.val:ℂ)^2=1 := by
    exact_mod_cast tableauCosine_sine_norm i T
  have he := sigma_formalYoungVector i T.val.val
  have h : sigma lam i.val.val (sigma lam i.val.val (formalYoungVector T.val.val))=
      ((wordCosine i T.val.val:ℂ)^2+(wordSine i T.val.val:ℂ)^2) • formalYoungVector T.val.val := by
    simp only [sigma_formalYoungVector,map_add,map_smul,wordCosine_swap,wordSine_swap,
      swapYoungWord_involutive i T.val.val,Complex.ofReal_neg]
    module
  rw [hs,one_smul,formalYoungVector_standard] at h
  exact h

lemma sigma_involution {lam : YoungDiagram} (i : Adjacent lam.cells.card) :
    sigma lam i.val.val*sigma lam i.val.val=1 := by
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext
  intro z
  have h := sigma_involution_single i T
  have he : Finsupp.single T z=z • vT T := by simp [vT]
  simpa only [LinearMap.comp_apply,Finsupp.lsingle_apply,Module.End.mul_apply,Module.End.one_apply,he,map_smul] using
    congrArg (fun x => z • x) h

lemma wordCosine_far {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) (w : YoungWord lam) :
    wordCosine i (swapYoungWord j w)=wordCosine i w := by
  simp only [wordCosine,wordContentDifference,swapYoungWord,Function.comp_apply,
    (adjacentPerm_far_fixed i j h).1,(adjacentPerm_far_fixed i j h).2]

lemma wordSine_far {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) (w : YoungWord lam) :
    wordSine i (swapYoungWord j w)=wordSine i w := by simp only [wordSine,wordCosine_far i j h w]

lemma swapYoungWord_far {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) (w : YoungWord lam) :
    swapYoungWord i (swapYoungWord j w)=swapYoungWord j (swapYoungWord i w) := by
  funext k
  simp only [swapYoungWord,Function.comp_apply,adjacentPerm_far_commute i j h]

lemma sigma_far_formal {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) (w : YoungWord lam) :
    sigma lam i.val.val (sigma lam j.val.val (formalYoungVector w))=
      sigma lam j.val.val (sigma lam i.val.val (formalYoungVector w)) := by
  simp only [sigma_formalYoungVector,map_add,map_smul,wordCosine_far i j h,
    wordCosine_far j i h.symm,wordSine_far i j h,wordSine_far j i h.symm,
    swapYoungWord_far i j h w]
  module

lemma sigma_far {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) :
    sigma lam i.val.val*sigma lam j.val.val=sigma lam j.val.val*sigma lam i.val.val := by
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext
  intro z
  have he : Finsupp.single T z=z • vT T := by simp [vT]
  have hr : sigma lam i.val.val (sigma lam j.val.val (vT T))=
      sigma lam j.val.val (sigma lam i.val.val (vT T)) := by
    simpa only [formalYoungVector_standard] using sigma_far_formal i j h T.val.val
  simpa only [LinearMap.comp_apply,Finsupp.lsingle_apply,Module.End.mul_apply,he,map_smul] using congrArg (fun x => z • x) hr

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungOrthogonalRelations
-- END Solutions.YoungOrthogonalRelations

-- BEGIN Solutions.FiniteCoxeterA
section p2mFlat_Solutions_FiniteCoxeterA

/- Coset-count argument adapted from accepted submission
4e23e7ec-ef3e-42c0-a668-3cbfba1354b7, CannonFloydParry.exists_mulEquiv_SigmaPres_SigmaPerm.
Only the first N generators need satisfy relations. -/
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.CoxeterA
variable {G : Type*} [Group G]

structure PartialCoxeter (N : ℕ) (t : ℕ → G) : Prop where
  sq : ∀ i,i < N → t i*t i=1
  cube : ∀ i,i+1 < N → (t i*t (i+1))^3=1
  comm : ∀ i j,i < N → j < N → i+2 ≤ j → t i*t j=t j*t i

/-  `⟨t₀, …, t_{n-1}⟩`. -/
def Sub (t : ℕ → G) (n : ℕ) : Subgroup G := Subgroup.closure (t '' Set.Iio n)

/-  `W t j s = t_{j+s-1} ⋯ t_{j+1} t_j`. -/
def W (t : ℕ → G) (j : ℕ) : ℕ → G
  | 0 => 1
  | s + 1 => t (j + s) * W t j s

variable {t : ℕ → G}

lemma W_succ (j s : ℕ) : W t j (s + 1) = t (j + s) * W t j s := rfl

lemma W_split (j a b : ℕ) : W t j (a + b) = W t (j + b) a * W t j b := by
  induction a with
  | zero => simp [W]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, W_succ, ih, W_succ,
      show j + b + a = j + (a + b) by omega, mul_assoc]

lemma W_bottom (j s : ℕ) : W t j (s + 1) = W t (j + 1) s * t j := by
  rw [W_split j s 1]; simp [W]

lemma Sub_mono {a b : ℕ} (h : a ≤ b) : Sub t a ≤ Sub t b :=
  Subgroup.closure_mono (Set.image_mono (Set.Iio_subset_Iio h))

lemma t_mem {i n : ℕ} (h : i < n) : t i ∈ Sub t n := Subgroup.subset_closure ⟨i, h, rfl⟩

lemma W_mem (j n : ℕ) : ∀ s, j + s ≤ n → W t j s ∈ Sub t n := by
  intro s
  induction s with
  | zero => intro; exact one_mem _
  | succ s ih => intro h; rw [W_succ]; exact mul_mem (t_mem (by omega)) (ih (by omega))

namespace PartialCoxeter

variable {N : ℕ} (h : PartialCoxeter N t)
include h

lemma inv (i : ℕ) (hi : i < N) : (t i)⁻¹ = t i := inv_eq_of_mul_eq_one_right (h.sq i hi)

lemma commute (x y : ℕ) (hx : x < N) (hy : y < N) (hxy : x + 2 ≤ y ∨ y + 2 ≤ x) : Commute (t x) (t y) := by
  rcases hxy with hxy | hxy
  · exact h.comm x y hx hy hxy
  · exact (h.comm y x hy hx hxy).symm

lemma braid (i : ℕ) (hi : i+1 < N) : t (i + 1) * t i * t (i + 1) = t i * t (i + 1) * t i := by
  have e : t (i + 1) * t i * t (i + 1) =
      (t i * t (i + 1) * t i)⁻¹ * (t i * t (i + 1)) ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; group
  rw [e, h.cube i hi, mul_one]
  simp only [mul_inv_rev, h.inv i (by omega), h.inv (i+1) hi]
  group

lemma W_comm (x j : ℕ) (hx : x < N) : ∀ s, j+s ≤ N → (∀ y, j ≤ y → y < j + s → x + 2 ≤ y ∨ y + 2 ≤ x) →
    Commute (t x) (W t j s) := by
  intro s
  induction s with
  | zero => intro _ _; exact Commute.one_right _
  | succ s ih =>
    intro hjs hy
    rw [W_succ]
    exact (h.commute x (j + s) hx (by omega) (hy _ (by omega) (by omega))).mul_right
      (ih (by omega) fun y h1 h2 => hy y h1 (by omega))

lemma step (k j i : ℕ) (hk : k+1 ≤ N) (hj : j ≤ k + 1) (hi : i < k + 1) :
    ∃ j', j' ≤ k + 1 ∧ ∃ h' ∈ Sub t k, W t j (k + 1 - j) * t i = h' * W t j' (k + 1 - j') := by
  rcases (show i + 2 ≤ j ∨ i + 1 = j ∨ i = j ∨ j < i by omega) with hc | hc | hc | hc
  · refine ⟨j, hj, t i, t_mem (by omega), ?_⟩
    exact (h.W_comm i j (by omega) _ (by omega) (fun y h1 _ => Or.inl (by omega))).eq.symm
  · subst hc
    refine ⟨i, by omega, 1, one_mem _, ?_⟩
    rw [one_mul, show k + 1 - i = (k + 1 - (i + 1)) + 1 by omega, W_bottom]
  · subst hc
    refine ⟨i + 1, by omega, 1, one_mem _, ?_⟩
    rw [one_mul, show k + 1 - i = (k + 1 - (i + 1)) + 1 by omega, W_bottom, mul_assoc, h.sq i (by omega),
      mul_one]
  · obtain ⟨a, b, ha, hb⟩ : ∃ a b, a = k - i ∧ b = i - 1 - j := ⟨_, _, rfl, rfl⟩
    obtain ⟨c, rfl⟩ : ∃ c, i = c + 1 := ⟨i - 1, by omega⟩
    have ht : k + 1 - j = (a + 2) + b := by omega
    have hcb : j + b = c := by omega
    refine ⟨j, hj, t c, t_mem (by omega), ?_⟩
    have e1 : W t j (k + 1 - j) = W t (c + 2) a * (t (c + 1) * t c) * W t j b := by
      rw [ht, W_split j (a + 2) b, hcb, W_split c a 2]
      simp [W]
    have cb : Commute (t (c + 1)) (W t j b) :=
      h.W_comm (c + 1) j (by omega) b (by omega) (fun y h1 h2 => Or.inr (by omega))
    have ca : Commute (t c) (W t (c + 2) a) :=
      h.W_comm c (c + 2) (by omega) a (by omega) (fun y h1 h2 => Or.inl (by omega))
    rw [e1]
    calc W t (c + 2) a * (t (c + 1) * t c) * W t j b * t (c + 1)
        = W t (c + 2) a * (t (c + 1) * t c) * (W t j b * t (c + 1)) := by group
      _ = W t (c + 2) a * (t (c + 1) * t c * t (c + 1)) * W t j b := by rw [← cb.eq]; group
      _ = W t (c + 2) a * (t c * t (c + 1) * t c) * W t j b := by rw [h.braid c (by omega)]
      _ = (W t (c + 2) a * t c) * (t (c + 1) * t c) * W t j b := by group
      _ = _ := by rw [← ca.eq]; group

lemma cover (k : ℕ) (hk : k+1 ≤ N) {g : G} (hg : g ∈ Sub t (k + 1)) :
    ∃ j, j ≤ k + 1 ∧ ∃ x ∈ Sub t k, g = x * W t j (k + 1 - j) := by
  unfold Sub at hg
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨k + 1, le_rfl, 1, one_mem _, by simp [W]⟩
  | mul_right x hx y hy ih =>
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨j, hj, z, hz, rfl⟩ := ih
    obtain ⟨j', hj', z', hz', e⟩ := h.step k j i hk hj hi
    exact ⟨j', hj', z * z', mul_mem hz hz', by rw [mul_assoc, e, mul_assoc]⟩
  | mul_inv_cancel x hx y hy ih =>
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨j, hj, z, hz, rfl⟩ := ih
    obtain ⟨j', hj', z', hz', e⟩ := h.step k j i hk hj hi
    exact ⟨j', hj', z * z', mul_mem hz hz', by rw [h.inv i (lt_of_lt_of_le hi hk), mul_assoc, e, mul_assoc]⟩

/-  `⟨t₀, …, t_{n-1}⟩` is finite, with at most `(n + 1)!` elements. -/
lemma finite_card (n : ℕ) (hn : n ≤ N) : Finite (Sub t n) ∧ Nat.card (Sub t n) ≤ (n + 1).factorial := by
  induction n with
  | zero =>
    have : Sub t 0 = ⊥ := by
      unfold Sub
      rw [show t '' Set.Iio 0 = ∅ by ext; simp, Subgroup.closure_empty]
    rw [this]
    exact ⟨inferInstance, by simp⟩
  | succ k ih =>
    obtain ⟨hfin, hcard⟩ := ih (by omega)
    let f : Sub t k × Fin (k + 2) → Sub t (k + 1) := fun p =>
      ⟨p.1 * W t p.2 (k + 1 - p.2), mul_mem (Sub_mono (by omega) p.1.2) (W_mem _ _ _ (by omega))⟩
    have hf : Function.Surjective f := by
      rintro ⟨g, hg⟩
      obtain ⟨j, hj, x, hx, rfl⟩ := h.cover k hn hg
      exact ⟨(⟨x, hx⟩, ⟨j, by omega⟩), rfl⟩
    refine ⟨Finite.of_surjective f hf, ?_⟩
    calc Nat.card (Sub t (k + 1)) ≤ Nat.card (Sub t k × Fin (k + 2)) :=
          Nat.card_le_card_of_surjective f hf
      _ = Nat.card (Sub t k) * (k + 2) := by rw [Nat.card_prod, Nat.card_fin]
      _ ≤ (k + 1).factorial * (k + 2) := Nat.mul_le_mul_right _ hcard
      _ = (k + 1 + 1).factorial := by rw [Nat.factorial_succ (k + 1)]; ring

end PartialCoxeter
end RandomDimReduction.Channel.CoxeterA
end
end p2mFlat_Solutions_FiniteCoxeterA
-- END Solutions.FiniteCoxeterA

-- BEGIN Solutions.SymmetricCoxeterPresentation
section p2mFlat_Solutions_SymmetricCoxeterPresentation

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.CoxeterA
open Equiv
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev typeASystem (n : ℕ) := (CoxeterMatrix.A n).toCoxeterSystem

def simpleSequence (n : ℕ) (i : ℕ) : (CoxeterMatrix.A n).Group :=
  if h : i < n then (typeASystem n).simple ⟨i,h⟩ else 1

lemma simpleSequence_relations (n : ℕ) : PartialCoxeter n (simpleSequence n) := by
  constructor
  · intro i hi
    simp only [simpleSequence,dif_pos hi]
    exact (typeASystem n).simple_mul_simple_self _
  · intro i hi
    have hi' : i < n := by omega
    have hne : (⟨i,hi'⟩:Fin n)≠⟨i+1,hi⟩ := by intro he;have := congrArg Fin.val he;dsimp at this;omega
    have hm : CoxeterMatrix.A n ⟨i,hi'⟩ ⟨i+1,hi⟩=3 := by simp [CoxeterMatrix.A,hne]
    simpa only [simpleSequence,dif_pos hi',dif_pos hi,hm] using
      (typeASystem n).simple_mul_simple_pow (⟨i,hi'⟩:Fin n) ⟨i+1,hi⟩
  · intro i j hi hj hij
    have hne : (⟨i,hi⟩:Fin n)≠⟨j,hj⟩ := by intro he;have := congrArg Fin.val he;dsimp at this;omega
    have hm : CoxeterMatrix.A n ⟨i,hi⟩ ⟨j,hj⟩=2 := by
      simp [CoxeterMatrix.A,hne,show ¬j+1=i by omega,show ¬i+1=j by omega]
    let a := (typeASystem n).simple (⟨i,hi⟩:Fin n)
    let b := (typeASystem n).simple (⟨j,hj⟩:Fin n)
    have hab : (a*b)^2=1 := by
      simpa only [hm] using (typeASystem n).simple_mul_simple_pow (⟨i,hi⟩:Fin n) ⟨j,hj⟩
    have ha : a⁻¹=a := (typeASystem n).inv_simple _
    have hb : b⁻¹=b := (typeASystem n).inv_simple _
    simp only [simpleSequence,dif_pos hi,dif_pos hj]
    change a*b=b*a
    calc
      _ = (a*b)⁻¹ := (inv_eq_of_mul_eq_one_right (by rw [← sq];exact hab)).symm
      _ = _ := by rw [mul_inv_rev,ha,hb]

lemma simpleSequence_sub_top (n : ℕ) : Sub (simpleSequence n) n=⊤ := by
  have he : simpleSequence n '' Set.Iio n=Set.range (typeASystem n).simple := by
    ext g
    constructor
    · rintro ⟨i,hi,rfl⟩
      change i < n at hi
      exact ⟨⟨i,hi⟩,by rw [simpleSequence,dif_pos hi]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.isLt,by rw [simpleSequence,dif_pos i.isLt]⟩
  unfold Sub
  rw [he,(typeASystem n).subgroup_closure_range_simple]

lemma typeA_finite_card (n : ℕ) : Finite (CoxeterMatrix.A n).Group ∧
    Nat.card (CoxeterMatrix.A n).Group ≤ (n+1).factorial := by
  obtain ⟨hfin,hcard⟩ := (simpleSequence_relations n).finite_card n le_rfl
  rw [simpleSequence_sub_top] at hfin hcard
  haveI := hfin
  have he : (⊤ : Subgroup (CoxeterMatrix.A n).Group) ≃ (CoxeterMatrix.A n).Group :=
    Subgroup.topEquiv.toEquiv
  refine ⟨Finite.of_equiv _ he,?_⟩
  simpa only [Nat.card_congr he] using hcard

lemma swap_adjacent_cube {α : Type} [DecidableEq α] (a b c : α) (hab : a≠b) (hbc : b≠c) (hac : a≠c) :
    (swap a b*swap b c)^3=1 := by
  have he : (swap a b*swap b c)^3=(swap a b*swap b c*swap a b)*(swap b c*swap a b*swap b c) := by
    simp only [pow_succ,pow_zero,one_mul]
    group
  have hL : swap a b*swap b c*swap a b=swap a c := by
    rw [swap_comm a b,swap_comm b c,swap_mul_swap_mul_swap (x:=c) (y:=b) (z:=a) hbc.symm hac.symm]
  have hR : swap b c*swap a b*swap b c=swap a c := by
    rw [swap_mul_swap_mul_swap (x:=a) (y:=b) (z:=c) hab hac,swap_comm]
  rw [he,hL,hR,swap_mul_self]

lemma finSwap_cube (n : ℕ) (i j : Fin n) (hij : i.val+1=j.val) :
    (swap i.castSucc i.succ*swap j.castSucc j.succ)^3=1 := by
  have he : j.castSucc=i.succ := Fin.ext hij.symm
  rw [he]
  apply swap_adjacent_cube
  · intro h;have := congrArg Fin.val h;simp only [Fin.val_castSucc,Fin.val_succ] at this;omega
  · intro h;have := congrArg Fin.val h;simp only [Fin.val_succ] at this;omega
  · intro h;have := congrArg Fin.val h;simp only [Fin.val_castSucc,Fin.val_succ] at this;omega

lemma finSwap_far (n : ℕ) (i j : Fin n) (hij : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val) :
    Commute (swap i.castSucc i.succ) (swap j.castSucc j.succ) := by
  have hd : Perm.Disjoint (swap i.castSucc i.succ) (swap j.castSucc j.succ) := by
    intro x
    by_cases hx : x=i.castSucc ∨ x=i.succ
    · right
      apply swap_apply_of_ne_of_ne
      · intro he
        rcases hx with hx|hx <;> have hv := congrArg Fin.val (hx.symm.trans he) <;>
          simp only [Fin.val_castSucc,Fin.val_succ] at hv <;> omega
      · intro he
        rcases hx with hx|hx <;> have hv := congrArg Fin.val (hx.symm.trans he) <;>
          simp only [Fin.val_castSucc,Fin.val_succ] at hv <;> omega
    · left
      push_neg at hx
      exact swap_apply_of_ne_of_ne hx.1 hx.2
  exact hd.commute

lemma adjacentSwaps_liftable (n : ℕ) :
    (CoxeterMatrix.A n).IsLiftable (fun i : Fin n => swap i.castSucc i.succ) := by
  intro i j
  by_cases he : i=j
  · subst j
    simp [CoxeterMatrix.A,swap_mul_self]
  · by_cases ha : j.val+1=i.val ∨ i.val+1=j.val
    · have hm : CoxeterMatrix.A n i j=3 := by simp [CoxeterMatrix.A,he,ha]
      rw [hm]
      rcases ha with ha|ha
      · have h := finSwap_cube n j i ha
        simpa only [mul_inv_rev,Equiv.swap_inv,← inv_pow,inv_one] using congrArg Inv.inv h
      · exact finSwap_cube n i j ha
    · have hm : CoxeterMatrix.A n i j=2 := by simp [CoxeterMatrix.A,he,ha]
      rw [hm,sq]
      have hc := finSwap_far n i j (by have hne := Fin.val_ne_of_ne he;omega)
      rw [mul_assoc,← mul_assoc (swap j.castSucc j.succ),← hc.eq,mul_assoc,swap_mul_self,mul_one,swap_mul_self]

def typeAToPerm (n : ℕ) : (CoxeterMatrix.A n).Group →* Equiv.Perm (Fin (n+1)) :=
  (typeASystem n).lift ⟨_,adjacentSwaps_liftable n⟩

lemma typeAToPerm_simple (n : ℕ) (i : Fin n) :
    typeAToPerm n ((typeASystem n).simple i)=swap i.castSucc i.succ :=
  (typeASystem n).lift_apply_simple (adjacentSwaps_liftable n) i

lemma typeAToPerm_surjective (n : ℕ) : Function.Surjective (typeAToPerm n) := by
  have hle : Submonoid.closure (Set.range (fun i : Fin n => swap i.castSucc i.succ)) ≤
      (typeAToPerm n).range.toSubmonoid := by
    apply Submonoid.closure_le.mpr
    rintro g ⟨i,rfl⟩
    exact ⟨(typeASystem n).simple i,typeAToPerm_simple n i⟩
  rw [Perm.mclosure_swap_castSucc_succ] at hle
  intro g
  exact hle trivial

lemma typeAToPerm_bijective (n : ℕ) : Function.Bijective (typeAToPerm n) := by
  obtain ⟨hfin,hcard⟩ := typeA_finite_card n
  haveI := hfin
  have hs := typeAToPerm_surjective n
  have hcod : Nat.card (Equiv.Perm (Fin (n+1)))=(n+1).factorial := by rw [Nat.card_perm,Nat.card_fin]
  have heq : Nat.card (CoxeterMatrix.A n).Group=Nat.card (Equiv.Perm (Fin (n+1))) :=
    le_antisymm (hcard.trans_eq hcod.symm) (Nat.card_le_card_of_surjective _ hs)
  obtain ⟨e⟩ := Finite.card_eq.mp heq
  exact ⟨(Finite.injective_iff_surjective_of_equiv e).mpr hs,hs⟩

noncomputable def typeAPermEquiv (n : ℕ) : (CoxeterMatrix.A n).Group ≃* Equiv.Perm (Fin (n+1)) :=
  MulEquiv.ofBijective (typeAToPerm n) (typeAToPerm_bijective n)

def symmetricGroupLift {G : Type*} [Monoid G] (n : ℕ) (f : Fin n → G)
    (hf : (CoxeterMatrix.A n).IsLiftable f) : Equiv.Perm (Fin (n+1)) →* G :=
  ((typeASystem n).lift ⟨f,hf⟩).comp (typeAPermEquiv n).symm.toMonoidHom

lemma symmetricGroupLift_adjacent {G : Type*} [Monoid G] (n : ℕ) (f : Fin n → G)
    (hf : (CoxeterMatrix.A n).IsLiftable f) (i : Fin n) :
    symmetricGroupLift n f hf (swap i.castSucc i.succ)=f i := by
  have he : typeAPermEquiv n ((typeASystem n).simple i)=swap i.castSucc i.succ := typeAToPerm_simple n i
  change (typeASystem n).lift ⟨f,hf⟩ ((typeAPermEquiv n).symm (swap i.castSucc i.succ))=f i
  rw [← he,MulEquiv.symm_apply_apply]
  exact (typeASystem n).lift_apply_simple hf i

end RandomDimReduction.Channel.CoxeterA
end
end p2mFlat_Solutions_SymmetricCoxeterPresentation
-- END Solutions.SymmetricCoxeterPresentation

-- BEGIN Solutions.YoungOrthogonalRepresentation
section p2mFlat_Solutions_YoungOrthogonalRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma involutions_braid_cube {G : Type*} [Monoid G] (P Q : G)
    (hP : P*P=1) (hQ : Q*Q=1) (hbraid : P*Q*P=Q*P*Q) : (P*Q)^3=1 := by
  calc
    _ = (P*Q*P)*(Q*P*Q) := by simp only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc]
    _ = (Q*P*Q)*(Q*P*Q) := by rw [hbraid]
    _ = Q*P*(Q*Q)*P*Q := by simp only [mul_assoc]
    _ = 1 := by rw [hQ,mul_one,mul_assoc Q P P,hP,mul_one,hQ]

lemma involutions_commute_square {G : Type*} [Monoid G] (P Q : G)
    (hP : P*P=1) (hQ : Q*Q=1) (hc : P*Q=Q*P) : (P*Q)^2=1 := by
  calc
    _ = P*(Q*P)*Q := by simp only [pow_two,mul_assoc]
    _ = P*(P*Q)*Q := by rw [← hc]
    _ = (P*P)*(Q*Q) := by simp only [mul_assoc]
    _ = 1 := by rw [hP,hQ,one_mul]

def shapeAdjacent {lam : YoungDiagram} {n : ℕ} (hn : lam.cells.card=n+1) (i : Fin n) :
    Adjacent lam.cells.card := ⟨⟨i.val,by omega⟩,by change i.val+1 < lam.cells.card;omega⟩

lemma young_sigma_liftable {lam : YoungDiagram} {n : ℕ} (hn : lam.cells.card=n+1) :
    (CoxeterMatrix.A n).IsLiftable (fun i : Fin n => sigma lam i.val) := by
  intro i j
  by_cases he : i=j
  · subst j
    have hm : CoxeterMatrix.A n i i=1 := by simp [CoxeterMatrix.A]
    rw [hm,pow_one]
    exact sigma_involution (shapeAdjacent hn i)
  · by_cases ha : i.val+1=j.val ∨ j.val+1=i.val
    · have hm : CoxeterMatrix.A n i j=3 := by simp only [CoxeterMatrix.A,Matrix.of_apply,if_neg he];split_ifs <;> omega
      rw [hm]
      apply involutions_braid_cube _ _ (sigma_involution (shapeAdjacent hn i))
        (sigma_involution (shapeAdjacent hn j))
      rcases ha with hij|hji
      · exact sigma_braid (shapeAdjacent hn i) (shapeAdjacent hn j) hij.symm
      · exact (sigma_braid (shapeAdjacent hn j) (shapeAdjacent hn i) hji.symm).symm
    · have hm : CoxeterMatrix.A n i j=2 := by simp only [CoxeterMatrix.A,Matrix.of_apply,if_neg he];split_ifs <;> omega
      rw [hm]
      apply involutions_commute_square _ _ (sigma_involution (shapeAdjacent hn i))
        (sigma_involution (shapeAdjacent hn j))
      apply sigma_far (shapeAdjacent hn i) (shapeAdjacent hn j)
      have hne := Fin.val_ne_of_ne he
      dsimp only [shapeAdjacent]
      omega

def youngOrthogonalRepresentationPlus (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) :
    Equiv.Perm (Fin (n+1)) →* Module.End ℂ (V lam) :=
  CoxeterA.symmetricGroupLift n _ (young_sigma_liftable hn)

lemma youngOrthogonalRepresentationPlus_adjacent (lam : YoungDiagram) (n : ℕ)
    (hn : lam.cells.card=n+1) (i : Fin n) :
    youngOrthogonalRepresentationPlus lam n hn (Equiv.swap i.castSucc i.succ)=sigma lam i.val :=
  CoxeterA.symmetricGroupLift_adjacent n _ (young_sigma_liftable hn) i

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungOrthogonalRepresentation
-- END Solutions.YoungOrthogonalRepresentation

-- BEGIN Solutions.YoungYjmRecurrence
section p2mFlat_Solutions_YoungYjmRecurrence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def plusAdjacent {n : ℕ} (i : Fin n) : Adjacent (n+1) :=
  ⟨i.castSucc,by change i.val+1 < n+1;omega⟩

def youngGroupAlgebraPlus (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) :
    SymmetricAlgebra (n+1) →ₐ[ℂ] Module.End ℂ (V lam) :=
  MonoidAlgebra.lift ℂ (Module.End ℂ (V lam)) (Equiv.Perm (Fin (n+1)))
    (youngOrthogonalRepresentationPlus lam n hn)

lemma youngGroupAlgebraPlus_single (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (g : Equiv.Perm (Fin (n+1))) (z : ℂ) :
    youngGroupAlgebraPlus lam n hn (MonoidAlgebra.single g z)=z • youngOrthogonalRepresentationPlus lam n hn g := by
  simp [youngGroupAlgebraPlus,MonoidAlgebra.lift_single]

lemma youngGroupAlgebraPlus_adjacent (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (i : Fin n) : youngGroupAlgebraPlus lam n hn (adjacentElement (plusAdjacent i))=sigma lam i.val := by
  simp only [adjacentElement,swapAlgebraElement,youngGroupAlgebraPlus_single,one_smul]
  change youngOrthogonalRepresentationPlus lam n hn (Equiv.swap i.castSucc i.succ)=_
  exact youngOrthogonalRepresentationPlus_adjacent lam n hn i

def youngYjmPlus (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) (i : Fin (n+1)) :
    Module.End ℂ (V lam) := youngGroupAlgebraPlus lam n hn (yjm i)

lemma youngYjmPlus_succ (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) (i : Fin n) :
    youngYjmPlus lam n hn i.succ=
      sigma lam i.val*youngYjmPlus lam n hn i.castSucc*sigma lam i.val+sigma lam i.val := by
  have he := congrArg (youngGroupAlgebraPlus lam n hn) (local_yjm_relations (plusAdjacent i)).2
  simp only [map_add,map_mul,map_one,youngGroupAlgebraPlus_adjacent] at he
  change sigma lam i.val*youngYjmPlus lam n hn i.castSucc+1=
    youngYjmPlus lam n hn i.succ*sigma lam i.val at he
  have hi := sigma_involution (shapeAdjacent hn i)
  change sigma lam i.val*sigma lam i.val=1 at hi
  have h := congrArg (fun x => x*sigma lam i.val) he
  rw [add_mul,one_mul,mul_assoc (youngYjmPlus lam n hn i.succ),hi,mul_one] at h
  exact h.symm

lemma youngYjmPlus_zero (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) :
    youngYjmPlus lam n hn 0=0 := by
  have he : yjm (0 : Fin (n+1))=0 := by simp [yjm]
  change youngGroupAlgebraPlus lam n hn _=0
  rw [he,map_zero]

lemma tableau_first_box {n : ℕ} (T : YoungTableau n) (i : Fin n) (hi : i.val=0) : T.val i=(0,0) := by
  obtain ⟨j,hj,hv⟩ := tableau_cell_index T i (0,0) ⟨Nat.zero_le _,Nat.zero_le _⟩
  have he : j=i := Fin.ext (by have hj' : j.val ≤ i.val := hj;omega)
  simpa only [he] using hv

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungYjmRecurrence
-- END Solutions.YoungYjmRecurrence

-- BEGIN Solutions.WeightedSpectralStep
section p2mFlat_Solutions_WeightedSpectralStep

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma weighted_spectral_step {V : Type} [AddCommGroup V] [Module ℂ V]
    (P Q : V →ₗ[ℂ] V) (v0 v1 : V) (a x A B : ℂ)
    (hP0 : P v0=a • v0+x • v1) (hP1 : P v1=(-a) • v1+x • v0)
    (hQ0 : Q v0=A • v0) (hQ1 : Q v1=B • v1)
    (hx : x^2=1-a^2) (hc : a*(B-A)=1) : P (Q (P v0))+P v0=B • v0 := by
  have h0 : a^2*A+x^2*B+a=B := by
    rw [hx]
    linear_combination -a*hc
  have h1 : a*x*A-a*x*B+x=0 := by linear_combination -x*hc
  calc
    _ = (a^2*A+x^2*B+a) • v0+(a*x*A-a*x*B+x) • v1 := by
      simp only [hP0,hQ0,hQ1,hP1,map_add,map_smul]
      module
    _ = _ := by rw [h0,h1,zero_smul,add_zero]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WeightedSpectralStep
-- END Solutions.WeightedSpectralStep

-- BEGIN Solutions.YoungYjmDiagonal
section p2mFlat_Solutions_YoungYjmDiagonal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngYjmPlus_formal (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (k : Fin (n+1)) (w : YoungWord lam) :
    youngYjmPlus lam n hn k (formalYoungVector w)=
      (boxContent (w (Fin.cast hn.symm k)):ℂ) • formalYoungVector w := by
  induction k using Fin.induction generalizing w with
  | zero =>
    rw [youngYjmPlus_zero]
    by_cases hw : IsStandardWord w
    · obtain ⟨T,rfl⟩ := hw
      have hb := tableau_first_box T.val (Fin.cast hn.symm 0) rfl
      simp only [hb,boxContent,Nat.cast_zero,sub_self,Int.cast_zero,zero_smul,LinearMap.zero_apply]
    · rw [formalYoungVector_not_standard w hw,map_zero,smul_zero]
  | succ i ih =>
    by_cases hw : IsStandardWord w
    · obtain ⟨T,rfl⟩ := hw
      let a := shapeAdjacent hn i
      have haidx : a.val.val=i.val := rfl
      have hidx : Fin.cast hn.symm i.castSucc=a.val := rfl
      have hnext : Fin.cast hn.symm i.succ=nextPosition a := rfl
      rw [youngYjmPlus_succ]
      simp only [LinearMap.add_apply,Module.End.mul_apply]
      have hQ0 := ih T.val.val
      have hQ1 : youngYjmPlus lam n hn i.castSucc (formalYoungVector (swapYoungWord a T.val.val))=
          (boxContent (T.val.val (nextPosition a)):ℂ) • formalYoungVector (swapYoungWord a T.val.val) := by
        simpa only [hidx,swapYoungWord,Function.comp_apply,adjacentPerm,Equiv.swap_apply_left] using
          ih (swapYoungWord a T.val.val)
      have hP1 : sigma lam i.val (formalYoungVector (swapYoungWord a T.val.val))=
          (-(wordCosine a T.val.val:ℂ)) • formalYoungVector (swapYoungWord a T.val.val)+
          (wordSine a T.val.val:ℂ) • formalYoungVector T.val.val := by
        simpa only [haidx,wordCosine_swap,wordSine_swap,swapYoungWord_involutive a T.val.val,Complex.ofReal_neg] using
          sigma_formalYoungVector a (swapYoungWord a T.val.val)
      have hdelta : wordContentDifference a T.val.val≠0 := tableauContentDifference_ne_zero a T
      have hx : (wordSine a T.val.val:ℂ)^2=1-(wordCosine a T.val.val:ℂ)^2 := by
        exact_mod_cast wordSine_sq a T.val.val hdelta
      have hc : (wordCosine a T.val.val:ℂ)*
          ((boxContent (T.val.val (nextPosition a)):ℂ)-(boxContent (T.val.val a.val):ℂ))=1 := by
        have hr : (wordContentDifference a T.val.val:ℝ)≠0 := by exact_mod_cast hdelta
        have he : wordCosine a T.val.val*
            ((boxContent (T.val.val (nextPosition a)):ℝ)-(boxContent (T.val.val a.val):ℝ))=1 := by
          change (wordContentDifference a T.val.val:ℝ)⁻¹*
            ((boxContent (T.val.val (nextPosition a)):ℝ)-(boxContent (T.val.val a.val):ℝ))=1
          rw [← Int.cast_sub]
          exact inv_mul_cancel₀ hr
        exact_mod_cast he
      rw [hnext]
      exact weighted_spectral_step (sigma lam i.val) (youngYjmPlus lam n hn i.castSucc)
        (formalYoungVector T.val.val) (formalYoungVector (swapYoungWord a T.val.val))
        (wordCosine a T.val.val:ℂ) (wordSine a T.val.val:ℂ)
        (boxContent (T.val.val a.val):ℂ) (boxContent (T.val.val (nextPosition a)):ℂ)
        (sigma_formalYoungVector a T.val.val) hP1 (by simpa only [hidx] using hQ0) hQ1 hx hc
    · rw [formalYoungVector_not_standard w hw,map_zero,smul_zero]

lemma youngYjmPlus_single (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (k : Fin (n+1)) (T : SYT lam) :
    youngYjmPlus lam n hn k (vT T)=(boxContent (T.val.val (Fin.cast hn.symm k)):ℂ) • vT T := by
  simpa only [formalYoungVector_standard] using youngYjmPlus_formal lam n hn k T.val.val

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungYjmDiagonal
-- END Solutions.YoungYjmDiagonal

-- BEGIN Solutions.YoungContentInjective
section p2mFlat_Solutions_YoungContentInjective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tableau_box_eq_of_prefix_content {n : ℕ} (T U : YoungTableau n) (i : Fin n)
    (hprev : ∀ j : Fin n,j.val < i.val → T.val j=U.val j)
    (hc : boxContent (T.val i)=boxContent (U.val i)) : T.val i=U.val i := by
  have hcomp : T.val i≤U.val i ∨ U.val i≤T.val i := by
    rcases le_total (T.val i).1 (U.val i).1 with hr|hr
    · left
      exact ⟨hr,by dsimp [boxContent] at hc;omega⟩
    · right
      exact ⟨hr,by dsimp [boxContent] at hc;omega⟩
  have hforward (T U : YoungTableau n) (hprev : ∀ j : Fin n,j.val < i.val → T.val j=U.val j)
      (h : T.val i≤U.val i) : T.val i=U.val i := by
    obtain ⟨j,hj,hjv⟩ := U.property.2 (i.val+1) (by omega) h ⟨i,by omega,rfl⟩
    by_cases he : j=i
    · simpa only [he] using hjv.symm
    · have hjlt : j.val < i.val := by have hv := Fin.val_ne_of_ne he;omega
      have ht : T.val j=T.val i := (hprev j hjlt).trans hjv
      exact False.elim (he (T.property.1 ht))
  rcases hcomp with h|h
  · exact hforward T U hprev h
  · exact (hforward U T (fun j hj => (hprev j hj).symm) h).symm

lemma youngTableau_content_injective {n : ℕ} : Function.Injective (tableauContent (n := n)) := by
  intro T U h
  have hc (i : Fin n) : boxContent (T.val i)=boxContent (U.val i) := by
    have he := congrFun h i
    change (boxContent (T.val i):ℂ)=(boxContent (U.val i):ℂ) at he
    exact_mod_cast he
  have hall : ∀ m : ℕ,∀ i : Fin n,i.val=m → T.val i=U.val i := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i hi
      apply tableau_box_eq_of_prefix_content T U i _ (hc i)
      intro j hj
      exact ih j.val (by omega) j rfl
  apply Subtype.ext
  funext i
  exact hall i.val i rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungContentInjective
-- END Solutions.YoungContentInjective

-- BEGIN Solutions.YoungCommutantDiagonal
section p2mFlat_Solutions_YoungCommutantDiagonal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngYjmPlus_coord (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (k : Fin (n+1)) (x : V lam) (U : SYT lam) :
    (youngYjmPlus lam n hn k x) U=(boxContent (U.val.val (Fin.cast hn.symm k)):ℂ)*x U := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy,mul_add]
  | single T z =>
    have he : Finsupp.single T z=z • vT T := by simp [vT]
    rw [he,map_smul,youngYjmPlus_single]
    simp only [vT,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
    by_cases h : T=U
    · subst U;simp;ring
    · simp [h]

lemma youngEnd_commutes_algebra (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (f : Module.End ℂ (V lam))
    (hf : ∀ g x,f (youngOrthogonalRepresentationPlus lam n hn g x)=youngOrthogonalRepresentationPlus lam n hn g (f x))
    (a : SymmetricAlgebra (n+1)) (x : V lam) :
    f (youngGroupAlgebraPlus lam n hn a x)=youngGroupAlgebraPlus lam n hn a (f x) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change f (youngGroupAlgebraPlus lam n hn (MonoidAlgebra.single g 1) x)=
      youngGroupAlgebraPlus lam n hn (MonoidAlgebra.single g 1) (f x)
    rw [youngGroupAlgebraPlus_single,one_smul]
    exact hf g x
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul z a ha => simp only [map_smul,LinearMap.smul_apply,ha]

lemma youngEnd_commutes_yjm (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (f : Module.End ℂ (V lam))
    (hf : ∀ g x,f (youngOrthogonalRepresentationPlus lam n hn g x)=youngOrthogonalRepresentationPlus lam n hn g (f x))
    (k : Fin (n+1)) (x : V lam) :
    f (youngYjmPlus lam n hn k x)=youngYjmPlus lam n hn k (f x) :=
  youngEnd_commutes_algebra lam n hn f hf (yjm k) x

lemma youngEnd_basis_diagonal (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (f : Module.End ℂ (V lam))
    (hf : ∀ g x,f (youngOrthogonalRepresentationPlus lam n hn g x)=youngOrthogonalRepresentationPlus lam n hn g (f x))
    (T : SYT lam) : f (vT T)=(f (vT T) T) • vT T := by
  ext U
  by_cases h : U=T
  · subst U;simp [vT]
  · have hne : tableauContent U.val≠tableauContent T.val := by
      intro he
      exact h (Subtype.ext (youngTableau_content_injective he))
    obtain ⟨k,hk⟩ : ∃ k : Fin lam.cells.card,tableauContent U.val k≠tableauContent T.val k := by
      by_contra hh
      push_neg at hh
      exact hne (funext hh)
    let j : Fin (n+1) := Fin.cast hn k
    have he := congrArg (fun x : V lam => x U) (youngEnd_commutes_yjm lam n hn f hf j (vT T))
    rw [youngYjmPlus_single,map_smul,youngYjmPlus_coord] at he
    simp only [Finsupp.smul_apply,smul_eq_mul] at he
    have hj : Fin.cast hn.symm j=k := Fin.ext rfl
    rw [hj] at he
    have hz : f (vT T) U=0 := by
      apply (mul_eq_zero.mp (show ((boxContent (T.val.val k):ℂ)-(boxContent (U.val.val k):ℂ))*f (vT T) U=0 by
        linear_combination he)).resolve_left
      exact sub_ne_zero.mpr hk.symm
    simp only [Finsupp.smul_apply]
    rw [show vT T U=0 by simp [vT,Ne.symm h],smul_zero]
    exact hz

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCommutantDiagonal
-- END Solutions.YoungCommutantDiagonal

-- BEGIN Solutions.YoungTableauConnectivity
section p2mFlat_Solutions_YoungTableauConnectivity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tableauStep_shape {n : ℕ} {T U : YoungTableau n} (h : TableauStep T U) : tableauShape T=tableauShape U := by
  obtain ⟨i,hr,hc,he⟩ := h
  apply YoungDiagram.ext
  change Finset.univ.image T.val=Finset.univ.image U.val
  rw [he,← Finset.image_image]
  have hs : Finset.univ.image (adjacentPerm i)=Finset.univ :=
    Finset.image_univ_of_surjective (adjacentPerm i).surjective
  rw [hs]

lemma standardTableau_step_partner {lam : YoungDiagram} (T U : SYT lam)
    (h : TableauStep T.val U.val) : ∃ i : Adjacent lam.cells.card,
      tableauCanSwap T i ∧ U=tableauPartner i T := by
  obtain ⟨i,hr,hc,he⟩ := h
  refine ⟨i,⟨hr,hc⟩,?_⟩
  rw [tableauPartner_of_canSwap i T ⟨hr,hc⟩]
  apply standardWord_unique
  exact he

lemma tableau_coeff_constant {lam : YoungDiagram} (f : SYT lam → ℂ)
    (hstep : ∀ (T : SYT lam) (i : Adjacent lam.cells.card),tableauCanSwap T i → f (tableauPartner i T)=f T)
    (T U : SYT lam) : f T=f U := by
  have hpath := lemma_5_4 T.val U.val (T.property.trans U.property.symm)
  have hall : ∀ (V : YoungTableau lam.cells.card),Relation.ReflTransGen TableauStep T.val V →
      ∀ hV : tableauShape V=lam,f T=f ⟨V,hV⟩ := by
    intro V hp
    induction hp with
    | refl =>
      intro hV
      rfl
    | @tail V W hp hVW ih =>
      intro hW
      have hV : tableauShape V=lam := (tableauStep_shape hVW).trans hW
      exact (ih hV).trans (by
        obtain ⟨i,hi,he⟩ := standardTableau_step_partner (⟨V,hV⟩:SYT lam) ⟨W,hW⟩ hVW
        rw [he]
        exact (hstep _ i hi).symm)
  exact hall U.val hpath U.property

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauConnectivity
-- END Solutions.YoungTableauConnectivity

-- BEGIN Solutions.YoungCommutantScalar
section p2mFlat_Solutions_YoungCommutantScalar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tableauSine_pos {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (h : tableauCanSwap T i) : 0 < tableauSine i T := by
  have hz := tableau_adjacent_other_content T.val i h.1 h.2
  have habs : (1:ℤ) < |tableauContentDifference i T| := by
    dsimp only [tableauContentDifference]
    rcases hz with hz|hz
    · exact lt_of_lt_of_le (by norm_num) (hz.trans (le_abs_self _))
    · have hle := neg_le_abs (boxContent (T.val.val (nextPosition i))-boxContent (T.val.val i.val))
      omega
  have hr : (1:ℝ) < |(tableauContentDifference i T:ℝ)| := by exact_mod_cast habs
  have hc : |tableauCosine i T| < 1 := by
    simpa only [tableauCosine,abs_inv] using inv_lt_one_of_one_lt₀ hr
  have h0 := (abs_lt.mp hc).1
  have h1 := (abs_lt.mp hc).2
  apply Real.sqrt_pos.mpr
  nlinarith

lemma youngEnd_diagonal_partner (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (f : Module.End ℂ (V lam))
    (hf : ∀ g x,f (youngOrthogonalRepresentationPlus lam n hn g x)=youngOrthogonalRepresentationPlus lam n hn g (f x))
    (T : SYT lam) (i : Adjacent lam.cells.card) (hcan : tableauCanSwap T i) :
    f (vT (tableauPartner i T)) (tableauPartner i T)=f (vT T) T := by
  let j : Fin n := ⟨i.val.val,by have hi := i.property;omega⟩
  have hj : j.val=i.val.val := rfl
  have he := hf (Equiv.swap j.castSucc j.succ) (vT T)
  rw [youngOrthogonalRepresentationPlus_adjacent,hj] at he
  rw [sigma_single_orthogonal,map_add,map_smul,map_smul,
    youngEnd_basis_diagonal lam n hn f hf T,
    youngEnd_basis_diagonal lam n hn f hf (tableauPartner i T)] at he
  rw [map_smul,sigma_single_orthogonal] at he
  have hne : tableauPartner i T≠T := by
    rw [tableauPartner_of_canSwap i T hcan]
    exact swapStandardTableau_ne T i hcan.1 hcan.2
  have he' := congrArg (fun x : V lam => x (tableauPartner i T)) he
  simp only [Finsupp.add_apply,Finsupp.smul_apply,vT,Finsupp.single_apply,
    if_neg hne.symm,if_true,smul_eq_mul,mul_zero,zero_add,mul_one] at he'
  have hb : (tableauSine i T:ℂ)≠0 := by exact_mod_cast (tableauSine_pos T i hcan).ne'
  apply (mul_left_cancel₀ hb)
  change (tableauSine i T:ℂ)*f (vT (tableauPartner i T)) (tableauPartner i T)=
    f (vT T) T*(tableauSine i T:ℂ) at he'
  exact he'.trans (mul_comm _ _)

lemma youngEnd_scalar (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (f : Module.End ℂ (V lam))
    (hf : ∀ g x,f (youngOrthogonalRepresentationPlus lam n hn g x)=youngOrthogonalRepresentationPlus lam n hn g (f x))
    (T0 : SYT lam) : ∃ c : ℂ,f=c • (1 : Module.End ℂ (V lam)) := by
  refine ⟨f (vT T0) T0,?_⟩
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext
  intro z
  have hc : f (vT T) T=f (vT T0) T0 :=
    tableau_coeff_constant (fun U => f (vT U) U) (youngEnd_diagonal_partner lam n hn f hf) T T0
  have he : Finsupp.single T z=z • vT T := by simp [vT]
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,LinearMap.smul_apply,Module.End.one_apply,he,map_smul]
  rw [youngEnd_basis_diagonal lam n hn f hf T,hc]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCommutantScalar
-- END Solutions.YoungCommutantScalar

-- BEGIN Solutions.YoungTableauExistence
section p2mFlat_Solutions_YoungTableauExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def tableauLexCells (lam : YoungDiagram) : Finset (ℕ ×ₗ ℕ) := lam.cells.image toLex

lemma tableauLexCells_card (lam : YoungDiagram) : (tableauLexCells lam).card=lam.cells.card :=
  Finset.card_image_of_injective _ (fun _ _ h => h)

def tableauLexEnum (lam : YoungDiagram) : Fin lam.cells.card ≃o tableauLexCells lam :=
  (tableauLexCells lam).orderIsoOfFin (tableauLexCells_card lam)

def tableauRowWord (lam : YoungDiagram) : Fin lam.cells.card → ℕ×ℕ :=
  fun i => ofLex (tableauLexEnum lam i).val

lemma tableauRowWord_injective (lam : YoungDiagram) : Function.Injective (tableauRowWord lam) := by
  intro i j h
  apply (tableauLexEnum lam).injective
  exact Subtype.ext h

lemma tableauRowWord_mem (lam : YoungDiagram) (i : Fin lam.cells.card) : tableauRowWord lam i ∈ lam.cells := by
  have h := (tableauLexEnum lam i).property
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp h
  have he' : c=tableauRowWord lam i := congrArg ofLex he
  exact he' ▸ hc

lemma tableauRowWord_surjective (lam : YoungDiagram) (c : ℕ×ℕ) (hc : c ∈ lam.cells) :
    ∃ i : Fin lam.cells.card,tableauRowWord lam i=c := by
  let x : tableauLexCells lam := ⟨toLex c,Finset.mem_image.mpr ⟨c,hc,rfl⟩⟩
  refine ⟨(tableauLexEnum lam).symm x,?_⟩
  change ofLex ((tableauLexEnum lam) ((tableauLexEnum lam).symm x)).val=c
  rw [OrderIso.apply_symm_apply]
  rfl

lemma tableauRowWord_index_le (lam : YoungDiagram) (i j : Fin lam.cells.card)
    (h : tableauRowWord lam i≤tableauRowWord lam j) : i≤j := by
  apply (tableauLexEnum lam).le_iff_le.mp
  change toLex (tableauRowWord lam i)≤toLex (tableauRowWord lam j)
  apply Prod.Lex.toLex_le_toLex.mpr
  rcases lt_or_eq_of_le h.1 with hr|hr
  · exact Or.inl hr
  · exact Or.inr ⟨hr,h.2⟩

def rowYoungTableau (lam : YoungDiagram) : YoungTableau lam.cells.card :=
  ⟨tableauRowWord lam,tableauRowWord_injective lam,by
    intro m hm b a hab hb
    obtain ⟨i,hi,hib⟩ := hb
    have ha : a ∈ lam.cells := lam.isLowerSet hab (hib ▸ tableauRowWord_mem lam i)
    obtain ⟨j,hja⟩ := tableauRowWord_surjective lam a ha
    refine ⟨j,?_,hja⟩
    have hji : j ≤ i := tableauRowWord_index_le lam j i (by rw [hja,hib];exact hab)
    have hv : j.val ≤ i.val := hji
    exact lt_of_le_of_lt hv hi⟩

lemma rowYoungTableau_shape (lam : YoungDiagram) : tableauShape (rowYoungTableau lam)=lam := by
  apply YoungDiagram.ext
  ext c
  change c ∈ Finset.univ.image (tableauRowWord lam) ↔ c ∈ lam.cells
  constructor
  · rintro hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    exact tableauRowWord_mem lam i
  · intro hc
    obtain ⟨i,hi⟩ := tableauRowWord_surjective lam c hc
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩

def rowStandardTableau (lam : YoungDiagram) : SYT lam := ⟨rowYoungTableau lam,rowYoungTableau_shape lam⟩

instance standardTableauNonempty (lam : YoungDiagram) : Nonempty (SYT lam) := ⟨rowStandardTableau lam⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauExistence
-- END Solutions.YoungTableauExistence

-- BEGIN Solutions.RepresentationScalarCriterion
section p2mFlat_Solutions_RepresentationScalarCriterion

set_option autoImplicit false
noncomputable section
open scoped MonoidAlgebra
namespace RandomDimReduction.Channel

lemma representation_irreducible_of_scalar_end {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [Nontrivial V] (rho : Representation ℂ G V)
    (hEnd : ∀ f : Representation.IntertwiningMap rho rho,
      ∃ c : ℂ,f.toLinearMap=c • (1 : Module.End ℂ V)) : rho.IsIrreducible := by
  haveI : NeZero (Nat.card G : ℂ) := ⟨by simp [Nat.card_eq_fintype_card]⟩
  haveI : Nontrivial rho.asModule := by change Nontrivial V;infer_instance
  haveI : Nontrivial (Submodule ℂ[G] rho.asModule) := by
    obtain ⟨x,hx⟩ := exists_ne (0 : rho.asModule)
    refine ⟨⟨⊥,⊤,?_⟩⟩
    intro h
    have hm : x ∈ (⊥ : Submodule ℂ[G] rho.asModule) := by rw [h];trivial
    exact hx hm
  apply (Representation.irreducible_iff_isSimpleModule_asModule rho).mpr
  apply (isSimpleModule_iff ℂ[G] rho.asModule).mpr
  refine {toNontrivial := inferInstance,eq_bot_or_eq_top := ?_}
  intro S
  obtain ⟨T,hST⟩ := exists_isCompl S
  let P := S.projection T hST
  let f := (Representation.IntertwiningMap.equivAlgEnd (ρ:=rho)).symm P
  obtain ⟨c,hc⟩ := hEnd f
  have hcP : P=c • (1 : Module.End ℂ[G] rho.asModule) := by
    apply LinearMap.ext
    intro x
    have he := congrArg (fun L : Module.End ℂ V => L x) hc
    exact he
  by_cases hcz : c=0
  · left
    have hp : P=0 := by simpa only [hcz,zero_smul] using hcP
    have hh := S.range_projection hST
    rw [show S.projection T hST=0 from hp,LinearMap.range_zero] at hh
    exact hh.symm
  · right
    rw [← S.range_projection hST]
    apply LinearMap.range_eq_top.mpr
    intro x
    refine ⟨c⁻¹ • x,?_⟩
    change P (c⁻¹ • x)=x
    rw [hcP]
    simp [smul_smul,hcz]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationScalarCriterion
-- END Solutions.RepresentationScalarCriterion

-- BEGIN Solutions.YoungIrreducible
section p2mFlat_Solutions_YoungIrreducible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngOrthogonalRepresentationPlus_irreducible (lam : YoungDiagram) (n : ℕ)
    (hn : lam.cells.card=n+1) :
    Representation.IsIrreducible (youngOrthogonalRepresentationPlus lam n hn) := by
  apply representation_irreducible_of_scalar_end
  intro f
  apply youngEnd_scalar lam n hn f.toLinearMap _ (rowStandardTableau lam)
  intro g x
  exact congrArg (fun L : Module.End ℂ (V lam) => L x) (f.isIntertwining' g)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungIrreducible
-- END Solutions.YoungIrreducible

-- BEGIN Solutions.YoungMatrixRepresentation
section p2mFlat_Solutions_YoungMatrixRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngEndToMatrix (lam : YoungDiagram) : Module.End ℂ (V lam) ≃ₐ[ℂ] Op (SYT lam) :=
  ((Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)).conjAlgEquiv ℂ).trans (Matrix.toLinAlgEquiv' (R:=ℂ) (n:=SYT lam)).symm

lemma youngEndToMatrix_sigma {lam : YoungDiagram} (i : Adjacent lam.cells.card) :
    youngEndToMatrix lam (sigma lam i.val.val)=youngOrthogonalMatrix i := by
  apply (Matrix.toLinAlgEquiv' (R:=ℂ) (n:=SYT lam)).injective
  simp only [youngEndToMatrix,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  funext U
  change ((Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam))
    (sigma lam i.val.val ((Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)).symm x))) U=
    (youngOrthogonalMatrix i *ᵥ x) U
  have he : x=∑ T : SYT lam,x T • Pi.single T 1 := by
    ext T
    simp [Pi.single_apply,Finset.sum_apply,Pi.smul_apply]
  rw [he]
  simp only [map_sum,map_smul,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply congrArg (fun f : SYT lam → ℂ => f U)
  apply Finset.sum_congr rfl
  intro T hT
  simp only [Finsupp.linearEquivFunOnFinite_symm_single]
  change x T • (Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)) (sigma lam i.val.val (vT T))=_
  rw [sigma_single_orthogonal]
  simp only [map_add,map_smul,vT,Finsupp.linearEquivFunOnFinite_single,youngOrthogonalMatrix_single]


def youngMatrixRepresentationPlus (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) :
    Equiv.Perm (Fin (n+1)) →* Op (SYT lam) :=
  (youngEndToMatrix lam).toMonoidHom.comp (youngOrthogonalRepresentationPlus lam n hn)

lemma youngMatrixRepresentationPlus_adjacent (lam : YoungDiagram) (n : ℕ)
    (hn : lam.cells.card=n+1) (i : Fin n) :
    youngMatrixRepresentationPlus lam n hn (Equiv.swap i.castSucc i.succ)=
      youngOrthogonalMatrix (shapeAdjacent hn i) := by
  change youngEndToMatrix lam (youngOrthogonalRepresentationPlus lam n hn _)=_
  rw [youngOrthogonalRepresentationPlus_adjacent]
  exact youngEndToMatrix_sigma (shapeAdjacent hn i)

lemma youngMatrixRepresentationPlus_unitary (lam : YoungDiagram) (n : ℕ)
    (hn : lam.cells.card=n+1) (g : Equiv.Perm (Fin (n+1))) :
    (youngMatrixRepresentationPlus lam n hn g)ᴴ*youngMatrixRepresentationPlus lam n hn g=1 := by
  let H : Submonoid (Equiv.Perm (Fin (n+1))) :=
    {carrier := {g | (youngMatrixRepresentationPlus lam n hn g)ᴴ*youngMatrixRepresentationPlus lam n hn g=1}
     one_mem' := by simp
     mul_mem' := by
      intro g h hg hh
      simp only [Set.mem_setOf_eq,map_mul,Matrix.conjTranspose_mul] at *
      rw [Matrix.mul_assoc,← Matrix.mul_assoc _ (youngMatrixRepresentationPlus lam n hn g) _,hg,
        Matrix.one_mul,hh]}
  have hle : Submonoid.closure (Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ))≤H := by
    apply Submonoid.closure_le.mpr
    rintro g ⟨i,rfl⟩
    change (youngMatrixRepresentationPlus lam n hn _)ᴴ*youngMatrixRepresentationPlus lam n hn _=1
    rw [youngMatrixRepresentationPlus_adjacent]
    exact youngOrthogonalMatrix_unitary _
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hle
  exact hle trivial

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungMatrixRepresentation
-- END Solutions.YoungMatrixRepresentation

-- BEGIN Solutions.YoungRepresentationAll
section p2mFlat_Solutions_YoungRepresentationAll

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngRepresentationAt (lam : YoungDiagram) :
    (n : ℕ) → lam.cells.card=n → Representation ℂ (Equiv.Perm (Fin n)) (V lam)
  | 0,_ => 1
  | n+1,hn => youngOrthogonalRepresentationPlus lam n hn

lemma youngRepresentationAt_adjacent (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n)
    (i : Adjacent n) : youngRepresentationAt lam n hn (adjacentPerm i)=sigma lam i.val.val := by
  cases n with
  | zero => exact Fin.elim0 i.val
  | succ n =>
    let j : Fin n := ⟨i.val.val,by have h := i.property;omega⟩
    change youngOrthogonalRepresentationPlus lam n hn (adjacentPerm i)=sigma lam i.val.val
    have he : adjacentPerm i=Equiv.swap j.castSucc j.succ := rfl
    rw [he,youngOrthogonalRepresentationPlus_adjacent]

lemma youngRepresentationAt_irreducible (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) :
    Representation.IsIrreducible (youngRepresentationAt lam n hn) := by
  cases n with
  | zero =>
    haveI : Subsingleton (SYT lam) := ⟨by
      intro T U
      apply standardWord_unique
      funext i
      exact Fin.elim0 (Fin.cast hn i)⟩
    apply representation_irreducible_of_scalar_end
    intro f
    let T0 := rowStandardTableau lam
    refine ⟨f (vT T0) T0,?_⟩
    apply Finsupp.lhom_ext'
    intro T
    apply LinearMap.ext
    intro z
    have he : Finsupp.single T z=z • vT T0 := by rw [Subsingleton.elim T T0];simp [vT]
    have hv : f (vT T0)=(f (vT T0) T0) • vT T0 := by
      ext U
      rw [Subsingleton.elim U T0]
      simp [vT]
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,he,map_smul,LinearMap.smul_apply,Module.End.one_apply]
    change z • f (vT T0)=z • (f (vT T0) T0) • vT T0
    exact congrArg (fun x : V lam => z • x) hv
  | succ n => exact youngOrthogonalRepresentationPlus_irreducible lam n hn

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRepresentationAll
-- END Solutions.YoungRepresentationAll

-- BEGIN Solutions.YoungTableauTransport
section p2mFlat_Solutions_YoungTableauTransport

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26

def castYoungTableau {n m : ℕ} (h : n=m) (T : YoungTableau n) : YoungTableau m := h ▸ T

lemma castYoungTableau_apply {n m : ℕ} (h : n=m) (T : YoungTableau n) (i : Fin m) :
    (castYoungTableau h T).val i=T.val (Fin.cast h.symm i) := by cases h;rfl

lemma castYoungTableau_shape {n m : ℕ} (h : n=m) (T : YoungTableau n) :
    tableauShape (castYoungTableau h T)=tableauShape T := by cases h;rfl

lemma castYoungTableau_content {n m : ℕ} (h : n=m) (T : YoungTableau n) (i : Fin m) :
    tableauContent (castYoungTableau h T) i=(boxContent (T.val (Fin.cast h.symm i)):ℂ) := by cases h;rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauTransport
-- END Solutions.YoungTableauTransport

-- BEGIN Solutions.YoungIntertwinerZero
section p2mFlat_Solutions_YoungIntertwinerZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngIntertwiner_algebra (lam mu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n+1) (hm : mu.cells.card=n+1)
    (f : Representation.IntertwiningMap (youngOrthogonalRepresentationPlus lam n hl)
      (youngOrthogonalRepresentationPlus mu n hm)) (a : SymmetricAlgebra (n+1)) (x : V lam) :
    f (youngGroupAlgebraPlus lam n hl a x)=youngGroupAlgebraPlus mu n hm a (f x) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change f (youngGroupAlgebraPlus lam n hl (MonoidAlgebra.single g 1) x)=
      youngGroupAlgebraPlus mu n hm (MonoidAlgebra.single g 1) (f x)
    rw [youngGroupAlgebraPlus_single,youngGroupAlgebraPlus_single,one_smul,one_smul]
    exact congrArg (fun L : V lam →ₗ[ℂ] V mu => L x) (f.isIntertwining' g)
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul z a ha => simp only [map_smul,LinearMap.smul_apply,ha]

lemma youngIntertwiner_coordinate_shape (lam mu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n+1) (hm : mu.cells.card=n+1)
    (f : Representation.IntertwiningMap (youngOrthogonalRepresentationPlus lam n hl)
      (youngOrthogonalRepresentationPlus mu n hm)) (T : SYT lam) (U : SYT mu)
    (hne : f (vT T) U≠0) : lam=mu := by
  have hc : tableauContent (castYoungTableau hl T.val)=tableauContent (castYoungTableau hm U.val) := by
    funext k
    have he := congrArg (fun x : V mu => x U) (youngIntertwiner_algebra lam mu n hl hm f (yjm k) (vT T))
    change (f (youngYjmPlus lam n hl k (vT T))) U=(youngYjmPlus mu n hm k (f (vT T))) U at he
    rw [youngYjmPlus_single,map_smul,youngYjmPlus_coord] at he
    simp only [Finsupp.smul_apply,smul_eq_mul] at he
    simp only [castYoungTableau_content]
    exact mul_right_cancel₀ hne he
  have he := youngTableau_content_injective hc
  have hs := congrArg tableauShape he
  simpa only [castYoungTableau_shape,T.property,U.property] using hs

lemma youngIntertwiner_eq_zero (lam mu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n+1) (hm : mu.cells.card=n+1) (hne : lam≠mu)
    (f : Representation.IntertwiningMap (youngOrthogonalRepresentationPlus lam n hl)
      (youngOrthogonalRepresentationPlus mu n hm)) : f=0 := by
  have hb (T : SYT lam) : f (vT T)=0 := by
    ext U
    by_contra hh
    exact hne (youngIntertwiner_coordinate_shape lam mu n hl hm f T U hh)
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext
  intro z
  have he : Finsupp.single T z=z • vT T := by simp [vT]
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,he,map_smul]
  change z • f (vT T)=z • (0 : V mu)
  rw [hb]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungIntertwinerZero
-- END Solutions.YoungIntertwinerZero

-- BEGIN Solutions.YoungRepresentationSeparation
section p2mFlat_Solutions_YoungRepresentationSeparation

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases

lemma youngRepresentationAt_hom_zero (lam mu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n) (hm : mu.cells.card=n) (hne : lam≠mu)
    (f : Representation.IntertwiningMap (youngRepresentationAt lam n hl) (youngRepresentationAt mu n hm)) :
    f=0 := by
  cases n with
  | zero =>
    apply False.elim
    apply hne
    apply YoungDiagram.ext
    rw [Finset.card_eq_zero.mp hl,Finset.card_eq_zero.mp hm]
  | succ n => exact youngIntertwiner_eq_zero lam mu n hl hm hne f

lemma youngRepresentationAt_equiv_shape (lam mu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n) (hm : mu.cells.card=n)
    (e : (youngRepresentationAt lam n hl).Equiv (youngRepresentationAt mu n hm)) : lam=mu := by
  by_contra hne
  have he := youngRepresentationAt_hom_zero lam mu n hl hm hne e.toIntertwiningMap
  have hz : e (vT (rowStandardTableau lam))=0 := by
    have h := congrArg (fun f : Representation.IntertwiningMap (youngRepresentationAt lam n hl)
      (youngRepresentationAt mu n hm) => f (vT (rowStandardTableau lam))) he
    exact h
  have hv : vT (rowStandardTableau lam)≠0 := by simp [vT]
  apply hv
  exact e.toLinearEquiv.map_eq_zero_iff.mp hz

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRepresentationSeparation
-- END Solutions.YoungRepresentationSeparation

-- BEGIN Solutions.YoungSpechtLabels
section p2mFlat_Solutions_YoungSpechtLabels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def partitionYoungRep {n : ℕ} (p : Nat.Partition n) :=
  youngRepresentationAt (OAI.Saxl.partitionDiagram p) n (OAI.Saxl.partitionDiagram_card p)

lemma partitionYoungRep_irreducible {n : ℕ} (p : Nat.Partition n) :
    Representation.IsIrreducible (partitionYoungRep p) :=
  youngRepresentationAt_irreducible _ _ _

lemma youngSpechtLabel_exists {n : ℕ} (p : Nat.Partition n) :
    ∃ q : Nat.Partition n,Nonempty ((partitionYoungRep p).Equiv (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau q))) := by
  haveI := partitionYoungRep_irreducible p
  exact OAI.Saxl.irreducible_equiv_specht (partitionYoungRep p)

def youngSpechtLabel {n : ℕ} (p : Nat.Partition n) : Nat.Partition n := (youngSpechtLabel_exists p).choose

def youngSpechtEquiv {n : ℕ} (p : Nat.Partition n) :
    (partitionYoungRep p).Equiv (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau (youngSpechtLabel p))) :=
  (youngSpechtLabel_exists p).choose_spec.some

lemma partitionDiagram_injective {n : ℕ} : Function.Injective (OAI.Saxl.partitionDiagram (n := n)) := by
  intro p q he
  apply Nat.Partition.ext
  have hr := congrArg YoungDiagram.rowLens he
  rw [OAI.Saxl.partitionDiagram_rowLens,OAI.Saxl.partitionDiagram_rowLens] at hr
  have hm := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hr
  simpa only [Multiset.sort_eq] using hm

lemma youngSpechtLabel_injective {n : ℕ} : Function.Injective (youngSpechtLabel (n := n)) := by
  intro p q he
  have ep := youngSpechtEquiv p
  have eq' : (partitionYoungRep q).Equiv
      (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau (youngSpechtLabel p))) := by
    rw [he]
    exact youngSpechtEquiv q
  have hshape := youngRepresentationAt_equiv_shape (OAI.Saxl.partitionDiagram p) (OAI.Saxl.partitionDiagram q)
    _ (OAI.Saxl.partitionDiagram_card p) (OAI.Saxl.partitionDiagram_card q) (ep.trans eq'.symm)
  exact partitionDiagram_injective hshape

lemma youngSpechtLabel_bijective (n : ℕ) : Function.Bijective (youngSpechtLabel (n := n)) :=
  ⟨youngSpechtLabel_injective,Finite.surjective_of_injective youngSpechtLabel_injective⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungSpechtLabels
-- END Solutions.YoungSpechtLabels

-- BEGIN Solutions.YoungTableauTruncate
section p2mFlat_Solutions_YoungTableauTruncate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def truncateYoungTableau {n : ℕ} (T : YoungTableau (n+1)) : YoungTableau n :=
  ⟨T.val ∘ Fin.castSucc,T.property.1.comp (Fin.castSucc_injective n),by
    intro m hm b a hab hb
    obtain ⟨i,hi,hib⟩ := hb
    obtain ⟨j,hj,hja⟩ := T.property.2 m (by omega) hab ⟨i.castSucc,hi,hib⟩
    refine ⟨⟨j.val,by omega⟩,hj,?_⟩
    exact hja⟩

lemma truncateYoungTableau_shape_le {n : ℕ} (T : YoungTableau (n+1)) :
    tableauShape (truncateYoungTableau T)≤tableauShape T := by
  intro c hc
  obtain ⟨i,hi,hic⟩ := Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨i.castSucc,Finset.mem_univ _,hic⟩

lemma truncateYoungTableau_last_not_mem {n : ℕ} (T : YoungTableau (n+1)) :
    T.val (Fin.last n)∉(tableauShape (truncateYoungTableau T)).cells := by
  intro hc
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hc
  have h := T.property.1 he
  have hv := congrArg Fin.val h
  change i.val=n at hv
  exact i.isLt.ne hv

lemma truncateYoungTableau_shape_edge {n : ℕ} (T : YoungTableau (n+1)) :
    YoungEdge (tableauShape (truncateYoungTableau T)) (tableauShape T) := by
  refine ⟨truncateYoungTableau_shape_le T,?_⟩
  rw [Finset.card_sdiff_of_subset (truncateYoungTableau_shape_le T),tableauShape_card,tableauShape_card]
  omega

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauTruncate
-- END Solutions.YoungTableauTruncate

-- BEGIN Solutions.YoungTableauAppend
section p2mFlat_Solutions_YoungTableauAppend

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma snoc_tableau_range {n : ℕ} (T : YoungTableau n) (c : ℕ×ℕ) :
    Finset.univ.image (Fin.snoc T.val c)=insert c (tableauShape T).cells := by
  ext b
  change b ∈ Finset.univ.image (Fin.snoc T.val c) ↔ b ∈ insert c (Finset.univ.image T.val)
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.lastCases ?_ (fun j => ?_) i hi
    · intro he;exact Or.inl (by simpa only [Fin.snoc_last] using he.symm)
    · intro he;exact Or.inr ⟨j,by simpa only [Fin.snoc_castSucc] using he⟩
  · rintro (rfl|⟨j,hj⟩)
    · exact ⟨Fin.last n,Fin.snoc_last _ _⟩
    · exact ⟨j.castSucc,by simpa only [Fin.snoc_castSucc] using hj⟩

def appendYoungTableau {n : ℕ} (T : YoungTableau n) (lam : YoungDiagram) (c : ℕ×ℕ)
    (he : lam.cells=insert c (tableauShape T).cells) (hc : c∉(tableauShape T).cells) : YoungTableau (n+1) :=
  ⟨Fin.snoc T.val c,Fin.snoc_injective_iff.mpr ⟨T.property.1,by
    rintro ⟨i,hi⟩
    exact hc (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)⟩,by
    intro m hm b a hab hb
    by_cases hmn : m≤n
    · obtain ⟨i,hi,hib⟩ := hb
      have hil : i.val < n := by omega
      let j : Fin n := ⟨i.val,hil⟩
      have hij : i=j.castSucc := Fin.ext rfl
      rw [hij,Fin.snoc_castSucc] at hib
      obtain ⟨k,hk,hka⟩ := T.property.2 m hmn hab ⟨j,hi,hib⟩
      exact ⟨k.castSucc,hk,by simpa only [Fin.snoc_castSucc] using hka⟩
    · have hm' : m=n+1 := by omega
      have hb' : b ∈ lam.cells := by
        rw [he,← snoc_tableau_range T c]
        obtain ⟨i,hi,hib⟩ := hb
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hib⟩
      have ha : a ∈ lam.cells := lam.isLowerSet hab hb'
      rw [he,← snoc_tableau_range T c] at ha
      obtain ⟨i,hi,hia⟩ := Finset.mem_image.mp ha
      exact ⟨i,by rw [hm'];exact i.isLt,hia⟩⟩

lemma appendYoungTableau_shape {n : ℕ} (T : YoungTableau n) (lam : YoungDiagram) (c : ℕ×ℕ)
    (he : lam.cells=insert c (tableauShape T).cells) (hc : c∉(tableauShape T).cells) :
    tableauShape (appendYoungTableau T lam c he hc)=lam := by
  apply YoungDiagram.ext
  exact (snoc_tableau_range T c).trans he.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauAppend
-- END Solutions.YoungTableauAppend

-- BEGIN Solutions.YoungEdgeEmbedding
section p2mFlat_Solutions_YoungEdgeEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngEdge_card {mu lam : YoungDiagram} (h : YoungEdge mu lam) : lam.cells.card=mu.cells.card+1 := by
  have hs := Finset.card_sdiff_of_subset h.1
  have hl := Finset.card_le_card h.1
  rw [h.2] at hs
  omega

def youngEdgeCorner {mu lam : YoungDiagram} (h : YoungEdge mu lam) : ℕ×ℕ :=
  (Finset.card_eq_one.mp h.2).choose

lemma youngEdgeCorner_sdiff {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    lam.cells \ mu.cells={youngEdgeCorner h} := (Finset.card_eq_one.mp h.2).choose_spec

lemma youngEdgeCorner_mem {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    youngEdgeCorner h ∈ lam.cells ∧ youngEdgeCorner h ∉ mu.cells := by
  apply Finset.mem_sdiff.mp
  rw [youngEdgeCorner_sdiff h]
  exact Finset.mem_singleton_self _

lemma youngEdge_insert {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    lam.cells=insert (youngEdgeCorner h) mu.cells := by
  ext c
  constructor
  · intro hc
    by_cases hm : c ∈ mu.cells
    · exact Finset.mem_insert_of_mem hm
    · have hd : c ∈ lam.cells \ mu.cells := Finset.mem_sdiff.mpr ⟨hc,hm⟩
      rw [youngEdgeCorner_sdiff h] at hd
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hd))
  · intro hc
    rcases Finset.mem_insert.mp hc with he|hm
    · subst c;exact (youngEdgeCorner_mem h).1
    · exact h.1 hm

def appendStandardTableau {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu) : SYT lam := by
  have he : lam.cells=insert (youngEdgeCorner h) (tableauShape T.val).cells := by
    rw [T.property]
    exact youngEdge_insert h
  have hc : youngEdgeCorner h∉(tableauShape T.val).cells := by
    rw [T.property]
    exact (youngEdgeCorner_mem h).2
  let U := appendYoungTableau T.val lam (youngEdgeCorner h) he hc
  exact ⟨castYoungTableau (youngEdge_card h).symm U,
    (castYoungTableau_shape _ U).trans (appendYoungTableau_shape _ _ _ he hc)⟩

lemma appendStandardTableau_apply {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu)
    (i : Fin lam.cells.card) : (appendStandardTableau h T).val.val i=
      (Fin.snoc T.val.val (youngEdgeCorner h) : Fin (mu.cells.card+1) → ℕ×ℕ) (Fin.cast (youngEdge_card h) i) := by
  simp only [appendStandardTableau,castYoungTableau_apply]
  rfl

lemma appendStandardTableau_prefix {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu)
    (i : Fin mu.cells.card) : (appendStandardTableau h T).val.val
      (Fin.cast (youngEdge_card h).symm i.castSucc)=T.val.val i := by
  rw [appendStandardTableau_apply]
  simp only [Fin.cast_cast,Fin.cast_refl,id_eq,Fin.snoc_castSucc]

lemma appendStandardTableau_last {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu) :
    (appendStandardTableau h T).val.val (Fin.cast (youngEdge_card h).symm (Fin.last mu.cells.card))=
      youngEdgeCorner h := by
  rw [appendStandardTableau_apply]
  simp only [Fin.cast_cast,Fin.cast_refl,id_eq,Fin.snoc_last]

lemma appendStandardTableau_injective {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    Function.Injective (appendStandardTableau h) := by
  intro T U he
  apply standardWord_unique
  funext i
  have hx := congrArg (fun V : SYT lam => V.val.val (Fin.cast (youngEdge_card h).symm i.castSucc)) he
  simpa only [appendStandardTableau_prefix] using hx

def youngBranchEmbedding {mu lam : YoungDiagram} (h : YoungEdge mu lam) : V mu →ₗ[ℂ] V lam :=
  Finsupp.linearCombination ℂ (fun T => vT (appendStandardTableau h T))

lemma youngBranchEmbedding_single {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu) :
    youngBranchEmbedding h (vT T)=vT (appendStandardTableau h T) := by
  simp only [youngBranchEmbedding,vT,Finsupp.linearCombination_single,one_smul]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungEdgeEmbedding
-- END Solutions.YoungEdgeEmbedding

-- BEGIN Solutions.YoungBranchExhaustion
section p2mFlat_Solutions_YoungBranchExhaustion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma standardTableau_eq_append {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu) (U : SYT lam)
    (hprefix : ∀ i : Fin mu.cells.card,U.val.val (Fin.cast (youngEdge_card h).symm i.castSucc)=T.val.val i)
    (hlast : U.val.val (Fin.cast (youngEdge_card h).symm (Fin.last mu.cells.card))=youngEdgeCorner h) :
    U=appendStandardTableau h T := by
  apply standardWord_unique
  have hall : ∀ j : Fin (mu.cells.card+1),U.val.val (Fin.cast (youngEdge_card h).symm j)=
      (appendStandardTableau h T).val.val (Fin.cast (youngEdge_card h).symm j) := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hlast,appendStandardTableau_last]
    · rw [hprefix,appendStandardTableau_prefix]
  funext k
  simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using hall (Fin.cast (youngEdge_card h) k)

lemma standardTableau_has_predecessor (lam : YoungDiagram) (n : ℕ) (hl : lam.cells.card=n+1) (U : SYT lam) :
    ∃ (mu : YoungDiagram) (h : YoungEdge mu lam) (T : SYT mu),
      mu.cells.card=n ∧ appendStandardTableau h T=U := by
  let W := castYoungTableau hl U.val
  let mu := tableauShape (truncateYoungTableau W)
  have hmu : mu.cells.card=n := tableauShape_card (truncateYoungTableau W)
  have hW : tableauShape W=lam := (castYoungTableau_shape hl U.val).trans U.property
  have hedge : YoungEdge mu lam := by
    have he := truncateYoungTableau_shape_edge W
    rw [hW] at he
    exact he
  let T : SYT mu := ⟨castYoungTableau hmu.symm (truncateYoungTableau W),
    castYoungTableau_shape hmu.symm (truncateYoungTableau W)⟩
  refine ⟨mu,hedge,T,hmu,?_⟩
  apply (standardTableau_eq_append hedge T U _ _).symm
  · intro i
    change U.val.val (Fin.cast (youngEdge_card hedge).symm i.castSucc)=
      (castYoungTableau hmu.symm (truncateYoungTableau W)).val i
    rw [castYoungTableau_apply]
    change U.val.val (Fin.cast (youngEdge_card hedge).symm i.castSucc)=
      W.val (Fin.cast hmu i).castSucc
    rw [castYoungTableau_apply]
    exact congrArg U.val.val (Fin.ext rfl)
  · have hcW : W.val (Fin.last n) ∈ lam.cells := by
      have hh : W.val (Fin.last n) ∈ (tableauShape W).cells :=
        Finset.mem_image.mpr ⟨Fin.last n,Finset.mem_univ _,rfl⟩
      simpa only [hW] using hh
    have hc : W.val (Fin.last n) ∈ lam.cells \ mu.cells :=
      Finset.mem_sdiff.mpr ⟨hcW,truncateYoungTableau_last_not_mem W⟩
    rw [youngEdgeCorner_sdiff hedge] at hc
    have hc' := Finset.mem_singleton.mp hc
    calc
      U.val.val (Fin.cast (youngEdge_card hedge).symm (Fin.last mu.cells.card))=W.val (Fin.last n) := by
        rw [castYoungTableau_apply]
        exact congrArg U.val.val (Fin.ext hmu)
      _ = _ := hc'

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchExhaustion
-- END Solutions.YoungBranchExhaustion

-- BEGIN Solutions.PermutationEmbeddingSwap
section p2mFlat_Solutions_PermutationEmbeddingSwap

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma perm_viaEmbedding_swap {a b : Type*} [DecidableEq a] [DecidableEq b] (e : a ↪ b) (i j : a) :
    (Equiv.swap i j).viaEmbedding e=Equiv.swap (e i) (e j) := by
  classical
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hx
    rw [Equiv.Perm.viaEmbedding_apply]
    exact e.injective.map_swap i j k
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ x hx]
    apply (Equiv.swap_apply_of_ne_of_ne _ _).symm
    · intro he;exact hx ⟨i,he.symm⟩
    · intro he;exact hx ⟨j,he.symm⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationEmbeddingSwap
-- END Solutions.PermutationEmbeddingSwap

-- BEGIN Solutions.YoungEdgeCoefficients
section p2mFlat_Solutions_YoungEdgeCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def edgeAdjacent {mu lam : YoungDiagram} (h : YoungEdge mu lam) (i : Adjacent mu.cells.card) :
    Adjacent lam.cells.card := ⟨⟨i.val.val,by have hi:=i.val.isLt;have hh:=youngEdge_card h;omega⟩,
      by change i.val.val+1 < lam.cells.card;have hi:=i.property;have hh:=youngEdge_card h;omega⟩

lemma appendStandardTableau_adjacent_entries {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (T : SYT mu) :
    (appendStandardTableau h T).val.val (edgeAdjacent h i).val=T.val.val i.val ∧
      (appendStandardTableau h T).val.val (nextPosition (edgeAdjacent h i))=T.val.val (nextPosition i) := by
  have he0 : (edgeAdjacent h i).val=Fin.cast (youngEdge_card h).symm i.val.castSucc := Fin.ext rfl
  have he1 : nextPosition (edgeAdjacent h i)=Fin.cast (youngEdge_card h).symm (nextPosition i).castSucc := Fin.ext rfl
  rw [he0,he1,appendStandardTableau_prefix,appendStandardTableau_prefix]
  exact ⟨rfl,rfl⟩

lemma appendStandardTableau_canSwap {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (T : SYT mu) :
    tableauCanSwap (appendStandardTableau h T) (edgeAdjacent h i) ↔ tableauCanSwap T i := by
  simp only [tableauCanSwap,(appendStandardTableau_adjacent_entries h i T).1,
    (appendStandardTableau_adjacent_entries h i T).2]

lemma appendStandardTableau_cosine {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (T : SYT mu) :
    tableauCosine (edgeAdjacent h i) (appendStandardTableau h T)=tableauCosine i T := by
  simp only [tableauCosine,tableauContentDifference,(appendStandardTableau_adjacent_entries h i T).1,
    (appendStandardTableau_adjacent_entries h i T).2]

lemma appendStandardTableau_sine {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (T : SYT mu) :
    tableauSine (edgeAdjacent h i) (appendStandardTableau h T)=tableauSine i T := by
  simp only [tableauSine,appendStandardTableau_cosine]

lemma snoc_comp_swap {a : Type} {n : ℕ} (w : Fin n → a) (c : a) (i j : Fin n) (k : Fin (n+1)) :
    (Fin.snoc (w ∘ Equiv.swap i j) c : Fin (n+1) → a) k=
      (Fin.snoc w c : Fin (n+1) → a) (Equiv.swap i.castSucc j.castSucc k) := by
  refine Fin.lastCases ?_ (fun l => ?_) k
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]
    simp only [Fin.snoc_last]
  · rw [← (Fin.castSucc_injective n).map_swap i j l]
    simp only [Fin.snoc_castSucc,Function.comp_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungEdgeCoefficients
-- END Solutions.YoungEdgeCoefficients

-- BEGIN Solutions.YoungEdgePartner
section p2mFlat_Solutions_YoungEdgePartner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma cast_adjacentPerm_edge {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (k : Fin lam.cells.card) :
    Fin.cast (youngEdge_card h) (adjacentPerm (edgeAdjacent h i) k)=
      Equiv.swap i.val.castSucc (nextPosition i).castSucc (Fin.cast (youngEdge_card h) k) := by
  have he0 : Fin.cast (youngEdge_card h) (edgeAdjacent h i).val=i.val.castSucc := Fin.ext rfl
  have he1 : Fin.cast (youngEdge_card h) (nextPosition (edgeAdjacent h i))=(nextPosition i).castSucc := Fin.ext rfl
  rw [adjacentPerm,(Fin.cast_injective (youngEdge_card h)).map_swap,he0,he1]

lemma appendStandardTableau_partner {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (T : SYT mu) :
    appendStandardTableau h (tableauPartner i T)=
      tableauPartner (edgeAdjacent h i) (appendStandardTableau h T) := by
  by_cases hc : tableauCanSwap T i
  · have hc' := (appendStandardTableau_canSwap h i T).mpr hc
    rw [tableauPartner_of_canSwap i T hc,tableauPartner_of_canSwap _ _ hc']
    apply standardWord_unique
    funext k
    rw [appendStandardTableau_apply,swapStandardTableau_apply,appendStandardTableau_apply,
      cast_adjacentPerm_edge]
    exact snoc_comp_swap T.val.val (youngEdgeCorner h) i.val (nextPosition i) (Fin.cast (youngEdge_card h) k)
  · have hc' : ¬tableauCanSwap (appendStandardTableau h T) (edgeAdjacent h i) := by
      simpa only [appendStandardTableau_canSwap] using hc
    rw [tableauPartner_of_not_canSwap i T hc,tableauPartner_of_not_canSwap _ _ hc']

lemma youngBranchEmbedding_sigma {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (x : V mu) :
    youngBranchEmbedding h (sigma mu i.val.val x)=
      sigma lam i.val.val (youngBranchEmbedding h x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single T z =>
    have he : Finsupp.single T z=z • vT T := by simp [vT]
    rw [he]
    simp only [map_smul]
    congr 1
    rw [sigma_single_orthogonal]
    simp only [map_add,map_smul,youngBranchEmbedding_single]
    have hi : (edgeAdjacent h i).val.val=i.val.val := rfl
    conv_rhs => rw [← hi,sigma_single_orthogonal]
    rw [appendStandardTableau_cosine,appendStandardTableau_sine,appendStandardTableau_partner]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungEdgePartner
-- END Solutions.YoungEdgePartner

-- BEGIN Solutions.YoungBranchIntertwiner
section p2mFlat_Solutions_YoungBranchIntertwiner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def castAdjacent {n m : ℕ} (h : n=m) (i : Adjacent n) : Adjacent m :=
  ⟨Fin.cast h i.val,by change i.val.val+1 < m;have hi:=i.property;omega⟩

def liftAdjacent {n : ℕ} (i : Adjacent n) : Adjacent (n+1) :=
  ⟨i.val.castSucc,by change i.val.val+1 < n+1;have hi:=i.property;omega⟩

lemma prefix_adjacentPerm {n : ℕ} (i : Adjacent n) :
    (adjacentPerm i).viaEmbedding (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))=adjacentPerm (liftAdjacent i) := by
  rw [adjacentPerm,perm_viaEmbedding_swap]
  rfl

lemma youngBranchEmbedding_adjacent (mu lam : YoungDiagram) (h : YoungEdge mu lam)
    (n : ℕ) (hm : mu.cells.card=n) (hl : lam.cells.card=n+1) (i : Adjacent n) (x : V mu) :
    youngBranchEmbedding h (youngRepresentationAt mu n hm (adjacentPerm i) x)=
      youngRepresentationAt lam (n+1) hl
        ((adjacentPerm i).viaEmbedding (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))) (youngBranchEmbedding h x) := by
  rw [prefix_adjacentPerm,youngRepresentationAt_adjacent,youngRepresentationAt_adjacent]
  exact youngBranchEmbedding_sigma h (castAdjacent hm.symm i) x

lemma youngBranchEmbedding_intertwines (mu lam : YoungDiagram) (h : YoungEdge mu lam)
    (n : ℕ) (hm : mu.cells.card=n) (hl : lam.cells.card=n+1)
    (g : Equiv.Perm (Fin n)) (x : V mu) :
    youngBranchEmbedding h (youngRepresentationAt mu n hm g x)=
      youngRepresentationAt lam (n+1) hl
        (g.viaEmbedding (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))) (youngBranchEmbedding h x) := by
  let phi := Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))
  let A := youngRepresentationAt mu n hm
  let B := (youngRepresentationAt lam (n+1) hl).comp phi
  let H : Submonoid (Equiv.Perm (Fin n)) :=
    {carrier := {g | ∀ x,youngBranchEmbedding h (A g x)=B g (youngBranchEmbedding h x)}
     one_mem' := by intro x;simp
     mul_mem' := by
      intro p q hp hq x
      simp only [Set.mem_setOf_eq,map_mul,Module.End.mul_apply] at *
      rw [hp,hq]}
  have htop : H=⊤ := by
    cases n with
    | zero =>
      apply top_unique
      intro g hg
      have he : g=1 := Subsingleton.elim _ _
      rw [he]
      exact H.one_mem
    | succ n =>
      have hle : Submonoid.closure (Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ))≤H := by
        apply Submonoid.closure_le.mpr
        rintro g ⟨i,rfl⟩
        intro x
        exact youngBranchEmbedding_adjacent mu lam h (n+1) hm hl (plusAdjacent i) x
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hle
      exact top_unique hle
  have hg : g ∈ H := by rw [htop];trivial
  exact hg x

def youngBranchIntertwiner (mu lam : YoungDiagram) (h : YoungEdge mu lam)
    (n : ℕ) (hm : mu.cells.card=n) (hl : lam.cells.card=n+1) :
    Representation.IntertwiningMap (youngRepresentationAt mu n hm)
      ((youngRepresentationAt lam (n+1) hl).comp (Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n)))) :=
  {toLinearMap := youngBranchEmbedding h
   isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact youngBranchEmbedding_intertwines mu lam h n hm hl g x}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchIntertwiner
-- END Solutions.YoungBranchIntertwiner

-- BEGIN Solutions.YoungBranchNecessity
section p2mFlat_Solutions_YoungBranchNecessity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngRestrictionMap_predecessor (lam nu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n+1) (hn : nu.cells.card=n)
    (f : Representation.IntertwiningMap
      ((youngRepresentationAt lam (n+1) hl).comp (Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))))
      (youngRepresentationAt nu n hn)) (hf : f≠0) : YoungEdge nu lam := by
  have hb : ∃ U : SYT lam,f (vT U)≠0 := by
    by_contra hh
    push_neg at hh
    apply hf
    apply Representation.IntertwiningMap.toLinearMap_injective
    apply Finsupp.lhom_ext'
    intro U
    apply LinearMap.ext
    intro z
    have he : Finsupp.single U z=z • vT U := by simp [vT]
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,he,map_smul]
    change z • f (vT U)=z • (0 : V nu)
    rw [hh]
  obtain ⟨U,hU⟩ := hb
  obtain ⟨mu,hedge,T,hmu,hT⟩ := standardTableau_has_predecessor lam n hl U
  let g := f.comp (youngBranchIntertwiner mu lam hedge n hmu hl)
  have heq : mu=nu := by
    by_contra hne
    have hg0 := youngRepresentationAt_hom_zero mu nu n hmu hn hne g
    have hz := congrArg (fun L : Representation.IntertwiningMap (youngRepresentationAt mu n hmu)
      (youngRepresentationAt nu n hn) => L (vT T)) hg0
    change f (youngBranchEmbedding hedge (vT T))=0 at hz
    rw [youngBranchEmbedding_single,hT] at hz
    exact hU hz
  simpa only [heq] using hedge

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchNecessity
-- END Solutions.YoungBranchNecessity

-- BEGIN Solutions.SaxlTableauExtension
section p2mFlat_Solutions_SaxlTableauExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def saxl_extendWord {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam) (s : OAI.Saxl.Tableau n mu) :
    Fin (n+1) → lam.cells :=
  Fin.snoc (fun i => ⟨(s i).val,h.1 (s i).property⟩) ⟨youngEdgeCorner h,(youngEdgeCorner_mem h).1⟩

lemma saxl_extendWord_prefix {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (s : OAI.Saxl.Tableau n mu) (i : Fin n) :
    saxl_extendWord h s i.castSucc=⟨(s i).val,h.1 (s i).property⟩ := by
  exact Fin.snoc_castSucc _ _ _

lemma saxl_extendWord_last {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (s : OAI.Saxl.Tableau n mu) :
    saxl_extendWord h s (Fin.last n)=⟨youngEdgeCorner h,(youngEdgeCorner_mem h).1⟩ := by
  exact Fin.snoc_last _ _

lemma saxl_extendWord_bijective {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (s : OAI.Saxl.Tableau n mu) : Function.Bijective (saxl_extendWord h s) := by
  constructor
  · apply Fin.snoc_injective_iff.mpr
    constructor
    · intro i j he
      apply s.injective
      have hv := congrArg (fun x : lam.cells => x.val) he
      exact Subtype.ext hv
    · rintro ⟨i,he⟩
      have hv := congrArg (fun x : lam.cells => x.val) he
      change (s i).val=youngEdgeCorner h at hv
      exact (youngEdgeCorner_mem h).2 (hv ▸ (s i).property)
  · intro c
    have hc : c.val ∈ insert (youngEdgeCorner h) mu.cells :=
      Eq.mp (congrArg (fun S : Finset (ℕ×ℕ) => c.val ∈ S) (youngEdge_insert h)) c.property
    rcases Finset.mem_insert.mp hc with he|hm
    · refine ⟨Fin.last n,?_⟩
      rw [saxl_extendWord_last]
      exact Subtype.ext he.symm
    · let x : mu.cells := ⟨c.val,hm⟩
      refine ⟨(s.symm x).castSucc,?_⟩
      rw [saxl_extendWord_prefix]
      apply Subtype.ext
      have hv := congrArg (fun y : mu.cells => y.val) (s.apply_symm_apply x)
      exact hv

def saxl_extendTableau {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam) (s : OAI.Saxl.Tableau n mu) :
    OAI.Saxl.Tableau (n+1) lam := Equiv.ofBijective (saxl_extendWord h s) (saxl_extendWord_bijective h s)

lemma saxl_tableauInclusion_prefix {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (s : OAI.Saxl.Tableau n mu) (i : Fin n) :
    OAI.Saxl.tableauInclusion s (saxl_extendTableau h s) h.1 i=i.castSucc := by
  apply (saxl_extendTableau h s).injective
  change (saxl_extendTableau h s) ((saxl_extendTableau h s).symm ⟨(s i).val,h.1 (s i).property⟩)=_
  rw [Equiv.apply_symm_apply]
  exact (saxl_extendWord_prefix h s i).symm

lemma youngEdge_horizontalStrip {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    OAI.Saxl.HorizontalStrip mu lam := by
  refine ⟨h.1,?_⟩
  intro x hx hnx y hy hny hcol
  have hx' : x ∈ lam.cells \ mu.cells := Finset.mem_sdiff.mpr ⟨hx,hnx⟩
  have hy' : y ∈ lam.cells \ mu.cells := Finset.mem_sdiff.mpr ⟨hy,hny⟩
  rw [youngEdgeCorner_sdiff h] at hx' hy'
  exact (Finset.mem_singleton.mp hx').trans (Finset.mem_singleton.mp hy').symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SaxlTableauExtension
-- END Solutions.SaxlTableauExtension

-- BEGIN Solutions.SaxlTableauEquivalence
section p2mFlat_Solutions_SaxlTableauEquivalence

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma saxl_spechtSub_eq {n : ℕ} {mu : YoungDiagram} (s t : OAI.Saxl.Tableau n mu) :
    OAI.Saxl.spechtSub s=OAI.Saxl.spechtSub t := by
  apply le_antisymm
  · exact (OAI.Saxl.cyclic_le _ _ _).mpr (OAI.Saxl.polytabloid_mem_all t s)
  · exact (OAI.Saxl.cyclic_le _ _ _).mpr (OAI.Saxl.polytabloid_mem_all s t)

def saxl_spechtTableauEquiv {n : ℕ} {mu : YoungDiagram} (s t : OAI.Saxl.Tableau n mu) :
    (OAI.Saxl.spechtRep s).Equiv (OAI.Saxl.spechtRep t) :=
  {toLinearEquiv := LinearEquiv.ofEq _ _ (congrArg Subrepresentation.toSubmodule (saxl_spechtSub_eq s t))
   isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SaxlTableauEquivalence
-- END Solutions.SaxlTableauEquivalence

-- BEGIN Solutions.RepresentationRestriction
section p2mFlat_Solutions_RepresentationRestriction

set_option autoImplicit false
universe uG uH uV uW
noncomputable section
namespace RandomDimReduction.Channel

def restrictRepresentationEquiv {A G H V W : Type*} [Semiring A] [Monoid G] [Monoid H]
    [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
    {rho : Representation A G V} {sig : Representation A G W}
    (phi : H →* G) (e : rho.Equiv sig) : Representation.Equiv (rho.comp phi) (sig.comp phi) :=
  {toLinearEquiv := e.toLinearEquiv
   isIntertwining' g := e.isIntertwining' (phi g)}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationRestriction
-- END Solutions.RepresentationRestriction

-- BEGIN Solutions.SaxlPieriPredecessor
section p2mFlat_Solutions_SaxlPieriPredecessor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma saxl_specht_predecessor {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (s : OAI.Saxl.Tableau n mu) (t : OAI.Saxl.Tableau (n+1) lam) :
    ∃ f : Representation.IntertwiningMap
      ((OAI.Saxl.spechtRep t).comp (Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))))
      (OAI.Saxl.spechtRep s),f≠0 := by
  let t' := saxl_extendTableau h s
  obtain ⟨F,hF,hint⟩ := OAI.Saxl.pieri_strip_restriction s t' (youngEdge_horizontalStrip h)
  let phi := Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))
  let P : Representation.IntertwiningMap ((OAI.Saxl.spechtRep t').comp phi) (OAI.Saxl.spechtRep s) :=
    {toLinearMap := F
     isIntertwining' g := by
      apply LinearMap.ext
      intro x
      apply hint (phi g) g _ x
      intro k
      rw [saxl_tableauInclusion_prefix,saxl_tableauInclusion_prefix]
      exact Equiv.Perm.viaEmbedding_apply g (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n)) k}
  let E := restrictRepresentationEquiv phi (saxl_spechtTableauEquiv t t')
  refine ⟨P.comp E.toIntertwiningMap,?_⟩
  intro he
  apply hF
  apply LinearMap.ext
  intro y
  have hx := congrArg (fun L : Representation.IntertwiningMap ((OAI.Saxl.spechtRep t).comp phi)
      (OAI.Saxl.spechtRep s) => L (E.toLinearEquiv.symm y)) he
  change F (E.toLinearEquiv (E.toLinearEquiv.symm y))=0 at hx
  change F y=0
  simpa only [LinearEquiv.apply_symm_apply] using hx

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SaxlPieriPredecessor
-- END Solutions.SaxlPieriPredecessor

-- BEGIN Solutions.IntertwinerNonzeroEquiv
section p2mFlat_Solutions_IntertwinerNonzeroEquiv

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma intertwiner_precompose_equiv_ne_zero {A G V W Z : Type*} [Semiring A] [Monoid G]
    [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W] [AddCommMonoid Z] [Module A Z]
    {rho : Representation A G V} {sig : Representation A G W} {tau : Representation A G Z}
    (f : Representation.IntertwiningMap sig tau) (hf : f≠0) (e : rho.Equiv sig) :
    f.comp e.toIntertwiningMap≠0 := by
  intro he
  apply hf
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply LinearMap.ext
  intro x
  have hz := congrArg (fun L : Representation.IntertwiningMap rho tau => L (e.symm x)) he
  change f (e (e.symm x))=0 at hz
  change f x=0
  simpa only [Representation.Equiv.apply_symm_apply] using hz

lemma intertwiner_postcompose_equiv_ne_zero {A G V W Z : Type*} [Semiring A] [Monoid G]
    [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W] [AddCommMonoid Z] [Module A Z]
    {rho : Representation A G V} {sig : Representation A G W} {tau : Representation A G Z}
    (f : Representation.IntertwiningMap rho sig) (hf : f≠0) (e : sig.Equiv tau) :
    e.toIntertwiningMap.comp f≠0 := by
  intro he
  apply hf
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply LinearMap.ext
  intro x
  have hz := congrArg (fun L : Representation.IntertwiningMap rho tau => L x) he
  change e (f x)=0 at hz
  change f x=0
  exact e.toLinearEquiv.map_eq_zero_iff.mp hz

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_IntertwinerNonzeroEquiv
-- END Solutions.IntertwinerNonzeroEquiv

-- BEGIN Solutions.YoungLabelBranch
section p2mFlat_Solutions_YoungLabelBranch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngSpechtLabel_predecessor_inclusion (n : ℕ)
    (ih : ∀ q : Nat.Partition n,youngSpechtLabel q=q) (p : Nat.Partition (n+1)) (q : Nat.Partition n)
    (h : YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram (youngSpechtLabel p))) :
    YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram p) := by
  let phi := Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))
  obtain ⟨F,hF⟩ := saxl_specht_predecessor h (OAI.Saxl.partitionTableau q)
    (OAI.Saxl.partitionTableau (youngSpechtLabel p))
  let ep := restrictRepresentationEquiv phi (youngSpechtEquiv p)
  have eq' : (partitionYoungRep q).Equiv (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau q)) := by
    exact Eq.ndrec (motive := fun r : Nat.Partition n =>
      Representation.Equiv (partitionYoungRep q) (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau r)))
      (youngSpechtEquiv q) (ih q)
  let H := eq'.symm.toIntertwiningMap.comp (F.comp ep.toIntertwiningMap)
  have hH : H≠0 := intertwiner_postcompose_equiv_ne_zero _
    (intertwiner_precompose_equiv_ne_zero F hF ep) eq'.symm
  exact youngRestrictionMap_predecessor (OAI.Saxl.partitionDiagram p) (OAI.Saxl.partitionDiagram q) n
    (OAI.Saxl.partitionDiagram_card p) (OAI.Saxl.partitionDiagram_card q) H hH

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLabelBranch
-- END Solutions.YoungLabelBranch

-- BEGIN Solutions.FinitePermutationSubsets
section p2mFlat_Solutions_FinitePermutationSubsets

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma finitePermutation_finset_eq {a b : Type*} [Fintype a] (f : a → a) (hf : Function.Bijective f)
    (P : a → Finset b) (hP : ∀ x,P (f x)⊆P x) (x : a) : P (f x)=P x := by
  have hsum : (∑ y : a,(P (f y)).card)=∑ y : a,(P y).card :=
    Equiv.sum_comp (Equiv.ofBijective f hf) (fun y => (P y).card)
  have hc : (P (f x)).card=(P x).card := by
    by_contra hne
    have hlt : (P (f x)).card < (P x).card := lt_of_le_of_ne (Finset.card_le_card (hP x)) hne
    have h := Finset.sum_lt_sum (fun y (_ : y ∈ (Finset.univ : Finset a)) => Finset.card_le_card (hP y))
      ⟨x,Finset.mem_univ x,hlt⟩
    exact (ne_of_lt h) hsum
  exact Finset.eq_of_subset_of_card_le (hP x) hc.ge

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FinitePermutationSubsets
-- END Solutions.FinitePermutationSubsets

-- BEGIN Solutions.YoungLabelPredecessors
section p2mFlat_Solutions_YoungLabelPredecessors

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def partitionPredecessors (n : ℕ) (p : Nat.Partition (n+1)) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun q => YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram p))

lemma mem_partitionPredecessors (n : ℕ) (p : Nat.Partition (n+1)) (q : Nat.Partition n) :
    q ∈ partitionPredecessors n p ↔ YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram p) := by
  simp only [partitionPredecessors,Finset.mem_filter,Finset.mem_univ,true_and]

lemma youngSpechtLabel_predecessor_finset (n : ℕ)
    (ih : ∀ q : Nat.Partition n,youngSpechtLabel q=q) (p : Nat.Partition (n+1)) :
    partitionPredecessors n (youngSpechtLabel p)=partitionPredecessors n p := by
  apply finitePermutation_finset_eq youngSpechtLabel (youngSpechtLabel_bijective (n+1)) (partitionPredecessors n) _ p
  intro r q hq
  apply (mem_partitionPredecessors n r q).mpr
  apply youngSpechtLabel_predecessor_inclusion n ih r q
  exact (mem_partitionPredecessors n (youngSpechtLabel r) q).mp hq

lemma youngSpechtLabel_predecessor_iff (n : ℕ)
    (ih : ∀ q : Nat.Partition n,youngSpechtLabel q=q) (p : Nat.Partition (n+1)) (q : Nat.Partition n) :
    YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram (youngSpechtLabel p)) ↔
      YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram p) := by
  rw [← mem_partitionPredecessors,youngSpechtLabel_predecessor_finset n ih,mem_partitionPredecessors]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLabelPredecessors
-- END Solutions.YoungLabelPredecessors

-- BEGIN Solutions.YoungCorners
section p2mFlat_Solutions_YoungCorners

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def IsYoungCorner (lam : YoungDiagram) (c : ℕ×ℕ) : Prop :=
  c ∈ lam.cells ∧ ∀ b ∈ lam.cells,c ≤ b → b=c

lemma young_corner_above (lam : YoungDiagram) (a : ℕ×ℕ) (ha : a ∈ lam.cells) :
    ∃ c,IsYoungCorner lam c ∧ a ≤ c := by
  let s := lam.cells.filter (fun b => a ≤ b)
  have hs : s.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,le_rfl⟩⟩
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image s (fun b : ℕ×ℕ => b.1+b.2) hs
  have hc' := Finset.mem_filter.mp hc
  refine ⟨c,⟨hc'.1,?_⟩,hc'.2⟩
  intro b hb hcb
  have hbs : b ∈ s := Finset.mem_filter.mpr ⟨hb,hc'.2.trans hcb⟩
  have hsum := hmax b hbs
  have hr := hcb.1
  have ht := hcb.2
  apply Prod.ext <;> omega

def eraseYoungCorner (lam : YoungDiagram) (c : ℕ×ℕ) (hc : IsYoungCorner lam c) : YoungDiagram where
  cells := lam.cells.erase c
  isLowerSet := by
    intro b a hab hb
    have hb' := Finset.mem_erase.mp hb
    apply Finset.mem_erase.mpr
    refine ⟨?_,lam.isLowerSet hab hb'.2⟩
    intro he
    subst a
    exact hb'.1 (hc.2 b hb'.2 hab)

lemma eraseYoungCorner_edge (lam : YoungDiagram) (c : ℕ×ℕ) (hc : IsYoungCorner lam c) :
    YoungEdge (eraseYoungCorner lam c hc) lam := by
  refine ⟨Finset.erase_subset c lam.cells,?_⟩
  have he : lam.cells \ (eraseYoungCorner lam c hc).cells={c} := by
    ext b
    change b ∈ lam.cells \ lam.cells.erase c ↔ b ∈ ({c} : Finset (ℕ×ℕ))
    by_cases hb : b=c
    · subst b;simp [hc.1]
    · simp [hb]
  rw [he,Finset.card_singleton]

lemma youngEdgeCorner_isCorner {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    IsYoungCorner lam (youngEdgeCorner h) := by
  refine ⟨(youngEdgeCorner_mem h).1,?_⟩
  intro b hb hle
  by_contra he
  have hbm : b ∈ mu.cells := by
    have hm : b ∈ insert (youngEdgeCorner h) mu.cells :=
      Eq.mp (congrArg (fun S : Finset (ℕ×ℕ) => b ∈ S) (youngEdge_insert h)) hb
    exact (Finset.mem_insert.mp hm).resolve_left he
  exact (youngEdgeCorner_mem h).2 (mu.isLowerSet hle hbm)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCorners
-- END Solutions.YoungCorners

-- BEGIN Solutions.YoungPredecessorGeometry
section p2mFlat_Solutions_YoungPredecessorGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma young_corner_eq_missing (lam mu : YoungDiagram)
    (hp : ∀ nu,YoungEdge nu lam → YoungEdge nu mu) (a : ℕ×ℕ)
    (ha : a ∈ lam.cells) (hna : a ∉ mu.cells) (c : ℕ×ℕ) (hc : IsYoungCorner lam c) : c=a := by
  by_contra hne
  apply hna
  have he := hp (eraseYoungCorner lam c hc) (eraseYoungCorner_edge lam c hc)
  apply he.1
  exact Finset.mem_erase.mpr ⟨Ne.symm hne,ha⟩

lemma young_missing_is_greatest (lam mu : YoungDiagram)
    (hp : ∀ nu,YoungEdge nu lam → YoungEdge nu mu) (a : ℕ×ℕ)
    (ha : a ∈ lam.cells) (hna : a ∉ mu.cells) :
    IsYoungCorner lam a ∧ (∀ c ∈ lam.cells,c ≤ a) ∧
      (∀ c ∈ lam.cells,c≠a → c ∈ mu.cells) := by
  have hca : IsYoungCorner lam a := by
    obtain ⟨c,hc,hac⟩ := young_corner_above lam a ha
    have he := young_corner_eq_missing lam mu hp a ha hna c hc
    exact he ▸ hc
  refine ⟨hca,?_,?_⟩
  · intro c hc
    obtain ⟨d,hd,hcd⟩ := young_corner_above lam c hc
    have he := young_corner_eq_missing lam mu hp a ha hna d hd
    exact he ▸ hcd
  · intro c hc hne
    have he := hp (eraseYoungCorner lam a hca) (eraseYoungCorner_edge lam a hca)
    exact he.1 (Finset.mem_erase.mpr ⟨hne,hc⟩)

lemma young_rectangle_card (lam : YoungDiagram) (a : ℕ×ℕ) (ha : a ∈ lam.cells)
    (hbound : ∀ c ∈ lam.cells,c ≤ a) : lam.cells.card=(a.1+1)*(a.2+1) := by
  have he : lam.cells=Finset.range (a.1+1) ×ˢ Finset.range (a.2+1) := by
    ext c
    simp only [Finset.mem_product,Finset.mem_range]
    constructor
    · intro hc
      have hr := (hbound c hc).1
      have ht := (hbound c hc).2
      exact ⟨by omega,by omega⟩
    · rintro ⟨hr,ht⟩
      apply lam.isLowerSet _ ha
      exact ⟨by omega,by omega⟩
  rw [he,Finset.card_product,Finset.card_range,Finset.card_range]

lemma young_two_point_geometry (lam mu : YoungDiagram) (a b : ℕ×ℕ)
    (ha : a ∈ lam.cells) (hb : b ∈ mu.cells) (hna : a ∉ mu.cells) (hnb : b ∉ lam.cells)
    (habound : ∀ c ∈ lam.cells,c ≤ a) (hbbound : ∀ c ∈ mu.cells,c ≤ b)
    (hdiffa : ∀ c ∈ lam.cells,c≠a → c ∈ mu.cells)
    (hdiffb : ∀ c ∈ mu.cells,c≠b → c ∈ lam.cells) (hrow : a.1 < b.1) :
    a=(0,1) ∧ b=(1,0) := by
  have hcol : b.2 < a.2 := by
    by_contra hh
    exact hna (mu.isLowerSet ⟨hrow.le,by omega⟩ hb)
  have ha0 : a.1=0 := by
    by_contra hh
    have hc : (0,a.2) ∈ lam.cells := lam.isLowerSet (show (0,a.2) ≤ a from ⟨Nat.zero_le _,le_rfl⟩) ha
    have hne : (0,a.2)≠a := by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.1) he;omega
    have he := (hbbound _ (hdiffa _ hc hne)).2
    change a.2 ≤ b.2 at he
    omega
  have hb0 : b.2=0 := by
    by_contra hh
    have hc : (b.1,0) ∈ mu.cells := mu.isLowerSet (show (b.1,0) ≤ b from ⟨le_rfl,Nat.zero_le _⟩) hb
    have hne : (b.1,0)≠b := by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.2) he;omega
    have he := (habound _ (hdiffb _ hc hne)).1
    change b.1 ≤ a.1 at he
    omega
  have ha1 : a.2=1 := by
    have hc : (0,a.2-1) ∈ lam.cells := lam.isLowerSet (show (0,a.2-1) ≤ a from ⟨Nat.zero_le _,Nat.sub_le _ _⟩) ha
    have hne : (0,a.2-1)≠a := by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.2) he;omega
    have he := (hbbound _ (hdiffa _ hc hne)).2
    change a.2-1 ≤ b.2 at he
    omega
  have hb1 : b.1=1 := by
    have hc : (b.1-1,0) ∈ mu.cells := mu.isLowerSet (show (b.1-1,0) ≤ b from ⟨Nat.sub_le _ _,Nat.zero_le _⟩) hb
    have hne : (b.1-1,0)≠b := by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.1) he;omega
    have he := (habound _ (hdiffb _ hc hne)).1
    change b.1-1 ≤ a.1 at he
    omega
  exact ⟨Prod.ext ha0 ha1,Prod.ext hb1 hb0⟩

lemma youngDiagram_eq_of_predecessors (lam mu : YoungDiagram) (hcard : lam.cells.card=mu.cells.card)
    (hn2 : lam.cells.card≠2) (hp : ∀ nu,YoungEdge nu lam ↔ YoungEdge nu mu) : lam=mu := by
  by_contra hne
  have hnsub : ¬lam.cells⊆mu.cells := by
    intro hsub
    apply hne
    apply YoungDiagram.ext
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hnsub' : ¬mu.cells⊆lam.cells := by
    intro hsub
    apply hne
    apply YoungDiagram.ext
    exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  obtain ⟨a,ha,hna⟩ := Finset.not_subset.mp hnsub
  obtain ⟨b,hb,hnb⟩ := Finset.not_subset.mp hnsub'
  obtain ⟨hca,habound,hdiffa⟩ := young_missing_is_greatest lam mu (fun nu => (hp nu).mp) a ha hna
  obtain ⟨hcb,hbbound,hdiffb⟩ := young_missing_is_greatest mu lam (fun nu => (hp nu).mpr) b hb hnb
  have hrowne : a.1≠b.1 := by
    intro he
    rcases le_total a.2 b.2 with hc|hc
    · exact hna (mu.isLowerSet ⟨he.le,hc⟩ hb)
    · exact hnb (lam.isLowerSet ⟨he.symm.le,hc⟩ ha)
  rcases lt_or_gt_of_ne hrowne with hr|hr
  · have he := (young_two_point_geometry lam mu a b ha hb hna hnb habound hbbound hdiffa hdiffb hr).1
    have hc := young_rectangle_card lam a ha habound
    rw [he] at hc
    exact hn2 (by norm_num at hc;exact hc)
  · have he := (young_two_point_geometry mu lam b a hb ha hnb hna hbbound habound hdiffb hdiffa hr).2
    have hc := young_rectangle_card lam a ha habound
    rw [he] at hc
    exact hn2 (by norm_num at hc;exact hc)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungPredecessorGeometry
-- END Solutions.YoungPredecessorGeometry

-- BEGIN Solutions.DiagramPartitions
section p2mFlat_Solutions_DiagramPartitions

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

def diagramPartitionAt (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) : Nat.Partition n where
  parts := lam.rowLens
  parts_pos := by
    intro i hi
    exact lam.pos_of_mem_rowLens i hi
  parts_sum := by
    rw [Multiset.sum_coe,← OAI.Saxl.card_eq_sum_rowLens]
    exact hn

lemma partitionDiagram_diagramPartitionAt (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) :
    OAI.Saxl.partitionDiagram (diagramPartitionAt lam n hn)=lam := by
  simp only [OAI.Saxl.partitionDiagram,diagramPartitionAt,Multiset.coe_sort,
    List.mergeSort_eq_self (· ≥ ·) lam.rowLens_sorted.pairwise]
  exact YoungDiagram.ofRowLens_to_rowLens_eq_self

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DiagramPartitions
-- END Solutions.DiagramPartitions

-- BEGIN Solutions.YoungCoordinateAction
section p2mFlat_Solutions_YoungCoordinateAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma basisPermutation_mulVec {a : Type} [Fintype a] [DecidableEq a] (p : a ≃ a) (x : a → ℂ) (U : a) :
    ((basisPermutationUnitary p : Op a)*ᵥx) U=x (p.symm U) := by
  simp only [Matrix.mulVec,dotProduct,basisPermutationUnitary_apply,← p.symm_apply_eq,
    ite_mul,one_mul,zero_mul]
  simp

lemma involutionReflectionMatrix_mulVec {a : Type} [Fintype a] [DecidableEq a]
    (p : a ≃ a) (c b : a → ℝ) (x : a → ℂ) (U : a) :
    (involutionReflectionMatrix p c b *ᵥ x) U=(c U:ℂ)*x U+(b U:ℂ)*x (p.symm U) := by
  simp only [involutionReflectionMatrix,Matrix.add_mulVec,← Matrix.mulVec_mulVec,Pi.add_apply,
    Matrix.mulVec_diagonal,basisPermutation_mulVec]

lemma youngEndToMatrix_mulVec (lam : YoungDiagram) (f : Module.End ℂ (V lam)) (x : V lam) :
    youngEndToMatrix lam f *ᵥ (fun U => x U)=(fun U => f x U) := by
  let e := Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)
  have he : Matrix.toLinAlgEquiv' (youngEndToMatrix lam f)=e.conjAlgEquiv ℂ f := by
    simp only [youngEndToMatrix,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]
    rfl
  have hx := congrArg (fun L : Module.End ℂ (SYT lam → ℂ) => L (e x)) he
  change youngEndToMatrix lam f *ᵥ (e x)=e (f (e.symm (e x))) at hx
  rw [e.symm_apply_apply] at hx
  exact hx

lemma sigma_coord {lam : YoungDiagram} (i : Adjacent lam.cells.card) (x : V lam) (T : SYT lam) :
    sigma lam i.val.val x T=(tableauCosine i T:ℂ)*x T+(tableauSine i T:ℂ)*x (tableauPartner i T) := by
  have he := congrFun (youngEndToMatrix_mulVec lam (sigma lam i.val.val) x) T
  rw [youngEndToMatrix_sigma] at he
  change (involutionReflectionMatrix (tableauPartnerEquiv i) (tableauCosine i) (tableauSine i) *ᵥ
    (fun U => x U)) T=_ at he
  rw [involutionReflectionMatrix_mulVec] at he
  exact he.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCoordinateAction
-- END Solutions.YoungCoordinateAction

-- BEGIN Solutions.SymmetricIntertwinerGeneration
section p2mFlat_Solutions_SymmetricIntertwinerGeneration

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26

lemma symmetricGroup_intertwines_of_adjacent {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (n : ℕ)
    (A : Representation ℂ (Equiv.Perm (Fin n)) V) (B : Representation ℂ (Equiv.Perm (Fin n)) W)
    (F : V →ₗ[ℂ] W)
    (hf : ∀ (i : Adjacent n) (x : V),F (A (adjacentPerm i) x)=B (adjacentPerm i) (F x))
    (g : Equiv.Perm (Fin n)) (x : V) : F (A g x)=B g (F x) := by
  let H : Submonoid (Equiv.Perm (Fin n)) :=
    {carrier := {g | ∀ x,F (A g x)=B g (F x)}
     one_mem' := by intro x;simp
     mul_mem' := by
      intro p q hp hq x
      simp only [Set.mem_setOf_eq,map_mul,Module.End.mul_apply] at *
      rw [hp,hq]}
  have htop : H=⊤ := by
    cases n with
    | zero =>
      apply top_unique
      intro g hg
      rw [show g=1 from Subsingleton.elim _ _]
      exact H.one_mem
    | succ n =>
      have hle : Submonoid.closure (Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ))≤H := by
        apply Submonoid.closure_le.mpr
        rintro g ⟨i,rfl⟩
        exact hf (plusAdjacent i)
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hle
      exact top_unique hle
  have hg : g ∈ H := by rw [htop];trivial
  exact hg x

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricIntertwinerGeneration
-- END Solutions.SymmetricIntertwinerGeneration

-- BEGIN Solutions.YoungRowDiagrams
section p2mFlat_Solutions_YoungRowDiagrams

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngDiagram_row_zero (lam : YoungDiagram) (hh : lam.colLen 0≤1) (c : ℕ×ℕ) (hc : c ∈ lam.cells) :
    c.1=0 := by
  have hm : (c.1,0) ∈ lam.cells := lam.isLowerSet (show (c.1,0) ≤ c from ⟨le_rfl,Nat.zero_le _⟩) hc
  have hl := YoungDiagram.mem_iff_lt_colLen.mp hm
  omega

lemma youngDiagram_eq_of_one_row (lam mu : YoungDiagram) (hl : lam.colLen 0≤1) (hm : mu.colLen 0≤1)
    (hcard : lam.cells.card=mu.cells.card) : lam=mu := by
  apply YoungDiagram.ext
  by_cases hsub : lam.cells⊆mu.cells
  · exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  · obtain ⟨a,ha,hna⟩ := Finset.not_subset.mp hsub
    have har := youngDiagram_row_zero lam hl a ha
    have hback : mu.cells⊆lam.cells := by
      intro b hb
      have hbr := youngDiagram_row_zero mu hm b hb
      rcases le_total b.2 a.2 with hcol|hcol
      · exact lam.isLowerSet ⟨by rw [hbr,har],hcol⟩ ha
      · exact False.elim (hna (mu.isLowerSet ⟨by rw [har,hbr],hcol⟩ hb))
    exact (Finset.eq_of_subset_of_card_le hback hcard.le).symm

lemma young_one_row_sigma (lam : YoungDiagram) (hh : lam.colLen 0≤1)
    (i : Adjacent lam.cells.card) (x : V lam) : sigma lam i.val.val x=x := by
  ext T
  have h0 := youngDiagram_row_zero lam hh (T.val.val i.val) ((tableauCellsFunction T i.val).property)
  have h1 := youngDiagram_row_zero lam hh (T.val.val (nextPosition i)) ((tableauCellsFunction T (nextPosition i)).property)
  have hr : (T.val.val i.val).1=(T.val.val (nextPosition i)).1 := h0.trans h1.symm
  have hc : tableauCosine i T=1 := by
    simp only [tableauCosine,tableauContentDifference,tableau_adjacent_row_content T.val i hr,Int.cast_one,inv_one]
  have hb : tableauSine i T=0 := tableauSine_of_not_canSwap i T (by intro h;exact h.1 hr)
  rw [sigma_coord,hc,hb,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero]

def youngRowFunctional (lam : YoungDiagram) (n : ℕ) : V lam →ₗ[ℂ] OAI.Saxl.WordSpace n 1 where
  toFun x := fun _ => x (rowStandardTableau lam)
  map_add' x y := rfl
  map_smul' z x := rfl

lemma young_one_row_word_intertwines (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n)
    (hh : lam.colLen 0≤1) (g : Equiv.Perm (Fin n)) (x : V lam) :
    youngRowFunctional lam n (youngRepresentationAt lam n hn g x)=
      OAI.Saxl.wordRep n 1 g (youngRowFunctional lam n x) := by
  apply symmetricGroup_intertwines_of_adjacent n (youngRepresentationAt lam n hn) (OAI.Saxl.wordRep n 1)
    (youngRowFunctional lam n) _ g x
  intro i y
  rw [youngRepresentationAt_adjacent]
  have he := young_one_row_sigma lam hh (castAdjacent hn.symm i) y
  change sigma lam i.val.val y=y at he
  rw [he]
  rfl

def youngRowWordIntertwiner (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) (hh : lam.colLen 0≤1) :
    Representation.IntertwiningMap (youngRepresentationAt lam n hn) (OAI.Saxl.wordRep n 1) :=
  {toLinearMap := youngRowFunctional lam n
   isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact young_one_row_word_intertwines lam n hn hh g x}

lemma youngRowWordIntertwiner_ne_zero (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) (hh : lam.colLen 0≤1) :
    youngRowWordIntertwiner lam n hn hh≠0 := by
  intro he
  have hz := congrArg (fun f : Representation.IntertwiningMap (youngRepresentationAt lam n hn)
      (OAI.Saxl.wordRep n 1) => f (vT (rowStandardTableau lam)) (fun _ => 0)) he
  change vT (rowStandardTableau lam) (rowStandardTableau lam)=0 at hz
  have h10 : (1:ℂ)=0 := by simpa only [vT,Finsupp.single_eq_same] using hz
  exact one_ne_zero h10

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRowDiagrams
-- END Solutions.YoungRowDiagrams

-- BEGIN Solutions.YoungRowLabel
section p2mFlat_Solutions_YoungRowLabel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngSpechtLabel_one_row {n : ℕ} (p : Nat.Partition n)
    (hp : (OAI.Saxl.partitionDiagram p).colLen 0≤1) : youngSpechtLabel p=p := by
  let lam := OAI.Saxl.partitionDiagram p
  let hn := OAI.Saxl.partitionDiagram_card p
  let F := youngRowWordIntertwiner lam n hn hp
  have hF := youngRowWordIntertwiner_ne_zero lam n hn hp
  let G := F.comp (youngSpechtEquiv p).symm.toIntertwiningMap
  have hG : G≠0 := intertwiner_precompose_equiv_ne_zero F hF (youngSpechtEquiv p).symm
  have hh := OAI.Saxl.specht_rows_of_hom (OAI.Saxl.partitionTableau (youngSpechtLabel p)) G hG
  apply partitionDiagram_injective
  exact youngDiagram_eq_of_one_row _ _ hh hp
    ((OAI.Saxl.partitionDiagram_card _).trans (OAI.Saxl.partitionDiagram_card p).symm)

lemma indiscrete_diagram_one_row (n : ℕ) (hn : n≠0) :
    (OAI.Saxl.partitionDiagram (Nat.Partition.indiscrete n)).colLen 0≤1 := by
  have he : (OAI.Saxl.partitionDiagram (Nat.Partition.indiscrete n)).rowLens=[n] := by
    rw [OAI.Saxl.partitionDiagram_rowLens,Nat.Partition.indiscrete_parts hn]
    exact Multiset.sort_singleton _ _
  have hl := congrArg List.length he
  simpa only [YoungDiagram.length_rowLens,List.length_singleton] using hl.le

lemma youngSpechtLabel_indiscrete (n : ℕ) :
    youngSpechtLabel (Nat.Partition.indiscrete n)=Nat.Partition.indiscrete n := by
  by_cases hn : n=0
  · subst n;exact Subsingleton.elim _ _
  · exact youngSpechtLabel_one_row _ (indiscrete_diagram_one_row n hn)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRowLabel
-- END Solutions.YoungRowLabel

-- BEGIN Solutions.FinitePermutationTwo
section p2mFlat_Solutions_FinitePermutationTwo

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma finitePermutation_eq_id_of_card_le_two {a : Type*} [Fintype a]
    (hc : Fintype.card a≤2) (f : a → a) (hf : Function.Injective f) (z : a) (hz : f z=z) :
    ∀ x,f x=x := by
  classical
  intro x
  by_cases hx : x=z
  · subst x;exact hz
  by_contra hne
  have hfz : f x≠z := by
    intro he
    exact hx (hf (he.trans hz.symm))
  have hs : ({z,x,f x} : Finset a).card=3 := by
    simp [Ne.symm hx,Ne.symm hfz,Ne.symm hne]
  have hh : ({z,x,f x} : Finset a).card≤Fintype.card a := Finset.card_le_univ _
  omega

lemma partition_two_card_le : Fintype.card (Nat.Partition 2)≤2 := by
  have he := Fintype.card_le_of_surjective (Nat.Partition.ofComposition 2) Nat.Partition.ofComposition_surj
  rw [composition_card] at he
  exact he

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FinitePermutationTwo
-- END Solutions.FinitePermutationTwo

-- BEGIN Solutions.YoungLabelAlignment
section p2mFlat_Solutions_YoungLabelAlignment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngSpechtLabel_all_predecessors (n : ℕ)
    (ih : ∀ q : Nat.Partition n,youngSpechtLabel q=q) (p : Nat.Partition (n+1)) (nu : YoungDiagram) :
    YoungEdge nu (OAI.Saxl.partitionDiagram (youngSpechtLabel p)) ↔ YoungEdge nu (OAI.Saxl.partitionDiagram p) := by
  constructor
  · intro h
    have hn : nu.cells.card=n := by
      have he := youngEdge_card h
      have hc : (OAI.Saxl.partitionDiagram (youngSpechtLabel p)).cells.card=n+1 :=
        OAI.Saxl.partitionDiagram_card (youngSpechtLabel p)
      omega
    let q := diagramPartitionAt nu n hn
    have hq : OAI.Saxl.partitionDiagram q=nu := partitionDiagram_diagramPartitionAt nu n hn
    have he := youngSpechtLabel_predecessor_iff n ih p q
    rw [hq] at he
    exact he.mp h
  · intro h
    have hn : nu.cells.card=n := by
      have he := youngEdge_card h
      have hc : (OAI.Saxl.partitionDiagram p).cells.card=n+1 := OAI.Saxl.partitionDiagram_card p
      omega
    let q := diagramPartitionAt nu n hn
    have hq : OAI.Saxl.partitionDiagram q=nu := partitionDiagram_diagramPartitionAt nu n hn
    have he := youngSpechtLabel_predecessor_iff n ih p q
    rw [hq] at he
    exact he.mpr h

lemma youngSpechtLabel_eq_of_previous (n : ℕ)
    (ih : ∀ q : Nat.Partition n,youngSpechtLabel q=q) (hn2 : n+1≠2) (p : Nat.Partition (n+1)) :
    youngSpechtLabel p=p := by
  apply partitionDiagram_injective
  apply youngDiagram_eq_of_predecessors
  · exact (OAI.Saxl.partitionDiagram_card _).trans (OAI.Saxl.partitionDiagram_card p).symm
  · simpa only [OAI.Saxl.partitionDiagram_card] using hn2
  · exact youngSpechtLabel_all_predecessors n ih p

lemma youngSpechtLabel_two (p : Nat.Partition 2) : youngSpechtLabel p=p :=
  finitePermutation_eq_id_of_card_le_two partition_two_card_le youngSpechtLabel youngSpechtLabel_injective
    (Nat.Partition.indiscrete 2) (youngSpechtLabel_indiscrete 2) p

lemma youngSpechtLabel_eq (n : ℕ) : ∀ p : Nat.Partition n,youngSpechtLabel p=p := by
  induction n with
  | zero => intro p;exact Subsingleton.elim _ _
  | succ n ih =>
    intro p
    by_cases hn : n+1=2
    · have hn' : n=1 := by omega
      subst n
      exact youngSpechtLabel_two p
    · exact youngSpechtLabel_eq_of_previous n ih hn p

def youngSpechtEquivSameShape {n : ℕ} (p : Nat.Partition n) :
    (partitionYoungRep p).Equiv (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau p)) :=
  Eq.ndrec (motive := fun q : Nat.Partition n =>
    Representation.Equiv (partitionYoungRep p) (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau q)))
    (youngSpechtEquiv p) (youngSpechtLabel_eq n p)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLabelAlignment
-- END Solutions.YoungLabelAlignment

-- BEGIN Solutions.YoungSpechtAllShapes
section p2mFlat_Solutions_YoungSpechtAllShapes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel

open GTAlternating.Bases

def youngSpechtAnyEquiv (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) (t : OAI.Saxl.Tableau n lam) :
    Representation.Equiv (youngRepresentationAt lam n hn) (OAI.Saxl.spechtRep t) := by
  let p := diagramPartitionAt lam n hn
  have E : ∀ (h : (OAI.Saxl.partitionDiagram p).cells.card=n)
      (s : OAI.Saxl.Tableau n (OAI.Saxl.partitionDiagram p)),
      Representation.Equiv (youngRepresentationAt (OAI.Saxl.partitionDiagram p) n h) (OAI.Saxl.spechtRep s) := by
    intro h s
    exact (youngSpechtEquivSameShape p).trans (saxl_spechtTableauEquiv (OAI.Saxl.partitionTableau p) s)
  have E' := Eq.ndrec (motive := fun D : YoungDiagram =>
    ∀ (h : D.cells.card=n) (s : OAI.Saxl.Tableau n D),
      Representation.Equiv (youngRepresentationAt D n h) (OAI.Saxl.spechtRep s)) E
        (partitionDiagram_diagramPartitionAt lam n hn)
  exact E' hn t

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungSpechtAllShapes
-- END Solutions.YoungSpechtAllShapes

-- BEGIN Solutions.QuantumSpechtYoung
section p2mFlat_Solutions_QuantumSpechtYoung

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open GTAlternating.Bases

def quantumSpechtYoungEquiv {n : ℕ} (lam : Shape n) :
    Representation.Equiv (quantumSpechtRep lam) (youngRepresentationAt lam.val n lam.property.1) :=
  (quantumSpechtSaxlEquiv lam).trans
    (youngSpechtAnyEquiv lam.val n lam.property.1 (quantumSpechtTableau lam)).symm

lemma spechtDim_eq_card_standardTableaux {n : ℕ} (lam : Shape n) :
    spechtDim lam=Fintype.card (SYT lam.val) := by
  change Module.finrank ℂ (QAlgorithms.Schur.spechtSpace lam)=_
  rw [(quantumSpechtYoungEquiv lam).toLinearEquiv.finrank_eq]
  exact Module.finrank_finsupp_self ℂ

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_QuantumSpechtYoung
-- END Solutions.QuantumSpechtYoung

-- BEGIN Solutions.YoungHookDimension
section p2mFlat_Solutions_YoungHookDimension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev HookTableaux (lam : YoungDiagram) :=
  {t : Fin lam.card → {c : ℕ×ℕ // c∈lam.cells} //
    QAlgorithms.Papers.Independent.Dependency50.P31.IsTableau lam (fun i => (t i).val)}

lemma hookTableau_index_le (lam : YoungDiagram) (T : HookTableaux lam) (i j : Fin lam.card)
    (h : (T.val i).val ≤ (T.val j).val) : i ≤ j := by
  let c : ℕ×ℕ := ((T.val i).val.1,(T.val j).val.2)
  have hc : c∈lam.cells := lam.isLowerSet (show c ≤ (T.val j).val from ⟨h.1,le_rfl⟩) (T.val j).property
  have himage := T.property.2.1
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (himage.symm ▸ hc)
  have hik : i ≤ k := by
    rcases lt_or_eq_of_le h.2 with hil|hie
    · apply le_of_lt
      apply T.property.2.2.1 i k
      · exact (congrArg (fun p : ℕ×ℕ => p.1) he).symm
      · simpa only [he] using hil
    · have hit : (T.val i).val=(T.val k).val := by
        rw [he]
        exact Prod.ext rfl hie
      exact le_of_eq (T.property.1 hit)
  have hkj : k ≤ j := by
    rcases lt_or_eq_of_le h.1 with hkj|hke
    · apply le_of_lt
      apply T.property.2.2.2 k j
      · have hcoord : (T.val k).val.2=c.2 := congrArg (fun p : ℕ×ℕ => p.2) he
        exact hcoord
      · simpa only [he] using hkj
    · have hkt : (T.val k).val=(T.val j).val := by
        rw [he]
        exact Prod.ext hke rfl
      exact le_of_eq (T.property.1 hkt)
  exact hik.trans hkj

def hookToYoungTableau (lam : YoungDiagram) (T : HookTableaux lam) : YoungTableau lam.cells.card :=
  ⟨fun i => (T.val i).val,T.property.1,by
    intro m hm b a hab hb
    obtain ⟨i,hi,he⟩ := hb
    change (T.val i).val=b at he
    have ha : a∈lam.cells := lam.isLowerSet hab (he ▸ (T.val i).property)
    obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp (T.property.2.1.symm ▸ ha)
    refine ⟨j,?_,hja⟩
    have hji := hookTableau_index_le lam T j i (by rw [hja,he];exact hab)
    exact lt_of_le_of_lt hji hi⟩

def hookToSYT (lam : YoungDiagram) (T : HookTableaux lam) : SYT lam :=
  ⟨hookToYoungTableau lam T,by apply YoungDiagram.ext;exact T.property.2.1⟩

def sytToHook (lam : YoungDiagram) (T : SYT lam) : HookTableaux lam :=
  ⟨tableauCellsFunction T,by
    refine ⟨T.val.property.1,?_,?_,?_⟩
    · exact congrArg YoungDiagram.cells T.property
    · intro i j hr hc
      apply tableau_box_lt_index T.val i j
      have hgrid : T.val.val i ≤ T.val.val j := ⟨hr.le,hc.le⟩
      apply lt_of_le_of_ne hgrid
      intro he
      exact (ne_of_lt hc) (congrArg Prod.snd he)
    · intro i j hc hr
      apply tableau_box_lt_index T.val i j
      have hgrid : T.val.val i ≤ T.val.val j := ⟨hr.le,hc.le⟩
      apply lt_of_le_of_ne hgrid
      intro he
      exact (ne_of_lt hr) (congrArg Prod.fst he)⟩

def hookTableauxEquiv (lam : YoungDiagram) : HookTableaux lam ≃ SYT lam where
  toFun := hookToSYT lam
  invFun := sytToHook lam
  left_inv T := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl
  right_inv T := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

def naturalHookProduct (lam : YoungDiagram) : ℕ :=
  ∏ z ∈ lam.cells,QAlgorithms.Papers.Independent.Next46.P26.hook lam z

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungHookDimension
-- END Solutions.YoungHookDimension

-- BEGIN Solutions.Toffoli
section p2mFlat_Solutions_Toffoli

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def threeWireEquiv : Bits 3 ≃ Bool×(Bool×Bool) where
  toFun x := (x 2,(x 0,x 1))
  invFun p := ![p.2.1,p.2.2,p.1]
  left_inv x := by funext i;fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨t,a,b⟩;rfl

def xorControlEquiv : (Bool×Bool) ≃ (Bool×Bool) where
  toFun p := (p.1,Bool.xor p.1 p.2)
  invFun p := (p.1,Bool.xor p.1 p.2)
  left_inv p := by rcases p with ⟨a,b⟩;cases a <;> cases b <;> rfl
  right_inv p := by rcases p with ⟨a,b⟩;cases a <;> cases b <;> rfl

def xorControls : Op (Bool×(Bool×Bool)) :=
  basisPermutationUnitary (Equiv.prodCongr (Equiv.refl Bool) xorControlEquiv)

lemma xorControls_selfAdjoint : xorControlsᴴ=xorControls := by
  rw [xorControls,basisPermutation_conjTranspose]
  rfl

lemma reindex_controlled_first (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.reindex threeWireEquiv threeWireEquiv (gateMatrix (.two 0 2 (by decide) (controlledUnitary U))) =
      Matrix.blockDiagonal (fun c : Bool×Bool => if c.1 then (U : Op Bool) else 1) := by
  ext p q
  rcases p with ⟨x,a,b⟩
  rcases q with ⟨y,a',b'⟩
  cases a <;> cases b <;> cases a' <;> cases b'
  <;> simp [Matrix.reindex_apply,Matrix.submatrix_apply,threeWireEquiv,gateMatrix,
    controlledUnitary,controlledMatrix,Matrix.blockDiagonal_apply,Fin.forall_fin_succ,Matrix.one_apply]

lemma reindex_controlled_second (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.reindex threeWireEquiv threeWireEquiv (gateMatrix (.two 1 2 (by decide) (controlledUnitary U))) =
      Matrix.blockDiagonal (fun c : Bool×Bool => if c.2 then (U : Op Bool) else 1) := by
  ext p q
  rcases p with ⟨x,a,b⟩
  rcases q with ⟨y,a',b'⟩
  cases a <;> cases b <;> cases a' <;> cases b'
  <;> simp [Matrix.reindex_apply,Matrix.submatrix_apply,threeWireEquiv,gateMatrix,
    controlledUnitary,controlledMatrix,Matrix.blockDiagonal_apply,Fin.forall_fin_succ,Matrix.one_apply]

lemma reindex_cnot_controls :
    Matrix.reindex threeWireEquiv threeWireEquiv (gateMatrix (.two 0 1 (by decide) cnotUnitary)) =
      xorControls := by
  ext p q
  rcases p with ⟨x,a,b⟩
  rcases q with ⟨y,a',b'⟩
  cases a <;> cases b <;> cases a' <;> cases b'
  <;> simp [Matrix.reindex_apply,Matrix.submatrix_apply,threeWireEquiv,gateMatrix,cnotUnitary_apply,
    xorControls,basisPermutationUnitary_apply,xorControlEquiv,Fin.forall_fin_succ,Prod.ext_iff,ite_and]

lemma xorControls_block (F : Bool×Bool → Op Bool) :
    xorControls*Matrix.blockDiagonal F*xorControls =
      Matrix.blockDiagonal (fun c => F (xorControlEquiv c)) := by
  have h := blockDiagonal_basisPermutation xorControlEquiv F
  change xorControls*Matrix.blockDiagonal F*xorControlsᴴ = _ at h
  rw [xorControls_selfAdjoint] at h
  exact h

/-  The standard five-two-qubit-gate Toffoli construction. -/
def toffoliCircuit : Circuit 3 3 where
  wires := 3
  input_fits := le_rfl
  output := Function.Embedding.refl _
  gates := [
    .two 1 2 (by decide) (controlledUnitary sqrtNotUnitary),
    .two 0 1 (by decide) cnotUnitary,
    .two 1 2 (by decide) (controlledUnitary (star sqrtNotUnitary)),
    .two 0 1 (by decide) cnotUnitary,
    .two 0 2 (by decide) (controlledUnitary sqrtNotUnitary)]

lemma toffoliCircuit_blocks :
    Matrix.reindex threeWireEquiv threeWireEquiv (circuitUnitary toffoliCircuit) =
      Matrix.blockDiagonal (fun c : Bool×Bool => if c.1 && c.2 then (notUnitary : Op Bool) else 1) := by
  let F₁ : Bool×Bool → Op Bool := fun c => if c.1 then (sqrtNotUnitary : Op Bool) else 1
  let F₂ : Bool×Bool → Op Bool := fun c => if c.2 then (sqrtNotUnitary : Op Bool) else 1
  let F₂' : Bool×Bool → Op Bool := fun c => if c.2 then (star sqrtNotUnitary : Matrix.unitaryGroup Bool ℂ) else 1
  have hreg : Matrix.reindex threeWireEquiv threeWireEquiv (circuitUnitary toffoliCircuit) =
      Matrix.blockDiagonal F₁ * xorControls * Matrix.blockDiagonal F₂' * xorControls * Matrix.blockDiagonal F₂ := by
    dsimp only [circuitUnitary,toffoliCircuit]
    change Matrix.reindex threeWireEquiv threeWireEquiv
      (gateMatrix (w:=3) (.two 0 2 (by decide) (controlledUnitary sqrtNotUnitary)) *
        (gateMatrix (w:=3) (.two 0 1 (by decide) cnotUnitary) *
          (gateMatrix (w:=3) (.two 1 2 (by decide) (controlledUnitary (star sqrtNotUnitary))) *
            (gateMatrix (w:=3) (.two 0 1 (by decide) cnotUnitary) *
              (gateMatrix (w:=3) (.two 1 2 (by decide) (controlledUnitary sqrtNotUnitary)) *
                (1 : Op (Bits 3))))))) = _
    have hm (A B : Op (Bits 3)) : Matrix.reindex threeWireEquiv threeWireEquiv (A*B) =
        Matrix.reindex threeWireEquiv threeWireEquiv A * Matrix.reindex threeWireEquiv threeWireEquiv B :=
      (reindex_mul threeWireEquiv threeWireEquiv threeWireEquiv A B).symm
    simp only [Matrix.mul_one,hm,reindex_controlled_first,reindex_controlled_second,reindex_cnot_controls]
    simp only [F₁,F₂,F₂',Matrix.mul_assoc]

  rw [hreg]
  calc
    _ = Matrix.blockDiagonal F₁ * (xorControls * Matrix.blockDiagonal F₂' * xorControls) *
        Matrix.blockDiagonal F₂ := by simp only [Matrix.mul_assoc]
    _ = Matrix.blockDiagonal F₁ * Matrix.blockDiagonal (fun c => F₂' (xorControlEquiv c)) *
        Matrix.blockDiagonal F₂ := by rw [xorControls_block]
    _ = Matrix.blockDiagonal (fun c => F₁ c * F₂' (xorControlEquiv c) * F₂ c) := by
      rw [← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
    _ = _ := by
      congr 1
      funext c
      rcases c with ⟨a,b⟩
      have hco := mul_eq_one_comm.mp sqrtNotMatrix_unitary
      cases a <;> cases b
      <;> simp [F₁,F₂,F₂',xorControlEquiv,sqrtNotUnitary,Unitary.coe_star,
        Matrix.star_eq_conjTranspose,sqrtNotMatrix_unitary,hco,sqrtNotMatrix_square]

def toffoliTargetEquiv : (Bool×(Bool×Bool)) ≃ (Bool×(Bool×Bool)) where
  toFun p := (Bool.xor (p.2.1 && p.2.2) p.1,p.2)
  invFun p := (Bool.xor (p.2.1 && p.2.2) p.1,p.2)
  left_inv p := by rcases p with ⟨t,a,b⟩;cases t <;> cases a <;> cases b <;> rfl
  right_inv p := by rcases p with ⟨t,a,b⟩;cases t <;> cases a <;> cases b <;> rfl

def toffoliBitsEquiv : Bits 3 ≃ Bits 3 :=
  (threeWireEquiv.trans toffoliTargetEquiv).trans threeWireEquiv.symm

lemma toffoliPermutation_blocks :
    Matrix.reindex threeWireEquiv threeWireEquiv (basisPermutationUnitary toffoliBitsEquiv : Op (Bits 3)) =
      Matrix.blockDiagonal (fun c : Bool×Bool => if c.1 && c.2 then (notUnitary : Op Bool) else 1) := by
  ext p q
  rcases p with ⟨x,a,b⟩
  rcases q with ⟨y,a',b'⟩
  cases a <;> cases b <;> cases a' <;> cases b' <;> cases x <;> cases y
  <;> simp [Matrix.reindex_apply,Matrix.submatrix_apply,basisPermutationUnitary_apply,
    toffoliBitsEquiv,threeWireEquiv,toffoliTargetEquiv,Matrix.blockDiagonal_apply,
    notUnitary_apply,Matrix.one_apply]

lemma toffoliCircuit_unitary : circuitUnitary toffoliCircuit =
    (basisPermutationUnitary toffoliBitsEquiv : Op (Bits 3)) := by
  apply (reindexStarAlgEquiv threeWireEquiv).injective
  change Matrix.reindex threeWireEquiv threeWireEquiv (circuitUnitary toffoliCircuit) =
    Matrix.reindex threeWireEquiv threeWireEquiv (basisPermutationUnitary toffoliBitsEquiv : Op (Bits 3))
  rw [toffoliCircuit_blocks,toffoliPermutation_blocks]

lemma toffoliBitsEquiv_apply (x : Bits 3) :
    toffoliBitsEquiv x = ![x 0,x 1,Bool.xor (x 0 && x 1) (x 2)] := rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_Toffoli
-- END Solutions.Toffoli

-- BEGIN Solutions.ClassicalWireLifting
section p2mFlat_Solutions_ClassicalWireLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def liftWireEquiv {w v : ℕ} (e : Fin w ↪ Fin v) (p : Bits w ≃ Bits w) : Bits v ≃ Bits v :=
  ((splitSelected e).trans (Equiv.prodCongr p (Equiv.refl (Unselected e → Bool)))).trans (splitSelected e).symm

lemma splitSelected_liftWireEquiv {w v : ℕ} (e : Fin w ↪ Fin v) (p : Bits w ≃ Bits w) (x : Bits v) :
    splitSelected e (liftWireEquiv e p x) = (p ((splitSelected e x).1),(splitSelected e x).2) := by
  simp only [liftWireEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Equiv.apply_symm_apply]
  rfl

lemma liftWireEquiv_selected {w v : ℕ} (e : Fin w ↪ Fin v) (p : Bits w ≃ Bits w)
    (x : Bits v) (i : Fin w) : liftWireEquiv e p x (e i) = p (fun j => x (e j)) i := by
  exact congrFun (congrArg Prod.fst (splitSelected_liftWireEquiv e p x)) i

lemma liftWireEquiv_unselected {w v : ℕ} (e : Fin w ↪ Fin v) (p : Bits w ≃ Bits w)
    (x : Bits v) (i : Unselected e) : liftWireEquiv e p x i.val=x i.val := by
  exact congrFun (congrArg Prod.snd (splitSelected_liftWireEquiv e p x)) i

lemma liftWireMatrix_permutation {w v : ℕ} (e : Fin w ↪ Fin v) (p : Bits w ≃ Bits w) :
    liftWireMatrix e (basisPermutationUnitary p : Op (Bits w)) =
      (basisPermutationUnitary (liftWireEquiv e p) : Op (Bits v)) := by
  ext x y
  rw [liftWireMatrix_apply,basisPermutationUnitary_apply,basisPermutationUnitary_apply]
  have he : x=liftWireEquiv e p y ↔
      (fun i => x (e i))=p (fun i => y (e i)) ∧
      (fun i : Unselected e => x i.val)=(fun i : Unselected e => y i.val) := by
    rw [← (splitSelected e).injective.eq_iff,splitSelected_liftWireEquiv,Prod.ext_iff]
    rfl
  simp only [he]
  split_ifs <;> simp_all

lemma liftedToffoli_unitary {w : ℕ} (e : Fin 3 ↪ Fin w) :
    (toffoliCircuit.gates.map (mapGate e)).foldl (fun U g => gateMatrix g*U) 1 =
      (basisPermutationUnitary (liftWireEquiv e toffoliBitsEquiv) : Op (Bits w)) := by
  rw [foldl_mapGate_one]
  change liftWireMatrix e (circuitUnitary toffoliCircuit) = _
  rw [toffoliCircuit_unitary,liftWireMatrix_permutation]

lemma liftedToffoli_gates_length {w : ℕ} (e : Fin 3 ↪ Fin w) :
    (toffoliCircuit.gates.map (mapGate e)).length=5 := by rw [List.length_map];rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ClassicalWireLifting
-- END Solutions.ClassicalWireLifting

-- BEGIN Solutions.ClosedCircuits
section p2mFlat_Solutions_ClosedCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev gateListCircuit {w : ℕ} (gs : List (Gate w)) : Circuit w w where
  wires := w
  input_fits := le_rfl
  output := Function.Embedding.refl _
  gates := gs

lemma gateListCircuit_input {w : ℕ} (gs : List (Gate w)) :
    inputEmbedding (gateListCircuit gs)=(1 : Op (Bits w)) := by
  ext x y
  change (if (∀ i : Fin w,x i=y i) ∧ (∀ i : Fin w,w ≤ i.val → x i=false) then (1:ℂ) else 0) =
    (1 : Op (Bits w)) x y
  have hn (i : Fin w) : ¬ (w ≤ i.val) := Nat.not_le.mpr i.isLt
  simp [hn,Matrix.one_apply,← funext_iff]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ClosedCircuits
-- END Solutions.ClosedCircuits

-- BEGIN Solutions.ReversibleBoolean
section p2mFlat_Solutions_ReversibleBoolean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma bool_xor_cancel_left (a b : Bool) : Bool.xor a (Bool.xor a b)=b := by
  cases a <;> cases b <;> rfl

def notWireEquiv {w : ℕ} (t : Fin w) : Bits w ≃ Bits w where
  toFun x := Function.update x t (!x t)
  invFun x := Function.update x t (!x t)
  left_inv x := by funext i;by_cases hi : i=t <;> simp [Function.update,hi]
  right_inv x := by funext i;by_cases hi : i=t <;> simp [Function.update,hi]

def xorWireEquiv {w : ℕ} (a t : Fin w) (hat : a ≠ t) : Bits w ≃ Bits w where
  toFun x := Function.update x t (Bool.xor (x a) (x t))
  invFun x := Function.update x t (Bool.xor (x a) (x t))
  left_inv x := by
    funext i
    by_cases hi : i=t
    · subst i;simp [Function.update,hat,bool_xor_cancel_left]
    · simp [Function.update,hi]
  right_inv x := by
    funext i
    by_cases hi : i=t
    · subst i;simp [Function.update,hat,bool_xor_cancel_left]
    · simp [Function.update,hi]

def andXorWireEquiv {w : ℕ} (a b t : Fin w) (hat : a ≠ t) (hbt : b ≠ t) : Bits w ≃ Bits w where
  toFun x := Function.update x t (Bool.xor (x a && x b) (x t))
  invFun x := Function.update x t (Bool.xor (x a && x b) (x t))
  left_inv x := by
    funext i
    by_cases hi : i=t
    · subst i;simp [Function.update,hat,hbt,bool_xor_cancel_left]
    · simp [Function.update,hi]
  right_inv x := by
    funext i
    by_cases hi : i=t
    · subst i;simp [Function.update,hat,hbt,bool_xor_cancel_left]
    · simp [Function.update,hi]

lemma gateMatrix_not {w : ℕ} (t : Fin w) :
    gateMatrix (.one t notUnitary)=(basisPermutationUnitary (notWireEquiv t) : Op (Bits w)) := by
  ext x y
  have he : x=notWireEquiv t y ↔ (∀ s,s≠t → x s=y s) ∧ x t=(!y t) := by
    constructor
    · rintro rfl
      constructor
      · intro s hs;simp [notWireEquiv,Function.update,hs]
      · simp [notWireEquiv,Function.update]
    · rintro ⟨hrest,ht⟩
      funext s
      by_cases hs : s=t
      · subst s;simpa [notWireEquiv,Function.update] using ht
      · simpa [notWireEquiv,Function.update,hs] using hrest s hs
  simp only [gateMatrix,notUnitary_apply,basisPermutationUnitary_apply,he,ite_and]

lemma gateMatrix_cnot {w : ℕ} (a t : Fin w) (hat : a≠t) :
    gateMatrix (.two a t hat cnotUnitary)=
      (basisPermutationUnitary (xorWireEquiv a t hat) : Op (Bits w)) := by
  ext x y
  have he : x=xorWireEquiv a t hat y ↔
      (∀ s,s≠a → s≠t → x s=y s) ∧ (x a=y a ∧ x t=Bool.xor (y a) (y t)) := by
    constructor
    · rintro rfl
      constructor
      · intro s hsa hst;simp [xorWireEquiv,Function.update,hst]
      · constructor <;> simp [xorWireEquiv,Function.update,hat]
    · rintro ⟨hrest,ha,ht⟩
      funext s
      by_cases hs : s=t
      · subst s;simpa [xorWireEquiv,Function.update] using ht
      · by_cases hsa : s=a
        · subst s;simpa [xorWireEquiv,Function.update,hat] using ha
        · simpa [xorWireEquiv,Function.update,hs] using hrest s hsa hs
  simp only [gateMatrix,cnotUnitary_apply,basisPermutationUnitary_apply,he,Prod.mk.injEq,ite_and]

def threeWireEmbedding {w : ℕ} (a b t : Fin w) (hab : a≠b) (hat : a≠t) (hbt : b≠t) : Fin 3 ↪ Fin w where
  toFun := ![a,b,t]
  inj' i j h := by fin_cases i <;> fin_cases j <;> simp_all

lemma liftedToffoli_equiv {w : ℕ} (a b t : Fin w) (hab : a≠b) (hat : a≠t) (hbt : b≠t) :
    liftWireEquiv (threeWireEmbedding a b t hab hat hbt) toffoliBitsEquiv =
      andXorWireEquiv a b t hat hbt := by
  let e := threeWireEmbedding a b t hab hat hbt
  apply Equiv.ext
  intro x
  have ha : liftWireEquiv e toffoliBitsEquiv x a=x a := by
    have h := liftWireEquiv_selected e toffoliBitsEquiv x (0:Fin 3)
    simpa [e,threeWireEmbedding,toffoliBitsEquiv_apply] using h
  have hb : liftWireEquiv e toffoliBitsEquiv x b=x b := by
    have h := liftWireEquiv_selected e toffoliBitsEquiv x (1:Fin 3)
    simpa [e,threeWireEmbedding,toffoliBitsEquiv_apply] using h
  have ht : liftWireEquiv e toffoliBitsEquiv x t=Bool.xor (x a && x b) (x t) := by
    have h := liftWireEquiv_selected e toffoliBitsEquiv x (2:Fin 3)
    simpa [e,threeWireEmbedding,toffoliBitsEquiv_apply] using h
  funext i
  by_cases hit : i=t
  · subst i;simpa [andXorWireEquiv,Function.update] using ht
  · by_cases hia : i=a
    · subst i;simpa [andXorWireEquiv,Function.update,hat] using ha
    · by_cases hib : i=b
      · subst i;simpa [andXorWireEquiv,Function.update,hbt] using hb
      · have hn : ∀ j : Fin 3,e j≠i := by
          intro j
          fin_cases j
          · simpa [e,threeWireEmbedding] using Ne.symm hia
          · simpa [e,threeWireEmbedding] using Ne.symm hib
          · simpa [e,threeWireEmbedding] using Ne.symm hit
        have h := liftWireEquiv_unselected e toffoliBitsEquiv x ⟨i,hn⟩
        simpa [andXorWireEquiv,Function.update,hit] using h

def andXorGateList {w : ℕ} (a b t : Fin w) (hat : a≠t) (hbt : b≠t) : List (Gate w) :=
  if hab : a=b then [.two a t hat cnotUnitary]
  else toffoliCircuit.gates.map (mapGate (threeWireEmbedding a b t hab hat hbt))

lemma andXorGateList_length {w : ℕ} (a b t : Fin w) (hat : a≠t) (hbt : b≠t) :
    (andXorGateList a b t hat hbt).length ≤ 5 := by
  unfold andXorGateList
  split_ifs
  · simp
  · rw [liftedToffoli_gates_length]

lemma andXorGateList_unitary {w : ℕ} (a b t : Fin w) (hat : a≠t) (hbt : b≠t) :
    (andXorGateList a b t hat hbt).foldl (fun U g => gateMatrix g*U) 1 =
      (basisPermutationUnitary (andXorWireEquiv a b t hat hbt) : Op (Bits w)) := by
  unfold andXorGateList
  split_ifs with hab
  · subst b
    simp only [List.foldl_cons,List.foldl_nil,Matrix.mul_one,gateMatrix_cnot]
    have he : xorWireEquiv a t hat=andXorWireEquiv a a t hat hbt := by
      apply Equiv.ext
      intro x
      simp [xorWireEquiv,andXorWireEquiv]
    rw [he]
  · rw [liftedToffoli_unitary,liftedToffoli_equiv]

inductive ReversibleOp (w : ℕ) where
  | bitNot (t : Fin w)
  | bitXor (a t : Fin w) (distinct : a≠t)
  | bitAndXor (a b t : Fin w) (first_distinct : a≠t) (second_distinct : b≠t)

def reversibleOpEquiv {w : ℕ} : ReversibleOp w → Bits w ≃ Bits w
  | .bitNot t => notWireEquiv t
  | .bitXor a t h => xorWireEquiv a t h
  | .bitAndXor a b t ha hb => andXorWireEquiv a b t ha hb

def compileReversibleOp {w : ℕ} : ReversibleOp w → List (Gate w)
  | .bitNot t => [.one t notUnitary]
  | .bitXor a t h => [.two a t h cnotUnitary]
  | .bitAndXor a b t ha hb => andXorGateList a b t ha hb

lemma compileReversibleOp_length {w : ℕ} (op : ReversibleOp w) :
    (compileReversibleOp op).length ≤ 5 := by
  cases op with
  | bitNot t => simp [compileReversibleOp]
  | bitXor a t h => simp [compileReversibleOp]
  | bitAndXor a b t ha hb => exact andXorGateList_length a b t ha hb

lemma compileReversibleOp_unitary {w : ℕ} (op : ReversibleOp w) :
    (compileReversibleOp op).foldl (fun U g => gateMatrix g*U) 1 =
      (basisPermutationUnitary (reversibleOpEquiv op) : Op (Bits w)) := by
  cases op with
  | bitNot t => simp [compileReversibleOp,reversibleOpEquiv,gateMatrix_not]
  | bitXor a t h => simp [compileReversibleOp,reversibleOpEquiv,gateMatrix_cnot]
  | bitAndXor a b t ha hb => exact andXorGateList_unitary a b t ha hb

lemma compileReversibleProgram_fold {w : ℕ} (ops : List (ReversibleOp w)) (p : Bits w ≃ Bits w) :
    (ops.flatMap compileReversibleOp).foldl (fun U g => gateMatrix g*U) (basisPermutationUnitary p : Op (Bits w)) =
      (basisPermutationUnitary (ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) p) : Op (Bits w)) := by
  induction ops generalizing p with
  | nil => rfl
  | cons op ops ih =>
    rw [List.flatMap_cons,List.foldl_append,List.foldl_cons]
    rw [foldl_gateMatrix_mul (compileReversibleOp op) (basisPermutationUnitary p : Op (Bits w)),
      compileReversibleOp_unitary,basisPermutation_mul_basis]
    exact ih _

lemma compileReversibleProgram_unitary {w : ℕ} (ops : List (ReversibleOp w)) :
    (ops.flatMap compileReversibleOp).foldl (fun U g => gateMatrix g*U) 1 =
      (basisPermutationUnitary (ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) (Equiv.refl _)) : Op (Bits w)) := by
  have h := compileReversibleProgram_fold ops (Equiv.refl _)
  simpa only [basisPermutation_refl] using h

lemma compileReversibleProgram_length {w : ℕ} (ops : List (ReversibleOp w)) :
    (ops.flatMap compileReversibleOp).length ≤ 5*ops.length := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have h := compileReversibleOp_length op
    omega

abbrev reversibleProgramCircuit {w : ℕ} (ops : List (ReversibleOp w)) : Circuit w w where
  wires := w
  input_fits := le_rfl
  output := Function.Embedding.refl _
  gates := ops.flatMap compileReversibleOp

lemma reversibleProgramCircuit_size {w : ℕ} (ops : List (ReversibleOp w)) :
    circuitSize (reversibleProgramCircuit ops) ≤ w+5*ops.length := by
  exact Nat.add_le_add_left (compileReversibleProgram_length ops) w

lemma reversibleProgramCircuit_unitary {w : ℕ} (ops : List (ReversibleOp w)) :
    circuitUnitary (reversibleProgramCircuit ops) =
      (basisPermutationUnitary (ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) (Equiv.refl _)) : Op (Bits w)) := by
  exact compileReversibleProgram_unitary ops

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ReversibleBoolean
-- END Solutions.ReversibleBoolean

-- BEGIN Solutions.BooleanGateCompiler
section p2mFlat_Solutions_BooleanGateCompiler

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def evaluateReversibleProgram {w : ℕ} (ops : List (ReversibleOp w)) : Bits w ≃ Bits w :=
  ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) (Equiv.refl _)

lemma evaluateReversibleProgram_append {w : ℕ} (p q : List (ReversibleOp w)) :
    evaluateReversibleProgram (p++q)=(evaluateReversibleProgram p).trans (evaluateReversibleProgram q) := by
  have H : ∀ (q : List (ReversibleOp w)) (e : Bits w ≃ Bits w),
      q.foldl (fun p op => p.trans (reversibleOpEquiv op)) e =
      e.trans (evaluateReversibleProgram q) := by
    intro q
    induction q with
    | nil => intro e;rfl
    | cons op q ih =>
      intro e
      simp only [List.foldl_cons]
      rw [ih,show evaluateReversibleProgram (op::q)=
        (reversibleOpEquiv op).trans (evaluateReversibleProgram q) from by
          unfold evaluateReversibleProgram;rw [List.foldl_cons,ih];rfl]
      rfl
  unfold evaluateReversibleProgram at ⊢
  rw [List.foldl_append,H]
  rfl

/-  XOR a Boolean gate value into a separate target wire. -/
def booleanGateProgram {w : ℕ} (op : BoolOp) (a b t : Fin w) (ha : a≠t) (hb : b≠t) :
    List (ReversibleOp w) :=
  match op with
  | .and => [.bitAndXor a b t ha hb]
  | .or => [.bitXor a t ha,.bitXor b t hb,.bitAndXor a b t ha hb]
  | .not => [.bitNot t,.bitXor a t ha]

lemma evaluateReversibleProgram_cons {w : ℕ} (op : ReversibleOp w) (ops : List (ReversibleOp w)) :
    evaluateReversibleProgram (op::ops)=(reversibleOpEquiv op).trans (evaluateReversibleProgram ops) :=
  evaluateReversibleProgram_append [op] ops

def reversibleOpBounded {w : ℕ} (q : ℕ) : ReversibleOp w → Prop
  | .bitNot t => t.val < q
  | .bitXor a t _ => a.val < q ∧ t.val < q
  | .bitAndXor a b t _ _ => a.val < q ∧ b.val < q ∧ t.val < q

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanGateCompiler
-- END Solutions.BooleanGateCompiler

-- BEGIN Solutions.BooleanCircuitCompiler
section p2mFlat_Solutions_BooleanCircuitCompiler

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma boolean_good_cons_head {N : ℕ} {g : BoolGate} {gs : List BoolGate}
    (h : BooleanPrograms.Good N (g::gs)) : g.a < N ∧ (g.op=BoolOp.not ∨ g.b < N) := by
  simpa using h ⟨0,by simp⟩

lemma boolean_good_cons_tail {N : ℕ} {g : BoolGate} {gs : List BoolGate}
    (h : BooleanPrograms.Good N (g::gs)) : BooleanPrograms.Good (N+1) gs := by
  intro k
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h k.succ

def effectiveSecondInput (g : BoolGate) : ℕ := if g.op=BoolOp.not then g.a else g.b

lemma effectiveSecondInput_lt {N : ℕ} (g : BoolGate)
    (h : g.a < N ∧ (g.op=BoolOp.not ∨ g.b < N)) : effectiveSecondInput g < N := by
  unfold effectiveSecondInput
  split_ifs with hn
  · exact h.1
  · exact h.2.resolve_left hn

def booleanListProgram {w : ℕ} (N : ℕ) (gs : List BoolGate)
    (h : BooleanPrograms.Good N gs) (hf : N+gs.length ≤ w) : List (ReversibleOp w) :=
  match gs with
  | [] => []
  | g::gs =>
    have hh := boolean_good_cons_head h
    have hb := effectiveSecondInput_lt g hh
    let a : Fin w := ⟨g.a,by simp only [List.length_cons] at hf;omega⟩
    let b : Fin w := ⟨effectiveSecondInput g,by simp only [List.length_cons] at hf;omega⟩
    let t : Fin w := ⟨N,by simp only [List.length_cons] at hf;omega⟩
    booleanGateProgram g.op a b t (by intro he;have := congrArg Fin.val he;dsimp [a,t] at this;omega)
      (by intro he;have := congrArg Fin.val he;dsimp [b,t] at this;omega) ++
      booleanListProgram (N+1) gs (boolean_good_cons_tail h) (by simp only [List.length_cons] at hf;omega)

def padBooleanValues (w : ℕ) (xs : List Bool) : Bits w := fun i => xs.getD i.val false

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanCircuitCompiler
-- END Solutions.BooleanCircuitCompiler

-- BEGIN Solutions.BooleanUncomputation
section p2mFlat_Solutions_BooleanUncomputation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def copyWireProgram {w m : ℕ} (src : Fin m → Fin w) (dst : Fin m ↪ Fin w)
    (hd : ∀ j k,src j≠dst k) (ks : List (Fin m)) : List (ReversibleOp w) :=
  ks.map (fun j => .bitXor (src j) (dst j) (hd j j))

def cleanCopyProgram {w m : ℕ} (ops : List (ReversibleOp w))
    (src : Fin m → Fin w) (dst : Fin m ↪ Fin w) (hd : ∀ j k,src j≠dst k) : List (ReversibleOp w) :=
  ops++copyWireProgram src dst hd (List.finRange m)++ops.reverse

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanUncomputation
-- END Solutions.BooleanUncomputation

-- BEGIN Solutions.BooleanComputeCircuit
section p2mFlat_Solutions_BooleanComputeCircuit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def booleanOutputSource {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) :
    Fin m → Fin (n+C.size+m) := fun j => ⟨C.outputs j,by have := hC.2 j;change C.outputs j < n+C.gates.length+m;omega⟩

def booleanOutputTarget {n m : ℕ} (C : BoolCircuit n m) : Fin m ↪ Fin (n+C.size+m) where
  toFun j := ⟨n+C.size+j.val,by omega⟩
  inj' j k h := by apply Fin.ext;have := congrArg Fin.val h;dsimp at this;omega

lemma booleanSourceTarget_disjoint {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) :
    ∀ j k,booleanOutputSource C hC j≠booleanOutputTarget C k := by
  intro j k he
  have hv := congrArg Fin.val he
  have hc := hC.2 j
  change C.outputs j=n+C.gates.length+k.val at hv
  omega

def booleanComputeProgram {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) :
    List (ReversibleOp (n+C.size+m)) :=
  cleanCopyProgram (booleanListProgram n C.gates hC.1 (by dsimp [BoolCircuit.size];omega))
    (booleanOutputSource C hC) (booleanOutputTarget C) (booleanSourceTarget_disjoint C hC)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanComputeCircuit
-- END Solutions.BooleanComputeCircuit



-- BEGIN Solutions.BooleanOracle
section p2mFlat_Solutions_BooleanOracle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def booleanOracleState {n m : ℕ} (C : BoolCircuit n m) (x : Bits n) (y : Bits m) : Bits (n+C.size+m) :=
  fun i => if h : i.val < n then x ⟨i.val,h⟩ else
    if h' : i.val < n+C.size then false else y ⟨i.val-(n+C.size),by omega⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanOracle
-- END Solutions.BooleanOracle

-- BEGIN Solutions.UnitaryExtension
section p2mFlat_Solutions_UnitaryExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-  Extend a unitary on an isometrically embedded subspace by the identity. -/
def unitaryExtensionMatrix (P : Matrix b a ℂ) (U : Op a) : Op b :=
  P*U*Pᴴ+(1-P*Pᴴ)

lemma unitaryExtensionMatrix_unitary (P : Matrix b a ℂ) (hP : Pᴴ*P=1)
    (U : Matrix.unitaryGroup a ℂ) :
    (unitaryExtensionMatrix P U)ᴴ*unitaryExtensionMatrix P U=1 := by
  have hU : (U : Op a)ᴴ*(U : Op a)=1 := U.property.1
  let Q : Op b := 1-P*Pᴴ
  let A : Op b := P*(U : Op a)*Pᴴ
  have hQP : Q*P=0 := by
    dsimp only [Q]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hP,Matrix.mul_one,sub_self]
  have hPQ : Pᴴ*Q=0 := by
    dsimp only [Q]
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hP,Matrix.one_mul,sub_self]
  have hQstar : Qᴴ=Q := by
    simp only [Q,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hQQ : Q*Q=Q := by
    change Q*(1-P*Pᴴ)=Q
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hQP,Matrix.zero_mul,sub_zero]
  have hQA : Q*A=0 := by
    dsimp only [A]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hQP,Matrix.zero_mul,Matrix.zero_mul]
  have hAQ : Aᴴ*Q=0 := by
    dsimp only [A]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,Matrix.mul_assoc,hPQ,Matrix.mul_zero,Matrix.mul_zero]
  have hAA : Aᴴ*A=P*Pᴴ := by
    dsimp only [A]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = P*(U : Op a)ᴴ*(Pᴴ*P)*(U : Op a)*Pᴴ := by simp only [Matrix.mul_assoc]
      _ = P*Pᴴ := by
        rw [hP,Matrix.mul_one,Matrix.mul_assoc P (U : Op a)ᴴ (U : Op a),
          hU,Matrix.mul_one]
  change (A+Q)ᴴ*(A+Q)=1
  rw [Matrix.conjTranspose_add,hQstar,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    hAA,hAQ,hQA,hQQ]
  dsimp only [Q]
  abel

def unitaryExtension (P : Matrix b a ℂ) (hP : Pᴴ*P=1)
    (U : Matrix.unitaryGroup a ℂ) : Matrix.unitaryGroup b ℂ :=
  ⟨unitaryExtensionMatrix P U,unitaryExtensionMatrix_unitary P hP U,
    mul_eq_one_comm.mp (unitaryExtensionMatrix_unitary P hP U)⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UnitaryExtension
-- END Solutions.UnitaryExtension

-- BEGIN Solutions.GivensRotations
section p2mFlat_Solutions_GivensRotations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A complex plane rotation, with the determinant-one convention. -/
def complexPlaneMatrix (a b : ℂ) : Op Bool := fun i j =>
  match i,j with
  | false,false => a
  | false,true => b
  | true,false => -star b
  | true,true => star a

lemma complexPlaneMatrix_unitary (a b : ℂ) (h : star a*a+star b*b=1) :
    (complexPlaneMatrix a b)ᴴ*complexPlaneMatrix a b=1 := by
  ext i j
  cases i <;> cases j
  <;> simp only [complexPlaneMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_bool,star_neg,star_star,Matrix.one_apply,Bool.false_eq_true,
    Bool.true_eq_false,if_false,if_true,neg_mul,neg_neg]
  all_goals first | linear_combination h | ring

def complexPlaneUnitary (a b : ℂ) (h : star a*a+star b*b=1) :
    Matrix.unitaryGroup Bool ℂ :=
  ⟨complexPlaneMatrix a b,complexPlaneMatrix_unitary a b h,
    mul_eq_one_comm.mp (complexPlaneMatrix_unitary a b h)⟩

def pairRadius (z w : ℂ) : ℝ := Real.sqrt (Complex.normSq z+Complex.normSq w)

lemma pairRadius_sq (z w : ℂ) :
    pairRadius z w^2=Complex.normSq z+Complex.normSq w :=
  Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg z) (Complex.normSq_nonneg w))

lemma givens_coefficients (z w : ℂ) (h : pairRadius z w≠0) :
    star (star z/(pairRadius z w:ℂ))*(star z/(pairRadius z w:ℂ))+
      star (star w/(pairRadius z w:ℂ))*(star w/(pairRadius z w:ℂ))=1 := by
  have hr : (pairRadius z w:ℂ)≠0 := by exact_mod_cast h
  have hs : (pairRadius z w:ℂ)^2=star z*z+star w*w := by
    change (pairRadius z w:ℂ)^2=starRingEnd ℂ z*z+starRingEnd ℂ w*w
    rw [← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast pairRadius_sq z w
  simp only [star_div₀,star_star,Complex.star_def,Complex.conj_ofReal,map_star,Complex.conj_conj]
  simp only [Complex.star_def] at hs
  field_simp
  linear_combination -hs

/-  This exact two-dimensional unitary eliminates the second coordinate. -/
def givensUnitary (z w : ℂ) : Matrix.unitaryGroup Bool ℂ :=
  if h : pairRadius z w=0 then 1
  else complexPlaneUnitary (star z/(pairRadius z w:ℂ))
    (star w/(pairRadius z w:ℂ)) (givens_coefficients z w h)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GivensRotations
-- END Solutions.GivensRotations

-- BEGIN Solutions.TwoLevelMatrices
section p2mFlat_Solutions_TwoLevelMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

def pairEmbedding (i j : b) (hij : i≠j) : Bool ↪ b where
  toFun t := if t then j else i
  inj' x y h := by cases x <;> cases y <;> simp_all

/-  An elementary two-coordinate unitary, with the identity on the complement. -/
def twoLevelUnitary (i j : b) (hij : i≠j) (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryGroup b ℂ :=
  unitaryExtension (inclusionMatrix (pairEmbedding i j hij))
    (inclusionMatrix_isometry _) U

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TwoLevelMatrices
-- END Solutions.TwoLevelMatrices

-- BEGIN Solutions.GateColumns
section p2mFlat_Solutions_GateColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def basisColumn {a : Type} [DecidableEq a] (i : a) : a → ℂ :=
  fun j => if j=i then 1 else 0

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GateColumns
-- END Solutions.GateColumns

-- BEGIN Solutions.ControlledWireIntertwiner
section p2mFlat_Solutions_ControlledWireIntertwiner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Apply a target unitary when a classical predicate of the input is true. -/
def controlledWireMatrix {n : ℕ} (p : Bits n → Bool) (t : Fin n)
    (U : Matrix.unitaryGroup Bool ℂ) : Op (Bits n) := fun x y =>
  if ∀ s,s≠t → x s=y s then
    (if p y then (U : Op Bool) else (1 : Op Bool)) (x t) (y t) else 0

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ControlledWireIntertwiner
-- END Solutions.ControlledWireIntertwiner

-- BEGIN Solutions.BooleanControlEncoding
section p2mFlat_Solutions_BooleanControlEncoding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def booleanDataWire {n m : ℕ} (C : BoolCircuit n m) (t : Fin n) : Fin (n+C.size+m) :=
  ⟨t.val,by omega⟩

lemma booleanOracleState_data {n m : ℕ} (C : BoolCircuit n m) (x : Bits n) (y : Bits m) (t : Fin n) :
    booleanOracleState C x y (booleanDataWire C t)=x t := by
  simp [booleanOracleState,booleanDataWire,t.isLt]

def booleanControlInput {n m : ℕ} (C : BoolCircuit n m) : Bits n ↪ Bits (n+C.size+m) where
  toFun x := booleanOracleState C x (fun _ => false)
  inj' x y h := by
    funext t
    have ht := congrFun h (booleanDataWire C t)
    simpa only [booleanOracleState_data] using ht

def booleanControlComputed {n m : ℕ} (C : BoolCircuit n m) : Bits n ↪ Bits (n+C.size+m) where
  toFun x := booleanOracleState C x (C.eval x)
  inj' x y h := by
    funext t
    have ht := congrFun h (booleanDataWire C t)
    simpa only [booleanOracleState_data] using ht

lemma booleanControl_wire_ne {n : ℕ} (C : BoolCircuit n 1) (t : Fin n) :
    booleanOutputTarget C 0≠booleanDataWire C t := by
  intro he
  have hv := congrArg (fun i : Fin (n+C.size+1) => i.val) he
  dsimp [booleanOutputTarget,booleanDataWire] at hv
  have ht := t.isLt
  omega

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanControlEncoding
-- END Solutions.BooleanControlEncoding

-- BEGIN Solutions.CleanCircuitSemantics
section p2mFlat_Solutions_CleanCircuitSemantics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fixedEnvironmentEmbedding {a b : ℕ} (C : Circuit a b) (e₀ : Environment C → Bool) :
    Bits b ↪ Bits C.wires where
  toFun z := (splitOutput C).symm (z,e₀)
  inj' z z' h := by
    have ht := congrArg (splitOutput C) h
    simpa using congrArg Prod.fst ht

/-  A circuit whose entire discarded register is fixed implements its coherent
output matrix on every input operator. -/
def prefixEmbedding (n s : ℕ) : Fin n ↪ Fin (n+s) where
  toFun i := i.castAdd s
  inj' i j h := Fin.ext (congrArg (fun z : Fin (n+s) => z.val) h)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CleanCircuitSemantics
-- END Solutions.CleanCircuitSemantics

-- BEGIN Solutions.BooleanControlledCircuit
section p2mFlat_Solutions_BooleanControlledCircuit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def booleanControlledGates {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed)
    (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ) : List (Gate (n+C.size+1)) :=
  (booleanComputeProgram C hC).flatMap compileReversibleOp ++
    [.two (booleanOutputTarget C 0) (booleanDataWire C t)
      (booleanControl_wire_ne C t) (controlledUnitary U)] ++
    (booleanComputeProgram C hC).reverse.flatMap compileReversibleOp

def booleanControlledCircuit {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed)
    (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ) : Circuit n n where
  wires := n+C.size+1
  input_fits := by omega
  output := ⟨booleanDataWire C,fun i j h => Fin.ext (congrArg (fun k : Fin (n+C.size+1) => k.val) h)⟩
  gates := booleanControlledGates C hC t U

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanControlledCircuit
-- END Solutions.BooleanControlledCircuit

-- BEGIN Solutions.BooleanEquality
section p2mFlat_Solutions_BooleanEquality

set_option autoImplicit false
noncomputable section
open QAlgorithms
open scoped BigOperators
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

lemma bool_mul_eq_true (a b : Bool) : a*b=true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> decide

lemma bool_prod_eq_true {ι : Type} (s : Finset ι) (f : ι → Bool) :
    ∏ i ∈ s,f i = true ↔ ∀ i ∈ s,f i=true := by
  induction s using Finset.induction_on with
  | empty => simp [← bool_true]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,bool_mul_eq_true,ih,Finset.forall_mem_insert]

lemma bool_not_xor_true (a b : Bool) : Bool.not (Bool.xor a b)=true ↔ a=b := by
  cases a <;> cases b <;> decide

def bitsEqual {q : ℕ} (x y : Fin q → Bool) : Bool := ∏ i,!(Bool.xor (x i) (y i))

lemma bitsEqual_correct {q : ℕ} (x y : Fin q → Bool) : bitsEqual x y=true ↔ x=y := by
  rw [bitsEqual,bool_prod_eq_true]
  constructor
  · intro h
    funext i
    exact (bool_not_xor_true (x i) (y i)).mp (h i (Finset.mem_univ _))
  · intro h i hi
    exact (bool_not_xor_true (x i) (y i)).mpr (congrFun h i)

lemma binaryValue_injective (q : ℕ) : Function.Injective (@binaryValue q) := by
  intro x y h
  funext i
  rw [← binaryValue_testBit x i,← binaryValue_testBit y i,h]

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanEquality
-- END Solutions.BooleanEquality

-- BEGIN Solutions.ZeroControlledCircuit
section p2mFlat_Solutions_ZeroControlledCircuit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise BigOperators
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def zeroExcept {n : ℕ} (t : Fin n) (x : Bits n) : Bool :=
  ∏ j,if j=t then true else !(x j)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ZeroControlledCircuit
-- END Solutions.ZeroControlledCircuit

-- BEGIN Solutions.TwoLevelElimination
section p2mFlat_Solutions_TwoLevelElimination

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable (a : Type) [Fintype a] [DecidableEq a]

structure TwoLevelFactor where
  first : a
  second : a
  distinct : first≠second
  block : Matrix.unitaryGroup Bool ℂ

variable {a}

def TwoLevelFactor.value (f : TwoLevelFactor a) : Matrix.unitaryGroup a ℂ :=
  twoLevelUnitary f.first f.second f.distinct f.block

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TwoLevelElimination
-- END Solutions.TwoLevelElimination

-- BEGIN Solutions.ZeroControlledTwoLevel
section p2mFlat_Solutions_ZeroControlledTwoLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise BigOperators
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def singleBit {n : ℕ} (t : Fin n) : Bits n := Function.update (fun _ => false) t true

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ZeroControlledTwoLevel
-- END Solutions.ZeroControlledTwoLevel



-- BEGIN Solutions.LiftWireIsometries
section p2mFlat_Solutions_LiftWireIsometries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def attachBits {v w : ℕ} (e : Fin v ↪ Fin w) (e₀ : Unselected e → Bool) : Bits v ↪ Bits w where
  toFun x := (splitSelected e).symm (x,e₀)
  inj' x y h := by
    have ht := congrArg (splitSelected e) h
    simpa using congrArg Prod.fst ht

lemma splitSelected_attachBits {v w : ℕ} (e : Fin v ↪ Fin w)
    (e₀ : Unselected e → Bool) (x : Bits v) :
    splitSelected e (attachBits e e₀ x)=(x,e₀) := Equiv.apply_symm_apply _ _

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_LiftWireIsometries
-- END Solutions.LiftWireIsometries










-- BEGIN Solutions.HookGridArithmetic
section p2mFlat_Solutions_HookGridArithmetic

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def hookRowMask {n : ℕ} (c : HookGrid n) (x : HookGrid n → Bool) : Fin n → Bool :=
  fun j => if c.2 < j then x (c.1,j) else false

def hookColMask {n : ℕ} (c : HookGrid n) (x : HookGrid n → Bool) : Fin n → Bool :=
  fun j => if c.1 < j then x (j,c.2) else false

def gridHook (n : ℕ) (x : HookGrid n → Bool) (c : HookGrid n) : ℕ :=
  if x c then 1+countBits (hookRowMask c x)+countBits (hookColMask c x) else 1

def gridHookWord {n : ℕ} (L : ℕ) (x : HookGrid n → Bool) (c : HookGrid n) : Fin L → Bool :=
  fun j => if x c then
    addWord (addWord (fun j => Nat.testBit (countBits (hookRowMask c x)) j.val)
      (fun j => Nat.testBit (countBits (hookColMask c x)) j.val) false)
      (fun j => Nat.testBit 1 j.val) false j else Nat.testBit 1 j.val

def gridHookCountCost (n L : ℕ) : ℕ := 3*n+20*(n+1)^2+L*(7*(n+1)+3)
def gridHookWordCost (n L : ℕ) : ℕ :=
  L*(2*gridHookCountCost n L+4*L^2+15*L+13)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_HookGridArithmetic
-- END Solutions.HookGridArithmetic

-- BEGIN Solutions.YoungLocalMatrices
section p2mFlat_Solutions_YoungLocalMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev CellPair (m : ℕ) := (Fin m×Fin m)×(Fin m×Fin m)

def cellPairDifference {m : ℕ} (p : CellPair m) : ℤ :=
  ((p.2.2.val:ℤ)-p.2.1.val)-((p.1.2.val:ℤ)-p.1.1.val)

lemma cellPairDifference_swap {m : ℕ} (p : CellPair m) :
    cellPairDifference p.swap= -cellPairDifference p := by dsimp [cellPairDifference];ring

def cellPairMix {m : ℕ} (p : CellPair m) : Prop :=
  p.1.1≠p.2.1 ∧ p.1.2≠p.2.2 ∧ cellPairDifference p≠0

lemma cellPairMix_swap {m : ℕ} (p : CellPair m) : cellPairMix p.swap ↔ cellPairMix p := by
  simp only [cellPairMix,cellPairDifference_swap]
  change (p.2.1≠p.1.1 ∧ p.2.2≠p.1.2 ∧ -cellPairDifference p≠0) ↔
    (p.1.1≠p.2.1 ∧ p.1.2≠p.2.2 ∧ cellPairDifference p≠0)
  rw [neg_ne_zero]
  simp only [ne_comm]

def cellPairPartner {m : ℕ} (p : CellPair m) : CellPair m := if cellPairMix p then p.swap else p

lemma cellPairPartner_involutive (m : ℕ) : Function.Involutive (@cellPairPartner m) := by
  intro p
  by_cases hp : cellPairMix p
  · have hs := (cellPairMix_swap p).mpr hp
    simp only [cellPairPartner,if_pos hp,if_pos hs,Prod.swap_swap]
  · simp only [cellPairPartner,if_neg hp]

def cellPairPartnerEquiv (m : ℕ) : CellPair m ≃ CellPair m :=
  ⟨cellPairPartner,cellPairPartner,cellPairPartner_involutive m,cellPairPartner_involutive m⟩

def cellPairCosine {m : ℕ} (p : CellPair m) : ℝ :=
  if cellPairMix p then (cellPairDifference p:ℝ)⁻¹
  else if cellPairDifference p < 0 then -1 else 1

def cellPairSine {m : ℕ} (p : CellPair m) : ℝ := Real.sqrt (1-cellPairCosine p^2)

lemma cellPairCosine_abs_le_one {m : ℕ} (p : CellPair m) : |cellPairCosine p| ≤ 1 := by
  by_cases hp : cellPairMix p
  · have hi := Int.one_le_abs hp.2.2
    have hr : (1:ℝ) ≤ |(cellPairDifference p:ℝ)| := by exact_mod_cast hi
    simpa only [cellPairCosine,if_pos hp,abs_inv] using inv_le_one_of_one_le₀ hr
  · simp only [cellPairCosine,if_neg hp]
    split_ifs <;> norm_num

lemma cellPairCosine_sq_le_one {m : ℕ} (p : CellPair m) : cellPairCosine p^2 ≤ 1 := by
  have h := abs_le.mp (cellPairCosine_abs_le_one p)
  nlinarith [h.1,h.2]

lemma cellPairCosine_partner {m : ℕ} (p : CellPair m) (hp : cellPairMix p) :
    cellPairCosine (cellPairPartner p)= -cellPairCosine p := by
  have hs := (cellPairMix_swap p).mpr hp
  simp only [cellPairPartner,if_pos hp,cellPairCosine,if_pos hs,
    cellPairDifference_swap,Int.cast_neg,inv_neg]

lemma cellPairSine_of_not_mix {m : ℕ} (p : CellPair m) (hp : ¬cellPairMix p) : cellPairSine p=0 := by
  dsimp only [cellPairSine]
  simp only [cellPairCosine,if_neg hp]
  split_ifs <;> norm_num

lemma cellPairSine_partner {m : ℕ} (p : CellPair m) : cellPairSine (cellPairPartner p)=cellPairSine p := by
  by_cases hp : cellPairMix p
  · simp only [cellPairSine,cellPairCosine_partner p hp,neg_sq]
  · simp only [cellPairPartner,if_neg hp]

lemma cellPairCoefficients_norm {m : ℕ} (p : CellPair m) :
    cellPairCosine p^2+cellPairSine p^2=1 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr (cellPairCosine_sq_le_one p))
  dsimp only [cellPairSine]
  linarith

lemma cellPairCoefficients_cross {m : ℕ} (p : CellPair m) :
    cellPairSine p*(cellPairCosine p+cellPairCosine (cellPairPartner p))=0 := by
  by_cases hp : cellPairMix p
  · rw [cellPairCosine_partner p hp,add_neg_cancel,mul_zero]
  · rw [cellPairSine_of_not_mix p hp,zero_mul]

/-  A unitary completion of the adjacent Young action on two cell registers.
It is defined on every pair, including repeated cells and equal contents. -/
def youngLocalUnitary (m : ℕ) : Matrix.unitaryGroup (CellPair m) ℂ := by
  let A := involutionReflectionMatrix (cellPairPartnerEquiv m) cellPairCosine cellPairSine
  have hA : Aᴴ*A=1 := involutionReflectionMatrix_unitary _ (cellPairPartner_involutive m) _ _
    cellPairCoefficients_norm cellPairSine_partner cellPairCoefficients_cross
  exact ⟨A,hA,mul_eq_one_comm.mp hA⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLocalMatrices
-- END Solutions.YoungLocalMatrices

-- BEGIN Solutions.YoungLocalTableaux
section p2mFlat_Solutions_YoungLocalTableaux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def tableauCellCoordinates {lam : YoungDiagram} (T : SYT lam) (j : Fin lam.cells.card) :
    Fin lam.cells.card×Fin lam.cells.card :=
  (⟨(T.val.val j).1,youngCell_row_lt_card lam _ (tableauCellsFunction T j).property⟩,
   ⟨(T.val.val j).2,youngCell_col_lt_card lam _ (tableauCellsFunction T j).property⟩)

def tableauLocalPair {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card) :
    CellPair lam.cells.card := (tableauCellCoordinates T i.val,tableauCellCoordinates T (nextPosition i))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLocalTableaux
-- END Solutions.YoungLocalTableaux

-- BEGIN Solutions.HookGridDiagrams
section p2mFlat_Solutions_HookGridDiagrams

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

lemma countBits_eq_card {n : ℕ} (x : Fin n → Bool) :
    countBits x=(Finset.univ.filter (fun j => x j=true)).card := by
  rw [Finset.card_filter]
  unfold countBits
  apply Finset.sum_congr rfl
  intro j hj
  cases x j <;> simp

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_HookGridDiagrams
-- END Solutions.HookGridDiagrams

-- BEGIN Solutions.HookGridColumnOrder
section p2mFlat_Solutions_HookGridColumnOrder

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma cellCode_bound {B : ℕ} (c : HookGrid B) : cellCode c < B*B := by
  exact (finProdFinEquiv (c.2,c.1)).isLt

lemma codeCell_cellCode {B : ℕ} (c : HookGrid B) : codeCell ⟨cellCode c,cellCode_bound c⟩=c := by
  change ((finProdFinEquiv.symm (finProdFinEquiv (c.2,c.1))).2,
    (finProdFinEquiv.symm (finProdFinEquiv (c.2,c.1))).1)=c
  rw [Equiv.symm_apply_apply]

lemma cellCode_injective (B : ℕ) : Function.Injective (@cellCode B) := by
  intro c d he
  have hh : (⟨cellCode c,cellCode_bound c⟩ : Fin (B*B))=⟨cellCode d,cellCode_bound d⟩:=Fin.ext he
  have hv:=congrArg codeCell hh
  simpa only [codeCell_cellCode] using hv

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookGridColumnOrder
-- END Solutions.HookGridColumnOrder



-- BEGIN Solutions.HookContentJTMoves
section p2mFlat_Solutions_HookContentJTMoves

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

inductive StepResult {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) : JTState B → Prop
  | fixed : StepResult grid state state
  | right (d : HookGrid B) (hd : rightCell state.2=some d) (hg : grid d=true) :
      StepResult grid state (Function.update (Function.update state.1 state.2 (state.1 d+1)) d (state.1 state.2),d)
  | down (d : HookGrid B) (hd : downCell state.2=some d) (hg : grid d=true) :
      StepResult grid state (Function.update (Function.update state.1 state.2 (state.1 d-1)) d (state.1 state.2),d)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentJTMoves
-- END Solutions.HookContentJTMoves








-- BEGIN Solutions.YoungTableauPrefixes
section p2mFlat_Solutions_YoungTableauPrefixes

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The initial segment of a standard tableau, retaining its actual cell coordinates. -/
def prefixYoungTableau {N : ℕ} (T : YoungTableau N) (n : ℕ) (hn : n ≤ N) : YoungTableau n :=
  ⟨T.val ∘ Fin.castLE hn,T.property.1.comp (Fin.castLE_injective hn),by
    intro k hk b a hab hb
    obtain ⟨i,hi,hib⟩:=hb
    obtain ⟨j,hj,hja⟩:=T.property.2 k (hk.trans hn) hab ⟨Fin.castLE hn i,hi,hib⟩
    exact ⟨⟨j.val,by omega⟩,hj,hja⟩⟩

lemma prefixYoungTableau_cells {N : ℕ} (T : YoungTableau N) (n : ℕ) (hn : n ≤ N) (c : ℕ×ℕ) :
    c∈(tableauShape (prefixYoungTableau T n hn)).cells ↔ ∃ i : Fin N,i.val<n ∧ T.val i=c := by
  change c∈Finset.univ.image (T.val ∘ Fin.castLE hn) ↔ _
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨Fin.castLE hn i,i.isLt,hi⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨⟨i.val,hi⟩,he⟩

/-  A tableau is determined by its sequence of prefix shapes. -/
lemma youngTableau_eq_of_prefix_shapes {N : ℕ} (T U : YoungTableau N)
    (h : ∀ n (hn : n ≤ N),tableauShape (prefixYoungTableau T n hn)=
      tableauShape (prefixYoungTableau U n hn)) : T=U := by
  apply Subtype.ext
  funext i
  have hi : T.val i∈(tableauShape (prefixYoungTableau T (i.val+1) (by omega))).cells :=
    (prefixYoungTableau_cells T _ _ _).mpr ⟨i,by omega,rfl⟩
  rw [h] at hi
  obtain ⟨j,hj,he⟩:=(prefixYoungTableau_cells U _ _ _).mp hi
  have hji : j.val=i.val := by
    by_contra hh
    have hjlt : j.val < i.val := by omega
    have hjmem : U.val j∈(tableauShape (prefixYoungTableau U i.val (by omega))).cells :=
      (prefixYoungTableau_cells U _ _ _).mpr ⟨j,hjlt,rfl⟩
    rw [← h] at hjmem
    obtain ⟨k,hk,hke⟩:=(prefixYoungTableau_cells T _ _ _).mp hjmem
    have hki : k=i := T.property.1 (hke.trans he)
    have hkv:=congrArg Fin.val hki
    omega
  have hji' : j=i := Fin.ext hji
  simpa only [hji'] using he.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauPrefixes
-- END Solutions.YoungTableauPrefixes

-- BEGIN Solutions.YoungBranchProjection
section p2mFlat_Solutions_YoungBranchProjection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngBranchProjection {mu lam : YoungDiagram} (h : YoungEdge mu lam) : V lam →ₗ[ℂ] V mu :=
  Finsupp.lcomapDomain (R:=ℂ) (M:=ℂ) (appendStandardTableau h) (appendStandardTableau_injective h)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchProjection
-- END Solutions.YoungBranchProjection

-- BEGIN Solutions.IntertwinerHilbertSpace
section p2mFlat_Solutions_IntertwinerHilbertSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def vectorMatrixEquiv (a b : ℕ) : EuclideanSpace ℂ (Fin b × Fin a) ≃ₗ[ℂ] Matrix (Fin b) (Fin a) ℂ where
  toFun x i j := x (i,j)
  invFun T := WithLp.toLp 2 (fun ij => T ij.1 ij.2)
  left_inv x := by ext ⟨i,j⟩; rfl
  right_inv T := by ext i j; rfl
  map_add' x y := rfl
  map_smul' c x := rfl

def intertwinerVectors {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin b × Fin a)) where
  carrier x := ∀ g, vectorMatrixEquiv a b x * (rA g : Op (Fin a)) =
    (rB g : Op (Fin b)) * vectorMatrixEquiv a b x
  zero_mem' := by intro g; simp
  add_mem' hx hy := by intro g; simp only [map_add,Matrix.add_mul,Matrix.mul_add,hx g,hy g]
  smul_mem' c x hx := by intro g; simp only [map_smul,Matrix.smul_mul,Matrix.mul_smul,hx g]

def intertwinerVectorsToMap {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ) :
    intertwinerVectors rA rB →ₗ[ℂ] Representation.IntertwiningMap (matrixRepresentation rA) (matrixRepresentation rB) where
  toFun x := matrixIntertwiner rA rB (vectorMatrixEquiv a b x.val) x.property
  map_add' x y := by
    apply Representation.IntertwiningMap.toLinearMap_injective
    change Matrix.toEuclideanLin (vectorMatrixEquiv a b (x.val+y.val)) =
      Matrix.toEuclideanLin (vectorMatrixEquiv a b x.val) + Matrix.toEuclideanLin (vectorMatrixEquiv a b y.val)
    rw [map_add,map_add]
  map_smul' c x := by
    apply Representation.IntertwiningMap.toLinearMap_injective
    change Matrix.toEuclideanLin (vectorMatrixEquiv a b (c • x.val)) =
      c • Matrix.toEuclideanLin (vectorMatrixEquiv a b x.val)
    rw [map_smul,map_smul]

def intertwinerVectorsEquiv {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ) :
    intertwinerVectors rA rB ≃ₗ[ℂ] Representation.IntertwiningMap (matrixRepresentation rA) (matrixRepresentation rB) :=
  LinearEquiv.ofBijective (intertwinerVectorsToMap rA rB) (by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply (vectorMatrixEquiv a b).injective
      apply Matrix.toEuclideanLin.injective
      exact congrArg Representation.IntertwiningMap.toLinearMap hxy
    · intro T
      let M : Matrix (Fin b) (Fin a) ℂ := Matrix.toEuclideanLin.symm T.toLinearMap
      have hM (g : G) : M * (rA g : Op (Fin a)) = (rB g : Op (Fin b)) * M := by
        apply Matrix.toEuclideanLin.injective
        have hT := T.isIntertwining' g
        change T.toLinearMap ∘ₗ Matrix.toEuclideanLin (rA g : Op (Fin a)) =
          Matrix.toEuclideanLin (rB g : Op (Fin b)) ∘ₗ T.toLinearMap at hT
        simp only [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same]
        change Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin (rA g : Op (Fin a)) =
          Matrix.toEuclideanLin (rB g : Op (Fin b)) ∘ₗ Matrix.toEuclideanLin M
        simpa only [M,LinearEquiv.apply_symm_apply] using hT
      let x : intertwinerVectors rA rB := ⟨(vectorMatrixEquiv a b).symm M,by
        intro g
        rw [LinearEquiv.apply_symm_apply]
        exact hM g⟩
      refine ⟨x,?_⟩
      apply Representation.IntertwiningMap.toLinearMap_injective
      change Matrix.toEuclideanLin (vectorMatrixEquiv a b ((vectorMatrixEquiv a b).symm M)) = T.toLinearMap
      rw [LinearEquiv.apply_symm_apply]
      exact Matrix.toEuclideanLin.apply_symm_apply T.toLinearMap)

lemma frobenius_inner_trace {a b : ℕ} (x y : EuclideanSpace ℂ (Fin b × Fin a)) :
    ((vectorMatrixEquiv a b x)ᴴ * vectorMatrixEquiv a b y).trace = inner ℂ x y := by
  change (∑ i : Fin a, ∑ j : Fin b, star (x (j,i)) * y (j,i)) = inner ℂ x y
  rw [Finset.sum_comm]
  simp only [PiLp.inner_apply,RCLike.inner_apply',Fintype.sum_prod_type]
  rfl

lemma intertwiner_gram_scalar {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (hA : Irreducible rA) (x y : intertwinerVectors rA rB) :
    (vectorMatrixEquiv a b x.val)ᴴ * vectorMatrixEquiv a b y.val =
      (inner ℂ x y / (a : ℂ)) • (1 : Op (Fin a)) := by
  let X := vectorMatrixEquiv a b x.val
  let Y := vectorMatrixEquiv a b y.val
  have hc (g : G) : Xᴴ * Y * (rA g : Op (Fin a)) = (rA g : Op (Fin a)) * (Xᴴ * Y) := by
    rw [Matrix.mul_assoc,y.property g,← Matrix.mul_assoc,
      adjoint_intertwiner rA rB X x.property g,Matrix.mul_assoc]
  obtain ⟨c,hc⟩ := matrix_schur_scalar rA hA (Xᴴ*Y) hc
  have ht := congrArg Matrix.trace hc
  rw [Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin] at ht
  rw [show (Xᴴ * Y).trace = inner ℂ x y from frobenius_inner_trace x.val y.val] at ht
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA.1)
  have hceq : c = inner ℂ x y / (a : ℂ) := by
    rw [ht]
    exact (mul_div_cancel_right₀ c ha).symm
  rw [hc,hceq]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_IntertwinerHilbertSpace
-- END Solutions.IntertwinerHilbertSpace

-- BEGIN Solutions.IntertwinerBasis
section p2mFlat_Solutions_IntertwinerBasis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev intertwinerMultiplicity {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ) :=
  Module.finrank ℂ (intertwinerVectors rA rB)

def intertwinerBasisMatrix {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (j : Fin (intertwinerMultiplicity rA rB)) : Matrix (Fin b) (Fin a) ℂ :=
  (Real.sqrt (a : ℝ) : ℂ) • vectorMatrixEquiv a b
    (stdOrthonormalBasis ℂ (intertwinerVectors rA rB) j).val

lemma intertwinerBasisMatrix_intertwines {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (j : Fin (intertwinerMultiplicity rA rB)) (g : G) :
    intertwinerBasisMatrix rA rB j * (rA g : Op (Fin a)) =
      (rB g : Op (Fin b)) * intertwinerBasisMatrix rA rB j := by
  unfold intertwinerBasisMatrix
  rw [Matrix.smul_mul,Matrix.mul_smul]
  congr 1
  exact (stdOrthonormalBasis ℂ (intertwinerVectors rA rB) j).property g

lemma sqrt_cast_gram (a : ℕ) :
    star (Real.sqrt (a : ℝ) : ℂ) * (Real.sqrt (a : ℝ) : ℂ) = (a : ℂ) := by
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg a),Complex.ofReal_natCast]

lemma intertwinerBasisMatrix_gram {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (hA : Irreducible rA) (i j : Fin (intertwinerMultiplicity rA rB)) :
    (intertwinerBasisMatrix rA rB i)ᴴ * intertwinerBasisMatrix rA rB j =
      if i = j then 1 else 0 := by
  let b := stdOrthonormalBasis ℂ (intertwinerVectors rA rB)
  have h := intertwiner_gram_scalar rA rB hA (b i) (b j)
  unfold intertwinerBasisMatrix
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sqrt_cast_gram,h,smul_smul]
  have hi := (orthonormal_iff_ite.mp b.orthonormal) i j
  rw [hi]
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA.1)
  by_cases hij : i = j
  · simp [hij,ha]
  · simp [hij]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_IntertwinerBasis
-- END Solutions.IntertwinerBasis

-- BEGIN Solutions.TensorAlgebra
section p2mFlat_Solutions_TensorAlgebra

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tensor_one {a : Type} [DecidableEq a] (n : ℕ) :
    tensor n (1 : Op a) = 1 := by
  ext i j
  simp only [tensor, Matrix.one_apply, Finset.prod_boole]
  simp [funext_iff]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TensorAlgebra
-- END Solutions.TensorAlgebra

-- BEGIN Solutions.SchurPermutations
section p2mFlat_Solutions_SchurPermutations

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tensorPermutation_one (n d : ℕ) : QAlgorithms.Schur.tensorPermutation d n 1 = 1 := by
  ext i j
  rfl

lemma tensorPermutation_adjoint (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    (QAlgorithms.Schur.tensorPermutation d n π)ᴴ = QAlgorithms.Schur.tensorPermutation d n π⁻¹ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, perm_entry_reversed]
  have he : (i = j ∘ π) ↔ j = i ∘ (π⁻¹ : Equiv.Perm (Fin n)) := by
    constructor <;> rintro rfl <;> funext t <;> simp
  simp [he]

def tensorPermutation_rep (n d : ℕ) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Word n d) ℂ where
  toFun π := ⟨QAlgorithms.Schur.tensorPermutation d n π, by
    constructor
    · change (QAlgorithms.Schur.tensorPermutation d n π)ᴴ * QAlgorithms.Schur.tensorPermutation d n π = 1
      rw [tensorPermutation_adjoint, tensorPermutation_mul, inv_mul_cancel, tensorPermutation_one]
    · change QAlgorithms.Schur.tensorPermutation d n π * (QAlgorithms.Schur.tensorPermutation d n π)ᴴ = 1
      rw [tensorPermutation_adjoint, tensorPermutation_mul, mul_inv_cancel, tensorPermutation_one]⟩
  map_one' := by apply Subtype.ext; exact tensorPermutation_one n d
  map_mul' π σ := by apply Subtype.ext; exact (tensorPermutation_mul d n π σ).symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurPermutations
-- END Solutions.SchurPermutations


-- BEGIN Solutions.SchurMultiplicityDimensions
section p2mFlat_Solutions_SchurMultiplicityDimensions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def oneRowDiagram (n : ℕ) : YoungDiagram where
  cells := (Finset.range n).image (fun j => (0,j))
  isLowerSet := by
    rintro a b hab hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨b.2,Finset.mem_range.mpr (hab.2.trans_lt (Finset.mem_range.mp hj)),?_⟩
    exact Prod.ext (Nat.eq_zero_of_le_zero hab.1).symm rfl

lemma diagram_colLen_le_card (D : YoungDiagram) (j : ℕ) : D.colLen j ≤ D.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

def oneRowShape (n : ℕ) : Shape n :=
  ⟨oneRowDiagram n,by
    have hc : (oneRowDiagram n).card = n := by
      simp only [YoungDiagram.card,oneRowDiagram]
      rw [Finset.card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2),Finset.card_range]
    exact ⟨hc,(diagram_colLen_le_card _ _).trans_eq hc⟩⟩

lemma intertwinerMultiplicity_character {G : Type} [Group G] [Fintype G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ) :
    (intertwinerMultiplicity rA rB : ℂ) = (Fintype.card G : ℂ)⁻¹ *
      ∑ g : G, (rB g : Op (Fin b)).trace * (rA g⁻¹ : Op (Fin a)).trace := by
  haveI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (matrixRepresentation rA) (matrixRepresentation rB)
  rw [← (intertwinerVectorsEquiv rA rB).finrank_eq] at h
  simpa only [Nat.card_eq_fintype_card,matrix_character_trace] using h.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurMultiplicityDimensions
-- END Solutions.SchurMultiplicityDimensions

-- BEGIN Solutions.YoungBranchTableaux
section p2mFlat_Solutions_YoungBranchTableaux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev YoungPredecessor (n : ℕ) (lam : YoungDiagram) := {mu : Shape n // YoungEdge mu.val lam}
abbrev PredecessorTableau (n : ℕ) (lam : YoungDiagram) := Σ mu : YoungPredecessor n lam,SYT mu.val.val

def appendPredecessorTableau {n : ℕ} {lam : YoungDiagram} (p : PredecessorTableau n lam) : SYT lam :=
  appendStandardTableau p.1.property p.2

lemma appendStandardTableau_prefix_at {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    {n : ℕ} (hm : mu.cells.card=n) (hl : lam.cells.card=n+1) (T : SYT mu) (j : Fin n) :
    (appendStandardTableau h T).val.val (Fin.cast hl.symm j.castSucc)=T.val.val (Fin.cast hm.symm j) := by
  have hh := appendStandardTableau_prefix h T (Fin.cast hm.symm j)
  convert hh using 1
  congr 1

lemma appendStandardTableau_prefix_image {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    {n : ℕ} (hm : mu.cells.card=n) (hl : lam.cells.card=n+1) (T : SYT mu) :
    Finset.univ.image (fun j : Fin n =>
      (appendStandardTableau h T).val.val (Fin.cast hl.symm j.castSucc))=mu.cells := by
  have he : (fun j : Fin n => (appendStandardTableau h T).val.val (Fin.cast hl.symm j.castSucc))=
      (fun j => T.val.val (Fin.cast hm.symm j)) := by
    funext j;exact appendStandardTableau_prefix_at h hm hl T j
  rw [he]
  apply Eq.trans (b := (tableauShape T.val).cells) _ (congrArg YoungDiagram.cells T.property)
  ext c
  simp only [tableauShape,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨Fin.cast hm.symm j,hj⟩
  · rintro ⟨j,hj⟩
    refine ⟨Fin.cast hm j,?_⟩
    simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using hj

lemma appendPredecessorTableau_injective (n : ℕ) (lam : YoungDiagram) (hl : lam.cells.card=n+1) :
    Function.Injective (@appendPredecessorTableau n lam) := by
  rintro ⟨mu,T⟩ ⟨nu,U⟩ he
  have hmu := appendStandardTableau_prefix_image mu.property mu.val.property.1 hl T
  have hnu := appendStandardTableau_prefix_image nu.property nu.val.property.1 hl U
  have hshape : mu=nu := by
    apply Subtype.ext
    apply Subtype.ext
    apply YoungDiagram.ext
    rw [← hmu,← hnu]
    exact congrArg (fun V : SYT lam => Finset.univ.image (fun j : Fin n =>
      V.val.val (Fin.cast hl.symm j.castSucc))) he
  cases hshape
  congr 1
  exact appendStandardTableau_injective mu.property he

lemma appendPredecessorTableau_surjective (n : ℕ) (lam : YoungDiagram) (hl : lam.cells.card=n+1) :
    Function.Surjective (@appendPredecessorTableau n lam) := by
  intro U
  obtain ⟨mu,h,T,hm,he⟩ := standardTableau_has_predecessor lam n hl U
  let shape : Shape n := ⟨mu,hm,(diagram_colLen_le_card mu 0).trans_eq hm⟩
  exact ⟨⟨⟨shape,h⟩,T⟩,he⟩

def predecessorTableauxEquiv (n : ℕ) (lam : YoungDiagram) (hl : lam.cells.card=n+1) :
    PredecessorTableau n lam ≃ SYT lam := Equiv.ofBijective appendPredecessorTableau
      ⟨appendPredecessorTableau_injective n lam hl,appendPredecessorTableau_surjective n lam hl⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchTableaux
-- END Solutions.YoungBranchTableaux


-- BEGIN Solutions.HookGridProducts
section p2mFlat_Solutions_HookGridProducts

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def gridHookWidth (n : ℕ) : ℕ := (2*n+2)*(n^2+1)+2

def gridHookFactors {n : ℕ} (x : HookGrid n → Bool) :
    (Fin (n*n)×Fin (gridHookWidth n)) → Bool :=
  fun z => gridHookWord (gridHookWidth n) x (finProdFinEquiv.symm z.1) z.2

def gridHookProductWord {n : ℕ} (x : HookGrid n → Bool) : Fin (gridHookWidth n) → Bool :=
  productWord (gridHookFactors x)

def gridHookProductCost (n : ℕ) : ℕ :=
  (n*n*gridHookWidth n)*gridHookWordCost n (gridHookWidth n)+productWordCost (n*n) (gridHookWidth n)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_HookGridProducts
-- END Solutions.HookGridProducts

-- BEGIN Solutions.YoungGridOperations
section p2mFlat_Solutions_YoungGridOperations

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def gridInsert {n : ℕ} (c : HookGrid n) (x : HookGrid n → Bool) : HookGrid n → Bool :=
  Function.update x c true
def gridNorth {n : ℕ} (c : HookGrid n) (x : HookGrid n → Bool) : Bool :=
  if h : c.1.val=0 then true else x (⟨c.1.val-1,by have := c.1.isLt;omega⟩,c.2)
def gridWest {n : ℕ} (c : HookGrid n) (x : HookGrid n → Bool) : Bool :=
  if h : c.2.val=0 then true else x (c.1,⟨c.2.val-1,by have := c.2.isLt;omega⟩)
def gridAddable {n : ℕ} (c : HookGrid n) (x : HookGrid n → Bool) : Bool :=
  ((!x c)&&gridNorth c x)&&gridWest c x

def successorHookWords {n : ℕ} (x : HookGrid n → Bool) : Fin (n*n) → Fin (gridHookWidth n) → Bool :=
  fun c => gridHookProductWord (gridInsert (finProdFinEquiv.symm c) x)
def successorMask {n : ℕ} (x : HookGrid n → Bool) : Fin (n*n) → Bool :=
  fun c => gridAddable (finProdFinEquiv.symm c) x

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungGridOperations
-- END Solutions.YoungGridOperations



-- BEGIN Solutions.RealRotationGates
section p2mFlat_Solutions_RealRotationGates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def realRotationUnitary (θ : ℝ) : Matrix.unitaryGroup Bool ℂ := by
  apply complexPlaneUnitary (Real.cos θ:ℂ) (-(Real.sin θ:ℂ))
  have h : (Real.cos θ:ℂ)^2+(Real.sin θ:ℂ)^2=1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  simpa only [star_neg,Complex.star_def,map_neg,Complex.conj_ofReal,neg_mul_neg,pow_two] using h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RealRotationGates
-- END Solutions.RealRotationGates

-- BEGIN Solutions.MultiplexRotations
section p2mFlat_Solutions_MultiplexRotations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def snocBitsEquiv (n : ℕ) : Bits (n+1) ≃ Bool×Bits n where
  toFun x := (x (Fin.last n),fun j => x j.castSucc)
  invFun p := Fin.snoc p.2 p.1
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv p := by
    apply Prod.ext
    · simp
    · funext j;simp

lemma blockDiagonal_bool_identity (o : Type) [DecidableEq o] :
    Matrix.blockDiagonal (fun _ : o => (1 : Op Bool))=(1 : Op (Bool×o)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.blockDiagonal_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

def blockRotationUnitary {n : ℕ} (θ : Bits n → ℝ) : Matrix.unitaryGroup (Bool×Bits n) ℂ := by
  let A := Matrix.blockDiagonal (fun x => (realRotationUnitary (θ x) : Op Bool))
  have hA : Aᴴ*A=1 := by
    dsimp only [A]
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    have hf : (fun x => (realRotationUnitary (θ x) : Op Bool)ᴴ*(realRotationUnitary (θ x) : Op Bool))=
        (fun _ : Bits n => (1 : Op Bool)) := by
      funext x
      exact (realRotationUnitary (θ x)).property.1
    rw [hf]
    exact blockDiagonal_bool_identity (Bits n)
  exact ⟨A,hA,mul_eq_one_comm.mp hA⟩

def multiplexRotation {n : ℕ} (θ : Bits n → ℝ) : Matrix.unitaryGroup (Bits (n+1)) ℂ :=
  reindexUnitaryHom (snocBitsEquiv n).symm (blockRotationUnitary θ)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_MultiplexRotations
-- END Solutions.MultiplexRotations


-- BEGIN Solutions.ComputedRotationCircuits
section p2mFlat_Solutions_ComputedRotationCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def computedBitAngle {n b : ℕ} (F : Bits (n+1) → Bits b) (w : Fin b → ℝ)
    (j : Fin b) (x : Bits n) : ℝ := if F (Fin.snoc x false) j then w j else 0

def computedAngle {n b : ℕ} (F : Bits (n+1) → Bits b) (w : Fin b → ℝ)
    (js : List (Fin b)) (x : Bits n) : ℝ := (js.map (fun j => computedBitAngle F w j x)).sum

/-  A Boolean computation of the angle bits gives a coherent rotation circuit.
Each angle bit controls one fixed elementary rotation and all work is uncomputed. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ComputedRotationCircuits
-- END Solutions.ComputedRotationCircuits

-- BEGIN Solutions.RotationAngleProgram
section p2mFlat_Solutions_RotationAngleProgram

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def hornerInitProgram : List (ArithmeticInstruction 32) :=
  [parameterInstruction (.constant 0) 0 0 23,
   parameterInstruction .multiply 22 22 26]

def angleFinishProgram : List (ArithmeticInstruction 32) :=
  [parameterInstruction (.constant 4) 0 0 29,
   parameterInstruction .multiply 22 23 30,
   parameterInstruction .multiply 29 30 30,
   parameterInstruction .divide 30 2 31,
   parameterInstruction (.constant 2) 0 0 29,
   parameterInstruction .multiply 29 2 29,
   parameterInstruction .minimum 31 29 31]

def rotationAngleProgram (b m : ℕ) : List (ArithmeticInstruction 32) :=
  rotationParameterProgram b++hornerInitProgram++hornerLoopProgram 0 m++angleFinishProgram

def rotationAngleWidth (A b m : ℕ) : ℕ := (A+b+m+4)*2^21

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RotationAngleProgram
-- END Solutions.RotationAngleProgram

-- BEGIN Solutions.RotationAngleBits
section p2mFlat_Solutions_RotationAngleBits

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def rotationAngleBits {A : ℕ} (b m : ℕ) (p q : Fin A → Bool) :
    Fin (rotationAngleWidth A b m) → Bool :=
  fun j => arithmeticWordRun (rotationAngleProgram b m)
    (rotationInputBits (padWord (rotationAngleWidth A b m) p)
      (padWord (rotationAngleWidth A b m) q)) (31,j)

def rotationAngleBooleanCost (A b m : ℕ) : ℕ :=
  let L := rotationAngleWidth A b m
  6*L+3+(30+5*m)*(32*L*wordOperationCost L)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RotationAngleBits
-- END Solutions.RotationAngleBits



-- BEGIN Solutions.DyadicAngleBits
section p2mFlat_Solutions_DyadicAngleBits

set_option autoImplicit false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def dyadicBitWeight (b r : ℕ) (j : Fin r) : ℝ := (2:ℝ)^j.val/(2:ℝ)^b

def probabilityRotationAngle (p q : ℕ) : ℝ :=
  2*Real.arctan (Real.sqrt (((q-p:ℕ):ℝ)/(q:ℝ))/(1+Real.sqrt ((p:ℝ)/(q:ℝ))))

/-  Coherent rotations controlled by polynomially computable rational
probabilities, using actual elementary gates and a whole-channel error bound. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DyadicAngleBits
-- END Solutions.DyadicAngleBits



-- BEGIN Solutions.NaturalWeightRotations
section p2mFlat_Solutions_NaturalWeightRotations

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def weightEliminationUnitary (p q : ℕ) : Matrix.unitaryGroup Bool ℂ :=
  givensUnitary (Real.sqrt (p:ℝ):ℂ) (Real.sqrt (q:ℝ):ℂ)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_NaturalWeightRotations
-- END Solutions.NaturalWeightRotations

-- BEGIN Solutions.NaturalWeightElimination
section p2mFlat_Solutions_NaturalWeightElimination

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def naturalEliminationStep {a : Type} [Fintype a] [DecidableEq a] (i j : a) (p q : ℕ) :
    Matrix.unitaryGroup a ℂ :=
  if h : i ≠ j then twoLevelUnitary i j h (weightEliminationUnitary p q) else 1

def naturalEliminationFactors {a : Type} [Fintype a] [DecidableEq a]
    (i : a) (w : a → ℕ) (p : ℕ) : List a → List (Matrix.unitaryGroup a ℂ)
  | [] => []
  | j::js => naturalEliminationFactors i w (p+w j) js++[naturalEliminationStep i j p (w j)]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_NaturalWeightElimination
-- END Solutions.NaturalWeightElimination

-- BEGIN Solutions.NaturalWeightPreparation
section p2mFlat_Solutions_NaturalWeightPreparation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def otherIndices {a : Type} [Fintype a] [DecidableEq a] (i : a) : List a :=
  (Finset.univ.erase i).toList

def naturalWeightState {a : Type} [Fintype a] (w : a → ℕ) : a → ℂ :=
  fun j => (Real.sqrt ((w j:ℝ)/((∑ k,w k:ℕ):ℝ)):ℂ)

def naturalPreparationUnitary {a : Type} [Fintype a] [DecidableEq a] (i : a) (w : a → ℕ) :
    Matrix.unitaryGroup a ℂ :=
  star (naturalEliminationFactors i w (w i) (otherIndices i)).prod

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_NaturalWeightPreparation
-- END Solutions.NaturalWeightPreparation

-- BEGIN Solutions.CommonDenominatorWeights
section p2mFlat_Solutions_CommonDenominatorWeights

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def denominatorProduct {a : Type} [Fintype a] (H : a → ℕ) : ℕ := ∏ i,H i
def commonDenominatorWeight {a : Type} [Fintype a] (H : a → ℕ) (mask : a → Bool) (i : a) : ℕ :=
  if mask i then denominatorProduct H/H i else 0

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CommonDenominatorWeights
-- END Solutions.CommonDenominatorWeights

-- BEGIN Solutions.ArithmeticSums
section p2mFlat_Solutions_ArithmeticSums

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def addRegisterInstruction {R : ℕ} (d j : Fin R) : ArithmeticInstruction R := ⟨.add,d,j,d⟩
def addRegisterProgram {R : ℕ} (d : Fin R) (sources : List (Fin R)) :
    List (ArithmeticInstruction R) := sources.map (addRegisterInstruction d)

def sumInputBits {N L : ℕ} (x : (Fin N×Fin L) → Bool) : (Fin (N+1)×Fin L) → Bool :=
  fun p => Fin.cases false (fun i => x (i,p.2)) p.1
def sumBitProgram (N : ℕ) : List (ArithmeticInstruction (N+1)) :=
  addRegisterProgram 0 (List.ofFn (fun i : Fin N => i.succ))
def sumWord {N L : ℕ} (x : (Fin N×Fin L) → Bool) : Fin L → Bool :=
  fun j => arithmeticWordRun (sumBitProgram N) (sumInputBits x) (0,j)

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_ArithmeticSums
-- END Solutions.ArithmeticSums

-- BEGIN Solutions.CommonDenominatorWords
section p2mFlat_Solutions_CommonDenominatorWords

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def commonWeightWidth (N A : ℕ) : ℕ := (A+1)*(N+1)+1
def wideDenominatorWords {N A : ℕ} (H : Fin N → Fin A → Bool) :
    (Fin N×Fin (commonWeightWidth N A)) → Bool :=
  fun z => padWord (commonWeightWidth N A) (H z.1) z.2
def denominatorProductWord {N A : ℕ} (H : Fin N → Fin A → Bool) : Fin (commonWeightWidth N A) → Bool :=
  productWord (wideDenominatorWords H)
def commonWeightWords {N A : ℕ} (H : Fin N → Fin A → Bool) (mask : Fin N → Bool) :
    (Fin N×Fin (commonWeightWidth N A)) → Bool :=
  fun z => if mask z.1 then divideWord
    (pairWordInput (denominatorProductWord H) (padWord (commonWeightWidth N A) (H z.1))) z.2 else false
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CommonDenominatorWords
-- END Solutions.CommonDenominatorWords

-- BEGIN Solutions.CommonDenominatorPrograms
section p2mFlat_Solutions_CommonDenominatorPrograms

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

abbrev DenominatorInputs (N A : ℕ) := Sum (Fin N×Fin A) (Fin N)
def inputDenominator {N A : ℕ} (x : DenominatorInputs N A → Bool) (i : Fin N) (j : Fin A) : Bool :=
  x (Sum.inl (i,j))
def inputWeightMask {N A : ℕ} (x : DenominatorInputs N A → Bool) (i : Fin N) : Bool := x (Sum.inr i)

def denominatorProductBooleanCost (N A : ℕ) : ℕ :=
  3*(N*commonWeightWidth N A)+productWordCost N (commonWeightWidth N A)
def commonWeightBooleanCost (N A : ℕ) : ℕ :=
  N*commonWeightWidth N A*(denominatorProductBooleanCost N A+3*commonWeightWidth N A+
    divisionWordCost (commonWeightWidth N A)+7)
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CommonDenominatorPrograms
-- END Solutions.CommonDenominatorPrograms

-- BEGIN Solutions.SuccessorWeightPrograms
section p2mFlat_Solutions_SuccessorWeightPrograms

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def successorWeightWidth (n : ℕ) : ℕ := commonWeightWidth (n*n) (gridHookWidth n)
def successorIntegerWeights {n : ℕ} (x : HookGrid n → Bool) : Fin (n*n) → ℕ :=
  commonDenominatorWeight (fun c => binaryValue (successorHookWords x c)) (successorMask x)

def successorWeightInputCost (n : ℕ) : ℕ :=
  (n*n*gridHookWidth n)*(3*(n*n)+gridHookProductCost n)+9*(n*n)
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorWeightPrograms
-- END Solutions.SuccessorWeightPrograms

-- BEGIN Solutions.YoungCharacters
section p2mFlat_Solutions_YoungCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngCharacter {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) : ℂ :=
  ∑ T : SYT lam.val,(youngRepresentationAt lam.val n lam.property.1 g (vT T)) T

lemma youngCharacter_eq_trace {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    youngCharacter lam g=(youngRepresentationAt lam.val n lam.property.1).character g := by
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace ℂ Finsupp.basisSingleOne]
  unfold youngCharacter Matrix.trace
  apply Finset.sum_congr rfl
  intro T hT
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,Finsupp.basisSingleOne_repr]
  rfl

lemma youngCharacter_eq_spechtCharacter {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    youngCharacter lam g=QAlgorithms.Schur.spechtCharacter lam g := by
  rw [youngCharacter_eq_trace]
  have hc := congrFun (Representation.char_iso (quantumSpechtYoungEquiv lam)) g
  have hm := congrFun (Representation.char_iso (quantumSpechtCoordinates lam)) g
  rw [← hc,hm]
  rw [matrix_character_trace]
  exact standardSpecht_trace lam g


end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCharacters
-- END Solutions.YoungCharacters


-- BEGIN Solutions.YoungSuccessorProbabilities
section p2mFlat_Solutions_YoungSuccessorProbabilities

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev YoungSuccessor (n : ℕ) (lam : Shape n) := {mu : Shape (n+1) // YoungEdge lam.val mu.val}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungSuccessorProbabilities
-- END Solutions.YoungSuccessorProbabilities

-- BEGIN Solutions.YoungGridSuccessors
section p2mFlat_Solutions_YoungGridSuccessors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def YoungCanInsert (lam : YoungDiagram) (c : ℕ×ℕ) : Prop :=
  c ∉ lam.cells ∧ (c.1=0 ∨ (c.1-1,c.2)∈lam.cells) ∧ (c.2=0 ∨ (c.1,c.2-1)∈lam.cells)

def insertYoungBox (lam : YoungDiagram) (c : ℕ×ℕ) (hc : YoungCanInsert lam c) : YoungDiagram where
  cells := insert c lam.cells
  isLowerSet := by
    intro b a hab hb
    rcases Finset.mem_insert.mp hb with he|hb
    · subst b
      by_cases ha : a=c
      · exact Finset.mem_insert.mpr (Or.inl ha)
      · have hcoord : a.1 < c.1 ∨ a.2 < c.2 := by
          by_cases hr : a.1 < c.1
          · exact Or.inl hr
          · apply Or.inr
            have he : a.1=c.1 := by have := hab.1;omega
            have hne : a.2 ≠ c.2 := fun hh => ha (Prod.ext he hh)
            have := hab.2
            omega
        apply Finset.mem_insert_of_mem
        rcases hcoord with hr|ht
        · have hmem : (c.1-1,c.2)∈lam.cells := hc.2.1.resolve_left (by omega)
          exact lam.isLowerSet (show a ≤ (c.1-1,c.2) from ⟨by omega,hab.2⟩) hmem
        · have hmem : (c.1,c.2-1)∈lam.cells := hc.2.2.resolve_left (by omega)
          exact lam.isLowerSet (show a ≤ (c.1,c.2-1) from ⟨hab.1,by omega⟩) hmem
    · exact Finset.mem_insert_of_mem (lam.isLowerSet hab hb)

lemma insertYoungBox_edge (lam : YoungDiagram) (c : ℕ×ℕ) (hc : YoungCanInsert lam c) :
    YoungEdge lam (insertYoungBox lam c hc) := by
  refine ⟨Finset.subset_insert _ _,?_⟩
  change ((insert c lam.cells)\lam.cells).card=1
  have he : (insert c lam.cells)\lam.cells={c} := by ext z;simp [hc.1]
  rw [he,Finset.card_singleton]

lemma youngEdgeCanInsert {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    YoungCanInsert mu (youngEdgeCorner h) := by
  let c := youngEdgeCorner h
  have hc := youngEdgeCorner_mem h
  refine ⟨hc.2,?_,?_⟩
  · by_cases hr : c.1=0
    · exact Or.inl hr
    · apply Or.inr
      have hn : (c.1-1,c.2)∈lam.cells := lam.isLowerSet (show (c.1-1,c.2) ≤ c from ⟨Nat.sub_le _ _,le_rfl⟩) hc.1
      have he : (c.1-1,c.2) ≠ c := by intro he;have := congrArg Prod.fst he;omega
      rw [youngEdge_insert h] at hn
      exact (Finset.mem_insert.mp hn).resolve_left he
  · by_cases ht : c.2=0
    · exact Or.inl ht
    · apply Or.inr
      have hn : (c.1,c.2-1)∈lam.cells := lam.isLowerSet (show (c.1,c.2-1) ≤ c from ⟨le_rfl,Nat.sub_le _ _⟩) hc.1
      have he : (c.1,c.2-1) ≠ c := by intro he;have := congrArg Prod.snd he;omega
      rw [youngEdge_insert h] at hn
      exact (Finset.mem_insert.mp hn).resolve_left he

lemma gridAddable_diagram_iff {n : ℕ} (lam : YoungDiagram) (c : HookGrid n) :
    gridAddable c (diagramHookGrid n lam)=true ↔ YoungCanInsert lam (c.1.val,c.2.val) := by
  by_cases hr : c.1.val=0 <;> by_cases ht : c.2.val=0 <;>
    simp [gridAddable,gridNorth,gridWest,diagramHookGrid,YoungCanInsert,hr,ht,
      Bool.and_eq_true,Bool.not_eq_true',and_assoc]

abbrev AddableGridCell {n : ℕ} (lam : Shape n) :=
  {c : HookGrid (n+1) // gridAddable c (diagramHookGrid (n+1) lam.val)=true}

def gridSuccessorShape {n : ℕ} (lam : Shape n) (c : AddableGridCell lam) : Shape (n+1) := by
  let hc := (gridAddable_diagram_iff lam.val c.val).mp c.property
  let D := insertYoungBox lam.val (c.val.1.val,c.val.2.val) hc
  have he : YoungEdge lam.val D := insertYoungBox_edge _ _ hc
  have hcard : D.cells.card=n+1 := (youngEdge_card he).trans (congrArg (fun j => j+1) lam.property.1)
  exact ⟨D,hcard,(diagram_colLen_le_card D 0).trans_eq hcard⟩

def gridSuccessor {n : ℕ} (lam : Shape n) (c : AddableGridCell lam) : YoungSuccessor n lam :=
  ⟨gridSuccessorShape lam c,insertYoungBox_edge _ _ ((gridAddable_diagram_iff lam.val c.val).mp c.property)⟩

lemma gridSuccessor_injective {n : ℕ} (lam : Shape n) : Function.Injective (gridSuccessor lam) := by
  intro c d he
  apply Subtype.ext
  have hcells : (gridSuccessorShape lam c).val.cells=(gridSuccessorShape lam d).val.cells :=
    congrArg (fun p : YoungSuccessor n lam => p.val.val.cells) he
  have hc := ((gridAddable_diagram_iff lam.val c.val).mp c.property).1
  have hmem : (c.val.1.val,c.val.2.val) ∈ (gridSuccessorShape lam d).val.cells := by
    rw [← hcells]
    exact Finset.mem_insert_self _ _
  change (c.val.1.val,c.val.2.val) ∈ insert (d.val.1.val,d.val.2.val) lam.val.cells at hmem
  have heq := (Finset.mem_insert.mp hmem).resolve_right hc
  exact Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))

lemma gridSuccessor_surjective {n : ℕ} (lam : Shape n) : Function.Surjective (gridSuccessor lam) := by
  intro mu
  let b := youngEdgeCorner mu.property
  have hb := (youngEdgeCorner_mem mu.property).1
  let c : HookGrid (n+1) :=
    (⟨b.1,(youngCell_row_lt_card mu.val.val b hb).trans_eq mu.val.property.1⟩,
     ⟨b.2,(youngCell_col_lt_card mu.val.val b hb).trans_eq mu.val.property.1⟩)
  have hc : gridAddable c (diagramHookGrid (n+1) lam.val)=true :=
    (gridAddable_diagram_iff lam.val c).mpr (youngEdgeCanInsert mu.property)
  refine ⟨⟨c,hc⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply YoungDiagram.ext
  exact (youngEdge_insert mu.property).symm

def addableGridEquivSuccessor {n : ℕ} (lam : Shape n) : AddableGridCell lam ≃ YoungSuccessor n lam :=
  Equiv.ofBijective (gridSuccessor lam) ⟨gridSuccessor_injective lam,gridSuccessor_surjective lam⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungGridSuccessors
-- END Solutions.YoungGridSuccessors


-- BEGIN Solutions.UnitaryExtensionHom
section p2mFlat_Solutions_UnitaryExtensionHom

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma unitaryExtensionMatrix_one {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (P : Matrix b a ℂ) : unitaryExtensionMatrix P (1 : Op a)=1 := by
  unfold unitaryExtensionMatrix
  rw [Matrix.mul_one]
  abel

lemma unitaryExtensionMatrix_mul {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (P : Matrix b a ℂ) (hP : Pᴴ*P=1) (U V : Op a) :
    unitaryExtensionMatrix P (U*V)=unitaryExtensionMatrix P U*unitaryExtensionMatrix P V := by
  let Q : Op b := 1-P*Pᴴ
  have hQP : Q*P=0 := by
    dsimp only [Q]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hP,Matrix.mul_one,sub_self]
  have hPQ : Pᴴ*Q=0 := by
    dsimp only [Q]
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hP,Matrix.one_mul,sub_self]
  have hQQ : Q*Q=Q := by
    change Q*(1-P*Pᴴ)=Q
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hQP,Matrix.zero_mul,sub_zero]
  change P*(U*V)*Pᴴ+Q=(P*U*Pᴴ+Q)*(P*V*Pᴴ+Q)
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  have hmain : (P*U*Pᴴ)*(P*V*Pᴴ)=P*(U*V)*Pᴴ := by
    calc
      _ = P*U*(Pᴴ*P)*V*Pᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP,Matrix.mul_one];simp only [Matrix.mul_assoc]
  have hleft : (P*U*Pᴴ)*Q=0 := by rw [Matrix.mul_assoc,hPQ,Matrix.mul_zero]
  have hright : Q*(P*V*Pᴴ)=0 := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hQP,Matrix.zero_mul,Matrix.zero_mul]
  rw [hmain,hleft,hright,hQQ,add_zero,zero_add]

def unitaryExtensionHom {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (P : Matrix b a ℂ) (hP : Pᴴ*P=1) : Matrix.unitaryGroup a ℂ →* Matrix.unitaryGroup b ℂ where
  toFun U := unitaryExtension P hP U
  map_one' := Subtype.ext (unitaryExtensionMatrix_one P)
  map_mul' U V := Subtype.ext (unitaryExtensionMatrix_mul P hP U V)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UnitaryExtensionHom
-- END Solutions.UnitaryExtensionHom

-- BEGIN Solutions.EncodedWeightPreparation
section p2mFlat_Solutions_EncodedWeightPreparation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

lemma weightIndex_bit_bound {N : ℕ} (i : Fin N) : i.val < 2^(qubits N+1) := by
  have hn : N ≤ 2^qubits N := Nat.le_pow_clog (by decide) N
  exact i.isLt.trans_le (hn.trans (Nat.pow_le_pow_right (by decide) (by omega)))

def weightIndexEncoding (N : ℕ) : Fin N ↪ Bits (qubits N+1) where
  toFun i := fun j => Nat.testBit i.val j.val
  inj' i j he := by
    have hv := congrArg binaryValue he
    rw [binaryValue_natBits (weightIndex_bit_bound i),binaryValue_natBits (weightIndex_bit_bound j)] at hv
    exact Fin.ext hv

def encodedNaturalPreparationUnitary (N : ℕ) (hN : 0 < N) (w : Fin N → ℕ) :
    Matrix.unitaryGroup (Bits (qubits N+1)) ℂ :=
  unitaryExtension (inclusionMatrix (weightIndexEncoding N)) (inclusionMatrix_isometry _)
    (naturalPreparationUnitary ⟨0,hN⟩ w)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_EncodedWeightPreparation
-- END Solutions.EncodedWeightPreparation

-- BEGIN Solutions.SuccessorPreparation
section p2mFlat_Solutions_SuccessorPreparation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def successorPreparationAtGrid (n : ℕ) (hn : 0 < n) (x : HookGrid n → Bool) :
    Matrix.unitaryGroup (Bits (qubits (n*n)+1)) ℂ :=
  encodedNaturalPreparationUnitary (n*n) (by positivity) (successorIntegerWeights x)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorPreparation
-- END Solutions.SuccessorPreparation

-- BEGIN Solutions.SubsetWordSums
section p2mFlat_Solutions_SubsetWordSums

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def subsetWordMask {N L : ℕ} (S : Finset (Fin N)) (x : (Fin N×Fin L) → Bool) :
    (Fin N×Fin L) → Bool := fun p => if p.1 ∈ S then x p else false

def subsetWordSum {N L : ℕ} (S : Finset (Fin N)) (x : (Fin N×Fin L) → Bool) : Fin L → Bool :=
  sumWord (subsetWordMask S x)

def subsetWordSumCost (N L : ℕ) : ℕ := 3*(N*L)+productWordCost N L

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_SubsetWordSums
-- END Solutions.SubsetWordSums

-- BEGIN Solutions.CommonWeightPartialSums
section p2mFlat_Solutions_CommonWeightPartialSums

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def commonWeightPartialWord {N A : ℕ} (S : Finset (Fin N)) (H : Fin N → Fin A → Bool) (mask : Fin N → Bool) :
    Fin (commonWeightWidth N A) → Bool := subsetWordSum S (commonWeightWords H mask)
def commonWeightPartialCost (N A : ℕ) : ℕ :=
  commonWeightBooleanCost N A+subsetWordSumCost N (commonWeightWidth N A)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CommonWeightPartialSums
-- END Solutions.CommonWeightPartialSums

-- BEGIN Solutions.SuccessorPartialWeights
section p2mFlat_Solutions_SuccessorPartialWeights

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def successorPartialWeightWord {n : ℕ} (S : Finset (Fin (n*n))) (x : HookGrid n → Bool) :
    Fin (successorWeightWidth n) → Bool :=
  commonWeightPartialWord S (successorHookWords x) (successorMask x)

def successorPartialWeightBooleanCost (n : ℕ) : ℕ :=
  successorWeightInputCost n+commonWeightPartialCost (n*n) (gridHookWidth n)

def unflattenHookGrid {n : ℕ} (x : Bits (n*n)) : HookGrid n → Bool := fun c => x (finProdFinEquiv c)
def flattenedSuccessorWeights {n : ℕ} (x : Bits (n*n)) : Fin (n*n) → ℕ :=
  successorIntegerWeights (unflattenHookGrid x)
def flattenedSuccessorPartialWord {n : ℕ} (S : Finset (Fin (n*n))) (x : Bits (n*n)) :
    Bits (successorWeightWidth n) := successorPartialWeightWord S (unflattenHookGrid x)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorPartialWeights
-- END Solutions.SuccessorPartialWeights

-- BEGIN Solutions.AdjointCircuits
section p2mFlat_Solutions_AdjointCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def adjointGate {w : ℕ} : Gate w → Gate w
  | .one i U => .one i (star U)
  | .two i j hij U => .two i j hij (star U)

def adjointCircuit {n : ℕ} (C : Circuit n n) : Circuit n n where
  wires := C.wires
  input_fits := C.input_fits
  output := ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩,
    fun i j h => Fin.ext (congrArg (fun z : Fin C.wires => z.val) h)⟩
  gates := C.gates.reverse.map adjointGate

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_AdjointCircuits
-- END Solutions.AdjointCircuits

-- BEGIN Solutions.RegisterControlledUnitaries
section p2mFlat_Solutions_RegisterControlledUnitaries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def appendBitsEquiv (a b : ℕ) : Bits (a+b) ≃ Bits a×Bits b where
  toFun x := (fun i => x (i.castAdd b),fun j => x (j.natAdd a))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv p := by
    apply Prod.ext <;> funext i <;> simp

lemma blockDiagonal_identity {p q : Type} [DecidableEq p] [DecidableEq q] :
    Matrix.blockDiagonal (fun _ : q => (1 : Op p))=(1 : Op (p×q)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.blockDiagonal_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

def blockFamilyUnitary {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (U : q → Matrix.unitaryGroup p ℂ) : Matrix.unitaryGroup (p×q) ℂ := by
  let A := Matrix.blockDiagonal (fun j => (U j : Op p))
  have hA : Aᴴ*A=1 := by
    dsimp only [A]
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    have he : (fun j => (U j : Op p)ᴴ*(U j : Op p))=(fun _ : q => (1 : Op p)) := by
      funext j
      exact (U j).property.1
    rw [he,blockDiagonal_identity]
  exact ⟨A,hA,mul_eq_one_comm.mp hA⟩

def registerControlledUnitary {a b : ℕ} (U : Bits a → Matrix.unitaryGroup (Bits b) ℂ) :
    Matrix.unitaryGroup (Bits (a+b)) ℂ :=
  reindexUnitaryHom ((appendBitsEquiv a b).trans (Equiv.prodComm _ _)).symm (blockFamilyUnitary U)

lemma registerControlledUnitary_mul {a b : ℕ}
    (U V : Bits a → Matrix.unitaryGroup (Bits b) ℂ) :
    (registerControlledUnitary (fun x => U x*V x) : Op (Bits (a+b)))=
      (registerControlledUnitary U : Op (Bits (a+b)))*(registerControlledUnitary V : Op (Bits (a+b))) := by
  change Matrix.reindex _ _ (Matrix.blockDiagonal (fun x => (U x : Op (Bits b))*(V x : Op (Bits b))))=
    Matrix.reindex _ _ (Matrix.blockDiagonal (fun x => (U x : Op (Bits b))))*
      Matrix.reindex _ _ (Matrix.blockDiagonal (fun x => (V x : Op (Bits b))))
  rw [reindex_mul,← Matrix.blockDiagonal_mul]

lemma registerControlledUnitary_one (a b : ℕ) :
    (registerControlledUnitary (fun _ : Bits a => (1 : Matrix.unitaryGroup (Bits b) ℂ)) : Op (Bits (a+b)))=1 := by
  change Matrix.reindex _ _ (Matrix.blockDiagonal (fun _ : Bits a => (1 : Op (Bits b))))=1
  rw [blockDiagonal_identity,reindex_one]

def registerFiberEmbedding {a b : ℕ} (z : Bits a) : Bits b ↪ Bits (a+b) where
  toFun y := (appendBitsEquiv a b).symm (z,y)
  inj' y y' h := by
    have he := congrArg (appendBitsEquiv a b) h
    simpa using congrArg Prod.snd he

lemma registerFiber_prefix {a b : ℕ} (z : Bits a) (y : Bits b) :
    (fun i => registerFiberEmbedding z y (i.castAdd b))=z :=
  congrArg Prod.fst ((appendBitsEquiv a b).apply_symm_apply (z,y))
lemma registerFiber_suffix {a b : ℕ} (z : Bits a) (y : Bits b) :
    (fun j => registerFiberEmbedding z y (j.natAdd a))=y :=
  congrArg Prod.snd ((appendBitsEquiv a b).apply_symm_apply (z,y))

end RandomDimReduction.Channel

namespace RandomDimReduction.Channel
open Matrix
open scoped Matrix ComplexConjugate
attribute [local instance] Classical.propDecidable Classical.decEq

def registerControlledUnitaryHom (a b : ℕ) :
    (Bits a → Matrix.unitaryGroup (Bits b) ℂ) →* Matrix.unitaryGroup (Bits (a+b)) ℂ where
  toFun := registerControlledUnitary
  map_one' := Subtype.ext (registerControlledUnitary_one a b)
  map_mul' U V := Subtype.ext (registerControlledUnitary_mul U V)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RegisterControlledUnitaries
-- END Solutions.RegisterControlledUnitaries


-- BEGIN Solutions.PartialWeightPreparation
section p2mFlat_Solutions_PartialWeightPreparation

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def partialWeightPreparationStep {N b : ℕ} (e : Fin N ↪ Bits b) (i j : Fin N)
    (w : Fin N → ℕ) (S : Finset (Fin N)) : Matrix.unitaryGroup (Bits b) ℂ :=
  if h : i≠j then twoLevelUnitary (e i) (e j) (fun he => h (e.injective he))
    (realRotationUnitary (probabilityRotationAngle (∑ k ∈ S,w k) (∑ k ∈ insert j S,w k))) else 1

def partialWeightPreparationFactors {a N b : ℕ} (e : Fin N ↪ Bits b) (i : Fin N)
    (w : Bits a → Fin N → ℕ) : Finset (Fin N) → List (Fin N) → List (Matrix.unitaryGroup (Bits (a+b)) ℂ)
  | _,[] => []
  | S,j::js => registerControlledUnitary (fun z => partialWeightPreparationStep e i j (w z) S)::
      partialWeightPreparationFactors e i w (insert j S) js

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PartialWeightPreparation
-- END Solutions.PartialWeightPreparation

-- BEGIN Solutions.NestedControlledRotations
section p2mFlat_Solutions_NestedControlledRotations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def nestedRotationAngle {a b : ℕ} (θ : Bits a → Bits b → ℝ) (x : Bits (a+b)) : ℝ :=
  θ (fun i => x (i.castAdd b)) (fun j => x (j.natAdd a))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_NestedControlledRotations
-- END Solutions.NestedControlledRotations

-- BEGIN Solutions.CleanProbabilityRotations
section p2mFlat_Solutions_CleanProbabilityRotations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def probabilityAngleBits {n A : ℕ} (p q : Bits n → Bits A) (b : ℕ) :
    Bits (n+1) → Bits (rotationAngleWidth A (b+8) (b+2)) :=
  fun x => rotationAngleBits (b+8) (b+2) (p (fun j => x j.castSucc)) (q (fun j => x j.castSucc))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CleanProbabilityRotations
-- END Solutions.CleanProbabilityRotations


-- BEGIN Solutions.ProbabilityWordCompletion
section p2mFlat_Solutions_ProbabilityWordCompletion

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def wordIsZero {A : ℕ} (q : Fin A → Bool) : Bool := bitsEqual q (fun _ => false)
def positiveDenominatorWord {A : ℕ} (q : Fin A → Bool) : Fin A → Bool :=
  fun j => if wordIsZero q then Nat.testBit 1 j.val else q j
def completedProbabilityWord {A : ℕ} (p q : Fin A → Bool) : Fin A → Bool :=
  fun j => if wordIsZero q then Nat.testBit 1 j.val else minWord p q j

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ProbabilityWordCompletion
-- END Solutions.ProbabilityWordCompletion

-- BEGIN Solutions.CompletedProbabilityRotations
section p2mFlat_Solutions_CompletedProbabilityRotations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def completedNumeratorCost (A sp sq : ℕ) : ℕ := sp+sq+A*(2*A+10+A*(11*A+7))
def positiveDenominatorCost (A sq : ℕ) : ℕ := sq+A*(2*A+10)

def switchedWord {A : ℕ} (c : Bool) (p q : Fin A → Bool) : Fin A → Bool := fun j => if c then p j else q j

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CompletedProbabilityRotations
-- END Solutions.CompletedProbabilityRotations

-- BEGIN Solutions.ParameterZeroRotations
section p2mFlat_Solutions_ParameterZeroRotations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def parameterZeroRotationCost (a b A sp sq r : ℕ) : ℕ :=
  10^68*(a+b+A+r+completedNumeratorCost A (A*(2*b+3+sp+sq+4)) sq+
    positiveDenominatorCost A sq+2)^7

/-  A parameter-dependent rotation on two selected label words, first in the
canonical zero/last-bit position, is compiled without measuring parameters. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ParameterZeroRotations
-- END Solutions.ParameterZeroRotations

-- BEGIN Solutions.ReversibleWireMaps
section p2mFlat_Solutions_ReversibleWireMaps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def mapReversibleOp {w v : ℕ} (e : Fin w ↪ Fin v) : ReversibleOp w → ReversibleOp v
  | .bitNot t => .bitNot (e t)
  | .bitXor a t h => .bitXor (e a) (e t) (fun he => h (e.injective he))
  | .bitAndXor a b t ha hb => .bitAndXor (e a) (e b) (e t)
      (fun he => ha (e.injective he)) (fun he => hb (e.injective he))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ReversibleWireMaps
-- END Solutions.ReversibleWireMaps

-- BEGIN Solutions.RegisterPermutations
section p2mFlat_Solutions_RegisterPermutations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def suffixWire (a b : ℕ) : Fin b ↪ Fin (a+b) :=
  ⟨fun i : Fin b => i.natAdd a,fun i j h => Fin.ext (by have := congrArg Fin.val h; simpa using this)⟩

def registerSuffixPermutation (a : ℕ) {b : ℕ} (p : Bits b ≃ Bits b) : Bits (a+b) ≃ Bits (a+b) :=
  (appendBitsEquiv a b).trans ((Equiv.prodCongr (Equiv.refl _) p).trans (appendBitsEquiv a b).symm)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RegisterPermutations
-- END Solutions.RegisterPermutations

-- BEGIN Solutions.AffinePairFixedTarget
section p2mFlat_Solutions_AffinePairFixedTarget

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def swapWireProgram {n : ℕ} (i j : Fin n) (hij : i ≠ j) : List (ReversibleOp n) :=
  [.bitXor i j hij,.bitXor j i hij.symm,.bitXor i j hij]

lemma swapWireProgram_action {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x : Bits n) :
    evaluateReversibleProgram (swapWireProgram i j hij) x=(fun k => x (Equiv.swap i j k)) := by
  funext k
  by_cases hki : k=i
  · subst k
    cases hi : x i <;> cases hj : x j <;>
      simp [swapWireProgram,evaluateReversibleProgram_cons,evaluateReversibleProgram,
        reversibleOpEquiv,xorWireEquiv,Function.update,hij,Ne.symm hij,hi,hj]
  · by_cases hkj : k=j
    · subst k
      cases hi : x i <;> cases hj : x j <;>
        simp [swapWireProgram,evaluateReversibleProgram_cons,evaluateReversibleProgram,
          reversibleOpEquiv,xorWireEquiv,Function.update,hij,Ne.symm hij,hi,hj]
    · simp [swapWireProgram,evaluateReversibleProgram_cons,evaluateReversibleProgram,
        reversibleOpEquiv,xorWireEquiv,Function.update,hki,hkj,Equiv.swap_apply_of_ne_of_ne hki hkj]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_AffinePairFixedTarget
-- END Solutions.AffinePairFixedTarget

-- BEGIN Solutions.ParameterTwoLevelRotations
section p2mFlat_Solutions_ParameterTwoLevelRotations

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def parameterTwoLevelRotationCost (a b A sp sq r : ℕ) : ℕ :=
  parameterZeroRotationCost a b A sp sq r+2*(a+(b+1)+5*(2*(b+1)+3))

/-  Selected label coordinates may be arbitrary fixed binary words. Affine
NOT/CNOT preprocessing moves them to the canonical rotation position. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ParameterTwoLevelRotations
-- END Solutions.ParameterTwoLevelRotations





-- BEGIN Solutions.SuccessorPreparationCircuit
section p2mFlat_Solutions_SuccessorPreparationCircuit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev successorPreparationRegisterWidth (n : ℕ) : ℕ := n*n+(qubits (n*n)+1)
def successorPreparationControlled (n : ℕ) (hn : 0 < n) :
    Matrix.unitaryGroup (Bits (successorPreparationRegisterWidth n)) ℂ :=
  registerControlledUnitary (fun x => successorPreparationAtGrid n hn (unflattenHookGrid x))

def successorPreparationCircuitCost (n r : ℕ) : ℕ :=
  successorPreparationRegisterWidth n+(n*n-1)*parameterTwoLevelRotationCost (n*n) (qubits (n*n))
    (successorWeightWidth n) (successorPartialWeightBooleanCost n) (successorPartialWeightBooleanCost n)
    (r+(successorPreparationRegisterWidth n+2)*(n*n-1))

/-  The successor-amplitude preparation is implemented with coherent arithmetic
on the diagram register, including a unitary completion on invalid diagrams. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorPreparationCircuit
-- END Solutions.SuccessorPreparationCircuit

-- BEGIN Solutions.SelectedWireCircuits
section p2mFlat_Solutions_SelectedWireCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def selectedCircuitWire {n v : ℕ} (C : Circuit n n) (e : Fin n ↪ Fin v) :
    Fin C.wires ↪ Fin (v+C.wires) where
  toFun i := if hi : i.val < n then ⟨(e ⟨i.val,hi⟩).val,by have := (e ⟨i.val,hi⟩).isLt;omega⟩
    else ⟨v+i.val,by omega⟩
  inj' := by
    intro i j h
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp only [dif_pos hi,dif_pos hj] at h
      have he : e ⟨i.val,hi⟩=e ⟨j.val,hj⟩ :=
        Fin.ext (congrArg (fun z : Fin (v+C.wires) => z.val) h)
      exact Fin.ext (congrArg (fun z : Fin n => z.val) (e.injective he))
    · simp only [dif_pos hi,dif_neg hj] at h
      have hh := congrArg Fin.val h
      have := (e ⟨i.val,hi⟩).isLt
      simp only at hh
      omega
    · simp only [dif_neg hi,dif_pos hj] at h
      have hh := congrArg Fin.val h
      have := (e ⟨j.val,hj⟩).isLt
      simp only at hh
      omega
    · simp only [dif_neg hi,dif_neg hj] at h
      apply Fin.ext
      have hh := congrArg Fin.val h
      simp only at hh
      omega

def selectedCircuit {n v : ℕ} (C : Circuit n n) (e : Fin n ↪ Fin v) : Circuit v v where
  wires := v+C.wires
  input_fits := by omega
  output := ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (fun z : Fin (v+C.wires) => z.val) h)⟩
  gates := C.gates.map (mapGate (selectedCircuitWire C e))

def selectedCircuitEnvironment {n v : ℕ} (C : Circuit n n) (e : Fin n ↪ Fin v)
    (env : Unselected e → Bool) (t : Unselected (selectedCircuitWire C e)) : Bool :=
  if ht : t.val.val < v then env ⟨⟨t.val.val,ht⟩,by
    intro i hi
    apply t.property ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩
    apply Fin.ext
    simp only [selectedCircuitWire,Function.Embedding.coeFn_mk,dif_pos i.isLt]
    exact congrArg Fin.val hi⟩ else false

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SelectedWireCircuits
-- END Solutions.SelectedWireCircuits

-- BEGIN Solutions.UnitaryWireLifting
section p2mFlat_Solutions_UnitaryWireLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def liftWireUnitary {v w : ℕ} (e : Fin v ↪ Fin w) (U : Matrix.unitaryGroup (Bits v) ℂ) :
    Matrix.unitaryGroup (Bits w) ℂ :=
  ⟨liftWireMatrix e U,Unitary.map_mem (reindexStarAlgEquiv (splitSelected e).symm)
    (Matrix.kronecker_mem_unitary U.property (show (1 : Op (Unselected e → Bool))∈unitary _ from one_mem _))⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UnitaryWireLifting
-- END Solutions.UnitaryWireLifting

-- BEGIN Solutions.SuccessorControlledColumns
section p2mFlat_Solutions_SuccessorControlledColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def flattenHookGrid {n : ℕ} (x : HookGrid n → Bool) : Bits (n*n) := fun j => x (finProdFinEquiv.symm j)

lemma unflatten_flattenHookGrid {n : ℕ} (x : HookGrid n → Bool) :
    unflattenHookGrid (flattenHookGrid x)=x := by
  funext j
  simp only [unflattenHookGrid,flattenHookGrid,Equiv.symm_apply_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorControlledColumns
-- END Solutions.SuccessorControlledColumns

-- BEGIN Solutions.FourRegisterLayout
section p2mFlat_Solutions_FourRegisterLayout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev FourRegisterIndex (a b c d : ℕ) := (Fin a⊕Fin b)⊕(Fin c⊕Fin d)
abbrev FourRegisterWord (a b c d : ℕ) := Bits ((a+b)+(c+d))

def fourIndexEquiv (a b c d : ℕ) : FourRegisterIndex a b c d ≃ Fin ((a+b)+(c+d)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

def packFour {a b c d : ℕ} (A : Bits a) (B : Bits b) (C : Bits c) (D : Bits d) : FourRegisterWord a b c d :=
  fun j => match (fourIndexEquiv a b c d).symm j with
    | .inl (.inl i) => A i
    | .inl (.inr i) => B i
    | .inr (.inl i) => C i
    | .inr (.inr i) => D i

def fourWireA (a b c d : ℕ) (i : Fin a) : Fin ((a+b)+(c+d)) := fourIndexEquiv a b c d (.inl (.inl i))
def fourWireB (a b c d : ℕ) (i : Fin b) : Fin ((a+b)+(c+d)) := fourIndexEquiv a b c d (.inl (.inr i))
def fourWireC (a b c d : ℕ) (i : Fin c) : Fin ((a+b)+(c+d)) := fourIndexEquiv a b c d (.inr (.inl i))
def fourWireD (a b c d : ℕ) (i : Fin d) : Fin ((a+b)+(c+d)) := fourIndexEquiv a b c d (.inr (.inr i))

@[simp] lemma packFour_A {a b c d : ℕ} (A : Bits a) (B : Bits b) (C : Bits c) (D : Bits d) (i : Fin a) :
    packFour A B C D (fourWireA a b c d i)=A i := by simp [packFour,fourWireA]
@[simp] lemma packFour_B {a b c d : ℕ} (A : Bits a) (B : Bits b) (C : Bits c) (D : Bits d) (i : Fin b) :
    packFour A B C D (fourWireB a b c d i)=B i := by simp [packFour,fourWireB]
@[simp] lemma packFour_C {a b c d : ℕ} (A : Bits a) (B : Bits b) (C : Bits c) (D : Bits d) (i : Fin c) :
    packFour A B C D (fourWireC a b c d i)=C i := by simp [packFour,fourWireC]
@[simp] lemma packFour_D {a b c d : ℕ} (A : Bits a) (B : Bits b) (C : Bits c) (D : Bits d) (i : Fin d) :
    packFour A B C D (fourWireD a b c d i)=D i := by simp [packFour,fourWireD]

def fourMidSumEmbedding (a b c d : ℕ) : Fin b⊕Fin c ↪ FourRegisterIndex a b c d where
  toFun := Sum.elim (fun i => .inl (.inr i)) (fun j => .inr (.inl j))
  inj' x y h := by cases x <;> cases y <;> cases h <;> rfl

def fourTransferSumEmbedding (a b c d : ℕ) : Fin b⊕Fin d ↪ FourRegisterIndex a b c d where
  toFun := Sum.elim (fun i => .inl (.inr i)) (fun j => .inr (.inr j))
  inj' x y h := by cases x <;> cases y <;> cases h <;> rfl

def fourMidSelection (a b c d : ℕ) : Fin (b+c) ↪ Fin ((a+b)+(c+d)) :=
  (finSumFinEquiv.symm.toEmbedding.trans (fourMidSumEmbedding a b c d)).trans (fourIndexEquiv a b c d).toEmbedding

def fourTransferSelection (a b c d : ℕ) : Fin (b+d) ↪ Fin ((a+b)+(c+d)) :=
  (finSumFinEquiv.symm.toEmbedding.trans (fourTransferSumEmbedding a b c d)).trans (fourIndexEquiv a b c d).toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourRegisterLayout
-- END Solutions.FourRegisterLayout


-- BEGIN Solutions.FourRegisterPreparation
section p2mFlat_Solutions_FourRegisterPreparation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourPrepSelection (a b c d : ℕ) : Fin (a+b) ↪ Fin ((a+b)+(c+d)) := prefixEmbedding (a+b) (c+d)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourRegisterPreparation
-- END Solutions.FourRegisterPreparation

-- BEGIN Solutions.WordArithmeticCombinators
section p2mFlat_Solutions_WordArithmeticCombinators

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def constantWord (w N : ℕ) : Fin w → Bool := fun j => Nat.testBit N j.val

lemma constantWord_value {w N : ℕ} (hN : N < 2^w) : binaryValue (constantWord w N)=N :=
  binaryValue_natBits hN

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_WordArithmeticCombinators
-- END Solutions.WordArithmeticCombinators

-- BEGIN Solutions.GridCandidateArithmetic
section p2mFlat_Solutions_GridCandidateArithmetic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def candidateQuotientWord {w : ℕ} (B : ℕ) (x : (Fin w → Bool)) : (Fin w → Bool) :=
  WordOp.divide.wordValue x (constantWord w B)
def candidateMultipleWord {w : ℕ} (B : ℕ) (x : (Fin w → Bool)) : (Fin w → Bool) :=
  WordOp.multiply.wordValue (candidateQuotientWord B x) (constantWord w B)
def candidateRemainderWord {w : ℕ} (B : ℕ) (x : (Fin w → Bool)) : (Fin w → Bool) :=
  WordOp.subtract.wordValue x (candidateMultipleWord B x)
def candidateQuotientCost (w : ℕ) : ℕ := 3*w+wordOperationCost w

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GridCandidateArithmetic
-- END Solutions.GridCandidateArithmetic

-- BEGIN Solutions.GridCandidateCodec
section p2mFlat_Solutions_GridCandidateCodec

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def candidateDecodeWord {w : ℕ} (q B : ℕ) (x : Fin w → Bool) : Fin (q+q) → Bool :=
  Fin.addCases (padWord q (candidateQuotientWord B x)) (padWord q (candidateRemainderWord B x))

def candidateEncodeWord (w : ℕ) {q : ℕ} (B : ℕ) (y : Fin (q+q) → Bool) : Fin w → Bool :=
  WordOp.add.wordValue
    (WordOp.multiply.wordValue (padWord w (fun j : Fin q => y (j.castAdd q))) (constantWord w B))
    (padWord w (fun j : Fin q => y (j.natAdd q)))

def candidateDecodeCost (w q : ℕ) : ℕ := 3*candidateQuotientCost w+wordOperationCost w+6*q
def candidateEncodeCost (w : ℕ) : ℕ := 9*w+2*wordOperationCost w

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GridCandidateCodec
-- END Solutions.GridCandidateCodec

-- BEGIN Solutions.DisjointWireSwaps
section p2mFlat_Solutions_DisjointWireSwaps

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma exists_disjointWireSwaps_subset {n w : ℕ} (u v : Fin n ↪ Fin w)
    (hd : ∀ i j,u i≠v j) (S : Finset (Fin n)) :
    ∃ ops : List (ReversibleOp w),ops.length ≤ 3*S.card ∧
      (∀ x i,evaluateReversibleProgram ops x (u i)=if i∈S then x (v i) else x (u i)) ∧
      (∀ x i,evaluateReversibleProgram ops x (v i)=if i∈S then x (u i) else x (v i)) ∧
      (∀ x k,(∀ i,u i≠k) → (∀ i,v i≠k) → evaluateReversibleProgram ops x k=x k) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by intros;simp [evaluateReversibleProgram],by intros;simp [evaluateReversibleProgram],by intros;rfl⟩
  | @insert j S hjs ih =>
    obtain ⟨ops,hlen,hu,hv,ho⟩ := ih
    let ss := swapWireProgram (u j) (v j) (hd j j)
    refine ⟨ops++ss,?_,?_,?_,?_⟩
    · simp only [List.length_append,ss,swapWireProgram,List.length_cons,List.length_nil,
        Finset.card_insert_of_notMem hjs]
      omega
    · intro x i
      rw [evaluateReversibleProgram_append,Equiv.trans_apply,swapWireProgram_action]
      dsimp only
      by_cases hij : i=j
      · subst i
        rw [Equiv.swap_apply_left,hv]
        simp [hjs]
      · have hui : u i≠u j := fun he => hij (u.injective he)
        rw [Equiv.swap_apply_of_ne_of_ne hui (hd i j),hu]
        simp only [Finset.mem_insert,hij,false_or]
    · intro x i
      rw [evaluateReversibleProgram_append,Equiv.trans_apply,swapWireProgram_action]
      dsimp only
      by_cases hij : i=j
      · subst i
        rw [Equiv.swap_apply_right,hu]
        simp [hjs]
      · have hvi : v i≠v j := fun he => hij (v.injective he)
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm (hd j i)) hvi,hv]
        simp only [Finset.mem_insert,hij,false_or]
    · intro x k hku hkv
      rw [evaluateReversibleProgram_append,Equiv.trans_apply,swapWireProgram_action]
      dsimp only
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm (hku j)) (Ne.symm (hkv j))]
      exact ho x k hku hkv

lemma exists_disjointWireSwaps {n w : ℕ} (u v : Fin n ↪ Fin w)
    (hd : ∀ i j,u i≠v j) :
    ∃ ops : List (ReversibleOp w),ops.length ≤ 3*n ∧
      (∀ x i,evaluateReversibleProgram ops x (u i)=x (v i)) ∧
      (∀ x i,evaluateReversibleProgram ops x (v i)=x (u i)) ∧
      (∀ x k,(∀ i,u i≠k) → (∀ i,v i≠k) → evaluateReversibleProgram ops x k=x k) := by
  obtain ⟨ops,hlen,hu,hv,ho⟩ := exists_disjointWireSwaps_subset u v hd Finset.univ
  exact ⟨ops,by simpa using hlen,by simpa using hu,by simpa using hv,ho⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DisjointWireSwaps
-- END Solutions.DisjointWireSwaps

-- BEGIN Solutions.InjectionCircuitLayout
section p2mFlat_Solutions_InjectionCircuitLayout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def injectionFirstWire (a b s t : ℕ) : Fin (a+s+b) ↪ Fin (a+s+b+t) where
  toFun i := ⟨i.val,by omega⟩
  inj' i j h := by
    apply Fin.ext
    exact congrArg (fun z : Fin (a+s+b+t) => z.val) h

def injectionSecondWire (a b s t : ℕ) : Fin (b+t+a) ↪ Fin (a+s+b+t) where
  toFun i := if h : i.val < b+t then ⟨a+s+i.val,by omega⟩ else ⟨i.val-(b+t),by omega⟩
  inj' i j he := by
    apply Fin.ext
    have hv := congrArg Fin.val he
    dsimp only at hv
    by_cases hi : i.val < b+t <;> by_cases hj : j.val < b+t <;> simp [hi,hj] at hv <;> omega

def injectionState {a b : ℕ} (s t : ℕ) (x : Bits a) (z : Bits b) : Bits (a+s+b+t) :=
  fun i => if h : i.val < a then x ⟨i.val,h⟩ else
    if h' : i.val < a+s then false else
      if h'' : i.val < a+s+b then z ⟨i.val-(a+s),by omega⟩ else false

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InjectionCircuitLayout
-- END Solutions.InjectionCircuitLayout

-- BEGIN Solutions.InjectionCircuitProgram
section p2mFlat_Solutions_InjectionCircuitProgram

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def injectionProgram {a b : ℕ} (F : BoolCircuit a b) (hF : F.WellFormed)
    (G : BoolCircuit b a) (hG : G.WellFormed) : List (ReversibleOp (a+F.size+b+G.size)) :=
  (booleanComputeProgram F hF).map (mapReversibleOp (injectionFirstWire a b F.size G.size)) ++
    (booleanComputeProgram G hG).map (mapReversibleOp (injectionSecondWire a b F.size G.size))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InjectionCircuitProgram
-- END Solutions.InjectionCircuitProgram

-- BEGIN Solutions.InjectionCircuit
section p2mFlat_Solutions_InjectionCircuit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def injectionOutput (a b s t : ℕ) : Fin b ↪ Fin (a+s+b+t) where
  toFun j := ⟨a+s+j.val,by omega⟩
  inj' i j h := by
    apply Fin.ext
    have he := congrArg (fun z : Fin (a+s+b+t) => z.val) h
    dsimp at he
    omega

abbrev injectionCircuit {a b : ℕ} (F : BoolCircuit a b) (hF : F.WellFormed)
    (G : BoolCircuit b a) (hG : G.WellFormed) : Circuit a b where
  wires := a+F.size+b+G.size
  input_fits := by omega
  output := injectionOutput a b F.size G.size
  gates := (injectionProgram F hF G hG).flatMap compileReversibleOp

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InjectionCircuit
-- END Solutions.InjectionCircuit

-- BEGIN Solutions.ProgramCleanCircuits
section p2mFlat_Solutions_ProgramCleanCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def prefixPadBits {n w : ℕ} (x : Bits n) : Bits w :=
  fun i => if h : i.val < n then x ⟨i.val,h⟩ else false

def programCleanCircuit {n w : ℕ} (hn : n ≤ w) (ops : List (ReversibleOp w)) : Circuit n n where
  wires := w
  input_fits := hn
  output := ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt hn⟩,fun i j h => Fin.ext (congrArg (fun z : Fin w => z.val) h)⟩
  gates := ops.flatMap compileReversibleOp

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ProgramCleanCircuits
-- END Solutions.ProgramCleanCircuits

-- BEGIN Solutions.InjectionCleanupSwaps
section p2mFlat_Solutions_InjectionCleanupSwaps

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def injectionPrefixWire (n s t : ℕ) : Fin n ↪ Fin (n+s+n+t) where
  toFun i := ⟨i.val,by have := i.isLt;omega⟩
  inj' i j h := Fin.ext (congrArg (fun z : Fin (n+s+n+t) => z.val) h)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InjectionCleanupSwaps
-- END Solutions.InjectionCleanupSwaps


-- BEGIN Solutions.CleanBooleanOracles
section p2mFlat_Solutions_CleanBooleanOracles

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def xorTargetWord {a b : ℕ} (f : Bits a → Bits b) (x : Bits (a+b)) : Bits (a+b) :=
  Fin.addCases (fun i => x (i.castAdd b))
    (fun j => Bool.xor (f (fun i => x (i.castAdd b)) j) (x (j.natAdd a)))

lemma xorTargetWord_prefix {a b : ℕ} (f : Bits a → Bits b) (x : Bits (a+b)) :
    (fun i : Fin a => xorTargetWord f x (i.castAdd b))=(fun i => x (i.castAdd b)) := by
  funext i
  simp only [xorTargetWord,Fin.addCases_left]
lemma xorTargetWord_suffix {a b : ℕ} (f : Bits a → Bits b) (x : Bits (a+b)) (j : Fin b) :
    xorTargetWord f x (j.natAdd a)=Bool.xor (f (fun i => x (i.castAdd b)) j) (x (j.natAdd a)) := by
  simp only [xorTargetWord,Fin.addCases_right]

lemma xorTargetWord_involutive {a b : ℕ} (f : Bits a → Bits b) : Function.Involutive (xorTargetWord f) := by
  intro x
  apply (appendBitsEquiv a b).injective
  apply Prod.ext
  · exact (xorTargetWord_prefix f _).trans (xorTargetWord_prefix f x)
  · funext j
    change xorTargetWord f (xorTargetWord f x) (j.natAdd a)=x (j.natAdd a)
    rw [xorTargetWord_suffix,xorTargetWord_prefix,xorTargetWord_suffix]
    cases f (fun i => x (i.castAdd b)) j <;> cases x (j.natAdd a) <;> rfl

def xorTargetPermutation {a b : ℕ} (f : Bits a → Bits b) : Bits (a+b) ≃ Bits (a+b) :=
  (xorTargetWord_involutive f).toPerm (xorTargetWord f)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CleanBooleanOracles
-- END Solutions.CleanBooleanOracles

-- BEGIN Solutions.CleanFirstBooleanOracles
section p2mFlat_Solutions_CleanFirstBooleanOracles

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def xorFirstWord {a b : ℕ} (f : Bits b → Bits a) (x : Bits (a+b)) : Bits (a+b) :=
  Fin.addCases (fun i => Bool.xor (f (fun j => x (j.natAdd a)) i) (x (i.castAdd b)))
    (fun j => x (j.natAdd a))

lemma xorFirstWord_prefix {a b : ℕ} (f : Bits b → Bits a) (x : Bits (a+b)) (i : Fin a) :
    xorFirstWord f x (i.castAdd b)=Bool.xor (f (fun j => x (j.natAdd a)) i) (x (i.castAdd b)) := by
  simp only [xorFirstWord,Fin.addCases_left]
lemma xorFirstWord_suffix {a b : ℕ} (f : Bits b → Bits a) (x : Bits (a+b)) :
    (fun j : Fin b => xorFirstWord f x (j.natAdd a))=(fun j => x (j.natAdd a)) := by
  funext j
  simp only [xorFirstWord,Fin.addCases_right]

lemma xorFirstWord_involutive {a b : ℕ} (f : Bits b → Bits a) : Function.Involutive (xorFirstWord f) := by
  intro x
  apply (appendBitsEquiv a b).injective
  apply Prod.ext
  · funext i
    change xorFirstWord f (xorFirstWord f x) (i.castAdd b)=x (i.castAdd b)
    rw [xorFirstWord_prefix,xorFirstWord_suffix,xorFirstWord_prefix]
    cases f (fun j => x (j.natAdd a)) i <;> cases x (i.castAdd b) <;> rfl
  · exact (xorFirstWord_suffix f _).trans (xorFirstWord_suffix f x)

def xorFirstPermutation {a b : ℕ} (f : Bits b → Bits a) : Bits (a+b) ≃ Bits (a+b) :=
  (xorFirstWord_involutive f).toPerm (xorFirstWord f)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CleanFirstBooleanOracles
-- END Solutions.CleanFirstBooleanOracles

-- BEGIN Solutions.OneHotOracles
section p2mFlat_Solutions_OneHotOracles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def oneHotWord {N w : ℕ} (e : Fin N ↪ Bits w) (x : Bits w) : Bits N :=
  fun j => bitsEqual x (e j)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_OneHotOracles
-- END Solutions.OneHotOracles

-- BEGIN Solutions.GridCandidateTransfer
section p2mFlat_Solutions_GridCandidateTransfer

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def candidateTransferPermutation (w q B : ℕ) : Bits (w+(q+q)) ≃ Bits (w+(q+q)) :=
  (xorTargetPermutation (@candidateDecodeWord w q B)).trans
    (xorFirstPermutation (@candidateEncodeWord w q B))

def candidateTransferBooleanCost (w q : ℕ) : ℕ :=
  (w+(q+q))*(candidateDecodeCost w q+4)+(w+(q+q))*(candidateEncodeCost w+4)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GridCandidateTransfer
-- END Solutions.GridCandidateTransfer

-- BEGIN Solutions.SuccessorAssembly
section p2mFlat_Solutions_SuccessorAssembly

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev successorCandidateWidth (B : ℕ) : ℕ := qubits (B*B)+1
abbrev successorAssemblyWidth (B q : ℕ) : ℕ :=
  (B*B+successorCandidateWidth B)+(B*B+(q+q))

def successorDiagramPermutation (B q : ℕ) : Bits (successorAssemblyWidth B q) ≃ Bits (successorAssemblyWidth B q) :=
  liftWireEquiv (fourMidSelection (B*B) (successorCandidateWidth B) (B*B) (q+q))
    (xorTargetPermutation (oneHotWord (weightIndexEncoding (B*B))))

def successorTransferPermutation (B q : ℕ) : Bits (successorAssemblyWidth B q) ≃ Bits (successorAssemblyWidth B q) :=
  liftWireEquiv (fourTransferSelection (B*B) (successorCandidateWidth B) (B*B) (q+q))
    (candidateTransferPermutation (successorCandidateWidth B) q B)

def successorAssemblyPermutation (B q : ℕ) : Bits (successorAssemblyWidth B q) ≃ Bits (successorAssemblyWidth B q) :=
  (successorDiagramPermutation B q).trans (successorTransferPermutation B q)

def successorAssemblyUnitary (B q : ℕ) (hB : 0 < B) : Matrix.unitaryGroup (Bits (successorAssemblyWidth B q)) ℂ :=
  basisPermutationUnitary (successorAssemblyPermutation B q)*
    liftWireUnitary (fourPrepSelection (B*B) (successorCandidateWidth B) (B*B) (q+q))
      (successorPreparationControlled B hB)

lemma successorCandidateWidth_bound (B : ℕ) (hB : 0 < B) : B < 2^successorCandidateWidth B := by
  have hBB : B ≤ B*B := by nlinarith
  have hN : B*B ≤ 2^qubits (B*B) := Nat.le_pow_clog (by decide) _
  exact (hBB.trans hN).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorAssembly
-- END Solutions.SuccessorAssembly

-- BEGIN Solutions.NaturalPolynomialBounds
section p2mFlat_Solutions_NaturalPolynomialBounds

set_option autoImplicit false
namespace RandomDimReduction.Channel

/-  A global polynomial bound relative to a specified positive resource base. -/
def NaturalPolynomialBound {ι : Type} (B f : ι → ℕ) : Prop :=
  ∃ c K : ℕ,∀ x,f x ≤ c*(B x)^K

namespace NaturalPolynomialBound
variable {ι : Type} {B f g : ι → ℕ}

end NaturalPolynomialBound
end RandomDimReduction.Channel
end p2mFlat_Solutions_NaturalPolynomialBounds
-- END Solutions.NaturalPolynomialBounds



-- BEGIN Solutions.SuccessorAssemblyCircuit
section p2mFlat_Solutions_SuccessorAssemblyCircuit

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def oneHotOracleSizeBound (w N : ℕ) : ℕ := 27*(w+N)+62*((w+N)*(N*(2*w+3)+4))
def candidateTransferSizeBound (w q : ℕ) : ℕ := 27*(w+(q+q))+62*candidateTransferBooleanCost w q

def successorAssemblyCircuitCost (B q r : ℕ) : ℕ :=
  3*successorAssemblyWidth B q+successorPreparationCircuitCost B r+
    oneHotOracleSizeBound (successorCandidateWidth B) (B*B)+candidateTransferSizeBound (successorCandidateWidth B) q

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorAssemblyCircuit
-- END Solutions.SuccessorAssemblyCircuit


-- BEGIN Solutions.SuccessorCellCoordinates
section p2mFlat_Solutions_SuccessorCellCoordinates

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def cellCoordinateBits {B : ℕ} (q : ℕ) (c : Fin B × Fin B) : Bits (q+q) :=
  Fin.addCases (constantWord q c.1.val) (constantWord q c.2.val)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorCellCoordinates
-- END Solutions.SuccessorCellCoordinates

-- BEGIN Solutions.YoungTableauBitWords
section p2mFlat_Solutions_YoungTableauBitWords

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def naturalCellBits (q : ℕ) (c : ℕ×ℕ) : Bits (q+q) :=
  Fin.addCases (constantWord q c.1) (constantWord q c.2)

lemma naturalCellBits_injective {q : ℕ} {a b : ℕ×ℕ}
    (ha : a.1 < 2^q ∧ a.2 < 2^q) (hb : b.1 < 2^q ∧ b.2 < 2^q)
    (h : naturalCellBits q a=naturalCellBits q b) : a=b := by
  have hr : constantWord q a.1=constantWord q b.1 := by
    funext j
    have he:=congrFun h (j.castAdd q)
    simpa only [naturalCellBits,Fin.addCases_left] using he
  have hc : constantWord q a.2=constantWord q b.2 := by
    funext j
    have he:=congrFun h (j.natAdd q)
    simpa only [naturalCellBits,Fin.addCases_right] using he
  apply Prod.ext
  · have he:=congrArg binaryValue hr
    simpa only [constantWord_value ha.1,constantWord_value hb.1] using he
  · have he:=congrArg binaryValue hc
    simpa only [constantWord_value ha.2,constantWord_value hb.2] using he

def tableauBitWord {n : ℕ} (q : ℕ) (T : YoungTableau n) : Bits (n*(q+q)) :=
  fun j => naturalCellBits q (T.val (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2

lemma tableauBitWord_cell {n q : ℕ} (T : YoungTableau n) (j : Fin n) (t : Fin (q+q)) :
    tableauBitWord q T (finProdFinEquiv (j,t))=naturalCellBits q (T.val j) t := by
  simp only [tableauBitWord,Equiv.symm_apply_apply]

lemma youngTableau_coordinate_bound {n : ℕ} (T : YoungTableau n) (j : Fin n) :
    (T.val j).1 < n ∧ (T.val j).2 < n := by
  have hm : T.val j∈(tableauShape T).cells := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hr:=youngCell_row_lt_card (tableauShape T) _ hm
  have hc:=youngCell_col_lt_card (tableauShape T) _ hm
  rw [tableauShape_card] at hr hc
  exact ⟨hr,hc⟩

lemma tableauBitWord_injective {n q : ℕ} (hn : n ≤ 2^q) :
    Function.Injective (@tableauBitWord n q) := by
  intro T U h
  apply Subtype.ext
  funext j
  apply naturalCellBits_injective
    ⟨(youngTableau_coordinate_bound T j).1.trans_le hn,(youngTableau_coordinate_bound T j).2.trans_le hn⟩
    ⟨(youngTableau_coordinate_bound U j).1.trans_le hn,(youngTableau_coordinate_bound U j).2.trans_le hn⟩
  funext t
  have he:=congrFun h (finProdFinEquiv (j,t))
  simpa only [tableauBitWord_cell] using he

/-  All branching levels can use one fixed coordinate width. The extra box is
appended by the same physical row/column word used by the successor circuit. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauBitWords
-- END Solutions.YoungTableauBitWords

-- BEGIN Solutions.HorizontalStripGeometry
section p2mFlat_Solutions_HorizontalStripGeometry

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma horizontalStrip_row_interlace {lam nu : YoungDiagram} (h : OAI.Saxl.HorizontalStrip lam nu) (i : ℕ) :
    nu.rowLen (i+1) ≤ lam.rowLen i := by
  by_contra hh
  have hb : (i+1,lam.rowLen i)∈nu := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have ha : (i,lam.rowLen i)∈nu := nu.up_left_mem (by omega : i ≤ i+1) (le_rfl) hb
  have hna : (i,lam.rowLen i)∉lam := fun hm => (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp hm)
  have hnb : (i+1,lam.rowLen i)∉lam := by
    intro hm
    have hc:=YoungDiagram.mem_iff_lt_rowLen.mp hm
    have hd:=lam.rowLen_anti i (i+1) (by omega)
    omega
  have he:=h.2 _ ha hna _ hb hnb rfl
  have hv:=congrArg (fun c : ℕ×ℕ => c.1) he
  omega

def shiftedRowLength (lam : YoungDiagram) {B : ℕ} (i : Fin B) : ℝ :=
  (lam.rowLen i.val:ℝ)-(i.val:ℝ)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_HorizontalStripGeometry
-- END Solutions.HorizontalStripGeometry



-- BEGIN Solutions.InterlacingTransitionWeights
section p2mFlat_Solutions_InterlacingTransitionWeights

set_option autoImplicit false
noncomputable section
open Finset
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def interlacingTransitionWeight {F : Type} [Field F] {n : ℕ} (x y : Fin n → F) (i : Fin n) : F :=
  (∏ j : Fin n,(y j-x i))/(∏ j ∈ Finset.univ.erase i,(x j-x i))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InterlacingTransitionWeights
-- END Solutions.InterlacingTransitionWeights


-- BEGIN Solutions.DiagramRowSums
section p2mFlat_Solutions_DiagramRowSums

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Grouping a bounded Young diagram by its rows is an actual finite bijection. -/
def diagramRowsEquiv (lam : YoungDiagram) (B : ℕ) (hB : lam.cells.card ≤ B) :
    ((i : Fin B)×Fin (lam.rowLen i.val)) ≃ {c : ℕ×ℕ // c∈lam.cells} where
  toFun p:=⟨(p.1.val,p.2.val),by
    change (p.1.val,p.2.val)∈lam
    exact YoungDiagram.mem_iff_lt_rowLen.mpr p.2.isLt⟩
  invFun c:=⟨⟨c.val.1,(youngCell_row_lt_card lam c.val c.property).trans_le hB⟩,
    ⟨c.val.2,by have hc : c.val∈lam:=c.property;exact YoungDiagram.mem_iff_lt_rowLen.mp hc⟩⟩
  left_inv p:=by rcases p with ⟨⟨i,hi⟩,⟨j,hj⟩⟩;rfl
  right_inv c:=by rcases c with ⟨⟨i,j⟩,h⟩;rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DiagramRowSums
-- END Solutions.DiagramRowSums

-- BEGIN Solutions.HorizontalStripDownWeights
section p2mFlat_Solutions_HorizontalStripDownWeights

set_option autoImplicit false
noncomputable section
open Finset
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def negativeShiftedRows (nu : YoungDiagram) {B : ℕ} (i : Fin B) : ℝ := -shiftedRowLength nu i

def horizontalStripDownWeight (lam nu : YoungDiagram) (B : ℕ) (i : Fin B) : ℝ :=
  interlacingTransitionWeight (negativeShiftedRows nu) (negativeShiftedRows lam) i

def horizontalStripDownProbability (lam nu : YoungDiagram) (B : ℕ) (i : Fin B) : ℝ :=
  horizontalStripDownWeight lam nu B i/((nu.cells.card:ℝ)-(lam.cells.card:ℝ))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_HorizontalStripDownWeights
-- END Solutions.HorizontalStripDownWeights

-- BEGIN Solutions.StripTableauCoefficients
section p2mFlat_Solutions_StripTableauCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def TableauExtends {s n : ℕ} (S : YoungTableau s) (T : YoungTableau n) : Prop :=
  ∃ h : s ≤ n,prefixYoungTableau T s h=S

def stripTableauStepProbability {s n : ℕ} (S : YoungTableau s) (T : YoungTableau n)
    (B : ℕ) (hB : n ≤ B) (i : Fin n) : ℝ :=
  horizontalStripDownProbability (tableauShape S)
    (tableauShape (prefixYoungTableau T (i.val+1) (by omega))) B
      ⟨(T.val i).1,(youngTableau_coordinate_bound T i).1.trans_le hB⟩

/-  The source's split-basis coefficient, expressed as a product of the
special positive F-symbol columns along the Young path. -/
def stripTableauCoefficient {s n : ℕ} (S : YoungTableau s) (T : YoungTableau n)
    (B : ℕ) (hB : n ≤ B) : ℝ :=
  if TableauExtends S T then
    ∏ i : Fin n,(if s ≤ i.val then Real.sqrt (stripTableauStepProbability S T B hB i) else 1)
  else 0

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripTableauCoefficients
-- END Solutions.StripTableauCoefficients


-- BEGIN Solutions.HorizontalStripRemoval
section p2mFlat_Solutions_HorizontalStripRemoval

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma horizontalStrip_row_corner {lam nu : YoungDiagram} (h : OAI.Saxl.HorizontalStrip lam nu)
    (i : ℕ) (hi : lam.rowLen i < nu.rowLen i) : IsYoungCorner nu (i,nu.rowLen i-1) := by
  refine ⟨?_,?_⟩
  · change (i,nu.rowLen i-1)∈nu
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  · intro b hb hcb
    have hbcol : b.2 < nu.rowLen b.1:=YoungDiagram.mem_iff_lt_rowLen.mp hb
    have hrow : b.1=i := by
      by_contra hh
      have hi' : i+1 ≤ b.1 := by have hr:=hcb.1;omega
      have hm:=nu.rowLen_anti (i+1) b.1 hi'
      have hinter:=horizontalStrip_row_interlace h i
      have hc:=hcb.2
      omega
    have hcol : b.2=nu.rowLen i-1 := by rw [hrow] at hbcol;have hc:=hcb.2;omega
    exact Prod.ext hrow hcol

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_HorizontalStripRemoval
-- END Solutions.HorizontalStripRemoval

-- BEGIN Solutions.YoungCornerRows
section p2mFlat_Solutions_YoungCornerRows

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngCorner_rowLen (nu : YoungDiagram) (c : ℕ×ℕ) (hc : IsYoungCorner nu c) :
    nu.rowLen c.1=c.2+1 := by
  have hlt : c.2 < nu.rowLen c.1:=YoungDiagram.mem_iff_lt_rowLen.mp hc.1
  have hnot : ¬c.2+1 < nu.rowLen c.1 := by
    intro hh
    have hm : (c.1,c.2+1)∈nu.cells:=YoungDiagram.mem_iff_lt_rowLen.mpr hh
    have he:=hc.2 _ hm (show c ≤ (c.1,c.2+1) from ⟨le_rfl,by omega⟩)
    have hv:=congrArg (fun d : ℕ×ℕ => d.2) he
    omega
  omega

lemma youngCorner_eq_rowEnd (nu : YoungDiagram) (c : ℕ×ℕ) (hc : IsYoungCorner nu c) :
    c=(c.1,nu.rowLen c.1-1) := by
  apply Prod.ext
  · rfl
  · have h:=youngCorner_rowLen nu c hc
    omega

lemma youngEdge_erase_cells {lam nu : YoungDiagram} (h : YoungEdge lam nu) :
    lam.cells=nu.cells.erase (youngEdgeCorner h) := by
  rw [youngEdge_insert h,Finset.erase_insert (youngEdgeCorner_mem h).2]

lemma youngEdgeCorner_erase (nu : YoungDiagram) (c : ℕ×ℕ) (hc : IsYoungCorner nu c) :
    youngEdgeCorner (eraseYoungCorner_edge nu c hc)=c := by
  have hm:=youngEdgeCorner_mem (eraseYoungCorner_edge nu c hc)
  by_contra hh
  exact hm.2 (Finset.mem_erase.mpr ⟨hh,hm.1⟩)

def youngPredecessorRowEmbedding (n : ℕ) (nu : YoungDiagram) (B : ℕ) (hB : nu.cells.card ≤ B) :
    YoungPredecessor n nu ↪ Fin B where
  toFun p:=⟨(youngEdgeCorner p.property).1,
    (youngCell_row_lt_card nu _ (youngEdgeCorner_mem p.property).1).trans_le hB⟩
  inj' := by
    intro p q he
    have hrow : (youngEdgeCorner p.property).1=(youngEdgeCorner q.property).1 :=congrArg Fin.val he
    have hp:=youngCorner_eq_rowEnd nu (youngEdgeCorner p.property) (youngEdgeCorner_isCorner p.property)
    have hq:=youngCorner_eq_rowEnd nu (youngEdgeCorner q.property) (youngEdgeCorner_isCorner q.property)
    have hc : youngEdgeCorner p.property=youngEdgeCorner q.property :=
      hp.trans ((congrArg (fun r : ℕ => (r,nu.rowLen r-1)) hrow).trans hq.symm)
    apply Subtype.ext
    apply Subtype.ext
    apply YoungDiagram.ext
    rw [youngEdge_erase_cells p.property,youngEdge_erase_cells q.property,hc]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCornerRows
-- END Solutions.YoungCornerRows






-- BEGIN Solutions.StripPieriIsometry
section p2mFlat_Solutions_StripPieriIsometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The positive horizontal-strip inclusion, in standard-tableau coordinates. -/
def stripPieriMatrix (lam nu : YoungDiagram) (B : ℕ) (hB : nu.cells.card ≤ B) :
    Matrix (SYT nu) (SYT lam) ℂ :=
  fun T S => (stripTableauCoefficient S.val T.val B hB:ℂ)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripPieriIsometry
-- END Solutions.StripPieriIsometry

-- BEGIN Solutions.StripPieriVectorAppend
section p2mFlat_Solutions_StripPieriVectorAppend

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def extendAdjacent {s n : ℕ} (h : s ≤ n) (i : Adjacent s) : Adjacent n :=
  ⟨⟨i.val.val,i.val.isLt.trans_le h⟩,i.property.trans_le h⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripPieriVectorAppend
-- END Solutions.StripPieriVectorAppend













-- BEGIN Solutions.HorizontalStripChains
section p2mFlat_Solutions_HorizontalStripChains

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A sequence of nonempty horizontal-strip additions, starting at the empty
diagram. It records precisely the used-label part of a GT/semistandard path. -/
inductive HorizontalStripChain : YoungDiagram → Type
  | empty : HorizontalStripChain ⊥
  | snoc {lam nu : YoungDiagram} (p : HorizontalStripChain lam)
      (h : OAI.Saxl.HorizontalStrip lam nu) (hstrict : lam.cells.card < nu.cells.card) : HorizontalStripChain nu

/-  Reverse order makes the last block's multiplicity available at the head. -/
def stripChainWeights : {nu : YoungDiagram} → HorizontalStripChain nu → List ℕ
  | _,.empty=>[]
  | nu,.snoc (lam:=lam) p _ _=>(nu.cells.card-lam.cells.card)::stripChainWeights p

def stripChainCuts : {nu : YoungDiagram} → HorizontalStripChain nu → Finset ℕ
  | _,.empty=>{0}
  | nu,.snoc p _ _=>insert nu.cells.card (stripChainCuts p)

def stripChainPrevious : {nu : YoungDiagram} → HorizontalStripChain nu → YoungDiagram
  | _,.empty=>⊥
  | _,.snoc (lam:=lam) _ _ _=>lam

def stripChainVector : {nu : YoungDiagram} → HorizontalStripChain nu →
    (B : ℕ) → nu.cells.card ≤ B → (SYT nu → ℂ)
  | _,.empty,_,_=>fun _=>1
  | nu,.snoc (lam:=lam) p h _,B,hB=>stripPieriMatrix lam nu B hB *ᵥ
      stripChainVector p B ((Finset.card_le_card h.1).trans hB)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_HorizontalStripChains
-- END Solutions.HorizontalStripChains

-- BEGIN Solutions.HorizontalStripTableaux
section p2mFlat_Solutions_HorizontalStripTableaux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def extendHorizontalStripTableau {lam nu : YoungDiagram} (T : SemistandardYoungTableau lam)
    (t : ℕ) (hbound : ∀ i j,(i,j)∈lam → T i j < t) (h : OAI.Saxl.HorizontalStrip lam nu) :
    SemistandardYoungTableau nu where
  entry i j:=if (i,j)∈lam then T i j else if (i,j)∈nu then t else 0
  row_weak' :=by
    intro i a b hab hb
    have ha : (i,a)∈nu:=nu.up_left_mem le_rfl hab.le hb
    by_cases hb' : (i,b)∈lam
    · have ha' : (i,a)∈lam:=lam.up_left_mem le_rfl hab.le hb'
      rw [if_pos ha',if_pos hb']
      exact T.row_weak hab hb'
    · rw [if_neg hb',if_pos hb]
      by_cases ha' : (i,a)∈lam
      · rw [if_pos ha']
        exact (hbound i a ha').le
      · rw [if_neg ha',if_pos ha]
  col_strict' :=by
    intro a b j hab hb
    have ha : (a,j)∈nu:=nu.up_left_mem hab.le le_rfl hb
    by_cases hb' : (b,j)∈lam
    · have ha' : (a,j)∈lam:=lam.up_left_mem hab.le le_rfl hb'
      rw [if_pos ha',if_pos hb']
      exact T.col_strict hab hb'
    · rw [if_neg hb',if_pos hb]
      by_cases ha' : (a,j)∈lam
      · rw [if_pos ha']
        exact hbound a j ha'
      · have he:=h.2 (a,j) ha ha' (b,j) hb hb' rfl
        have hv:=congrArg Prod.fst he
        omega
  zeros' :=by
    intro i j hn
    have hl : (i,j)∉lam:=fun hc=>hn (h.1 hc)
    rw [if_neg hl,if_neg hn]

lemma extendHorizontalStripTableau_old {lam nu : YoungDiagram} (T : SemistandardYoungTableau lam)
    (t : ℕ) (hbound : ∀ i j,(i,j)∈lam → T i j < t) (h : OAI.Saxl.HorizontalStrip lam nu)
    (i j : ℕ) (hc : (i,j)∈lam) : extendHorizontalStripTableau T t hbound h i j=T i j :=by
  exact if_pos hc

lemma extendHorizontalStripTableau_new {lam nu : YoungDiagram} (T : SemistandardYoungTableau lam)
    (t : ℕ) (hbound : ∀ i j,(i,j)∈lam → T i j < t) (h : OAI.Saxl.HorizontalStrip lam nu)
    (i j : ℕ) (hc : (i,j)∈nu) (hn : (i,j)∉lam) : extendHorizontalStripTableau T t hbound h i j=t :=by
  change (if (i,j)∈lam then T i j else if (i,j)∈nu then t else 0)=t
  rw [if_neg hn,if_pos hc]

lemma extendHorizontalStripTableau_bound {lam nu : YoungDiagram} (T : SemistandardYoungTableau lam)
    (t : ℕ) (hbound : ∀ i j,(i,j)∈lam → T i j < t) (h : OAI.Saxl.HorizontalStrip lam nu) :
    ∀ i j,(i,j)∈nu → extendHorizontalStripTableau T t hbound h i j < t+1 :=by
  intro i j hc
  by_cases hl : (i,j)∈lam
  · rw [extendHorizontalStripTableau_old T t hbound h i j hl]
    exact (hbound i j hl).trans (Nat.lt_succ_self _)
  · rw [extendHorizontalStripTableau_new T t hbound h i j hc hl]
    exact Nat.lt_succ_self _

/-  A horizontal-strip chain canonically labels each successive strip by
0,1,..., using Mathlib's semistandard tableaux. -/
def stripChainBoundedTableau : {nu : YoungDiagram} → (p : HorizontalStripChain nu) →
    BoundedSemistandard nu (stripChainWeights p).length
  | _,.empty=>⟨SemistandardYoungTableau.highestWeight ⊥,by intro i j hc;exact False.elim (YoungDiagram.notMem_bot _ hc)⟩
  | _,.snoc p h _=>
    let prev:=stripChainBoundedTableau p
    ⟨extendHorizontalStripTableau prev.val (stripChainWeights p).length prev.property h,
      extendHorizontalStripTableau_bound prev.val (stripChainWeights p).length prev.property h⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_HorizontalStripTableaux
-- END Solutions.HorizontalStripTableaux






-- BEGIN Solutions.HookContentJTChoices
section p2mFlat_Solutions_HookContentJTChoices

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

inductive DetailedStepResult {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) : JTState B → Prop
  | fixed : DetailedStepResult grid state state
  | right (d : HookGrid B) (hd : rightCell state.2=some d) (hg : grid d=true)
      (hsmall : state.1 d < state.1 state.2)
      (hchoice : neighbor grid state.1 (rightCell state.2)+1 < neighbor grid state.1 (downCell state.2)) :
      DetailedStepResult grid state (Function.update (Function.update state.1 state.2 (state.1 d+1)) d (state.1 state.2),d)
  | down (d : HookGrid B) (hd : downCell state.2=some d) (hg : grid d=true)
      (hsmall : state.1 d ≤ state.1 state.2)
      (hchoice : ¬neighbor grid state.1 (rightCell state.2)+1 < neighbor grid state.1 (downCell state.2)) :
      DetailedStepResult grid state (Function.update (Function.update state.1 state.2 (state.1 d-1)) d (state.1 state.2),d)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentJTChoices
-- END Solutions.HookContentJTChoices







-- BEGIN Solutions.HookContentEntryBounds
section p2mFlat_Solutions_HookContentEntryBounds

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def EntryBounds {B : ℕ} (grid : HookGrid B → Bool) (b : ℤ) (T : Filling B) : Prop :=
  (∀ c,grid c=true → T c ≤ b) ∧ (∀ c,grid c=true → 1 ≤ shiftedFilling T c)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentEntryBounds
-- END Solutions.HookContentEntryBounds



































































-- BEGIN Solutions.SchurSemistandardDimension
section p2mFlat_Solutions_SchurSemistandardDimension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma polynomialRepresentation_one {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    QAlgorithms.Schur.polynomialRepresentation lam (1 : Op (Fin d))=1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (QAlgorithms.Schur.schurModule lam).starProjection
    (Matrix.toEuclideanLin (QAlgorithms.piKron n (1 : Op (Fin d))) x.val)=x.val
  have he : QAlgorithms.piKron n (1 : Op (Fin d))=1 := tensor_one n
  rw [he]
  have hx : Matrix.toEuclideanLin (1 : Op (Word n d)) x.val=x.val := by
    simp only [Matrix.toEuclideanLin,Matrix.toLpLin_one,LinearMap.id_apply]
  rw [hx]
  exact (QAlgorithms.Schur.schurModule lam).starProjection_eq_self_iff.mpr x.property

lemma schurModule_finrank_semistandard {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    Module.finrank ℂ (QAlgorithms.Schur.schurModule lam)=
      (Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling lam)).card := by
  have he := KWSpectrum.Estimator.eq_20 lam (1 : Op (Fin d)) (by simp) (fun _ => 1)
  have hId : (1 : Op (Fin d))*Matrix.diagonal (fun _ : Fin d => ((1:ℝ):ℂ))*star (1 : Op (Fin d))=1 := by simp
  rw [hId,polynomialRepresentation_one,LinearMap.trace_one] at he
  have hpoly : MvPolynomial.eval (fun _ => (1:ℝ)) (QAlgorithms.Schur.schurPolynomial lam)=
      ((Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling lam)).card:ℝ) := by
    simp [QAlgorithms.Schur.schurPolynomial]
  rw [hpoly] at he
  exact_mod_cast he

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurSemistandardDimension
-- END Solutions.SchurSemistandardDimension

-- BEGIN Solutions.BoundedSemistandardFilling
section p2mFlat_Solutions_BoundedSemistandardFilling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Mathlib's bounded tableaux and the published cell-filling model use the
same row and column conditions. -/
def boundedSemistandardFilling {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n)
    (T : BoundedSemistandard lam.val d) :
    {f : lam.val.cells → Fin d // QAlgorithms.Schur.IsSemistandardFilling lam f} where
  val:=boundedSemistandardCells T
  property:=by
    intro a b
    constructor
    · intro hr hc
      change T.val a.val.1 a.val.2 ≤ T.val b.val.1 b.val.2
      rw [hr]
      exact T.val.row_weak hc b.property
    · intro hc hr
      change T.val a.val.1 a.val.2 < T.val b.val.1 b.val.2
      rw [hc]
      exact T.val.col_strict hr b.property

def fillingToBoundedSemistandard {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n)
    (f : lam.val.cells → Fin d) (hf : QAlgorithms.Schur.IsSemistandardFilling lam f) :
    BoundedSemistandard lam.val d := by
  let T : SemistandardYoungTableau lam.val :=
    {entry:=fun i j=>if h : (i,j)∈lam.val.cells then (f ⟨(i,j),h⟩).val else 0
     row_weak':=by
       intro i a b hab hb
       have ha : (i,a)∈lam.val:=lam.val.up_left_mem le_rfl hab.le hb
       change (i,a)∈lam.val.cells at ha
       change (i,b)∈lam.val.cells at hb
       rw [dif_pos ha,dif_pos hb]
       exact (hf ⟨(i,a),ha⟩ ⟨(i,b),hb⟩).1 rfl hab
     col_strict':=by
       intro a b j hab hb
       have ha : (a,j)∈lam.val:=lam.val.up_left_mem hab.le le_rfl hb
       change (a,j)∈lam.val.cells at ha
       change (b,j)∈lam.val.cells at hb
       rw [dif_pos ha,dif_pos hb]
       exact (hf ⟨(a,j),ha⟩ ⟨(b,j),hb⟩).2 rfl hab
     zeros':=by intro i j hn;change (i,j)∉lam.val.cells at hn;exact dif_neg hn}
  refine ⟨T,?_⟩
  intro i j hc
  change (i,j)∈lam.val.cells at hc
  change (if h : (i,j)∈lam.val.cells then (f ⟨(i,j),h⟩).val else 0) < d
  rw [dif_pos hc]
  exact (f ⟨(i,j),hc⟩).isLt

lemma fillingToBoundedSemistandard_cells {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n)
    (f : lam.val.cells → Fin d) (hf : QAlgorithms.Schur.IsSemistandardFilling lam f) :
    boundedSemistandardCells (fillingToBoundedSemistandard lam f hf)=f := by
  funext c
  apply Fin.ext
  simp only [boundedSemistandardCells,fillingToBoundedSemistandard]
  change (if h : (c.val.1,c.val.2)∈lam.val.cells then (f ⟨(c.val.1,c.val.2),h⟩).val else 0)=(f c).val
  rw [dif_pos c.property]

/-  The finite cell encodings form an actual equivalence, not only a
cardinality comparison. -/
def boundedSemistandardEquivFilling {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    BoundedSemistandard lam.val d ≃ {f : lam.val.cells → Fin d // QAlgorithms.Schur.IsSemistandardFilling lam f} :=
  Equiv.ofBijective (boundedSemistandardFilling lam)
    ⟨fun T U he=>boundedSemistandardCells_injective lam.val d (congrArg Subtype.val he),by
      intro f
      refine ⟨fillingToBoundedSemistandard lam f.val f.property,?_⟩
      apply Subtype.ext
      exact fillingToBoundedSemistandard_cells lam f.val f.property⟩

lemma boundedSemistandard_card {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    Fintype.card (BoundedSemistandard lam.val d)=
      (Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling lam)).card := by
  let S:=Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling lam)
  let e : {f : lam.val.cells → Fin d // QAlgorithms.Schur.IsSemistandardFilling lam f} ≃ S :=
    {toFun:=fun f=>⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩⟩
     invFun:=fun f=>⟨f.val,(Finset.mem_filter.mp f.property).2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  have he:=Fintype.card_congr ((boundedSemistandardEquivFilling lam).trans e)
  simpa only [S,Fintype.card_coe] using he

lemma schurModule_finrank_boundedSemistandard {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    Module.finrank ℂ (QAlgorithms.Schur.schurModule lam)=Fintype.card (BoundedSemistandard lam.val d) :=
  (schurModule_finrank_semistandard lam).trans (boundedSemistandard_card lam).symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BoundedSemistandardFilling
-- END Solutions.BoundedSemistandardFilling

-- BEGIN Solutions.SemistandardHeight
section p2mFlat_Solutions_SemistandardHeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma semistandard_entry_ge_row {nu : YoungDiagram} (T : SemistandardYoungTableau nu)
    (i j : ℕ) (hc : (i,j)∈nu) : i ≤ T i j := by
  induction i with
  | zero=>exact Nat.zero_le _
  | succ i ih=>
    have hc' : (i,j)∈nu:=nu.up_left_mem (Nat.le_succ i) le_rfl hc
    have h:=T.col_strict (Nat.lt_succ_self i) hc
    exact Nat.succ_le_of_lt ((ih hc').trans_lt h)

lemma boundedSemistandard_height {nu : YoungDiagram} {d : ℕ} (T : BoundedSemistandard nu d) :
    nu.colLen 0 ≤ d := by
  by_contra hh
  have hd : d < nu.colLen 0:=by omega
  have hc : (d,0)∈nu:=YoungDiagram.mem_iff_lt_colLen.mpr hd
  have hlo:=semistandard_entry_ge_row T.val d 0 hc
  have hhi:=T.property d 0 hc
  omega

lemma boundedSemistandard_card_absent (nu : YoungDiagram) (d : ℕ) (h : ¬nu.colLen 0 ≤ d) :
    Fintype.card (BoundedSemistandard nu d)=0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun T=>h (boundedSemistandard_height T)⟩

lemma weylDim_eq_card_boundedSemistandard {n d : ℕ} (lam : Shape n) :
    weylDim d lam=Fintype.card (BoundedSemistandard lam.val d) := by
  by_cases h : height lam ≤ d
  · unfold weylDim
    rw [dif_pos h]
    convert schurModule_finrank_boundedSemistandard (shapeAt lam h) using 1
    rfl
  · rw [boundedSemistandard_card_absent lam.val d h]
    simp only [weylDim,dif_neg h]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SemistandardHeight
-- END Solutions.SemistandardHeight






-- BEGIN Solutions.FiniteFourierMatrix
section p2mFlat_Solutions_FiniteFourierMatrix

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev FourierIndex {L : Type} (d : L → ℕ) := (l : L)×(Fin (d l)×Fin (d l))

def fourierNormalization {G : Type} [Fintype G] (d : ℕ) : ℂ :=
  (Real.sqrt ((d:ℝ)/(Fintype.card G:ℝ)):ℂ)

def finiteFourierMatrix {G L : Type} [Group G] [Fintype G] (d : L → ℕ)
    (r : (l : L) → G →* Matrix.unitaryGroup (Fin (d l)) ℂ) : Matrix (FourierIndex d) G ℂ :=
  fun row g => fourierNormalization (G:=G) (d row.1)*(r row.1 g : Op (Fin (d row.1))) row.2.1 row.2.2

end RandomDimReduction.Channel

namespace RandomDimReduction.Channel
open Matrix
open scoped Matrix ComplexConjugate
attribute [local instance] Classical.propDecidable Classical.decEq

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteFourierMatrix
-- END Solutions.FiniteFourierMatrix

-- BEGIN Solutions.YoungFourierRepresentation
section p2mFlat_Solutions_YoungFourierRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngMatrixAt (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) :
    Equiv.Perm (Fin n) →* Op (SYT lam) :=
  (youngEndToMatrix lam).toMonoidHom.comp (youngRepresentationAt lam n hn)

lemma youngMatrixAt_unitary (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n)
    (g : Equiv.Perm (Fin n)) : (youngMatrixAt lam n hn g)ᴴ*youngMatrixAt lam n hn g=1 := by
  cases n with
  | zero =>
    have hg : g=1 := Subsingleton.elim _ _
    rw [hg,map_one,Matrix.conjTranspose_one,Matrix.one_mul]
  | succ n => exact youngMatrixRepresentationPlus_unitary lam n hn g

def youngUnitaryAt (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (SYT lam) ℂ where
  toFun g := ⟨youngMatrixAt lam n hn g,Matrix.mem_unitaryGroup_iff'.mpr (youngMatrixAt_unitary lam n hn g)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g h)

def youngTableauCoordinates {n : ℕ} (lam : Shape n) : SYT lam.val ≃ Fin (spechtDim lam) :=
  (Fintype.equivFin (SYT lam.val)).trans (finCongr (spechtDim_eq_card_standardTableaux lam).symm)

def youngFiniteUnitary {n : ℕ} (lam : Shape n) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin (spechtDim lam)) ℂ :=
  (reindexUnitaryHom (youngTableauCoordinates lam)).comp (youngUnitaryAt lam.val n lam.property.1)

lemma youngMatrixAt_entry (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n)
    (g : Equiv.Perm (Fin n)) (T U : SYT lam) :
    youngMatrixAt lam n hn g T U=(youngRepresentationAt lam n hn g (vT U)) T := by
  change youngEndToMatrix lam (youngRepresentationAt lam n hn g) T U=_
  change (((Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)).conjAlgEquiv ℂ)
    (youngRepresentationAt lam n hn g)) (Pi.single U 1) T=_
  simp only [LinearEquiv.conjAlgEquiv_apply,LinearMap.comp_apply,
    Finsupp.linearEquivFunOnFinite_symm_single]
  change (Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam))
    ((youngRepresentationAt lam n hn g) ((Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)).symm (Pi.single U 1))) T=_
  rw [Finsupp.linearEquivFunOnFinite_symm_single]
  rfl

lemma youngFiniteUnitary_trace {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    (youngFiniteUnitary lam g : Op (Fin (spechtDim lam))).trace=QAlgorithms.Schur.spechtCharacter lam g := by
  change (Matrix.reindex (youngTableauCoordinates lam) (youngTableauCoordinates lam)
    (youngMatrixAt lam.val n lam.property.1 g)).trace=_
  change (∑ i : Fin (spechtDim lam), youngMatrixAt lam.val n lam.property.1 g
    ((youngTableauCoordinates lam).symm i) ((youngTableauCoordinates lam).symm i))=_
  rw [(youngTableauCoordinates lam).symm.sum_comp (fun T => youngMatrixAt lam.val n lam.property.1 g T T)]
  simp only [youngMatrixAt_entry]
  exact youngCharacter_eq_spechtCharacter lam g

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFourierRepresentation
-- END Solutions.YoungFourierRepresentation

-- BEGIN Solutions.YoungFourierMatrix
section p2mFlat_Solutions_YoungFourierMatrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngFourierMatrix (n : ℕ) : Matrix (FourierIndex (@spechtDim n)) (Equiv.Perm (Fin n)) ℂ :=
  finiteFourierMatrix (@spechtDim n) youngFiniteUnitary

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFourierMatrix
-- END Solutions.YoungFourierMatrix

-- BEGIN Solutions.YoungBranchMatrices
section p2mFlat_Solutions_YoungBranchMatrices

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngAppendEmbedding {mu lam : YoungDiagram} (h : YoungEdge mu lam) : SYT mu ↪ SYT lam :=
  ⟨appendStandardTableau h,appendStandardTableau_injective h⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchMatrices
-- END Solutions.YoungBranchMatrices

-- BEGIN Solutions.PartitionedInclusions
section p2mFlat_Solutions_PartitionedInclusions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {L b : Type} {A : L → Type} [Fintype L] [Fintype b]
  [DecidableEq L] [DecidableEq b] [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]

def partitionInclusion (e : (Σ l,A l) ≃ b) (l : L) : A l ↪ b :=
  ⟨fun x => e ⟨l,x⟩,by intro x y h;exact eq_of_heq (Sigma.mk.inj (e.injective h)).2⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PartitionedInclusions
-- END Solutions.PartitionedInclusions


-- BEGIN Solutions.SymmetricCosets
section p2mFlat_Solutions_SymmetricCosets

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def prefixPermutation (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n+1)) :=
  Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))

def lastTransversal {n : ℕ} (i : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.swap i (Fin.last n)

lemma prefixPermutation_castSucc {n : ℕ} (g : Equiv.Perm (Fin n)) (i : Fin n) :
    prefixPermutation n g i.castSucc=(g i).castSucc :=
  Equiv.Perm.viaEmbedding_apply _ _ _

lemma prefixPermutation_last {n : ℕ} (g : Equiv.Perm (Fin n)) :
    prefixPermutation n g (Fin.last n)=Fin.last n := by
  apply Equiv.Perm.viaEmbedding_apply_of_notMem
  rintro ⟨i,hi⟩
  have he := congrArg (fun j : Fin (n+1) => j.val) hi
  change i.val=n at he
  omega

lemma prefixPermutation_injective (n : ℕ) : Function.Injective (prefixPermutation n) :=
  Equiv.Perm.viaEmbeddingHom_injective _

lemma lastTransversal_last {n : ℕ} (i : Fin (n+1)) : lastTransversal i (Fin.last n)=i :=
  Equiv.swap_apply_right _ _

/-  Distinct last-coordinate representatives lie in distinct left cosets of
S_n inside S_(n+1), with the source's prefix embedding convention. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricCosets
-- END Solutions.SymmetricCosets

-- BEGIN Solutions.YoungFiniteBranches
section p2mFlat_Solutions_YoungFiniteBranches

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngFiniteBranchMatrix {n : ℕ} (mu : Shape n) (lam : Shape (n+1))
    (h : YoungEdge mu.val lam.val) : Matrix (Fin (spechtDim lam)) (Fin (spechtDim mu)) ℂ :=
  Matrix.reindex (youngTableauCoordinates lam) (youngTableauCoordinates mu)
    (inclusionMatrix (youngAppendEmbedding h))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFiniteBranches
-- END Solutions.YoungFiniteBranches





-- BEGIN Solutions.YoungRestrictedFourierBlock
section p2mFlat_Solutions_YoungRestrictedFourierBlock

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngRestrictedBlock {n : ℕ} (lam : Shape n) (mu : Shape (n+1))
    (z : Equiv.Perm (Fin (n+1))) : Op (Fin (spechtDim lam)) :=
  if h : YoungEdge lam.val mu.val then
    (youngFiniteBranchMatrix lam mu h)ᴴ*(youngFiniteUnitary mu z : Op (Fin (spechtDim mu)))*
      youngFiniteBranchMatrix lam mu h else 0

/-  Fourier coefficient extraction on the subgroup isolates the predecessor
block, and is zero for a shape which is not a predecessor. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRestrictedFourierBlock
-- END Solutions.YoungRestrictedFourierBlock



-- BEGIN Solutions.YoungInductionMatrix
section p2mFlat_Solutions_YoungInductionMatrix

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev YoungInductionOutput {n : ℕ} (lam : Shape n) := (mu : YoungSuccessor n lam)×Fin (spechtDim mu.val)

def youngInductionMatrix {n : ℕ} (lam : Shape n) :
    Matrix (YoungInductionOutput lam) (Fin (n+1)×Fin (spechtDim lam)) ℂ :=
  fun row col => fourierNormalization (G:=Fin ((n+1)*spechtDim lam)) (spechtDim row.1.val)*
    ((youngFiniteUnitary row.1.val (lastTransversal col.1) : Op (Fin (spechtDim row.1.val)))*
      youngFiniteBranchMatrix lam row.1.val row.1.property) row.2 col.2

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungInductionMatrix
-- END Solutions.YoungInductionMatrix


-- BEGIN Solutions.YoungInductionSource
section p2mFlat_Solutions_YoungInductionSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngFiniteAppendEmbedding {n : ℕ} (lam : Shape n) (mu : Shape (n+1))
    (h : YoungEdge lam.val mu.val) : Fin (spechtDim lam) ↪ Fin (spechtDim mu) :=
  ((youngTableauCoordinates lam).symm.toEmbedding.trans (youngAppendEmbedding h)).trans
    (youngTableauCoordinates mu).toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungInductionSource
-- END Solutions.YoungInductionSource



-- BEGIN Solutions.TensorMultiplicity
section p2mFlat_Solutions_TensorMultiplicity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev tensorWordDimension (n d : ℕ) := Fintype.card (Word n d)

def finiteTensorPermutationRep (n d : ℕ) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin (tensorWordDimension n d)) ℂ :=
  (reindexUnitaryHom (Fintype.equivFin (Word n d))).comp (tensorPermutation_rep n d)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TensorMultiplicity
-- END Solutions.TensorMultiplicity

-- BEGIN Solutions.SymmetricCosetCoordinates
section p2mFlat_Solutions_SymmetricCosetCoordinates

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def lastCosetAssemble (n : ℕ) (p : Fin (n+1)×Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  lastTransversal p.1*prefixPermutation n p.2

lemma lastCosetAssemble_injective (n : ℕ) : Function.Injective (lastCosetAssemble n) := by
  rintro ⟨i,g⟩ ⟨j,h⟩ he
  have hi : i=j := by
    have hh:=congrArg (fun p : Equiv.Perm (Fin (n+1)) => p (Fin.last n)) he
    simpa only [lastCosetAssemble,Equiv.Perm.mul_apply,prefixPermutation_last,lastTransversal_last] using hh
  subst j
  have hg : g=h := prefixPermutation_injective n (mul_left_cancel he)
  exact Prod.ext rfl hg

lemma lastCoset_card (n : ℕ) :
    Fintype.card (Fin (n+1)×Equiv.Perm (Fin n))=Fintype.card (Equiv.Perm (Fin (n+1))) := by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_perm,Nat.factorial_succ]

def lastCosetEquiv (n : ℕ) : Fin (n+1)×Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (lastCosetAssemble n)
    ((Fintype.bijective_iff_injective_and_card (lastCosetAssemble n)).mpr
      ⟨lastCosetAssemble_injective n,lastCoset_card n⟩)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricCosetCoordinates
-- END Solutions.SymmetricCosetCoordinates




-- BEGIN Solutions.CharacterUnitaryIntertwiner
section p2mFlat_Solutions_CharacterUnitaryIntertwiner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma intertwinerMultiplicity_self_pos {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 0 < d) :
    0 < intertwinerMultiplicity r r := by
  let x : intertwinerVectors r r:=⟨(vectorMatrixEquiv d d).symm (1 : Op (Fin d)),by
    intro g
    rw [LinearEquiv.apply_symm_apply,Matrix.one_mul,Matrix.mul_one]⟩
  have hx : x≠0 := by
    intro hh
    have hm:=congrArg (fun z : intertwinerVectors r r=>vectorMatrixEquiv d d z.val) hh
    have hm' : (1 : Op (Fin d))=0:=by simpa only [x,LinearEquiv.apply_symm_apply,Submodule.coe_zero,map_zero] using hm
    have hv:=congrArg (fun M : Op (Fin d)=>M ⟨0,hd⟩ ⟨0,hd⟩) hm'
    simpa only [Matrix.one_apply_eq,Matrix.zero_apply,one_ne_zero] using hv
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x,hx⟩

/-  Equal characters provide a unitary intertwiner between unitary models
when the source is irreducible. -/
lemma exists_unitaryIntertwiner_of_character {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r s : G →* Matrix.unitaryGroup (Fin d) ℂ) (hr : Irreducible r)
    (hchar : ∀ g : G,(s g : Op (Fin d)).trace=(r g : Op (Fin d)).trace) :
    ∃ E : Matrix.unitaryGroup (Fin d) ℂ,∀ g : G,
      (E : Op (Fin d))*(r g : Op (Fin d))*(E : Op (Fin d))ᴴ=(s g : Op (Fin d)) := by
  have hm : intertwinerMultiplicity r s=intertwinerMultiplicity r r := by
    have hs:=intertwinerMultiplicity_character r s
    have hr:=intertwinerMultiplicity_character r r
    simp only [hchar] at hs
    exact_mod_cast hs.trans hr.symm
  have hp : 0 < intertwinerMultiplicity r s:=hm ▸ intertwinerMultiplicity_self_pos r hr.1
  let j : Fin (intertwinerMultiplicity r s):=⟨0,hp⟩
  let M:=intertwinerBasisMatrix r s j
  have hM : Mᴴ*M=1:=by simpa only [M,if_pos rfl,if_true] using intertwinerBasisMatrix_gram r s hr j j
  let E : Matrix.unitaryGroup (Fin d) ℂ:=⟨M,Matrix.mem_unitaryGroup_iff'.mpr hM⟩
  refine ⟨E,?_⟩
  intro g
  change M*(r g : Op (Fin d))*Mᴴ=(s g : Op (Fin d))
  rw [intertwinerBasisMatrix_intertwines,Matrix.mul_assoc,show M*Mᴴ=1 from mul_eq_one_comm.mp hM,Matrix.mul_one]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CharacterUnitaryIntertwiner
-- END Solutions.CharacterUnitaryIntertwiner

-- BEGIN Solutions.YoungLabelledSpechtModel
section p2mFlat_Solutions_YoungLabelledSpechtModel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngFiniteUnitary_labelled {n : ℕ} (lam : Shape n) :
    ∃ E : Matrix.unitaryGroup (Fin (spechtDim lam)) ℂ,∀ g,
      (E : Op (Fin (spechtDim lam)))*(youngFiniteUnitary lam g : Op (Fin (spechtDim lam)))*(E : Op (Fin (spechtDim lam)))ᴴ=
        standardSpecht lam g := by
  obtain ⟨E,hE⟩:=exists_unitaryIntertwiner_of_character ((canonicalSpechtModel n).action lam) (youngFiniteUnitary lam)
    (SpechtModel_irreducible (canonicalSpechtModel n) lam) (by
      intro g
      rw [youngFiniteUnitary_trace,SpechtModel_trace])
  refine ⟨star E,?_⟩
  intro g
  simp only [Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
  rw [←hE g]
  have hunit : (E : Op (Fin (spechtDim lam)))ᴴ*(E : Op (Fin (spechtDim lam)))=1:=
    Matrix.mem_unitaryGroup_iff'.mp E.property
  calc
    _ = ((E : Op (Fin (spechtDim lam)))ᴴ*(E : Op (Fin (spechtDim lam))))*
        ((canonicalSpechtModel n).action lam g : Op (Fin (spechtDim lam)))*
        ((E : Op (Fin (spechtDim lam)))ᴴ*(E : Op (Fin (spechtDim lam)))) := by simp only [Matrix.mul_assoc]
    _ = standardSpecht lam g := by rw [hunit,Matrix.one_mul,Matrix.mul_one];rfl

/-  One correctly labelled Young orthogonal Specht model, shared by all
physical dimensions in the efficient construction. -/
def youngSpechtModel (n : ℕ) : SpechtModel n where
  action:=youngFiniteUnitary
  labelled:=youngFiniteUnitary_labelled

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLabelledSpechtModel
-- END Solutions.YoungLabelledSpechtModel





-- BEGIN Solutions.HookContentOffsetEncoding
section p2mFlat_Solutions_HookContentOffsetEncoding

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  One fixed offset removes signed arithmetic from every intermediate
content-tabloid filling. -/
def offsetFilling {B : ℕ} (T : Filling B) (c : HookGrid B) : ℕ := (T c+(B : ℤ)).toNat

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentOffsetEncoding
-- END Solutions.HookContentOffsetEncoding

-- BEGIN Solutions.HookContentNatAlgorithm
section p2mFlat_Solutions_HookContentNatAlgorithm

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

abbrev NatFilling (B : ℕ) := HookGrid B → ℕ
abbrev NatJTState (B : ℕ) := NatFilling B × HookGrid B

def natNeighbor {B : ℕ} (grid : HookGrid B → Bool) (F : NatFilling B) : Option (HookGrid B) → WithTop ℕ
  | none=>⊤
  | some c=>bif grid c then (F c : WithTop ℕ) else ⊤

/-  The same modified slides on nonnegative, uniformly offset entries. -/
def natJTStep {B : ℕ} (grid : HookGrid B → Bool) (state : NatJTState B) : NatJTState B :=
  let F:=state.1
  let c:=state.2
  let s:=F c
  let x:=natNeighbor grid F (rightCell c)
  let y:=natNeighbor grid F (downCell c)
  if (s : WithTop ℕ)≤x ∧ (s : WithTop ℕ)<y then state else
  if x+1<y then
    match rightCell c with
    | none=>state
    | some d=>bif grid d then (Function.update (Function.update F c (F d+1)) d s,d) else state
  else
    match downCell c with
    | none=>state
    | some d=>bif grid d then (Function.update (Function.update F c (F d-1)) d s,d) else state

def offsetState {B : ℕ} (state : JTState B) : NatJTState B := (offsetFilling state.1,state.2)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentNatAlgorithm
-- END Solutions.HookContentNatAlgorithm

-- BEGIN Solutions.BooleanSuccessorComparison
section p2mFlat_Solutions_BooleanSuccessorComparison

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

/-  Comparing x+1 with y without widening the registers. The initial x<y
check prevents the increment's modular overflow from affecting the answer. -/
def successorLess {q : ℕ} (a b : Fin q → Bool) : Bool :=
  binaryLess a b && !(bitsEqual (addWord a (fun _=>false) true) b)

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanSuccessorComparison
-- END Solutions.BooleanSuccessorComparison

-- BEGIN Solutions.HookContentWordPredicates
section p2mFlat_Solutions_HookContentWordPredicates

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

/-  Grid membership, entry words, and a one-hot position register. -/
abbrev WordFrame (B q : ℕ) := HookGrid B ⊕ ((HookGrid B×Fin q) ⊕ HookGrid B)

def frameGrid {B q : ℕ} (x : WordFrame B q → Bool) (c : HookGrid B) : Bool:=x (.inl c)
def frameWord {B q : ℕ} (x : WordFrame B q → Bool) (c : HookGrid B) (j : Fin q) : Bool:=x (.inr (.inl (c,j)))
def frameHole {B q : ℕ} (x : WordFrame B q → Bool) (c : HookGrid B) : Bool:=x (.inr (.inr c))
def frameFilling {B q : ℕ} (x : WordFrame B q → Bool) : NatFilling B:=fun c=>binaryValue (frameWord x c)

def wordCanStop {B q : ℕ} (x : WordFrame B q → Bool) (c : HookGrid B) : Bool :=
  (match rightCell c with
   | none=>true
   | some r=>!frameGrid x r || !(binaryLess (frameWord x r) (frameWord x c))) &&
  (match downCell c with
   | none=>true
   | some d=>!frameGrid x d || binaryLess (frameWord x c) (frameWord x d))

def wordRightChoice {B q : ℕ} (x : WordFrame B q → Bool) (c : HookGrid B) : Bool :=
  match rightCell c with
  | none=>false
  | some r=>frameGrid x r &&
      (match downCell c with
       | none=>true
       | some d=>!frameGrid x d || successorLess (frameWord x r) (frameWord x d))

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentWordPredicates
-- END Solutions.HookContentWordPredicates

-- BEGIN Solutions.HookContentWordMoves
section p2mFlat_Solutions_HookContentWordMoves

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def incrementWord {q : ℕ} (a : Fin q → Bool) : Fin q → Bool:=addWord a (fun _=>false) true
def decrementWord {q : ℕ} (a : Fin q → Bool) : Fin q → Bool:=subtractWord a (constantWord q 1)

def wordMove {B q : ℕ} (inc : Bool) (x : WordFrame B q → Bool) (c d : HookGrid B) : WordFrame B q → Bool
  | .inl a=>frameGrid x a
  | .inr (.inl (a,j))=>
      if a=d then frameWord x c j else if a=c then
        (bif inc then incrementWord (frameWord x d) else decrementWord (frameWord x d)) j
      else frameWord x a j
  | .inr (.inr a)=>decide (a=d)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentWordMoves
-- END Solutions.HookContentWordMoves



-- BEGIN Solutions.HookContentWordStep
section p2mFlat_Solutions_HookContentWordStep

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

/-  A completed JT step at a specified position, with Boolean comparisons
and fixed-width increment/decrement operations. -/
def wordPointStep {B q : ℕ} (c : HookGrid B) (x : WordFrame B q → Bool) : WordFrame B q → Bool :=
  if wordCanStop x c then x else
  if wordRightChoice x c then
    match rightCell c with
    | none=>x
    | some d=>bif frameGrid x d then wordMove true x c d else x
  else
    match downCell c with
    | none=>x
    | some d=>bif frameGrid x d then wordMove false x c d else x

/-  One-hot selection computes every local alternative from the original
input, so a newly moved hole cannot trigger a second move in the same step. -/
def wordJTStep {B q : ℕ} (x : WordFrame B q → Bool) (j : WordFrame B q) : Bool :=
  ∑ c : HookGrid B,frameHole x c*wordPointStep c x j

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentWordStep
-- END Solutions.HookContentWordStep


-- BEGIN Solutions.HookContentWordPrograms
section p2mFlat_Solutions_HookContentWordPrograms

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def wordMoveCost (q : ℕ) : ℕ:=2*q^2+10*q+6
def wordPointCost (q : ℕ) : ℕ:=(22*q+15)+(2*q^2+31*q+25)+2*(wordMoveCost q+4)+8

def wordJTCost (B q : ℕ) : ℕ:=Fintype.card (WordFrame B q)*(B*B*(wordPointCost q+5)+3)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentWordPrograms
-- END Solutions.HookContentWordPrograms

-- BEGIN Solutions.HookContentTableauAlgorithm
section p2mFlat_Solutions_HookContentTableauAlgorithm

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def tableauStep {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (start : HookGrid B) : Filling B :=
  bif grid start then (jtRun grid T start).1 else T

def tableauAlgorithm {B : ℕ} (grid : HookGrid B → Bool) (C : Filling B) : Filling B :=
  (gridOrder B).foldl (tableauStep grid) C

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentTableauAlgorithm
-- END Solutions.HookContentTableauAlgorithm


-- BEGIN Solutions.HookContentWordSweep
section p2mFlat_Solutions_HookContentWordSweep

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def wordResetHole {B q : ℕ} (c : HookGrid B) (x : WordFrame B q → Bool) : WordFrame B q → Bool
  | .inl a=>frameGrid x a
  | .inr (.inl a)=>x (.inr (.inl a))
  | .inr (.inr a)=>decide (a=c)

def wordTableauCell {B q : ℕ} (c : HookGrid B) (x : WordFrame B q → Bool) : WordFrame B q → Bool :=
  if frameGrid x c then (wordJTStep^[2*B]) (wordResetHole c x) else x

def wordTableauAlgorithm {B q : ℕ} (x : WordFrame B q → Bool) : WordFrame B q → Bool :=
  (gridOrder B).foldl (fun z c=>wordTableauCell c z) x

def wordCellCost (B q : ℕ) : ℕ:=
  Fintype.card (WordFrame B q)*3+(2*B)*wordJTCost B q+4*Fintype.card (WordFrame B q)

def wordTableauCost (B q : ℕ) : ℕ:=B*B*wordCellCost B q

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentWordSweep
-- END Solutions.HookContentWordSweep



-- BEGIN Solutions.HookContentFrameEncoding
section p2mFlat_Solutions_HookContentFrameEncoding

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def FrameEncodesJT {B q : ℕ} (grid : HookGrid B → Bool) (state : JTState B) (x : WordFrame B q → Bool) : Prop :=
  frameGrid x=grid ∧ frameFilling x=offsetFilling state.1 ∧
    ∀ a : HookGrid B,frameHole x a=decide (a=state.2)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentFrameEncoding
-- END Solutions.HookContentFrameEncoding


-- BEGIN Solutions.HookContentWordSweepCorrectness
section p2mFlat_Solutions_HookContentWordSweepCorrectness

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def FrameEncodesFilling {B q : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (x : WordFrame B q → Bool) : Prop :=
  frameGrid x=grid ∧ frameFilling x=offsetFilling T

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentWordSweepCorrectness
-- END Solutions.HookContentWordSweepCorrectness

-- BEGIN Solutions.HookContentFramePacking
section p2mFlat_Solutions_HookContentFramePacking

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def framePack {B q : ℕ} (grid : HookGrid B → Bool) (F : HookGrid B → Fin q → Bool) (hole : HookGrid B → Bool) :
    WordFrame B q → Bool := Sum.elim grid (Sum.elim (fun p=>F p.1 p.2) hole)

def frameOfContent {nu : YoungDiagram} {b B : ℕ} (q : ℕ) (C : ContentTabloid nu b) : WordFrame B q → Bool :=
  framePack (diagramHookGrid B nu) (fun c=>constantWord q (offsetFilling (extendContent C) c)) (fun _=>false)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentFramePacking
-- END Solutions.HookContentFramePacking

-- BEGIN Solutions.HookContentWordOutput
section p2mFlat_Solutions_HookContentWordOutput

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

/-  The circuit's output labels use zero-based tableau entries; absent
padding cells have the fixed code zero. -/
def tableauOutputWord {B q : ℕ} (x : WordFrame B q → Bool) (c : HookGrid B) : Fin q → Bool :=
  if frameGrid x c then subtractWord (frameWord x c) (constantWord q (B+1)) else constantWord q 0

def wordTableauOutput {B q : ℕ} (x : WordFrame B q → Bool) (j : HookGrid B×Fin q) : Bool :=
  tableauOutputWord (wordTableauAlgorithm x) j.1 j.2

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentWordOutput
-- END Solutions.HookContentWordOutput

-- BEGIN Solutions.HookContentTableauGridCode
section p2mFlat_Solutions_HookContentTableauGridCode

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def tableauGridCode {nu : YoungDiagram} {b B : ℕ} (q : ℕ) (T : BoundedSemistandard nu b) : HookGrid B×Fin q → Bool :=
  fun j=>if h : (j.1.1.val,j.1.2.val)∈nu.cells then
    Nat.testBit ((boundedSemistandardCells T ⟨(j.1.1.val,j.1.2.val),h⟩).val) j.2.val else false

end RandomDimReduction.Channel.HookContent

namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentTableauGridCode
-- END Solutions.HookContentTableauGridCode

-- BEGIN Solutions.BinaryWordEquivalence
section p2mFlat_Solutions_BinaryWordEquivalence

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms

def binaryWordEquiv (q : ℕ) : (Fin q → Bool) ≃ Fin (2^q) where
  toFun x:=⟨binaryValue x,binaryValue_lt x⟩
  invFun y:=constantWord q y.val
  left_inv x:=by
    funext j
    exact binaryValue_testBit x j
  right_inv y:=Fin.ext (constantWord_value y.isLt)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BinaryWordEquivalence
-- END Solutions.BinaryWordEquivalence

-- BEGIN Solutions.ComputedXorWires
section p2mFlat_Solutions_ComputedXorWires

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

/-  A Boolean oracle with arbitrary static control and target wire positions. -/
def computedXorWireMap {a b w : ℕ} (input : Fin a → Fin w) (target : Fin w → Option (Fin b))
    (f : Bits a → Bits b) (x : Bits w) : Bits w :=
  fun i=>match target i with
    | none=>x i
    | some j=>Bool.xor (x i) (f (fun k=>x (input k)) j)

lemma computedXorWireMap_involutive {a b w : ℕ} (input : Fin a → Fin w) (target : Fin w → Option (Fin b))
    (f : Bits a → Bits b) (hdis : ∀ k,target (input k)=none) :
    Function.Involutive (computedXorWireMap input target f) := by
  intro x
  funext i
  cases hi : target i with
  | none=>simp only [computedXorWireMap,hi]
  | some j=>
    simp only [computedXorWireMap,hi,hdis]
    cases x i <;> cases f (fun k=>x (input k)) j <;> rfl

def computedXorWirePermutation {a b w : ℕ} (input : Fin a → Fin w) (target : Fin w → Option (Fin b))
    (f : Bits a → Bits b) (hdis : ∀ k,target (input k)=none) : Bits w ≃ Bits w :=
  (computedXorWireMap_involutive input target f hdis).toPerm _

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ComputedXorWires
-- END Solutions.ComputedXorWires

-- BEGIN Solutions.FiniteWireBlockXor
section p2mFlat_Solutions_FiniteWireBlockXor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev BlockXorWire (I J K : Type) := I ⊕ (J ⊕ K)

def blockXorMap {I J K : Type} (f : (I → Bool) → J → Bool)
    (x : BlockXorWire I J K → Bool) : BlockXorWire I J K → Bool
  | .inl i=>x (.inl i)
  | .inr (.inl j)=>Bool.xor (x (.inr (.inl j))) (f (fun i=>x (.inl i)) j)
  | .inr (.inr k)=>x (.inr (.inr k))

def finiteWireEncoding {W : Type} {n : ℕ} (e : W ≃ Fin n) : (W → Bool) ≃ Bits n where
  toFun x:=fun i=>x (e.symm i)
  invFun y:=fun w=>y (e w)
  left_inv:=by intro x;funext w;simp
  right_inv:=by intro y;funext i;simp

def blockXorInput {I J K : Type} [Fintype I] [Fintype J] [Fintype K] :
    Fin (Fintype.card I) → Fin (Fintype.card (BlockXorWire I J K)) :=
  fun i=>Fintype.equivFin _ (.inl ((Fintype.equivFin I).symm i))

def blockXorTarget {I J K : Type} [Fintype I] [Fintype J] [Fintype K] :
    Fin (Fintype.card (BlockXorWire I J K)) → Option (Fin (Fintype.card J)) :=fun w=>
  match (Fintype.equivFin (BlockXorWire I J K)).symm w with
  | .inl _=>none
  | .inr (.inl j)=>some (Fintype.equivFin J j)
  | .inr (.inr _)=>none

lemma blockXor_disjoint {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (i : Fin (Fintype.card I)) : blockXorTarget (blockXorInput (I:=I) (J:=J) (K:=K) i)=none := by
  simp only [blockXorTarget,blockXorInput,Equiv.symm_apply_apply]

def blockXorBooleanFunction {I J : Type} [Fintype I] [Fintype J] (f : (I → Bool) → J → Bool) :
    Bits (Fintype.card I) → Bits (Fintype.card J) :=
  fun x j=>f (fun i=>x (Fintype.equivFin I i)) ((Fintype.equivFin J).symm j)

def blockXorFinitePermutation {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : (I → Bool) → J → Bool) : Bits (Fintype.card (BlockXorWire I J K)) ≃ Bits (Fintype.card (BlockXorWire I J K)) :=
  computedXorWirePermutation blockXorInput blockXorTarget (blockXorBooleanFunction f) blockXor_disjoint

def blockXorPack {I J K : Type} (control : I → Bool) (target : J → Bool) (rest : K → Bool) :
    BlockXorWire I J K → Bool:=Sum.elim control (Sum.elim target rest)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteWireBlockXor
-- END Solutions.FiniteWireBlockXor

-- BEGIN Solutions.FiniteUniformMass
section p2mFlat_Solutions_FiniteUniformMass

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def finiteUniformMass {A B : Type} [Fintype A] (f : A → B) (b : B) : ℝ:=
  (Fintype.card A : ℝ)⁻¹*∑ a : A,if f a=b then 1 else 0

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteUniformMass
-- END Solutions.FiniteUniformMass

-- BEGIN Solutions.ProductSeedBits
section p2mFlat_Solutions_ProductSeedBits

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev productSeedBitIndex {I : Type} (q : I → ℕ) := Σ i : I,Fin (q i)

def productSeedBitEquiv {I : Type} [Fintype I] (q : I → ℕ) :
    Bits (Fintype.card (productSeedBitIndex q)) ≃ (∀ i,Bits (q i)) where
  toFun x i j:=x (Fintype.equivFin (productSeedBitIndex q) ⟨i,j⟩)
  invFun x j:=x ((Fintype.equivFin (productSeedBitIndex q)).symm j).1
    ((Fintype.equivFin (productSeedBitIndex q)).symm j).2
  left_inv x:=by
    funext j
    dsimp only
    have hp : (⟨((Fintype.equivFin (productSeedBitIndex q)).symm j).1,((Fintype.equivFin (productSeedBitIndex q)).symm j).2⟩ : productSeedBitIndex q)=
        (Fintype.equivFin (productSeedBitIndex q)).symm j:=by cases (Fintype.equivFin (productSeedBitIndex q)).symm j;rfl
    rw [hp,Equiv.apply_symm_apply]
  right_inv x:=by
    funext i j
    dsimp only
    rw [Equiv.symm_apply_apply]

def productSeedWordEquiv {I : Type} [Fintype I] (q : I → ℕ) :
    Bits (Fintype.card (productSeedBitIndex q)) ≃ (∀ i,Fin (2^(q i))):=
  (productSeedBitEquiv q).trans (Equiv.piCongrRight (fun i=>binaryWordEquiv (q i)))

def trialSeedBitsEquiv {I : Type} [Fintype I] (q : I → ℕ) (t : ℕ) :
    Bits (Fintype.card (productSeedBitIndex (fun p : I×Fin t=>q p.1))) ≃ (∀ i,Fin t → Fin (2^(q i))) where
  toFun x i j:=productSeedWordEquiv (fun p : I×Fin t=>q p.1) x (i,j)
  invFun x:=(productSeedWordEquiv (fun p : I×Fin t=>q p.1)).symm (fun p=>x p.1 p.2)
  left_inv x:=by
    change (productSeedWordEquiv (fun p : I×Fin t=>q p.1)).symm
      ((productSeedWordEquiv (fun p : I×Fin t=>q p.1)) x)=x
    rw [Equiv.symm_apply_apply]
  right_inv x:=by
    funext i j
    change ((productSeedWordEquiv (fun p : I×Fin t=>q p.1))
      ((productSeedWordEquiv (fun p : I×Fin t=>q p.1)).symm (fun p=>x p.1 p.2))) (i,j)=x i j
    rw [Equiv.apply_symm_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ProductSeedBits
-- END Solutions.ProductSeedBits

-- BEGIN Solutions.FiniteChannelMixtures
section p2mFlat_Solutions_FiniteChannelMixtures

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def finiteChannelMixture {I a b : Type} [Fintype I] [Fintype a] [Fintype b]
    (p : I → ℝ) (F : I → Op a →ₗ[ℂ] Op b) : Op a →ₗ[ℂ] Op b:=∑ i,(p i : ℂ) • F i

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteChannelMixtures
-- END Solutions.FiniteChannelMixtures


-- BEGIN Solutions.FiniteDominationDiamond
section p2mFlat_Solutions_FiniteDominationDiamond

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def finiteUniformChannel {I a b : Type} [Fintype I] [Fintype a] [Fintype b]
    (F : I → Op a →ₗ[ℂ] Op b) : Op a →ₗ[ℂ] Op b:=finiteChannelMixture (fun _ : I=>(Fintype.card I : ℝ)⁻¹) F

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteDominationDiamond
-- END Solutions.FiniteDominationDiamond


-- BEGIN Solutions.FiniteRejectionSampling
section p2mFlat_Solutions_FiniteRejectionSampling

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The first accepted draw, with a fixed valid fallback when every draw
fails. Draws remain available as an environment in its circuit realization. -/
def rejectionSample {m L : ℕ} (hm : 0 < m) : (t : ℕ) → (Fin t → Fin L) → Fin m
  | 0,_=>⟨0,hm⟩
  | t+1,x=>if h : (x 0).val < m then ⟨(x 0).val,h⟩ else rejectionSample hm t (fun i=>x i.succ)

def headTailEquiv (A : Type) (t : ℕ) : (Fin (t+1) → A) ≃ A×(Fin t → A) where
  toFun x:=(x 0,fun i=>x i.succ)
  invFun p:=Fin.cases p.1 p.2
  left_inv x:=by funext i;exact Fin.cases rfl (fun _=>rfl) i
  right_inv p:=rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteRejectionSampling
-- END Solutions.FiniteRejectionSampling

-- BEGIN Solutions.FiniteRejectionDistribution
section p2mFlat_Solutions_FiniteRejectionDistribution

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def rejectionExpectation {m L : ℕ} (hm : 0< m) (t : ℕ) (f : Fin m → ℝ) : ℝ :=
  ((L : ℝ)^t)⁻¹*∑ x : Fin t → Fin L,f (rejectionSample hm t x)

def rejectionFailure (m L : ℕ) : ℝ:=((L-m : ℕ) : ℝ)/(L : ℝ)

def uniformMean {m : ℕ} (f : Fin m → ℝ) : ℝ:=(m : ℝ)⁻¹*∑ i,f i

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteRejectionDistribution
-- END Solutions.FiniteRejectionDistribution

-- BEGIN Solutions.FiniteProductFailure
section p2mFlat_Solutions_FiniteProductFailure

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

def rejectionTrials (N accuracy : ℕ) : ℕ:=accuracy+Nat.clog 2 (N+1)+1

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteProductFailure
-- END Solutions.FiniteProductFailure

-- BEGIN Solutions.RejectionProductMass
section p2mFlat_Solutions_RejectionProductMass

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def rejectionProductMap {I : Type} {m L : I → ℕ} (hm : ∀ i,0 < m i) (t : ℕ)
    (x : ∀ i,Fin t → Fin (L i)) : ∀ i,Fin (m i):=fun i=>rejectionSample (hm i) t (x i)

def rejectionProductGood {I : Type} [Fintype I] (m L : I → ℕ) (t : ℕ) : ℝ:=
  ∏ i : I,(1-(rejectionFailure (m i) (L i))^t)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RejectionProductMass
-- END Solutions.RejectionProductMass



-- BEGIN Solutions.RejectionWordWidth
section p2mFlat_Solutions_RejectionWordWidth

set_option autoImplicit false
namespace RandomDimReduction.Channel

/-  A positive word width whose full range is less than twice the accepted
interval, and whose threshold itself is representable. -/
def rejectionWidth (m : ℕ) : ℕ:=Nat.clog 2 (m+1)

lemma rejectionWidth_pos {m : ℕ} (hm : 0< m) : 0<rejectionWidth m := by
  unfold rejectionWidth
  exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using hm)

end RandomDimReduction.Channel
end p2mFlat_Solutions_RejectionWordWidth
-- END Solutions.RejectionWordWidth

-- BEGIN Solutions.RejectionBitChannelDiamond
section p2mFlat_Solutions_RejectionBitChannelDiamond

set_option autoImplicit false
noncomputable section
open Matrix
open scoped ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev RejectionSeedWidth {I : Type} [Fintype I] (m : I → ℕ) (t : ℕ) : ℕ:=
  Fintype.card (productSeedBitIndex (fun p : I×Fin t=>rejectionWidth (m p.1)))

def rejectionBitSamples {I : Type} [Fintype I] {m : I → ℕ} (hm : ∀ i,0 < m i) (t : ℕ)
    (seed : Bits (RejectionSeedWidth m t)) : ∀ i,Fin (m i):=
  rejectionProductMap hm t (trialSeedBitsEquiv (fun i=>rejectionWidth (m i)) t seed)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RejectionBitChannelDiamond
-- END Solutions.RejectionBitChannelDiamond

-- BEGIN Solutions.HookContentStaticSlots
section p2mFlat_Solutions_HookContentStaticSlots

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
local instance staticSlotsGridDecEq (B : ℕ) : DecidableEq (HookGrid B) := Classical.decEq _

def contentSlotWidth {B : ℕ} (b : ℕ) (c : HookGrid B) : ℕ := max 1 (b+c.2.val-c.1.val)

lemma contentSlotWidth_pos {B : ℕ} (b : ℕ) (c : HookGrid B) : 0 < contentSlotWidth b c := by
  unfold contentSlotWidth
  omega

lemma content_row_lt {nu : YoungDiagram} {b : ℕ} (hb : nu.colLen 0 ≤ b) (c : nu.cells) : c.val.1 < b := by
  have hc0 := nu.up_left_mem le_rfl (Nat.zero_le c.val.2) c.property
  have hr := YoungDiagram.mem_iff_lt_colLen.mp hc0
  exact lt_of_lt_of_le hr hb

def contentSlotEquiv {nu : YoungDiagram} {b B : ℕ} (hB : nu.cells.card ≤ B)
    (hb : nu.colLen 0 ≤ b) (c : nu.cells) :
    Fin (contentSlotWidth b (diagramCellGrid hB c)) ≃
      Set.Icc (1+(c.val.1 : ℤ)-(c.val.2 : ℤ)) (b : ℤ) where
  toFun v := ⟨1+(c.val.1 : ℤ)-(c.val.2 : ℤ)+(v.val : ℤ),by
    have hr := content_row_lt hb c
    have hv := v.isLt
    change v.val < max 1 (b+c.val.2-c.val.1) at hv
    try dsimp only at *
    constructor <;> omega⟩
  invFun v := ⟨(v.val-(1+(c.val.1 : ℤ)-(c.val.2 : ℤ))).toNat,by
    have hr := content_row_lt hb c
    have hv : 1+(c.val.1 : ℤ)-(c.val.2 : ℤ) ≤ v.val ∧ v.val ≤ (b : ℤ) := v.property
    try dsimp only at *
    have hn : 0 ≤ v.val-(1+(c.val.1 : ℤ)-(c.val.2 : ℤ)) := by omega
    have he := Int.toNat_of_nonneg hn
    change _ < max 1 (b+c.val.2-c.val.1)
    omega⟩
  left_inv v := by apply Fin.ext;dsimp;omega
  right_inv v := by
    apply Subtype.ext
    have hv : 1+(c.val.1 : ℤ)-(c.val.2 : ℤ) ≤ v.val ∧ v.val ≤ (b : ℤ) := v.property
    try dsimp only at *
    omega

abbrev StaticContentSlots (B b : ℕ) := (c : HookGrid B) → Fin (contentSlotWidth b c)
abbrev AbsentContentSlots (nu : YoungDiagram) (B b : ℕ) :=
  (c : {d : HookGrid B // (d.1.val,d.2.val) ∉ nu.cells}) → Fin (contentSlotWidth b c.val)

def contentFromSlots {nu : YoungDiagram} {b B : ℕ} (hB : nu.cells.card ≤ B)
    (hb : nu.colLen 0 ≤ b) (x : StaticContentSlots B b) : ContentTabloid nu b :=
  fun c => contentSlotEquiv hB hb c (x (diagramCellGrid hB c))

def staticContentEquiv {nu : YoungDiagram} {b B : ℕ} (hB : nu.cells.card ≤ B)
    (hb : nu.colLen 0 ≤ b) : StaticContentSlots B b ≃ ContentTabloid nu b × AbsentContentSlots nu B b where
  toFun x := (contentFromSlots hB hb x,fun c => x c.val)
  invFun x d := if hd : (d.1.val,d.2.val) ∈ nu.cells then
    (contentSlotEquiv hB hb ⟨(d.1.val,d.2.val),hd⟩).symm (x.1 ⟨(d.1.val,d.2.val),hd⟩)
    else x.2 ⟨d,hd⟩
  left_inv x := by
    funext d
    dsimp only
    split_ifs with hd
    · simp only [contentFromSlots,Equiv.symm_apply_apply]
      congr 1

    · rfl
  right_inv x := by
    apply Prod.ext
    · funext c
      rcases c with ⟨⟨row,col⟩,hc⟩
      dsimp only [contentFromSlots,diagramCellGrid]
      simp only [dif_pos hc]
      exact (contentSlotEquiv hB hb ⟨(row,col),hc⟩).apply_symm_apply _
    · funext c
      dsimp only
      rw [dif_neg c.property]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentStaticSlots
-- END Solutions.HookContentStaticSlots


-- BEGIN Solutions.ImplementationWordWidth
section p2mFlat_Solutions_ImplementationWordWidth

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

def implementationWordWidth (n d : ℕ) : ℕ := qubits (d+n+1)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationWordWidth
-- END Solutions.ImplementationWordWidth

-- BEGIN Solutions.RejectionWords
section p2mFlat_Solutions_RejectionWords

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

/-  The finite-word implementation keeps the first value below m and
uses zero if its bounded list of trials contains no accepted value. -/
def rejectionWord (q m : ℕ) : (t : ℕ) → (Fin t → Fin q → Bool) → Fin q → Bool
  | 0,_=>constantWord q 0
  | t+1,x=>if binaryLess (x 0) (constantWord q m) then x 0 else rejectionWord q m t (fun i=>x i.succ)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RejectionWords
-- END Solutions.RejectionWords

-- BEGIN Solutions.RejectionBitWords
section p2mFlat_Solutions_RejectionBitWords

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def rejectionTrialBit {I : Type} [Fintype I] (m : I → ℕ) (t : ℕ) (i : I) (j : Fin t)
    (k : Fin (rejectionWidth (m i))) : Fin (RejectionSeedWidth m t) :=
  Fintype.equivFin (productSeedBitIndex (fun p : I×Fin t => rejectionWidth (m p.1))) ⟨(i,j),k⟩

def rejectionBitWords {I : Type} [Fintype I] (m : I → ℕ) (t Q : ℕ)
    (x : Bits (RejectionSeedWidth m t)) : I×Fin Q → Bool :=
  fun p => padWord Q (rejectionWord (rejectionWidth (m p.1)) (m p.1) t
    (fun j k => x (rejectionTrialBit m t p.1 j k))) p.2

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RejectionBitWords
-- END Solutions.RejectionBitWords

-- BEGIN Solutions.ImplementationChoices
section p2mFlat_Solutions_ImplementationChoices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev ImplementationChoice (n : ℕ) := HookGrid n⊕Fin n

noncomputable instance (priority := 2000) implementationChoiceDecEq (n : ℕ) :
    DecidableEq (ImplementationChoice n) := Classical.decEq _

def implementationChoiceBound (n k : ℕ) : ImplementationChoice n → ℕ :=
  Sum.elim (HookContent.contentSlotWidth k) (fun _ => k)

abbrev ImplementationChoiceSpace (n k : ℕ) := (i : ImplementationChoice n) → Fin (implementationChoiceBound n k i)

lemma implementationChoiceBound_pos {n k : ℕ} (hk : 1 ≤ k) (i : ImplementationChoice n) :
    0 < implementationChoiceBound n k i := by
  cases i with
  | inl c => exact HookContent.contentSlotWidth_pos k c
  | inr j => exact hk

def implementationChoicesEquiv (n k : ℕ) :
    ImplementationChoiceSpace n k ≃ HookContent.StaticContentSlots n k×Word n k where
  toFun x := (fun c => x (.inl c),fun j => x (.inr j))
  invFun x
    | .inl c => x.1 c
    | .inr j => x.2 j
  left_inv x := by funext i;cases i <;> rfl
  right_inv x := by rcases x with ⟨c,w⟩;rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationChoices
-- END Solutions.ImplementationChoices

-- BEGIN Solutions.BlockTargetIsometry
section p2mFlat_Solutions_BlockTargetIsometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def blockTargetSelection (I J K : Type) [Fintype I] [Fintype J] [Fintype K] :
    Fin (Fintype.card J) ↪ Fin (Fintype.card (BlockXorWire I J K)) where
  toFun i := Fintype.equivFin _ (.inr (.inl ((Fintype.equivFin J).symm i)))
  inj' := by
    intro i j h
    have H := (Fintype.equivFin (BlockXorWire I J K)).injective h
    simp only [Sum.inr.injEq,Sum.inl.injEq] at H
    exact (Fintype.equivFin J).symm.injective H

def blockTargetBits {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (control : I → Bool) (rest : K → Bool) (y : Bits (Fintype.card J)) :
    Bits (Fintype.card (BlockXorWire I J K)) :=
  finiteWireEncoding (Fintype.equivFin _) (blockXorPack control (fun j => y (Fintype.equivFin J j)) rest)

lemma blockTargetBits_selected {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (control : I → Bool) (rest : K → Bool) (y : Bits (Fintype.card J)) :
    (fun i => blockTargetBits control rest y (blockTargetSelection I J K i))=y := by
  funext i
  simp only [blockTargetBits,blockTargetSelection,Function.Embedding.coeFn_mk,finiteWireEncoding,
    Equiv.coe_fn_mk,Equiv.symm_apply_apply,Equiv.apply_symm_apply,blockXorPack,Sum.elim_inr,Sum.elim_inl]

def blockTargetEmbedding {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (control : I → Bool) (rest : K → Bool) :
    Bits (Fintype.card J) ↪ Bits (Fintype.card (BlockXorWire I J K)) where
  toFun y := blockTargetBits control rest y
  inj' := by
    intro x y h
    have H := congrArg (fun z => fun i => z (blockTargetSelection I J K i)) h
    simpa only [blockTargetBits_selected] using H

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BlockTargetIsometry
-- END Solutions.BlockTargetIsometry


-- BEGIN Solutions.CleanCircuitRestriction
section p2mFlat_Solutions_CleanCircuitRestriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def zeroPadEmbedding (n v : ℕ) (h : n ≤ v) : Bits n ↪ Bits v where
  toFun x i := if hi : i.val < n then x ⟨i.val,hi⟩ else false
  inj' := by
    intro x y he
    funext i
    have ht := congrFun he (⟨i.val,lt_of_lt_of_le i.isLt h⟩ : Fin v)
    simpa only [dif_pos i.isLt] using ht

def restrictCircuit {v n : ℕ} (C : Circuit v v) (hn : n ≤ v) : Circuit n n where
  wires := C.wires
  input_fits := hn.trans C.input_fits
  output := ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt (hn.trans C.input_fits)⟩,
    fun i j h => Fin.ext (congrArg (fun z : Fin C.wires => z.val) h)⟩
  gates := C.gates

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CleanCircuitRestriction
-- END Solutions.CleanCircuitRestriction

-- BEGIN Solutions.FlagControlledUnitaries
section p2mFlat_Solutions_FlagControlledUnitaries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def flagControlledUnitary {n : ℕ} (U : Matrix.unitaryGroup (Bits n) ℂ) :
    Matrix.unitaryGroup (Bits (1+n)) ℂ :=
  registerControlledUnitary (fun z : Bits 1 => if z 0 then U else 1)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FlagControlledUnitaries
-- END Solutions.FlagControlledUnitaries

-- BEGIN Solutions.FlagWireLifting
section p2mFlat_Solutions_FlagWireLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def flagWireSelection {k w : ℕ} (e : Fin k ↪ Fin w) : Fin (1+k) ↪ Fin (1+w) where
  toFun := Fin.addCases (fun _ : Fin 1 => (0 : Fin (1+w))) (fun j => (e j).natAdd 1)
  inj' := by
    intro i j h
    revert h
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · intro _;congr 1;exact Subsingleton.elim _ _
    · intro h;have hh:=congrArg Fin.val h;simp at hh <;> omega
    · intro h;have hh:=congrArg Fin.val h;simp at hh <;> omega
    · intro h
      congr 1
      apply e.injective
      apply Fin.ext
      have hh:=congrArg Fin.val h
      simpa using hh

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FlagWireLifting
-- END Solutions.FlagWireLifting

-- BEGIN Solutions.ElementaryGateSupports
section p2mFlat_Solutions_ElementaryGateSupports

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def gateAsUnitary {w : ℕ} (g : Gate w) : Matrix.unitaryGroup (Bits w) ℂ :=
  ⟨gateMatrix g,gateMatrix_unitary g⟩

def gateListAsUnitary {w : ℕ} (gs : List (Gate w)) : Matrix.unitaryGroup (Bits w) ℂ :=
  ⟨circuitUnitary (gateListCircuit gs),circuitUnitary_unitary _⟩

def oneGateSelection {w : ℕ} (i : Fin w) : Fin 1 ↪ Fin w :=
  ⟨fun _ => i,fun a b _ => Subsingleton.elim a b⟩

def twoGateSelection {w : ℕ} (i j : Fin w) (hij : i ≠ j) : Fin 2 ↪ Fin w where
  toFun a := if a=0 then i else j
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (hij (by simpa using h))
    · exact False.elim (hij (by simpa using h.symm))
    · rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ElementaryGateSupports
-- END Solutions.ElementaryGateSupports






-- BEGIN Solutions.SuccessorUpCircuit
section p2mFlat_Solutions_SuccessorUpCircuit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev successorUpWidth (n q : ℕ) := n*(q+q)+(1+successorAssemblyWidth (n+1) q)

def successorUpUnitary (n q : ℕ) : Matrix.unitaryGroup (Bits (successorUpWidth n q)) ℂ :=
  liftWireUnitary (suffixWire (n*(q+q)) (1+successorAssemblyWidth (n+1) q))
    (flagControlledUnitary (successorAssemblyUnitary (n+1) q (by omega)))

def successorUpSeed {n : ℕ} (q : ℕ) (lam : Shape n) (T : SYT lam.val) : Bits (successorUpWidth n q) :=
  registerFiberEmbedding (tableauBitWord q (castYoungTableau lam.property.1 T.val))
    (registerFiberEmbedding (fun _ : Fin 1 => true)
      (packFour (flattenHookGrid (diagramHookGrid (n+1) lam.val)) (fun _ => false)
        (flattenHookGrid (diagramHookGrid (n+1) lam.val)) (fun _ : Fin (q+q) => false)))

def successorUpBranch {n : ℕ} (q : ℕ) (lam : Shape n) (c : AddableGridCell lam) (T : SYT lam.val) :
    Bits (successorUpWidth n q) :=
  registerFiberEmbedding (tableauBitWord q (castYoungTableau lam.property.1 T.val))
    (registerFiberEmbedding (fun _ : Fin 1 => true)
      (packFour (flattenHookGrid (diagramHookGrid (n+1) lam.val)) (fun _ => false)
        (flattenHookGrid (diagramHookGrid (n+1) (gridSuccessorShape lam c).val))
        (naturalCellBits q (youngEdgeCorner (gridSuccessor lam c).property))))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorUpCircuit
-- END Solutions.SuccessorUpCircuit


-- BEGIN Solutions.YoungLocalCircuits
section p2mFlat_Solutions_YoungLocalCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def cellPairWord {m : ℕ} (p : CellPair m) : Word 4 m := ![p.1.1,p.1.2,p.2.1,p.2.2]

lemma cellPairWord_injective (m : ℕ) : Function.Injective (@cellPairWord m) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  exact Prod.ext (Prod.ext h0 h1) (Prod.ext h2 h3)

def cellPairEncoding (m : ℕ) : CellPair m ↪ Bits (4*qubits m) :=
  ⟨fun p => encodedWord (cellPairWord p),(encodedWord_injective 4 m).comp (cellPairWord_injective m)⟩

def youngLocalQubitUnitary (m : ℕ) : Matrix.unitaryGroup (Bits (4*qubits m)) ℂ :=
  unitaryExtension (inclusionMatrix (cellPairEncoding m)) (inclusionMatrix_isometry _) (youngLocalUnitary m)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLocalCircuits
-- END Solutions.YoungLocalCircuits

-- BEGIN Solutions.YoungTableauEncoding
section p2mFlat_Solutions_YoungTableauEncoding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma encodedWord_finProd {n d : ℕ} (x : Word n d) (i : Fin n) (j : Fin (qubits d)) :
    encodedWord x (finProdFinEquiv (i,j))=Nat.testBit (x i).val j.val := by
  have hq : 0 < qubits d := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hdv : (j.val+qubits d*i.val)/qubits d=i.val := by
    simpa [Nat.mul_comm,Nat.add_comm,Nat.div_eq_of_lt j.isLt] using Nat.mul_add_div hq i.val j.val
  have hmd : (j.val+qubits d*i.val)%qubits d=j.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  simp only [encodedWord,dif_neg (Nat.ne_zero_of_lt hq),finProdFinEquiv_apply_val,hdv,hmd]

def tableauCoordinateWord {lam : YoungDiagram} (T : SYT lam) : Word (lam.cells.card*2) lam.cells.card :=
  fun j => let p : Fin lam.cells.card×Fin 2 := finProdFinEquiv.symm j
    if p.2=0 then (tableauCellCoordinates T p.1).1 else (tableauCellCoordinates T p.1).2

lemma tableauCoordinateWord_row {lam : YoungDiagram} (T : SYT lam) (j : Fin lam.cells.card) :
    tableauCoordinateWord T (finProdFinEquiv (j,(0:Fin 2)))=(tableauCellCoordinates T j).1 := by
  simp [tableauCoordinateWord]

lemma tableauCoordinateWord_col {lam : YoungDiagram} (T : SYT lam) (j : Fin lam.cells.card) :
    tableauCoordinateWord T (finProdFinEquiv (j,(1:Fin 2)))=(tableauCellCoordinates T j).2 := by
  simp [tableauCoordinateWord]

lemma tableauCoordinateWord_injective (lam : YoungDiagram) :
    Function.Injective (@tableauCoordinateWord lam) := by
  intro T U h
  apply Subtype.ext
  apply Subtype.ext
  funext j
  have hr := congrArg Fin.val (congrFun h (finProdFinEquiv (j,(0:Fin 2))))
  have hc := congrArg Fin.val (congrFun h (finProdFinEquiv (j,(1:Fin 2))))
  rw [tableauCoordinateWord_row,tableauCoordinateWord_row] at hr
  rw [tableauCoordinateWord_col,tableauCoordinateWord_col] at hc
  exact Prod.ext hr hc

def adjacentPairEmbedding {n : ℕ} (i : Adjacent n) : Fin 2 ↪ Fin n where
  toFun b := if b=0 then i.val else nextPosition i
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (adjacent_positions_ne i (by simpa using h))
    · exact False.elim (adjacent_positions_ne i (by simpa using h.symm))
    · rfl

def tableauCellSelection {n : ℕ} (i : Adjacent n) : Fin 4 ↪ Fin (n*2) :=
  ((finProdFinEquiv : Fin 2×Fin 2 ≃ Fin 4).symm.toEmbedding.trans
    ((adjacentPairEmbedding i).prodMap (Function.Embedding.refl (Fin 2)))).trans finProdFinEquiv.toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauEncoding
-- END Solutions.YoungTableauEncoding

-- BEGIN Solutions.YoungCapacityCoordinates
section p2mFlat_Solutions_YoungCapacityCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def castCellPair {n : ℕ} (m : ℕ) (hm : n ≤ m) (p : CellPair n) : CellPair m :=
  ((Fin.castLE hm p.1.1,Fin.castLE hm p.1.2),(Fin.castLE hm p.2.1,Fin.castLE hm p.2.2))

def tableauPairIn {lam : YoungDiagram} (m : ℕ) (hm : lam.cells.card ≤ m)
    (T : SYT lam) (i : Adjacent lam.cells.card) : CellPair m := castCellPair m hm (tableauLocalPair T i)

def tableauWordIn {lam : YoungDiagram} (m : ℕ) (hm : lam.cells.card ≤ m) (T : SYT lam) :
    Word (lam.cells.card*2) m := fun j => Fin.castLE hm (tableauCoordinateWord T j)

lemma tableauWordIn_injective (lam : YoungDiagram) (m : ℕ) (hm : lam.cells.card ≤ m) :
    Function.Injective (tableauWordIn m hm : SYT lam → Word (lam.cells.card*2) m) := by
  intro T U h
  apply tableauCoordinateWord_injective lam
  funext j
  apply Fin.ext
  exact congrArg (fun z : Fin m => z.val) (congrFun h j)

def tableauEncodingIn (lam : YoungDiagram) (m : ℕ) (hm : lam.cells.card ≤ m) :
    SYT lam ↪ Bits (lam.cells.card*2*qubits m) :=
  ⟨fun T => encodedWord (tableauWordIn m hm T),
    (encodedWord_injective _ _).comp (tableauWordIn_injective lam m hm)⟩

def tableauWireSelectionIn {n : ℕ} (q : ℕ) (i : Adjacent n) :
    Fin (4*q) ↪ Fin (n*2*q) :=
  ((finProdFinEquiv : Fin 4×Fin q ≃ Fin (4*q)).symm.toEmbedding.trans
    ((tableauCellSelection i).prodMap (Function.Embedding.refl (Fin q)))).trans finProdFinEquiv.toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCapacityCoordinates
-- END Solutions.YoungCapacityCoordinates



-- BEGIN Solutions.YoungCapacityWords
section p2mFlat_Solutions_YoungCapacityWords

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngCoordinateUnitary (n m : ℕ) (i : Adjacent n) : Matrix.unitaryGroup (Bits (n*2*qubits m)) ℂ :=
  liftWireUnitary (tableauWireSelectionIn (qubits m) i) (youngLocalQubitUnitary m)

def youngWordUnitary (n m : ℕ) (ws : List (Adjacent n)) : Matrix.unitaryGroup (Bits (n*2*qubits m)) ℂ :=
  (ws.map (youngCoordinateUnitary n m)).prod

def youngCoordinateGateCost (n m : ℕ) : ℕ :=
  n*2*qubits m+4*m+(1068*m+195)*((2*m)^8+(2*m)^4)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCapacityWords
-- END Solutions.YoungCapacityWords

-- BEGIN Solutions.SymmetricTransversalWords
section p2mFlat_Solutions_SymmetricTransversalWords

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Every swap along the ordered finite set has a linearly bounded adjacent
word. This includes the swap-last coset transversal used for induction. -/
lemma exists_adjacentSwapWord (N a b : ℕ) (ha : a < N) (hb : b < N) (hab : a ≤ b) :
    ∃ ws : List (Adjacent N),ws.length ≤ 2*(b-a) ∧
      (ws.map adjacentPerm).prod=Equiv.swap (⟨a,ha⟩ : Fin N) ⟨b,hb⟩ := by
  generalize hd : b-a=d
  induction d using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    by_cases he : a=b
    · subst b
      refine ⟨[],by simp,?_⟩
      simp only [List.map_nil,List.prod_nil,Equiv.swap_self,Equiv.Perm.one_def]
    · have hab' : a < b := by omega
      let i : Adjacent N := ⟨⟨a,ha⟩,by change a+1<N;omega⟩
      by_cases hn : b=a+1
      · refine ⟨[i],by simp only [List.length_singleton];omega,?_⟩
        simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        change Equiv.swap i.val (nextPosition i)=_
        congr 1
        apply Fin.ext
        exact hn.symm
      · have hc : a+1 < b := by omega
        obtain ⟨ws,hlen,hws⟩ := ih (b-(a+1)) (by omega) (a+1) b (by omega) hb (by omega) rfl
        refine ⟨[i]++ws++[i],?_,?_⟩
        · simp only [List.length_append,List.length_singleton]
          omega
        · simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,
            List.prod_cons,List.prod_nil,mul_one,hws]
          have hii : i.val=(⟨a,ha⟩ : Fin N) := rfl
          have hin : nextPosition i=(⟨a+1,by omega⟩ : Fin N) := rfl
          change (Equiv.swap i.val (nextPosition i)*Equiv.swap (⟨a+1,by omega⟩ : Fin N) ⟨b,hb⟩)*
            Equiv.swap i.val (nextPosition i)=_
          rw [hii,hin]
          rw [Equiv.swap_comm (⟨a,ha⟩ : Fin N) ⟨a+1,by omega⟩,
            Equiv.swap_comm (⟨a+1,by omega⟩ : Fin N) ⟨b,hb⟩]
          exact Equiv.swap_mul_swap_mul_swap
            (x:=(⟨b,hb⟩ : Fin N)) (y:=⟨a+1,by omega⟩) (z:=⟨a,ha⟩)
            (by intro he;have hh:=congrArg Fin.val he;dsimp only at hh;omega)
            (by intro he;have hh:=congrArg Fin.val he;dsimp only at hh;omega)

lemma exists_swapLastWord (n : ℕ) (i : Fin (n+1)) :
    ∃ ws : List (Adjacent (n+1)),ws.length ≤ 2*n ∧
      (ws.map adjacentPerm).prod=Equiv.swap i (Fin.last n) := by
  obtain ⟨ws,hlen,hws⟩ := exists_adjacentSwapWord (n+1) i.val n i.isLt (by omega) (by have := i.isLt;omega)
  refine ⟨ws,hlen.trans ?_,?_⟩
  · omega
  · exact hws

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricTransversalWords
-- END Solutions.SymmetricTransversalWords

-- BEGIN Solutions.YoungTransversalCircuits
section p2mFlat_Solutions_YoungTransversalCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def bitWidthEquiv {a b : ℕ} (h : a=b) : Bits a ≃ Bits b :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)

def shapeTableauEncoding {n : ℕ} (lam : Shape n) (m : ℕ) (hm : n ≤ m) :
    SYT lam.val ↪ Bits (n*2*qubits m) :=
  (tableauEncodingIn lam.val m (lam.property.1.trans_le hm)).trans
    (bitWidthEquiv (congrArg (fun a => a*2*qubits m) lam.property.1)).toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTransversalCircuits
-- END Solutions.YoungTransversalCircuits

-- BEGIN Solutions.TableauBitEncodingCompatibility
section p2mFlat_Solutions_TableauBitEncodingCompatibility

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

lemma tableauBitWord_encodingIn (lam : YoungDiagram) (m : ℕ) (hm : lam.cells.card ≤ m)
    (T : SYT lam) (j : Fin (lam.cells.card*2*qubits m)) :
    tableauBitWord (qubits m) T.val (Fin.cast (by ring : lam.cells.card*2*qubits m=lam.cells.card*(qubits m+qubits m)) j)=
      tableauEncodingIn lam m hm T j := by
  let q := qubits m
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Fin (lam.cells.card*2)×Fin q ≃ _).surjective j
  obtain ⟨⟨i,c⟩,rfl⟩ := (finProdFinEquiv : Fin lam.cells.card×Fin 2 ≃ _).surjective a
  change tableauBitWord q T.val (Fin.cast _ (finProdFinEquiv (finProdFinEquiv (i,c),b)))=
    encodedWord (tableauWordIn m hm T) (finProdFinEquiv (finProdFinEquiv (i,c),b))
  rw [encodedWord_finProd]
  fin_cases c
  · have he : Fin.cast (by ring : lam.cells.card*2*q=lam.cells.card*(q+q))
        (finProdFinEquiv (finProdFinEquiv (i,(0:Fin 2)),b))=finProdFinEquiv (i,b.castAdd q) := by
      apply Fin.ext
      simp only [Fin.val_cast,finProdFinEquiv_apply_val,Fin.val_zero,Fin.val_castAdd]
      ring
    have hr : (Fin.castLE hm (tableauCoordinateWord T (finProdFinEquiv (i,(0:Fin 2))))).val=(T.val.val i).1 :=
      congrArg (fun z : Fin lam.cells.card => z.val) (tableauCoordinateWord_row T i)
    calc
      _ = tableauBitWord q T.val (finProdFinEquiv (i,b.castAdd q)) := congrArg (tableauBitWord q T.val) he
      _ = Nat.testBit (T.val.val i).1 b.val := by rw [tableauBitWord_cell];simp only [naturalCellBits,Fin.addCases_left,constantWord]
      _ = _ := congrArg (fun v => Nat.testBit v b.val) hr.symm
  · have he : Fin.cast (by ring : lam.cells.card*2*q=lam.cells.card*(q+q))
        (finProdFinEquiv (finProdFinEquiv (i,(1:Fin 2)),b))=finProdFinEquiv (i,b.natAdd q) := by
      apply Fin.ext
      simp only [Fin.val_cast,finProdFinEquiv_apply_val,Fin.val_one,Fin.val_natAdd]
      ring
    have hr : (Fin.castLE hm (tableauCoordinateWord T (finProdFinEquiv (i,(1:Fin 2))))).val=(T.val.val i).2 :=
      congrArg (fun z : Fin lam.cells.card => z.val) (tableauCoordinateWord_col T i)
    calc
      _ = tableauBitWord q T.val (finProdFinEquiv (i,b.natAdd q)) := congrArg (tableauBitWord q T.val) he
      _ = Nat.testBit (T.val.val i).2 b.val := by rw [tableauBitWord_cell];simp only [naturalCellBits,Fin.addCases_right,constantWord]
      _ = _ := congrArg (fun v => Nat.testBit v b.val) hr.symm

lemma shapeTableauEncoding_bitWord {n : ℕ} (lam : Shape n) (m : ℕ) (hm : n ≤ m)
    (T : SYT lam.val) (j : Fin (n*2*qubits m)) :
    shapeTableauEncoding lam m hm T j=
      tableauBitWord (qubits m) (castYoungTableau lam.property.1 T.val)
        (Fin.cast (by ring : n*2*qubits m=n*(qubits m+qubits m)) j) := by
  obtain ⟨lam,hn,hd⟩ := lam
  subst n
  exact (tableauBitWord_encodingIn lam m hm T j).symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauBitEncodingCompatibility
-- END Solutions.TableauBitEncodingCompatibility

-- BEGIN Solutions.SuccessorUpTableauWires
section p2mFlat_Solutions_SuccessorUpTableauWires

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma fourWireD_injective (a b c d : ℕ) : Function.Injective (fourWireD a b c d) := by
  intro i j h
  have he : (Sum.inr (Sum.inr i) : FourRegisterIndex a b c d)=Sum.inr (Sum.inr j) :=
    (fourIndexEquiv a b c d).injective h
  exact Sum.inr.inj (Sum.inr.inj he)

def upTableauSumSelection (n q : ℕ) : Fin (n*(q+q))⊕Fin (q+q) ↪ Fin (successorUpWidth n q) where
  toFun := Sum.elim (fun i => i.castAdd (1+successorAssemblyWidth (n+1) q))
    (fun t => (fourWireD ((n+1)*(n+1)) (successorCandidateWidth (n+1)) ((n+1)*(n+1)) (q+q) t).natAdd 1 |>.natAdd (n*(q+q)))
  inj' := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (Fin.ext (congrArg (fun z : Fin (successorUpWidth n q) => z.val) h))
      | inr j =>
        have hh:=congrArg Fin.val h
        change i.val=n*(q+q)+(1+(fourWireD _ _ _ _ j).val) at hh
        have := i.isLt
        omega
    | inr i =>
      cases j with
      | inl j =>
        have hh:=congrArg Fin.val h
        change n*(q+q)+(1+(fourWireD _ _ _ _ i).val)=j.val at hh
        have := j.isLt
        omega
      | inr j =>
        apply congrArg Sum.inr
        apply fourWireD_injective ((n+1)*(n+1)) (successorCandidateWidth (n+1)) ((n+1)*(n+1)) (q+q)
        apply Fin.ext
        have hh:=congrArg Fin.val h
        change n*(q+q)+(1+(fourWireD _ _ _ _ i).val)=n*(q+q)+(1+(fourWireD _ _ _ _ j).val) at hh
        omega

def upTableauWireSelection (n q : ℕ) : Fin ((n+1)*(q+q)) ↪ Fin (successorUpWidth n q) :=
  ((finCongr (by ring : (n+1)*(q+q)=n*(q+q)+(q+q))).toEmbedding.trans
    finSumFinEquiv.symm.toEmbedding).trans (upTableauSumSelection n q)

lemma upTableauWireSelection_left (n q : ℕ) (i : Fin (n*(q+q))) :
    upTableauWireSelection n q (Fin.cast (by ring : n*(q+q)+(q+q)=(n+1)*(q+q)) (i.castAdd (q+q)))=
      i.castAdd (1+successorAssemblyWidth (n+1) q) := by
  simp only [upTableauWireSelection,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    finCongr_apply,Fin.cast_cast,Fin.cast_refl,id_eq,Equiv.symm_symm,finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma upTableauWireSelection_right (n q : ℕ) (t : Fin (q+q)) :
    upTableauWireSelection n q (Fin.cast (by ring : n*(q+q)+(q+q)=(n+1)*(q+q)) (t.natAdd (n*(q+q))))=
      ((fourWireD ((n+1)*(n+1)) (successorCandidateWidth (n+1)) ((n+1)*(n+1)) (q+q) t).natAdd 1).natAdd (n*(q+q)) := by
  simp only [upTableauWireSelection,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    finCongr_apply,Fin.cast_cast,Fin.cast_refl,id_eq,Equiv.symm_symm,finSumFinEquiv_symm_apply_natAdd]
  rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorUpTableauWires
-- END Solutions.SuccessorUpTableauWires

-- BEGIN Solutions.SuccessorUpFrames
section p2mFlat_Solutions_SuccessorUpFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev upGridWidth (n : ℕ) := (n+1)*(n+1)
abbrev upOldTableauWidth (n q : ℕ) := n*(q+q)

def upPhysicalWord (n q : ℕ) (ctrl label : Bits (upGridWidth n)) (flag : Bool)
    (old : Bits (upOldTableauWidth n q)) (last : Bits (q+q)) : Bits (successorUpWidth n q) :=
  registerFiberEmbedding old (registerFiberEmbedding (fun _ : Fin 1 => flag)
    (packFour ctrl (fun _ : Fin (successorCandidateWidth (n+1)) => false) label last))

lemma upPhysicalWord_old (n q : ℕ) (ctrl label : Bits (upGridWidth n)) (flag : Bool)
    (old : Bits (upOldTableauWidth n q)) (last : Bits (q+q)) (i : Fin (upOldTableauWidth n q)) :
    upPhysicalWord n q ctrl label flag old last (i.castAdd (1+successorAssemblyWidth (n+1) q))=old i :=
  congrFun (registerFiber_prefix _ _) i

lemma upPhysicalWord_assembly (n q : ℕ) (ctrl label : Bits (upGridWidth n)) (flag : Bool)
    (old : Bits (upOldTableauWidth n q)) (last : Bits (q+q)) (i : Fin (successorAssemblyWidth (n+1) q)) :
    upPhysicalWord n q ctrl label flag old last ((i.natAdd 1).natAdd (upOldTableauWidth n q))=
      packFour ctrl (fun _ : Fin (successorCandidateWidth (n+1)) => false) label last i := by
  change registerFiberEmbedding old (registerFiberEmbedding (fun _ : Fin 1 => flag) (packFour _ _ _ _))
    ((i.natAdd 1).natAdd (upOldTableauWidth n q))=_
  calc
    _ = registerFiberEmbedding (fun _ : Fin 1 => flag) (packFour _ _ _ _) (i.natAdd 1) :=
      congrFun (registerFiber_suffix _ _) _
    _ = _ := congrFun (registerFiber_suffix _ _) _

lemma upPhysicalWord_flag (n q : ℕ) (ctrl label : Bits (upGridWidth n)) (flag : Bool)
    (old : Bits (upOldTableauWidth n q)) (last : Bits (q+q)) :
    upPhysicalWord n q ctrl label flag old last
      ((0 : Fin (1+successorAssemblyWidth (n+1) q)).natAdd (upOldTableauWidth n q))=flag := by
  change registerFiberEmbedding old (registerFiberEmbedding (fun _ : Fin 1 => flag) (packFour _ _ _ _))
    ((0 : Fin (1+successorAssemblyWidth (n+1) q)).natAdd (upOldTableauWidth n q))=_
  calc
    _ = registerFiberEmbedding (fun _ : Fin 1 => flag) (packFour _ _ _ _) 0 :=
      congrFun (registerFiber_suffix _ _) _
    _ = _ := congrFun (registerFiber_prefix _ _) 0

lemma upPhysicalWord_selected (n q : ℕ) (ctrl label : Bits (upGridWidth n)) (flag : Bool)
    (old : Bits (upOldTableauWidth n q)) (last : Bits (q+q)) (j : Fin (upOldTableauWidth n q+(q+q))) :
    upPhysicalWord n q ctrl label flag old last
      (upTableauWireSelection n q (Fin.cast (by ring : upOldTableauWidth n q+(q+q)=(n+1)*(q+q)) j))=
      Fin.addCases old last j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [upTableauWireSelection_left,upPhysicalWord_old,Fin.addCases_left]
  · rw [upTableauWireSelection_right,upPhysicalWord_assembly,packFour_D,Fin.addCases_right]

lemma upPhysicalWord_unselected (n q : ℕ) (ctrl label : Bits (upGridWidth n)) (flag : Bool)
    (old old' : Bits (upOldTableauWidth n q)) (last last' : Bits (q+q))
    (i : Fin (successorUpWidth n q)) (hi : ∀ j,upTableauWireSelection n q j≠i) :
    upPhysicalWord n q ctrl label flag old last i=upPhysicalWord n q ctrl label flag old' last' i := by
  revert hi
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · intro hi
    exact False.elim (hi (Fin.cast (by ring : upOldTableauWidth n q+(q+q)=(n+1)*(q+q)) (i.castAdd (q+q)))
      (upTableauWireSelection_left n q i))
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · fin_cases i
      intro _
      exact (upPhysicalWord_flag n q ctrl label flag old last).trans
        (upPhysicalWord_flag n q ctrl label flag old' last').symm
    · intro hi
      rw [upPhysicalWord_assembly,upPhysicalWord_assembly]
      obtain ⟨j,rfl⟩ := (fourIndexEquiv (upGridWidth n) (successorCandidateWidth (n+1)) (upGridWidth n) (q+q)).surjective i
      rcases j with (j|j)|(j|j)
      · exact Eq.trans (packFour_A ctrl (fun _ => false) label last j) (packFour_A ctrl (fun _ => false) label last' j).symm
      · exact Eq.trans (packFour_B ctrl (fun _ => false) label last j) (packFour_B ctrl (fun _ => false) label last' j).symm
      · exact Eq.trans (packFour_C ctrl (fun _ => false) label last j) (packFour_C ctrl (fun _ => false) label last' j).symm
      · exact False.elim (hi (Fin.cast (by ring : upOldTableauWidth n q+(q+q)=(n+1)*(q+q)) (j.natAdd (upOldTableauWidth n q)))
          (upTableauWireSelection_right n q j))

def upTableauFrame (n q : ℕ) (ctrl label : Bits (upGridWidth n)) (flag : Bool) :
    Bits ((n+1)*(q+q)) ↪ Bits (successorUpWidth n q) :=
  attachBits (upTableauWireSelection n q)
    (fun t => upPhysicalWord n q ctrl label flag (fun _ => false) (fun _ => false) t.val)

lemma upPhysicalWord_eq_frame (n q : ℕ) (ctrl label : Bits (upGridWidth n)) (flag : Bool)
    (old : Bits (upOldTableauWidth n q)) (last : Bits (q+q)) :
    upPhysicalWord n q ctrl label flag old last=
      upTableauFrame n q ctrl label flag
        (fun j => Fin.addCases old last (Fin.cast (by ring : (n+1)*(q+q)=upOldTableauWidth n q+(q+q)) j)) := by
  apply (splitSelected (upTableauWireSelection n q)).injective
  rw [show splitSelected (upTableauWireSelection n q)
      (upTableauFrame n q ctrl label flag _)=_ from splitSelected_attachBits _ _ _]
  apply Prod.ext
  · funext j
    change upPhysicalWord n q ctrl label flag old last (upTableauWireSelection n q j)=_
    have hh:=upPhysicalWord_selected n q ctrl label flag old last
      (Fin.cast (by ring : (n+1)*(q+q)=upOldTableauWidth n q+(q+q)) j)
    simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using hh
  · funext t
    exact upPhysicalWord_unselected n q ctrl label flag old (fun _ => false) last (fun _ => false) t.val t.property

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorUpFrames
-- END Solutions.SuccessorUpFrames

-- BEGIN Solutions.SuccessorUpFrameCoordinates
section p2mFlat_Solutions_SuccessorUpFrameCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def fullTableauSplit (n q : ℕ) : Bits ((n+1)*(q+q)) ≃ Bits (upOldTableauWidth n q)×Bits (q+q) :=
  (bitWidthEquiv (by ring : (n+1)*(q+q)=upOldTableauWidth n q+(q+q))).trans
    (appendBitsEquiv (upOldTableauWidth n q) (q+q))

lemma upTableauFrame_physical (n q : ℕ) (ctrl label : Bits (upGridWidth n)) (flag : Bool)
    (x : Bits ((n+1)*(q+q))) :
    upPhysicalWord n q ctrl label flag (fullTableauSplit n q x).1 (fullTableauSplit n q x).2=
      upTableauFrame n q ctrl label flag x := by
  rw [upPhysicalWord_eq_frame]
  change upTableauFrame n q ctrl label flag ((fullTableauSplit n q).symm (fullTableauSplit n q x))=_
  rw [Equiv.symm_apply_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorUpFrameCoordinates
-- END Solutions.SuccessorUpFrameCoordinates



-- BEGIN Solutions.SuccessorUpYoungAction
section p2mFlat_Solutions_SuccessorUpYoungAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def upYoungWireSelection (n m : ℕ) : Fin ((n+1)*2*qubits m) ↪ Fin (successorUpWidth n (qubits m)) :=
  (finCongr (by ring : (n+1)*2*qubits m=(n+1)*(qubits m+qubits m))).toEmbedding.trans
    (upTableauWireSelection n (qubits m))

def upEncodedTableauFrame {n : ℕ} (m : ℕ) (hm : n+1 ≤ m)
    (ctrl label : Bits (upGridWidth n)) (flag : Bool) (mu : Shape (n+1)) :
    SYT mu.val ↪ Bits (successorUpWidth n (qubits m)) :=
  ((shapeTableauEncoding mu m hm).trans
    (bitWidthEquiv (by ring : (n+1)*2*qubits m=(n+1)*(qubits m+qubits m))).toEmbedding).trans
      (upTableauFrame n (qubits m) ctrl label flag)

lemma upEncodedTableauFrame_apply {n : ℕ} (m : ℕ) (hm : n+1 ≤ m)
    (ctrl label : Bits (upGridWidth n)) (flag : Bool) (mu : Shape (n+1)) (T : SYT mu.val) :
    upEncodedTableauFrame m hm ctrl label flag mu T=
      upTableauFrame n (qubits m) ctrl label flag
        (tableauBitWord (qubits m) (castYoungTableau mu.property.1 T.val)) := by
  apply congrArg (upTableauFrame n (qubits m) ctrl label flag)
  funext j
  change shapeTableauEncoding mu m hm T (Fin.cast (by ring : (n+1)*(qubits m+qubits m)=(n+1)*2*qubits m) j)=_
  have h:=shapeTableauEncoding_bitWord mu m hm T
    (Fin.cast (by ring : (n+1)*(qubits m+qubits m)=(n+1)*2*qubits m) j)
  simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using h

def upYoungWordUnitary (n m : ℕ) (ws : List (Adjacent (n+1))) :
    Matrix.unitaryGroup (Bits (successorUpWidth n (qubits m))) ℂ :=
  liftWireUnitary (upYoungWireSelection n m) (youngWordUnitary (n+1) m ws)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SuccessorUpYoungAction
-- END Solutions.SuccessorUpYoungAction

-- BEGIN Solutions.DiagramGridEncoding
section p2mFlat_Solutions_DiagramGridEncoding

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma diagramHookGrid_injective_bounded {B : ℕ} {lam mu : YoungDiagram}
    (hl : lam.cells.card ≤ B) (hm : mu.cells.card ≤ B)
    (h : diagramHookGrid B lam=diagramHookGrid B mu) : lam=mu := by
  apply YoungDiagram.ext
  ext c
  constructor
  · intro hc
    let t : HookGrid B := ⟨⟨c.1,(youngCell_row_lt_card lam c hc).trans_le hl⟩,
      ⟨c.2,(youngCell_col_lt_card lam c hc).trans_le hl⟩⟩
    have he:=congrFun h t
    change decide (c∈lam.cells)=decide (c∈mu.cells) at he
    exact of_decide_eq_true (he ▸ decide_eq_true hc)
  · intro hc
    let t : HookGrid B := ⟨⟨c.1,(youngCell_row_lt_card mu c hc).trans_le hm⟩,
      ⟨c.2,(youngCell_col_lt_card mu c hc).trans_le hm⟩⟩
    have he:=congrFun h t
    change decide (c∈lam.cells)=decide (c∈mu.cells) at he
    exact of_decide_eq_true (he.symm ▸ decide_eq_true hc)

def shapeGridEncoding (n B : ℕ) (hB : n ≤ B) : Shape n ↪ Bits (B*B) where
  toFun lam := flattenHookGrid (diagramHookGrid B lam.val)
  inj' := by
    intro lam mu he
    apply Subtype.ext
    apply diagramHookGrid_injective_bounded (lam.property.1.trans_le hB) (mu.property.1.trans_le hB)
    have hh:=congrArg unflattenHookGrid he
    simpa only [unflatten_flattenHookGrid] using hh

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DiagramGridEncoding
-- END Solutions.DiagramGridEncoding

-- BEGIN Solutions.InductionOutputFrames
section p2mFlat_Solutions_InductionOutputFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma upTableauFrame_label (n q : ℕ) (ctrl label : Bits (upGridWidth n)) (flag : Bool)
    (x : Bits ((n+1)*(q+q))) (j : Fin (upGridWidth n)) :
    upTableauFrame n q ctrl label flag x
      (((fourWireC (upGridWidth n) (successorCandidateWidth (n+1)) (upGridWidth n) (q+q) j).natAdd 1).natAdd (upOldTableauWidth n q))=
      label j := by
  rw [← upTableauFrame_physical n q ctrl label flag x,upPhysicalWord_assembly,packFour_C]

abbrev inductionPhysicalWidth (n m : ℕ) := 1+successorUpWidth n (qubits m)

def inductionOutputFrame {n : ℕ} (m : ℕ) (hm : n+1 ≤ m) (lam : Shape n) :
    YoungInductionOutput lam ↪ Bits (inductionPhysicalWidth n m) where
  toFun z := registerFiberEmbedding (fun _ : Fin 1 => true)
    (upEncodedTableauFrame m hm (flattenHookGrid (diagramHookGrid (n+1) lam.val))
      (flattenHookGrid (diagramHookGrid (n+1) z.1.val.val)) true z.1.val
      ((youngTableauCoordinates z.1.val).symm z.2))
  inj' := by
    rintro ⟨mu,Q⟩ ⟨nu,R⟩ he
    have hinner : upEncodedTableauFrame m hm (flattenHookGrid (diagramHookGrid (n+1) lam.val))
        (flattenHookGrid (diagramHookGrid (n+1) mu.val.val)) true mu.val ((youngTableauCoordinates mu.val).symm Q)=
        upEncodedTableauFrame m hm (flattenHookGrid (diagramHookGrid (n+1) lam.val))
        (flattenHookGrid (diagramHookGrid (n+1) nu.val.val)) true nu.val ((youngTableauCoordinates nu.val).symm R) :=
      (registerFiberEmbedding (b:=successorUpWidth n (qubits m)) (fun _ : Fin 1 => true)).injective he
    have hgrid : flattenHookGrid (diagramHookGrid (n+1) mu.val.val)=flattenHookGrid (diagramHookGrid (n+1) nu.val.val) := by
      funext j
      have hj:=congrFun hinner
        (((fourWireC (upGridWidth n) (successorCandidateWidth (n+1)) (upGridWidth n) (qubits m+qubits m) j).natAdd 1).natAdd (upOldTableauWidth n (qubits m)))
      rw [upEncodedTableauFrame_apply,upEncodedTableauFrame_apply,upTableauFrame_label,upTableauFrame_label] at hj
      exact hj
    have hmu : mu=nu := by
      apply Subtype.ext
      exact (shapeGridEncoding (n+1) (n+1) le_rfl).injective hgrid
    cases hmu
    have hQ := (upEncodedTableauFrame m hm (flattenHookGrid (diagramHookGrid (n+1) lam.val))
      (flattenHookGrid (diagramHookGrid (n+1) mu.val.val)) true mu.val).injective hinner
    have hQR : Q=R := (youngTableauCoordinates mu.val).symm.injective hQ
    subst R
    rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionOutputFrames
-- END Solutions.InductionOutputFrames

-- BEGIN Solutions.BooleanWordSwap
section p2mFlat_Solutions_BooleanWordSwap

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def swapWords {q : ℕ} (a b x : Fin q → Bool) : Fin q → Bool :=
  fun j => if bitsEqual x a then b j else if bitsEqual x b then a j else x j

lemma swapWords_eq_swap {q : ℕ} (a b x : Fin q → Bool) : swapWords a b x=Equiv.swap a b x := by
  funext j
  by_cases hxa : x=a
  · subst x
    by_cases hab : a=b
    · subst b
      simp only [swapWords,Bool.false_eq_true,(bitsEqual_correct _ _).mpr rfl,if_true,Equiv.swap_self,Equiv.refl_apply]
    · have hn : ¬bitsEqual a b=true := fun h => hab ((bitsEqual_correct _ _).mp h)
      simp only [swapWords,Bool.false_eq_true,(bitsEqual_correct _ _).mpr rfl,if_true,Equiv.swap_apply_left]
  · have hna : ¬bitsEqual x a=true := fun h => hxa ((bitsEqual_correct _ _).mp h)
    by_cases hxb : x=b
    · subst x
      simp only [swapWords,Bool.false_eq_true,hna,if_false,(bitsEqual_correct _ _).mpr rfl,if_true,Equiv.swap_apply_right]
    · have hnb : ¬bitsEqual x b=true := fun h => hxb ((bitsEqual_correct _ _).mp h)
      simp only [swapWords,Bool.false_eq_true,if_neg hna,if_neg hnb,Equiv.swap_apply_of_ne_of_ne hxa hxb]

lemma swapWords_involutive {q : ℕ} (a b : Fin q → Bool) : Function.Involutive (swapWords a b) := by
  intro x
  rw [swapWords_eq_swap,swapWords_eq_swap,Equiv.swap_apply_self]

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanWordSwap
-- END Solutions.BooleanWordSwap

-- BEGIN Solutions.SymmetricCosetWordProgram
section p2mFlat_Solutions_SymmetricCosetWordProgram

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def cosetLastWord (n q : ℕ) (x : Bits (n*q+q)) : Bits q := fun j => x (j.natAdd (n*q))
def cosetRowWord (n q : ℕ) (x : Bits (n*q+q)) (a : Fin n) : Bits q :=
  fun j => x ((finProdFinEquiv (a,j)).castAdd q)

def cosetWordMap (n q : ℕ) (x : Bits (n*q+q)) : Bits (n*q+q) :=
  Fin.addCases (fun i =>
    swapWords (cosetLastWord n q x) (constantWord q n)
      (cosetRowWord n q x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2)
    (cosetLastWord n q x)

lemma cosetWordMap_last (n q : ℕ) (x : Bits (n*q+q)) :
    cosetLastWord n q (cosetWordMap n q x)=cosetLastWord n q x := by
  funext j
  simp only [cosetLastWord,cosetWordMap,Fin.addCases_right]
lemma cosetWordMap_row (n q : ℕ) (x : Bits (n*q+q)) (a : Fin n) :
    cosetRowWord n q (cosetWordMap n q x) a=
      swapWords (cosetLastWord n q x) (constantWord q n) (cosetRowWord n q x a) := by
  funext j
  simp only [cosetRowWord,cosetWordMap,Fin.addCases_left,Equiv.symm_apply_apply]

lemma cosetWordMap_involutive (n q : ℕ) : Function.Involutive (cosetWordMap n q) := by
  intro x
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv : Fin n×Fin q ≃ _).surjective j
    change cosetRowWord n q (cosetWordMap n q (cosetWordMap n q x)) a j=cosetRowWord n q x a j
    rw [cosetWordMap_row,cosetWordMap_last,cosetWordMap_row,swapWords_involutive]
  · change cosetLastWord n q (cosetWordMap n q (cosetWordMap n q x)) j=cosetLastWord n q x j
    rw [cosetWordMap_last,cosetWordMap_last]

def cosetWordPermutation (n q : ℕ) : Bits (n*q+q) ≃ Bits (n*q+q) :=
  (cosetWordMap_involutive n q).toPerm _

def cosetWordBooleanCost (n q : ℕ) := (n*q+q)*(3*q+q*(12*q+14))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricCosetWordProgram
-- END Solutions.SymmetricCosetWordProgram

-- BEGIN Solutions.SymmetricCosetWordSource
section p2mFlat_Solutions_SymmetricCosetWordSource

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def finiteWordEncoding (N q : ℕ) (h : N ≤ 2^q) : Fin N ↪ Bits q where
  toFun j := constantWord q j.val
  inj' := by
    intro i j he
    apply Fin.ext
    have hh:=congrArg binaryValue he
    simpa only [constantWord_value (i.isLt.trans_le h),constantWord_value (j.isLt.trans_le h)] using hh

def permutationArrayWord (n q : ℕ) (g : Equiv.Perm (Fin (n+1))) : Bits (n*q+q) :=
  Fin.addCases (fun i => constantWord q (g (finProdFinEquiv.symm i).1.castSucc).val (finProdFinEquiv.symm i).2)
    (constantWord q (g (Fin.last n)).val)

def cosetCoordinateWord (n q : ℕ) (p : Fin (n+1)×Equiv.Perm (Fin n)) : Bits (n*q+q) :=
  Fin.addCases (fun i => constantWord q (p.2 (finProdFinEquiv.symm i).1).val (finProdFinEquiv.symm i).2)
    (constantWord q p.1.val)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricCosetWordSource
-- END Solutions.SymmetricCosetWordSource

-- BEGIN Solutions.InductionInputFrames
section p2mFlat_Solutions_InductionInputFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma registerFiber_eq_parts {a b : ℕ} (z z' : Bits a) (x x' : Bits b) :
    registerFiberEmbedding z x=registerFiberEmbedding z' x' ↔ z=z' ∧ x=x' := by
  rw [← (appendBitsEquiv a b).injective.eq_iff]
  simp only [registerFiberEmbedding,Function.Embedding.coeFn_mk,Equiv.apply_symm_apply,Prod.mk.injEq]

def shapePathEncoding {n : ℕ} (q : ℕ) (hq : n ≤ 2^q) (lam : Shape n) :
    SYT lam.val ↪ Bits (n*(q+q)) where
  toFun T := tableauBitWord q (castYoungTableau lam.property.1 T.val)
  inj' := by
    intro T U he
    have hh:=tableauBitWord_injective hq he
    obtain ⟨lam,hn,hd⟩ := lam
    subst n
    apply Subtype.ext
    exact hh

def inductionInputFrame {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) (lam : Shape n) :
    Fin (n+1)×Fin (spechtDim lam) ↪ Bits (inductionPhysicalWidth n m) where
  toFun p := registerFiberEmbedding (fun _ : Fin 1 => false)
    (registerFiberEmbedding (shapePathEncoding (qubits m) hq lam ((youngTableauCoordinates lam).symm p.2))
      (registerFiberEmbedding (fun _ : Fin 1 => false)
        (packFour (flattenHookGrid (diagramHookGrid (n+1) lam.val))
          (finiteWordEncoding (n+1) (successorCandidateWidth (n+1))
            (Nat.le_of_lt (successorCandidateWidth_bound (n+1) (by omega))) p.1)
          (flattenHookGrid (diagramHookGrid (n+1) lam.val)) (fun _ : Fin (qubits m+qubits m) => false))))
  inj' := by
    rintro ⟨i,P⟩ ⟨j,Q⟩ he
    have hinner := (registerFiberEmbedding (b:=successorUpWidth n (qubits m)) (fun _ : Fin 1 => false)).injective he
    have hparts := (registerFiber_eq_parts _ _ _ _).mp hinner
    have hPQ : P=Q := (youngTableauCoordinates lam).symm.injective ((shapePathEncoding (qubits m) hq lam).injective hparts.1)
    have hasm := (registerFiberEmbedding (b:=successorAssemblyWidth (n+1) (qubits m)) (fun _ : Fin 1 => false)).injective hparts.2
    have hcan : finiteWordEncoding (n+1) (successorCandidateWidth (n+1))
        (Nat.le_of_lt (successorCandidateWidth_bound (n+1) (by omega))) i=
        finiteWordEncoding (n+1) (successorCandidateWidth (n+1))
        (Nat.le_of_lt (successorCandidateWidth_bound (n+1) (by omega))) j := by
      funext k
      have hk:=congrFun hasm (fourWireB (upGridWidth n) (successorCandidateWidth (n+1)) (upGridWidth n) (qubits m+qubits m) k)
      simpa only [packFour_B] using hk
    exact Prod.ext ((finiteWordEncoding (n+1) (successorCandidateWidth (n+1))
      (Nat.le_of_lt (successorCandidateWidth_bound (n+1) (by omega)))).injective hcan) hPQ

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionInputFrames
-- END Solutions.InductionInputFrames

-- BEGIN Solutions.IsometryProductColumns
section p2mFlat_Solutions_IsometryProductColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def productFiberEmbedding {t a : Type} (i : t) : a ↪ t×a :=
  ⟨fun x => (i,x),fun x y h => congrArg Prod.snd h⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_IsometryProductColumns
-- END Solutions.IsometryProductColumns

-- BEGIN Solutions.InductionFrames
section p2mFlat_Solutions_InductionFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma inclusion_disjoint_gram {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c]
    (e : a ↪ c) (f : b ↪ c) (h : ∀ x y,e x ≠ f y) :
    (inclusionMatrix e)ᴴ*inclusionMatrix f=(0 : Matrix a b ℂ) := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,inclusionMatrix,apply_ite,star_one,star_zero,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z=e x
  · have hz' : z≠f y := fun he => h x y (hz.symm.trans he)
    simp only [if_pos hz,if_neg hz',mul_zero]
  · simp only [if_neg hz,zero_mul,ite_self]

def inductionSeedFrame {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) (lam : Shape n) :
    Fin (spechtDim lam) ↪ Bits (inductionPhysicalWidth n m) where
  toFun P := registerFiberEmbedding (fun _ : Fin 1 => true)
    (successorUpSeed (qubits m) lam ((youngTableauCoordinates lam).symm P))
  inj' := by
    intro P Q he
    have hinner := (registerFiberEmbedding (b:=successorUpWidth n (qubits m)) (fun _ : Fin 1 => true)).injective he
    have hparts := (registerFiber_eq_parts _ _ _ _).mp hinner
    have hT := (shapePathEncoding (qubits m) hq lam).injective hparts.1
    exact (youngTableauCoordinates lam).symm.injective hT

def inductionOutputIsometry {n : ℕ} (m : ℕ) (hm : n+1 ≤ m) (lam : Shape n) :
    Matrix (Bits (inductionPhysicalWidth n m)) (Fin (n+1)×Fin (spechtDim lam)) ℂ :=
  inclusionMatrix (inductionOutputFrame m hm lam)*youngInductionMatrix lam

def inductionOutputColumn {n : ℕ} (m : ℕ) (hm : n+1 ≤ m) (lam : Shape n) (i : Fin (n+1)) :
    Matrix (Bits (inductionPhysicalWidth n m)) (Fin (spechtDim lam)) ℂ :=
  inductionOutputIsometry m hm lam*inclusionMatrix (productFiberEmbedding (a:=Fin (spechtDim lam)) i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionFrames
-- END Solutions.InductionFrames

-- BEGIN Solutions.BooleanPredicates
section p2mFlat_Solutions_BooleanPredicates

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

noncomputable def predicateBit (P : Prop) : Bool := @decide P (Classical.propDecidable P)
lemma predicateBit_true (P : Prop) : predicateBit P=true ↔ P := by
  unfold predicateBit
  exact @decide_eq_true_iff P (Classical.propDecidable P)

abbrev HasPredicateProgram {ι : Type} (P : (ι → Bool) → Prop) (s : ℕ) :=
  HasProgram (fun x (_ : Unit) => predicateBit (P x)) s

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanPredicates
-- END Solutions.BooleanPredicates


-- BEGIN Solutions.ConditionalInvolutions
section p2mFlat_Solutions_ConditionalInvolutions

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def conditionalInvolution {n : ℕ} (f : Bits n → Bits n) (P : Bits n → Prop) (x : Bits n) : Bits n :=
  if P x then f x else x

lemma conditionalInvolution_involutive {n : ℕ} (f : Bits n → Bits n) (P : Bits n → Prop)
    (hf : Function.Involutive f) (hP : ∀ x,P (f x) ↔ P x) : Function.Involutive (conditionalInvolution f P) := by
  intro x
  by_cases hx : P x
  · have hfx:= (hP x).mpr hx
    simp only [conditionalInvolution,if_pos hx,if_pos hfx]
    exact hf x
  · simp only [conditionalInvolution,if_neg hx]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ConditionalInvolutions
-- END Solutions.ConditionalInvolutions

-- BEGIN Solutions.LiftedSwapPrograms
section p2mFlat_Solutions_LiftedSwapPrograms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

lemma liftWireSwap_involutive {w v : ℕ} (e : Fin w ↪ Fin v) (a b : Bits w) :
    Function.Involutive (liftWireEquiv e (Equiv.swap a b)) := by
  intro x
  apply (splitSelected e).injective
  simp only [splitSelected_liftWireEquiv]
  apply Prod.ext
  · exact Equiv.swap_apply_self a b _
  · rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_LiftedSwapPrograms
-- END Solutions.LiftedSwapPrograms

-- BEGIN Solutions.InductionTagLayout
section p2mFlat_Solutions_InductionTagLayout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev InductionPhysicalIndex (n m : ℕ) := Fin 1⊕
  (Fin (upOldTableauWidth n (qubits m))⊕(Fin 1⊕FourRegisterIndex (upGridWidth n)
    (successorCandidateWidth (n+1)) (upGridWidth n) (qubits m+qubits m)))

def inductionPhysicalIndexEquiv (n m : ℕ) : InductionPhysicalIndex n m ≃ Fin (inductionPhysicalWidth n m) :=
  (Equiv.sumCongr (Equiv.refl (Fin 1))
    ((Equiv.sumCongr (Equiv.refl (Fin (upOldTableauWidth n (qubits m))))
      ((Equiv.sumCongr (Equiv.refl (Fin 1))
        (fourIndexEquiv (upGridWidth n) (successorCandidateWidth (n+1)) (upGridWidth n) (qubits m+qubits m))).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

abbrev inductionTagWidth (n : ℕ) := 1+(1+successorCandidateWidth (n+1))
abbrev InductionTagIndex (n : ℕ) := Fin 1⊕(Fin 1⊕Fin (successorCandidateWidth (n+1)))

def inductionTagIndexEquiv (n : ℕ) : InductionTagIndex n ≃ Fin (inductionTagWidth n) :=
  (Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv).trans finSumFinEquiv

def inductionTagSumEmbedding (n m : ℕ) : InductionTagIndex n ↪ InductionPhysicalIndex n m where
  toFun := Sum.elim Sum.inl (Sum.elim (fun i => .inr (.inr (.inl i)))
    (fun j => .inr (.inr (.inr (.inl (.inr j))))))
  inj' := by
    intro a b h
    rcases a with a|(a|a) <;> rcases b with b|(b|b) <;> cases h <;> rfl

def inductionTagSelection (n m : ℕ) : Fin (inductionTagWidth n) ↪ Fin (inductionPhysicalWidth n m) :=
  (((inductionTagIndexEquiv n).symm.toEmbedding).trans (inductionTagSumEmbedding n m)).trans
    (inductionPhysicalIndexEquiv n m).toEmbedding

def inductionOldWire (n m : ℕ) (j : Fin (upOldTableauWidth n (qubits m))) : Fin (inductionPhysicalWidth n m) :=
  inductionPhysicalIndexEquiv n m (.inr (.inl j))
def inductionControlWire (n m : ℕ) (j : Fin (upGridWidth n)) : Fin (inductionPhysicalWidth n m) :=
  inductionPhysicalIndexEquiv n m (.inr (.inr (.inr (.inl (.inl j)))))
def inductionLabelWire (n m : ℕ) (j : Fin (upGridWidth n)) : Fin (inductionPhysicalWidth n m) :=
  inductionPhysicalIndexEquiv n m (.inr (.inr (.inr (.inr (.inl j)))))
def inductionLastWire (n m : ℕ) (j : Fin (qubits m+qubits m)) : Fin (inductionPhysicalWidth n m) :=
  inductionPhysicalIndexEquiv n m (.inr (.inr (.inr (.inr (.inr j)))))

lemma inductionTagSelection_unselected (n m : ℕ) (j : InductionPhysicalIndex n m)
    (hj : ∀ t,inductionTagSumEmbedding n m t≠j) :
    ∀ t,inductionTagSelection n m t≠inductionPhysicalIndexEquiv n m j := by
  intro t ht
  apply hj ((inductionTagIndexEquiv n).symm t)
  exact (inductionPhysicalIndexEquiv n m).injective ht

lemma inductionOldWire_unselected (n m : ℕ) (j : Fin (upOldTableauWidth n (qubits m))) :
    ∀ t,inductionTagSelection n m t≠inductionOldWire n m j := by
  apply inductionTagSelection_unselected
  intro t
  rcases t with t|(t|t) <;> simp only [inductionTagSumEmbedding,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr] <;> intro h <;> cases h
lemma inductionControlWire_unselected (n m : ℕ) (j : Fin (upGridWidth n)) :
    ∀ t,inductionTagSelection n m t≠inductionControlWire n m j := by
  apply inductionTagSelection_unselected
  intro t
  rcases t with t|(t|t) <;> simp only [inductionTagSumEmbedding,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr] <;> intro h <;> cases h
lemma inductionLabelWire_unselected (n m : ℕ) (j : Fin (upGridWidth n)) :
    ∀ t,inductionTagSelection n m t≠inductionLabelWire n m j := by
  apply inductionTagSelection_unselected
  intro t
  rcases t with t|(t|t) <;> simp only [inductionTagSumEmbedding,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr] <;> intro h <;> cases h
lemma inductionLastWire_unselected (n m : ℕ) (j : Fin (qubits m+qubits m)) :
    ∀ t,inductionTagSelection n m t≠inductionLastWire n m j := by
  apply inductionTagSelection_unselected
  intro t
  rcases t with t|(t|t) <;> simp only [inductionTagSumEmbedding,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr] <;> intro h <;> cases h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionTagLayout
-- END Solutions.InductionTagLayout

-- BEGIN Solutions.InductionWordLayout
section p2mFlat_Solutions_InductionWordLayout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def packInductionBits (n m : ℕ) (outer inner : Bool) (old : Bits (upOldTableauWidth n (qubits m)))
    (ctrl label : Bits (upGridWidth n)) (cand : Bits (successorCandidateWidth (n+1)))
    (last : Bits (qubits m+qubits m)) : Bits (inductionPhysicalWidth n m) :=
  registerFiberEmbedding (fun _ : Fin 1 => outer) (registerFiberEmbedding old
    (registerFiberEmbedding (fun _ : Fin 1 => inner) (packFour ctrl cand label last)))

def inductionIndexValue (n m : ℕ) (outer inner : Bool) (old : Bits (upOldTableauWidth n (qubits m)))
    (ctrl label : Bits (upGridWidth n)) (cand : Bits (successorCandidateWidth (n+1)))
    (last : Bits (qubits m+qubits m)) : InductionPhysicalIndex n m → Bool
  | .inl _ => outer
  | .inr (.inl i) => old i
  | .inr (.inr (.inl _)) => inner
  | .inr (.inr (.inr (.inl (.inl i)))) => ctrl i
  | .inr (.inr (.inr (.inl (.inr i)))) => cand i
  | .inr (.inr (.inr (.inr (.inl i)))) => label i
  | .inr (.inr (.inr (.inr (.inr i)))) => last i

lemma packInductionBits_at (n m : ℕ) (outer inner : Bool) (old : Bits (upOldTableauWidth n (qubits m)))
    (ctrl label : Bits (upGridWidth n)) (cand : Bits (successorCandidateWidth (n+1)))
    (last : Bits (qubits m+qubits m)) (j : InductionPhysicalIndex n m) :
    packInductionBits n m outer inner old ctrl label cand last (inductionPhysicalIndexEquiv n m j)=
      inductionIndexValue n m outer inner old ctrl label cand last j := by
  rcases j with j|(j|(j|((j|j)|(j|j)))) <;>
    simp [packInductionBits,inductionIndexValue,inductionPhysicalIndexEquiv,registerFiberEmbedding,
      appendBitsEquiv,packFour,fourIndexEquiv]

def packInductionTag (n : ℕ) (outer inner : Bool) (cand : Bits (successorCandidateWidth (n+1))) : Bits (inductionTagWidth n) :=
  registerFiberEmbedding (fun _ : Fin 1 => outer) (registerFiberEmbedding (fun _ : Fin 1 => inner) cand)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionWordLayout
-- END Solutions.InductionWordLayout


-- BEGIN Solutions.TableauGridRecognition
section p2mFlat_Solutions_TableauGridRecognition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def ListsGrid (n B : ℕ) (f : Fin n → ℕ×ℕ) (grid : HookGrid B → Bool) : Prop :=
  (∀ i,(f i).1 < B ∧ (f i).2 < B) ∧ Function.Injective f ∧
    (∀ i j,f i ≤ f j → i ≤ j) ∧
    (∀ c : HookGrid B,grid c=true ↔ ∃ i,f i=(c.1.val,c.2.val))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauGridRecognition
-- END Solutions.TableauGridRecognition

-- BEGIN Solutions.TableauWordCodec
section p2mFlat_Solutions_TableauWordCodec

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def coordinateWordDecode (n q : ℕ) (x : Bits (n*(q+q))) (i : Fin n) : ℕ×ℕ :=
  (binaryValue (fun j : Fin q => x (finProdFinEquiv (i,j.castAdd q))),
   binaryValue (fun j : Fin q => x (finProdFinEquiv (i,j.natAdd q))))

def coordinateWordEncode (n q : ℕ) (f : Fin n → ℕ×ℕ) : Bits (n*(q+q)) :=
  fun j => naturalCellBits q (f (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauWordCodec
-- END Solutions.TableauWordCodec

-- BEGIN Solutions.InductionWordComponents
section p2mFlat_Solutions_InductionWordComponents

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def inductionOldWord (n m : ℕ) (x : Bits (inductionPhysicalWidth n m)) : Bits (upOldTableauWidth n (qubits m)) :=
  fun j => x (inductionOldWire n m j)
def inductionControlWord (n m : ℕ) (x : Bits (inductionPhysicalWidth n m)) : Bits (upGridWidth n) :=
  fun j => x (inductionControlWire n m j)
def inductionLabelWord (n m : ℕ) (x : Bits (inductionPhysicalWidth n m)) : Bits (upGridWidth n) :=
  fun j => x (inductionLabelWire n m j)
def inductionLastWord (n m : ℕ) (x : Bits (inductionPhysicalWidth n m)) : Bits (qubits m+qubits m) :=
  fun j => x (inductionLastWire n m j)
def inductionTagWord (n m : ℕ) (x : Bits (inductionPhysicalWidth n m)) : Bits (inductionTagWidth n) :=
  fun j => x (inductionTagSelection n m j)

lemma packInductionBits_control (n m : ℕ) (outer inner : Bool) (old : Bits (upOldTableauWidth n (qubits m)))
    (ctrl label : Bits (upGridWidth n)) (cand : Bits (successorCandidateWidth (n+1))) (last : Bits (qubits m+qubits m)) :
    inductionControlWord n m (packInductionBits n m outer inner old ctrl label cand last)=ctrl := by
  funext j
  exact packInductionBits_at n m outer inner old ctrl label cand last (.inr (.inr (.inr (.inl (.inl j)))))
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionWordComponents
-- END Solutions.InductionWordComponents

-- BEGIN Solutions.TableauGridProgram
section p2mFlat_Solutions_TableauGridProgram

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wireCoordinates {ι : Type} {n q : ℕ} (row col : Fin n → Fin q → ι) (x : ι → Bool) (i : Fin n) : ℕ×ℕ :=
  (binaryValue (fun j => x (row i j)),binaryValue (fun j => x (col i j)))

def tableauGridBooleanCost (n B q : ℕ) : ℕ :=
  (n*(28*q+8)+3)+(n*n*(12*q+9)+3)+(n*n*(22*q+11)+3)+
    (B*B*(2*(n*(18*q+9)+4)+12)+3)+3

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauGridProgram
-- END Solutions.TableauGridProgram

-- BEGIN Solutions.YoungGridRecognition
section p2mFlat_Solutions_YoungGridRecognition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def GridLower (B : ℕ) (grid : HookGrid B → Bool) : Prop :=
  ∀ a b : HookGrid B,a.1 ≤ b.1 → a.2 ≤ b.2 → grid b=true → grid a=true

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungGridRecognition
-- END Solutions.YoungGridRecognition

-- BEGIN Solutions.InductionRestPredicate
section p2mFlat_Solutions_InductionRestPredicate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def inductionRowWire (n m : ℕ) (i : Fin n) (j : Fin (qubits m)) : Fin (inductionPhysicalWidth n m) :=
  inductionOldWire n m (finProdFinEquiv (i,j.castAdd (qubits m)))
def inductionColWire (n m : ℕ) (i : Fin n) (j : Fin (qubits m)) : Fin (inductionPhysicalWidth n m) :=
  inductionOldWire n m (finProdFinEquiv (i,j.natAdd (qubits m)))
def inductionGridWire (n m : ℕ) (c : HookGrid (n+1)) : Fin (inductionPhysicalWidth n m) :=
  inductionControlWire n m (finProdFinEquiv c)

def inductionRestGood (n m : ℕ) (x : Bits (inductionPhysicalWidth n m)) : Prop :=
  (GridLower (n+1) (fun c => x (inductionGridWire n m c)) ∧
    ListsGrid n (n+1) (wireCoordinates (inductionRowWire n m) (inductionColWire n m) x)
      (fun c => x (inductionGridWire n m c))) ∧
    ((∀ j,x (inductionLabelWire n m j)=x (inductionControlWire n m j)) ∧
      (∀ j,x (inductionLastWire n m j)=false))

def inductionRestBooleanCost (n m : ℕ) : ℕ :=
  ((n+1)*(n+1))*((n+1)*(n+1))*6+3+tableauGridBooleanCost n (n+1) (qubits m)+1+
    ((6*upGridWidth n+3)+((qubits m+qubits m)*2+3)+1)+1

def inductionTagSwap (n m : ℕ) (a b : Bits (inductionTagWidth n)) :
    Bits (inductionPhysicalWidth n m) ≃ Bits (inductionPhysicalWidth n m) :=
  liftWireEquiv (inductionTagSelection n m) (Equiv.swap a b)

lemma inductionTagSwap_old (n m : ℕ) (a b : Bits (inductionTagWidth n))
    (x : Bits (inductionPhysicalWidth n m)) (j : Fin (upOldTableauWidth n (qubits m))) :
    inductionTagSwap n m a b x (inductionOldWire n m j)=x (inductionOldWire n m j) :=
  liftWireEquiv_unselected _ _ x ⟨_,inductionOldWire_unselected n m j⟩
lemma inductionTagSwap_control (n m : ℕ) (a b : Bits (inductionTagWidth n))
    (x : Bits (inductionPhysicalWidth n m)) (j : Fin (upGridWidth n)) :
    inductionTagSwap n m a b x (inductionControlWire n m j)=x (inductionControlWire n m j) :=
  liftWireEquiv_unselected _ _ x ⟨_,inductionControlWire_unselected n m j⟩
lemma inductionTagSwap_label (n m : ℕ) (a b : Bits (inductionTagWidth n))
    (x : Bits (inductionPhysicalWidth n m)) (j : Fin (upGridWidth n)) :
    inductionTagSwap n m a b x (inductionLabelWire n m j)=x (inductionLabelWire n m j) :=
  liftWireEquiv_unselected _ _ x ⟨_,inductionLabelWire_unselected n m j⟩
lemma inductionTagSwap_last (n m : ℕ) (a b : Bits (inductionTagWidth n))
    (x : Bits (inductionPhysicalWidth n m)) (j : Fin (qubits m+qubits m)) :
    inductionTagSwap n m a b x (inductionLastWire n m j)=x (inductionLastWire n m j) :=
  liftWireEquiv_unselected _ _ x ⟨_,inductionLastWire_unselected n m j⟩

lemma inductionRestGood_invariant (n m : ℕ) (a b : Bits (inductionTagWidth n))
    (x : Bits (inductionPhysicalWidth n m)) :
    inductionRestGood n m (inductionTagSwap n m a b x) ↔ inductionRestGood n m x := by
  have hc : wireCoordinates (inductionRowWire n m) (inductionColWire n m) (inductionTagSwap n m a b x)=
      wireCoordinates (inductionRowWire n m) (inductionColWire n m) x := by
    funext i
    simp only [wireCoordinates,inductionRowWire,inductionColWire,inductionTagSwap_old]
  simp only [inductionRestGood,hc,inductionGridWire,inductionTagSwap_control,
    inductionTagSwap_label,inductionTagSwap_last]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionRestPredicate
-- END Solutions.InductionRestPredicate

-- BEGIN Solutions.InductionSwapCircuits
section p2mFlat_Solutions_InductionSwapCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def inductionInputTag (n : ℕ) (i : Fin (n+1)) : Bits (inductionTagWidth n) :=
  registerFiberEmbedding (fun _ : Fin 1 => false) (registerFiberEmbedding (fun _ : Fin 1 => false)
    (finiteWordEncoding (n+1) (successorCandidateWidth (n+1))
      (Nat.le_of_lt (successorCandidateWidth_bound (n+1) (by omega))) i))

def inductionSeedTag (n : ℕ) : Bits (inductionTagWidth n) :=
  registerFiberEmbedding (fun _ : Fin 1 => true) (registerFiberEmbedding (fun _ : Fin 1 => true) (fun _ => false))

def inductionSwapFunction (n m : ℕ) (i : Fin (n+1)) : Bits (inductionPhysicalWidth n m) → Bits (inductionPhysicalWidth n m) :=
  conditionalInvolution (inductionTagSwap n m (inductionInputTag n i) (inductionSeedTag n)) (inductionRestGood n m)

lemma inductionSwapFunction_involutive (n m : ℕ) (i : Fin (n+1)) : Function.Involutive (inductionSwapFunction n m i) :=
  conditionalInvolution_involutive _ _
    (liftWireSwap_involutive (inductionTagSelection n m) _ _)
    (inductionRestGood_invariant n m _ _)

def inductionSwapPermutation (n m : ℕ) (i : Fin (n+1)) :
    Bits (inductionPhysicalWidth n m) ≃ Bits (inductionPhysicalWidth n m) :=
  (inductionSwapFunction_involutive n m i).toPerm _

def inductionSwapBooleanCost (n m : ℕ) : ℕ := inductionPhysicalWidth n m*
  (inductionRestBooleanCost n m+inductionPhysicalWidth n m*(18*inductionTagWidth n+20)+4)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionSwapCircuits
-- END Solutions.InductionSwapCircuits

-- BEGIN Solutions.InductionGlobalInputFrames
section p2mFlat_Solutions_InductionGlobalInputFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev InductionSourceIndex (n : ℕ) := (lam : Shape n)×Fin (spechtDim lam)

lemma inductionInputFrame_eq_pack {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) (lam : Shape n)
    (i : Fin (n+1)) (P : Fin (spechtDim lam)) :
    inductionInputFrame m hq lam (i,P)=packInductionBits n m false false
      (shapePathEncoding (qubits m) hq lam ((youngTableauCoordinates lam).symm P))
      (flattenHookGrid (diagramHookGrid (n+1) lam.val)) (flattenHookGrid (diagramHookGrid (n+1) lam.val))
      (finiteWordEncoding (n+1) (successorCandidateWidth (n+1))
        (Nat.le_of_lt (successorCandidateWidth_bound (n+1) (by omega))) i) (fun _ => false) := rfl

lemma inductionSeedFrame_eq_pack {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) (lam : Shape n) (P : Fin (spechtDim lam)) :
    inductionSeedFrame m hq lam P=packInductionBits n m true true
      (shapePathEncoding (qubits m) hq lam ((youngTableauCoordinates lam).symm P))
      (flattenHookGrid (diagramHookGrid (n+1) lam.val)) (flattenHookGrid (diagramHookGrid (n+1) lam.val))
      (fun _ => false) (fun _ => false) := rfl

def inductionGlobalInputFrame {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) (i : Fin (n+1)) :
    InductionSourceIndex n ↪ Bits (inductionPhysicalWidth n m) where
  toFun s := inductionInputFrame m hq s.1 (i,s.2)
  inj' := by
    rintro ⟨lam,P⟩ ⟨mu,Q⟩ he
    dsimp only at he
    have hctrl:=congrArg (inductionControlWord n m) he
    rw [inductionInputFrame_eq_pack,inductionInputFrame_eq_pack,packInductionBits_control,packInductionBits_control] at hctrl
    have hlam : lam=mu := (shapeGridEncoding n (n+1) (by omega)).injective hctrl
    cases hlam
    have hp : P=Q := congrArg Prod.snd ((inductionInputFrame m hq lam).injective he)
    subst Q
    rfl

def inductionGlobalSeedFrame {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) :
    InductionSourceIndex n ↪ Bits (inductionPhysicalWidth n m) where
  toFun s := inductionSeedFrame m hq s.1 s.2
  inj' := by
    rintro ⟨lam,P⟩ ⟨mu,Q⟩ he
    dsimp only at he
    have hctrl:=congrArg (inductionControlWord n m) he
    rw [inductionSeedFrame_eq_pack,inductionSeedFrame_eq_pack,packInductionBits_control,packInductionBits_control] at hctrl
    have hlam : lam=mu := (shapeGridEncoding n (n+1) (by omega)).injective hctrl
    cases hlam
    have hp:=(inductionSeedFrame m hq lam).injective he
    subst Q
    rfl

lemma inductionGlobalInput_seed_disjoint {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) (i : Fin (n+1))
    (a b : InductionSourceIndex n) : inductionGlobalInputFrame m hq i a≠inductionGlobalSeedFrame m hq b := by
  intro he
  have hh:=(registerFiber_eq_parts _ _ _ _).mp he
  exact Bool.false_ne_true (congrFun hh.1 (0 : Fin 1))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionGlobalInputFrames
-- END Solutions.InductionGlobalInputFrames

-- BEGIN Solutions.InductionGlobalOutputFrames
section p2mFlat_Solutions_InductionGlobalOutputFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma inductionOutputFrame_eq_pack {n : ℕ} (m : ℕ) (hm : n+1 ≤ m) (lam : Shape n) (z : YoungInductionOutput lam) :
    let word:=tableauBitWord (qubits m) (castYoungTableau z.1.val.property.1
      ((youngTableauCoordinates z.1.val).symm z.2).val)
    inductionOutputFrame m hm lam z=packInductionBits n m true true
      (fullTableauSplit n (qubits m) word).1 (flattenHookGrid (diagramHookGrid (n+1) lam.val))
      (flattenHookGrid (diagramHookGrid (n+1) z.1.val.val)) (fun _ => false) (fullTableauSplit n (qubits m) word).2 := by
  dsimp only
  let ctrl:=flattenHookGrid (diagramHookGrid (n+1) lam.val)
  let label:=flattenHookGrid (diagramHookGrid (n+1) z.1.val.val)
  let T:=(youngTableauCoordinates z.1.val).symm z.2
  let word:=tableauBitWord (qubits m) (castYoungTableau z.1.val.property.1 T.val)
  have hcode:=upEncodedTableauFrame_apply m hm ctrl label true z.1.val T
  have hphys:=upTableauFrame_physical n (qubits m) ctrl label true word
  calc
    _ = registerFiberEmbedding (fun _ : Fin 1 => true) (upTableauFrame n (qubits m) ctrl label true word) :=
      congrArg (registerFiberEmbedding (fun _ : Fin 1 => true)) hcode
    _ = _ := congrArg (registerFiberEmbedding (fun _ : Fin 1 => true)) hphys.symm

lemma inductionOutputFrame_control {n : ℕ} (m : ℕ) (hm : n+1 ≤ m) (lam : Shape n) (z : YoungInductionOutput lam) :
    inductionControlWord n m (inductionOutputFrame m hm lam z)=flattenHookGrid (diagramHookGrid (n+1) lam.val) := by
  rw [inductionOutputFrame_eq_pack,packInductionBits_control]

abbrev InductionGlobalOutputIndex (n : ℕ) := (lam : Shape n)×YoungInductionOutput lam

def inductionGlobalOutputFrame {n : ℕ} (m : ℕ) (hm : n+1 ≤ m) :
    InductionGlobalOutputIndex n ↪ Bits (inductionPhysicalWidth n m) where
  toFun s := inductionOutputFrame m hm s.1 s.2
  inj' := by
    rintro ⟨lam,P⟩ ⟨mu,Q⟩ he
    dsimp only at he
    have hctrl:=congrArg (inductionControlWord n m) he
    rw [inductionOutputFrame_control,inductionOutputFrame_control] at hctrl
    have hlam : lam=mu := (shapeGridEncoding n (n+1) (by omega)).injective hctrl
    cases hlam
    have hp:=(inductionOutputFrame m hm lam).injective he
    subst Q
    rfl

def inductionGlobalJointInputFrame {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) :
    Fin (n+1)×InductionSourceIndex n ↪ Bits (inductionPhysicalWidth n m) where
  toFun s := inductionInputFrame m hq s.2.1 (s.1,s.2.2)
  inj' := by
    rintro ⟨i,lam,P⟩ ⟨j,mu,Q⟩ he
    dsimp only at he
    have hctrl:=congrArg (inductionControlWord n m) he
    rw [inductionInputFrame_eq_pack,inductionInputFrame_eq_pack,packInductionBits_control,packInductionBits_control] at hctrl
    have hlam : lam=mu := (shapeGridEncoding n (n+1) (by omega)).injective hctrl
    cases hlam
    have hp:=(inductionInputFrame m hq lam).injective he
    have hij : i=j := congrArg Prod.fst hp
    have hPQ : P=Q := congrArg Prod.snd hp
    subst j
    subst Q
    rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionGlobalOutputFrames
-- END Solutions.InductionGlobalOutputFrames

-- BEGIN Solutions.DependentBlockInclusions
section p2mFlat_Solutions_DependentBlockInclusions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def sigmaFiberEmbedding {L : Type} (A : L → Type) (l : L) : A l ↪ Σ k,A k :=
  ⟨Sigma.mk l,fun x y h => eq_of_heq (Sigma.mk.inj h).2⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DependentBlockInclusions
-- END Solutions.DependentBlockInclusions

-- BEGIN Solutions.InductionGlobalIsometry
section p2mFlat_Solutions_InductionGlobalIsometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev InductionBlockInputIndex (n : ℕ) := (lam : Shape n)×(Fin (n+1)×Fin (spechtDim lam))

def inductionInputShuffle (n : ℕ) : Fin (n+1)×InductionSourceIndex n ≃ InductionBlockInputIndex n where
  toFun p := ⟨p.2.1,(p.1,p.2.2)⟩
  invFun p := (p.2.1,⟨p.1,p.2.2⟩)
  left_inv p := by rcases p with ⟨i,lam,P⟩;rfl
  right_inv p := by rcases p with ⟨lam,i,P⟩;rfl

def inductionSourceLambda {n : ℕ} (lam : Shape n) : Fin (spechtDim lam) ↪ InductionSourceIndex n :=
  sigmaFiberEmbedding (fun mu : Shape n => Fin (spechtDim mu)) lam

def inductionInputLambda {n : ℕ} (lam : Shape n) :
    Fin (n+1)×Fin (spechtDim lam) ↪ Fin (n+1)×InductionSourceIndex n :=
  (Function.Embedding.refl (Fin (n+1))).prodMap (inductionSourceLambda lam)

def inductionGlobalIsometry {n : ℕ} (m : ℕ) (hm : n+1 ≤ m) :
    Matrix (Bits (inductionPhysicalWidth n m)) (Fin (n+1)×InductionSourceIndex n) ℂ :=
  inclusionMatrix (inductionGlobalOutputFrame m hm)*Matrix.blockDiagonal' (@youngInductionMatrix n)*
    inclusionMatrix (inductionInputShuffle n).toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionGlobalIsometry
-- END Solutions.InductionGlobalIsometry




-- BEGIN Solutions.OrthogonalIsometrySwap
section p2mFlat_Solutions_OrthogonalIsometrySwap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

def isometryPairMatrix (E F : Matrix b a ℂ) : Matrix b (a×Bool) ℂ :=
  fun x y => if y.2 then F x y.1 else E x y.1

lemma isometryPairMatrix_isometry (E F : Matrix b a ℂ)
    (hE : Eᴴ*E=1) (hF : Fᴴ*F=1) (hEF : Eᴴ*F=0) :
    (isometryPairMatrix E F)ᴴ*isometryPairMatrix E F=1 := by
  have hFE : Fᴴ*E=0 := by
    have h := congrArg Matrix.conjTranspose hEF
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] using h
  ext ⟨i,s⟩ ⟨j,t⟩
  have h1 := congrArg (fun A : Op a => A i j) hE
  have h2 := congrArg (fun A : Op a => A i j) hF
  have h3 := congrArg (fun A : Op a => A i j) hEF
  have h4 := congrArg (fun A : Op a => A i j) hFE
  cases s <;> cases t <;>
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,isometryPairMatrix,if_true,if_false,
      Bool.false_eq_true,Matrix.one_apply,Matrix.zero_apply,Prod.mk.injEq,Bool.false_eq_true,
      Bool.true_eq_false,and_true,and_false,ite_false] using (by first | exact h1 | exact h3 | exact h4 | exact h2)

def swapPairBit (a : Type) : (a×Bool) ≃ (a×Bool) where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by cases x with | mk i s => cases s <;> rfl
  right_inv x := by cases x with | mk i s => cases s <;> rfl

/-  A canonical unitary exchanges two orthogonal isometric copies of the same
space and fixes their orthogonal complement. -/
def orthogonalIsometrySwap (E F : Matrix b a ℂ)
    (hE : Eᴴ*E=1) (hF : Fᴴ*F=1) (hEF : Eᴴ*F=0) : Matrix.unitaryGroup b ℂ :=
  unitaryExtension (isometryPairMatrix E F) (isometryPairMatrix_isometry E F hE hF hEF)
    (basisPermutationUnitary (swapPairBit a))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_OrthogonalIsometrySwap
-- END Solutions.OrthogonalIsometrySwap

-- BEGIN Solutions.PermutationIsometryExtension
section p2mFlat_Solutions_PermutationIsometryExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def disjointPairEmbedding {a b : Type} (e f : a ↪ b) (hef : ∀ x y,e x≠f y) : a×Bool ↪ b where
  toFun p := if p.2 then f p.1 else e p.1
  inj' := by
    rintro ⟨x,s⟩ ⟨y,t⟩ he
    cases s <;> cases t
    · exact Prod.ext (e.injective he) rfl
    · exact False.elim (hef x y he)
    · exact False.elim (hef y x he.symm)
    · exact Prod.ext (f.injective he) rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationIsometryExtension
-- END Solutions.PermutationIsometryExtension

-- BEGIN Solutions.InductionSwapCorrectness
section p2mFlat_Solutions_InductionSwapCorrectness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def inductionGlobalPairEmbedding {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) (i : Fin (n+1)) :
    InductionSourceIndex n×Bool ↪ Bits (inductionPhysicalWidth n m) :=
  disjointPairEmbedding (inductionGlobalInputFrame m hq i) (inductionGlobalSeedFrame m hq)
    (inductionGlobalInput_seed_disjoint m hq i)

lemma inductionGlobalInput_seed_orthogonal {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) (i : Fin (n+1)) :
    (inclusionMatrix (inductionGlobalInputFrame m hq i))ᴴ*inclusionMatrix (inductionGlobalSeedFrame m hq)=0 :=
  inclusion_disjoint_gram _ _ (inductionGlobalInput_seed_disjoint m hq i)

def inductionGlobalSwapUnitary {n : ℕ} (m : ℕ) (hq : n ≤ 2^qubits m) (i : Fin (n+1)) :
    Matrix.unitaryGroup (Bits (inductionPhysicalWidth n m)) ℂ :=
  orthogonalIsometrySwap (inclusionMatrix (inductionGlobalInputFrame m hq i))
    (inclusionMatrix (inductionGlobalSeedFrame m hq)) (inclusionMatrix_isometry _) (inclusionMatrix_isometry _)
    (inductionGlobalInput_seed_orthogonal m hq i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionSwapCorrectness
-- END Solutions.InductionSwapCorrectness


-- BEGIN Solutions.InductionConjugators
section p2mFlat_Solutions_InductionConjugators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def inductionConjugator (n m : ℕ) (ws : List (Adjacent (n+1))) :
    Matrix.unitaryGroup (Bits (inductionPhysicalWidth n m)) ℂ :=
  flagControlledUnitary (upYoungWordUnitary n m ws)*
    liftWireUnitary (suffixWire 1 (successorUpWidth n (qubits m))) (successorUpUnitary n (qubits m))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionConjugators
-- END Solutions.InductionConjugators

-- BEGIN Solutions.InductionTableauCoefficients
section p2mFlat_Solutions_InductionTableauCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev InductionTableauOutput {n : ℕ} (lam : Shape n) := (c : AddableGridCell lam)×SYT (gridSuccessorShape lam c).val

def inductionTableauOutputEquiv {n : ℕ} (lam : Shape n) : InductionTableauOutput lam ≃ YoungInductionOutput lam :=
  Equiv.sigmaCongr (addableGridEquivSuccessor lam) (fun c => youngTableauCoordinates (gridSuccessorShape lam c))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionTableauCoefficients
-- END Solutions.InductionTableauCoefficients



-- BEGIN Solutions.OrthogonalSwapProduct
section p2mFlat_Solutions_OrthogonalSwapProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {a b t : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [DecidableEq t]

def orthogonalSwapFamily (E F : t → Matrix b a ℂ)
    (hE : ∀ j k,(E j)ᴴ*E k=if j=k then 1 else 0)
    (hF : ∀ j k,(F j)ᴴ*F k=if j=k then 1 else 0)
    (hEF : ∀ j k,(E j)ᴴ*F k=0) (j : t) : Matrix.unitaryGroup b ℂ :=
  orthogonalIsometrySwap (E j) (F j) (by simpa using hE j j) (by simpa using hF j j) (hEF j j)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_OrthogonalSwapProduct
-- END Solutions.OrthogonalSwapProduct


-- BEGIN Solutions.InductionBealsUnitary
section p2mFlat_Solutions_InductionBealsUnitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def inductionTransversalWord (n : ℕ) (i : Fin (n+1)) : List (Adjacent (n+1)) :=
  (exists_swapLastWord n i).choose
def inductionConjugatorAt (n m : ℕ) (i : Fin (n+1)) : Matrix.unitaryGroup (Bits (inductionPhysicalWidth n m)) ℂ :=
  inductionConjugator n m (inductionTransversalWord n i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionBealsUnitary
-- END Solutions.InductionBealsUnitary

-- BEGIN Solutions.InductionGlobalColumns
section p2mFlat_Solutions_InductionGlobalColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def inductionGlobalOutputColumn {n : ℕ} (m : ℕ) (hm : n+1 ≤ m) (i : Fin (n+1)) :
    Matrix (Bits (inductionPhysicalWidth n m)) (InductionSourceIndex n) ℂ :=
  inductionGlobalIsometry m hm*inclusionMatrix (productFiberEmbedding (a:=InductionSourceIndex n) i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionGlobalColumns
-- END Solutions.InductionGlobalColumns

-- BEGIN Solutions.InductionGlobalBeals
section p2mFlat_Solutions_InductionGlobalBeals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def inductionGlobalBealsStep (n m : ℕ) (hq : n ≤ 2^qubits m) (i : Fin (n+1)) :
    Matrix.unitaryGroup (Bits (inductionPhysicalWidth n m)) ℂ :=
  inductionConjugatorAt n m i*inductionGlobalSwapUnitary m hq i*star (inductionConjugatorAt n m i)

def inductionGlobalBealsUnitary (n m : ℕ) (hq : n ≤ 2^qubits m) :
    Matrix.unitaryGroup (Bits (inductionPhysicalWidth n m)) ℂ :=
  ((List.finRange (n+1)).map (inductionGlobalBealsStep n m hq)).prod

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionGlobalBeals
-- END Solutions.InductionGlobalBeals

-- BEGIN Solutions.InductionConjugatorCircuits
section p2mFlat_Solutions_InductionConjugatorCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def successorUpCircuitSizeBound (n q r : ℕ) : ℕ := successorUpWidth n q+
  (successorAssemblyCircuitCost (n+1) q r+1)*(successorAssemblyCircuitCost (n+1) q r+80002)
def inductionYoungSizeBound (n m L : ℕ) : ℕ :=
  successorUpWidth n (qubits m)+(n+1)*2*qubits m+L*youngCoordinateGateCost (n+1) m
def inductionConjugatorSizeBound (n m L r : ℕ) : ℕ :=
  inductionPhysicalWidth n m+successorUpCircuitSizeBound n (qubits m) (r+inductionPhysicalWidth n m)+
    (inductionYoungSizeBound n m L+1)*(inductionYoungSizeBound n m L+80002)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionConjugatorCircuits
-- END Solutions.InductionConjugatorCircuits



-- BEGIN Solutions.InductionGlobalCircuitFactors
section p2mFlat_Solutions_InductionGlobalCircuitFactors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def inductionGlobalFactors (n m : ℕ) (hq : n ≤ 2^qubits m) :
    List (Matrix.unitaryGroup (Bits (inductionPhysicalWidth n m)) ℂ) :=
  (List.finRange (n+1)).flatMap (fun i =>
    [inductionConjugatorAt n m i,inductionGlobalSwapUnitary m hq i,star (inductionConjugatorAt n m i)])

def inductionFactorSizeBound (n m r : ℕ) : ℕ :=
  inductionConjugatorSizeBound n m (2*n) r+27*inductionPhysicalWidth n m+62*inductionSwapBooleanCost n m

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionGlobalCircuitFactors
-- END Solutions.InductionGlobalCircuitFactors


-- BEGIN Solutions.SymmetricFourierArena
section p2mFlat_Solutions_SymmetricFourierArena

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Fixed workspace for all subgroup levels. History grids encode the second
Fourier tableau; the first tableau occupies one shared, mutable coordinate register. -/
abbrev FourierGridIndex (N : ℕ) := Σ t : Fin N, Fin ((t.val+1)*(t.val+1))
abbrev FourierCandidateIndex (N : ℕ) := Σ t : Fin N, Fin (successorCandidateWidth (t.val+1))
abbrev FourierWorkIndex (N q : ℕ) := (Fin N×Fin (q+q)) ⊕
  ((Fin N×Fin 2) ⊕ (FourierGridIndex N ⊕ (FourierGridIndex N ⊕ FourierCandidateIndex N)))
abbrev FourierArenaIndex (N q : ℕ) := (Fin N×Fin q) ⊕ FourierWorkIndex N q
abbrev fourierWorkWidth (N q : ℕ) := Fintype.card (FourierWorkIndex N q)
abbrev fourierArenaWidth (N q : ℕ) := N*q+fourierWorkWidth N q

def fourierArenaEquiv (N q : ℕ) : FourierArenaIndex N q ≃ Fin (fourierArenaWidth N q) :=
  (Equiv.sumCongr finProdFinEquiv (Fintype.equivFin _)).trans finSumFinEquiv

def fourierArrayWire (N q : ℕ) (i : Fin N) (j : Fin q) : Fin (fourierArenaWidth N q) :=
  fourierArenaEquiv N q (.inl (i,j))
def fourierTableauWire (N q : ℕ) (i : Fin N) (j : Fin (q+q)) : Fin (fourierArenaWidth N q) :=
  fourierArenaEquiv N q (.inr (.inl (i,j)))
def fourierFlagWire (N q : ℕ) (i : Fin N) (j : Fin 2) : Fin (fourierArenaWidth N q) :=
  fourierArenaEquiv N q (.inr (.inr (.inl (i,j))))
def fourierControlWire (N q : ℕ) (i : Fin N) (j : Fin ((i.val+1)*(i.val+1))) : Fin (fourierArenaWidth N q) :=
  fourierArenaEquiv N q (.inr (.inr (.inr (.inl ⟨i,j⟩))))
def fourierLabelWire (N q : ℕ) (i : Fin N) (j : Fin ((i.val+1)*(i.val+1))) : Fin (fourierArenaWidth N q) :=
  fourierArenaEquiv N q (.inr (.inr (.inr (.inr (.inl ⟨i,j⟩)))))
def fourierCandidateWire (N q : ℕ) (i : Fin N) (j : Fin (successorCandidateWidth (i.val+1))) : Fin (fourierArenaWidth N q) :=
  fourierArenaEquiv N q (.inr (.inr (.inr (.inr (.inr ⟨i,j⟩)))))

def fourierInductionIndex {N m : ℕ} (t : Fin N) :
    InductionPhysicalIndex t.val m → FourierArenaIndex N (qubits m)
  | .inl _ => .inr (.inr (.inl (t,0)))
  | .inr (.inl j) => .inr (.inl
      (Fin.castLE (Nat.le_of_lt t.isLt) (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2))
  | .inr (.inr (.inl _)) => .inr (.inr (.inl (t,1)))
  | .inr (.inr (.inr (.inl (.inl j)))) => .inr (.inr (.inr (.inl ⟨t,j⟩)))
  | .inr (.inr (.inr (.inl (.inr j)))) => .inr (.inr (.inr (.inr (.inr ⟨t,j⟩))))
  | .inr (.inr (.inr (.inr (.inl j)))) => .inr (.inr (.inr (.inr (.inl ⟨t,j⟩))))
  | .inr (.inr (.inr (.inr (.inr j)))) => .inr (.inl (t,j))

lemma fourierInductionIndex_injective {N m : ℕ} (t : Fin N) :
    Function.Injective (fourierInductionIndex (m:=m) t) := by
  intro a b h
  rcases a with a|(a|(a|((a|a)|(a|a)))) <;>
    rcases b with b|(b|(b|((b|b)|(b|b)))) <;>
    simp only [fourierInductionIndex,Sum.inr.injEq,Sum.inl.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,Prod.mk.injEq,Sigma.mk.inj_iff,Fin.zero_ne_one,show (1 : Fin 2)≠0 from by decide,true_and,heq_eq_eq] at h
  all_goals try contradiction
  all_goals try { cases h; rfl }
  all_goals try { simp_all only [true_and,heq_eq_eq] }
  all_goals try { have hab : a=b := Subsingleton.elim _ _; cases hab; rfl }
  · have hfirst:=Fin.castLE_injective (Nat.le_of_lt t.isLt) h.1
    have he : finProdFinEquiv.symm a=finProdFinEquiv.symm b := Prod.ext hfirst h.2
    have hab : a=b := (finProdFinEquiv.symm).injective he
    cases hab
    rfl
  · have hv:=congrArg Fin.val h.1
    have hlt:=(finProdFinEquiv.symm a).1.isLt
    change (finProdFinEquiv.symm a).1.val=t.val at hv
    omega
  · have hv:=congrArg Fin.val h.1
    have hlt:=(finProdFinEquiv.symm b).1.isLt
    change t.val=(finProdFinEquiv.symm b).1.val at hv
    omega

def fourierInductionSelection {N m : ℕ} (t : Fin N) :
    Fin (inductionPhysicalWidth t.val m) ↪ Fin (fourierArenaWidth N (qubits m)) :=
  (((inductionPhysicalIndexEquiv t.val m).symm.toEmbedding).trans
    ⟨fourierInductionIndex t,fourierInductionIndex_injective t⟩).trans (fourierArenaEquiv N (qubits m)).toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricFourierArena
-- END Solutions.SymmetricFourierArena

-- BEGIN Solutions.SymmetricFourierStageWords
section p2mFlat_Solutions_SymmetricFourierStageWords

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A quantum induction stage. The coordinate tableau and the shape-history
register are independent data; no history of the first tableau is retained. -/
def fourierStageIndexWord {N n : ℕ} (q : ℕ) (hn : n ≤ N)
    (Q R : YoungTableau n) (array : Fin N → Bits q) : FourierArenaIndex N q → Bool
  | .inl (i,j) => array i j
  | .inr (.inl (i,j)) => if hi : i.val < n then naturalCellBits q (Q.val ⟨i.val,hi⟩) j else false
  | .inr (.inr (.inl (i,_))) => decide (i.val < n)
  | .inr (.inr (.inr (.inl ⟨i,j⟩))) => if hi : i.val < n then
      flattenHookGrid (diagramHookGrid (i.val+1) (tableauShape (prefixYoungTableau R i.val (by omega)))) j else false
  | .inr (.inr (.inr (.inr (.inl ⟨i,j⟩)))) => if hi : i.val < n then
      flattenHookGrid (diagramHookGrid (i.val+1) (tableauShape (prefixYoungTableau R (i.val+1) (by omega)))) j else false
  | .inr (.inr (.inr (.inr (.inr _)))) => false

def fourierStageWord {N n : ℕ} (q : ℕ) (hn : n ≤ N)
    (Q R : YoungTableau n) (array : Fin N → Bits q) : Bits (fourierArenaWidth N q) :=
  fourierStageIndexWord q hn Q R array ∘ (fourierArenaEquiv N q).symm

lemma fourierStageWord_at {N n : ℕ} (q : ℕ) (hn : n ≤ N)
    (Q R : YoungTableau n) (array : Fin N → Bits q) (j : FourierArenaIndex N q) :
    fourierStageWord q hn Q R array (fourierArenaEquiv N q j)=fourierStageIndexWord q hn Q R array j := by
  simp only [fourierStageWord,Function.comp_apply,Equiv.symm_apply_apply]

lemma fourierStageWord_array {N n : ℕ} (q : ℕ) (hn : n ≤ N)
    (Q R : YoungTableau n) (array : Fin N → Bits q) (i : Fin N) (j : Fin q) :
    fourierStageWord q hn Q R array (fourierArrayWire N q i j)=array i j :=
  fourierStageWord_at q hn Q R array (.inl (i,j))

lemma fourierStageWord_tableau {N n : ℕ} (q : ℕ) (hn : n ≤ N)
    (Q R : YoungTableau n) (array : Fin N → Bits q) (i : Fin n) (j : Fin (q+q)) :
    fourierStageWord q hn Q R array (fourierTableauWire N q (Fin.castLE hn i) j)=naturalCellBits q (Q.val i) j := by
  rw [fourierTableauWire,fourierStageWord_at]
  simp only [fourierStageIndexWord,Fin.val_castLE,dif_pos i.isLt]

lemma fourierStageWord_label {N n : ℕ} (q : ℕ) (hn : n ≤ N)
    (Q R : YoungTableau n) (array : Fin N → Bits q) (i : Fin n) :
    (fun j => fourierStageWord q hn Q R array (fourierLabelWire N q (Fin.castLE hn i) j))=
      flattenHookGrid (diagramHookGrid (i.val+1)
        (tableauShape (prefixYoungTableau R (i.val+1) (by omega)))) := by
  funext j
  rw [fourierLabelWire,fourierStageWord_at]
  simp only [fourierStageIndexWord,Fin.val_castLE,dif_pos i.isLt]

lemma fourierStageWord_injective {N n q : ℕ} (hn : n ≤ N) (hq : n ≤ 2^q)
    {Q R Q' R' : YoungTableau n} {a a' : Fin N → Bits q}
    (he : fourierStageWord q hn Q R a=fourierStageWord q hn Q' R' a') : Q=Q' ∧ R=R' ∧ a=a' := by
  have hQ : Q=Q' := by
    apply tableauBitWord_injective hq
    funext j
    obtain ⟨⟨i,b⟩,rfl⟩:=(finProdFinEquiv : Fin n×Fin (q+q) ≃ _).surjective j
    have h:=congrFun he (fourierTableauWire N q (Fin.castLE hn i) b)
    simpa only [fourierStageWord_tableau,tableauBitWord_cell] using h
  have hR : R=R' := by
    apply youngTableau_eq_of_prefix_shapes
    intro k hk
    by_cases hz : k=0
    · subst k
      congr 1
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    · let i : Fin n := ⟨k-1,by omega⟩
      have hik : i.val+1=k := by dsimp only [i];omega
      have hh:=congrArg (fun x => fun j => x (fourierLabelWire N q (Fin.castLE hn i) j)) he
      rw [fourierStageWord_label,fourierStageWord_label] at hh
      have hg:=congrArg unflattenHookGrid hh
      simp only [unflatten_flattenHookGrid] at hg
      have hs:=diagramHookGrid_injective_bounded (B:=i.val+1)
        (by rw [tableauShape_card]) (by rw [tableauShape_card]) hg
      let z : {v : ℕ // v ≤ n} := ⟨i.val+1,by omega⟩
      let z' : {v : ℕ // v ≤ n} := ⟨k,hk⟩
      have hzz : z=z' := Subtype.ext hik
      exact (congrArg (fun z : {v : ℕ // v ≤ n} => tableauShape (prefixYoungTableau R z.val z.property)) hzz.symm).trans
        (hs.trans (congrArg (fun z : {v : ℕ // v ≤ n} => tableauShape (prefixYoungTableau R' z.val z.property)) hzz))

  refine ⟨hQ,hR,?_⟩
  funext i j
  have h:=congrFun he (fourierArrayWire N q i j)
  simpa only [fourierStageWord_array] using h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricFourierStageWords
-- END Solutions.SymmetricFourierStageWords



-- BEGIN Solutions.AlphabetRankPrograms
section p2mFlat_Solutions_AlphabetRankPrograms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms
open scoped BigOperators
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def bitsWord {n q : ℕ} (x : Fin n → Fin q → Bool) : Word n (2^q) :=
  fun i => ⟨binaryValue (x i),binaryValue_lt _⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_AlphabetRankPrograms
-- END Solutions.AlphabetRankPrograms

-- BEGIN Solutions.ColorPrefixWeights
section p2mFlat_Solutions_ColorPrefixWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def colorWord {N r : ℕ} (x : Bits (N*r)) (i : Fin N) : Bits r := fun k => x (finProdFinEquiv (i,k))

def colorPrefixWeight {N r : ℕ} (j : Fin N) (x : Bits (N*r)) (i : Fin N) : ℕ :=
  if i.val ≤ j.val ∧ colorWord x i=colorWord x j then 1 else 0

def colorPrefixIndicator {N r : ℕ} (j : Fin N) (S : Finset (Fin N)) (x : Bits (N*r)) (i : Fin N) : Bool :=
  if i∈S ∧ i.val ≤ j.val then bitsEqual (colorWord x i) (colorWord x j) else false

def colorPrefixPartialWord {N r : ℕ} (j : Fin N) (S : Finset (Fin N)) (x : Bits (N*r)) : Bits (rejectionWidth N) :=
  constantWord (rejectionWidth N) (countBits (colorPrefixIndicator j S x))

def colorPrefixPartialCost (N r : ℕ) : ℕ :=
  N*(6*r+3)+20*(N+1)^2+rejectionWidth N*(7*(N+1)+3)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ColorPrefixWeights
-- END Solutions.ColorPrefixWeights


-- BEGIN Solutions.ColorPrefixPreparation
section p2mFlat_Solutions_ColorPrefixPreparation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev colorPrefixRegisterWidth (N r : ℕ) := N*r+(qubits N+1)

def colorPrefixControlled (N r : ℕ) (hN : 0 < N) (j : Fin N) :
    Matrix.unitaryGroup (Bits (colorPrefixRegisterWidth N r)) ℂ :=
  registerControlledUnitary (fun x => encodedNaturalPreparationUnitary N hN (colorPrefixWeight j x))

def colorPrefixPreparationCost (N r accuracy : ℕ) : ℕ :=
  colorPrefixRegisterWidth N r+(N-1)*parameterTwoLevelRotationCost (N*r) (qubits N) (rejectionWidth N)
    (colorPrefixPartialCost N r) (colorPrefixPartialCost N r)
    (accuracy+(colorPrefixRegisterWidth N r+2)*(N-1))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ColorPrefixPreparation
-- END Solutions.ColorPrefixPreparation

-- BEGIN Solutions.FiniteUniformVectors
section p2mFlat_Solutions_FiniteUniformVectors

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

/-  The positive amplitude of a uniform finite pure state. -/
def uniformAmplitude (A : Type) [Fintype A] : ℂ := (Real.sqrt (Fintype.card A : ℝ) : ℂ)⁻¹

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteUniformVectors
-- END Solutions.FiniteUniformVectors

-- BEGIN Solutions.ColorPrefixFibers
section p2mFlat_Solutions_ColorPrefixFibers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev PrefixColorFiber {N r : ℕ} (j : Fin N) (x : Bits (N*r)) :=
  {i : Fin N // i.val ≤ j.val ∧ colorWord x i=colorWord x j}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ColorPrefixFibers
-- END Solutions.ColorPrefixFibers


-- BEGIN Solutions.StabilizerArenaLayout
section p2mFlat_Solutions_StabilizerArenaLayout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev stabilizerArenaWidth (N r q : ℕ) := N*r+fourierArenaWidth N q

def stabilizerPrepSumEmbedding {N : ℕ} (r q : ℕ) (j : Fin N) :
    Fin (N*r) ⊕ Fin q ↪ Fin (stabilizerArenaWidth N r q) where
  toFun := Sum.elim (fun i => i.castAdd (fourierArenaWidth N q))
    (fun k => (fourierArrayWire N q j k).natAdd (N*r))
  inj' := by
    rintro (i|i) (k|k) h
    · apply congrArg Sum.inl
      apply Fin.ext
      have hh := congrArg (fun t : Fin (stabilizerArenaWidth N r q) => t.val) h
      exact hh
    · have hh := congrArg Fin.val h
      change i.val=N*r+(fourierArrayWire N q j k).val at hh
      have hi := i.isLt
      omega
    · have hh := congrArg Fin.val h
      change N*r+(fourierArrayWire N q j i).val=k.val at hh
      have hk := k.isLt
      omega
    · apply congrArg Sum.inr
      have hw : fourierArrayWire N q j i=fourierArrayWire N q j k := by
        apply Fin.ext
        have hh := congrArg Fin.val h
        change N*r+(fourierArrayWire N q j i).val=N*r+(fourierArrayWire N q j k).val at hh
        omega
      have he := (fourierArenaEquiv N q).injective hw
      exact congrArg Prod.snd (Sum.inl.inj he)

def stabilizerPrepSelection {N : ℕ} (r q : ℕ) (j : Fin N) :
    Fin (N*r+q) ↪ Fin (stabilizerArenaWidth N r q) :=
  finSumFinEquiv.symm.toEmbedding.trans (stabilizerPrepSumEmbedding r q j)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StabilizerArenaLayout
-- END Solutions.StabilizerArenaLayout


-- BEGIN Solutions.YoungFiniteTableau
section p2mFlat_Solutions_YoungFiniteTableau

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngFiniteTableau {n : ℕ} (lam : Shape n) (P : Fin (spechtDim lam)) : YoungTableau n :=
  castYoungTableau lam.property.1 ((youngTableauCoordinates lam).symm P).val

lemma youngFiniteTableau_shape {n : ℕ} (lam : Shape n) (P : Fin (spechtDim lam)) :
    tableauShape (youngFiniteTableau lam P)=lam.val := by
  rw [youngFiniteTableau,castYoungTableau_shape]
  exact ((youngTableauCoordinates lam).symm P).property

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFiniteTableau
-- END Solutions.YoungFiniteTableau

-- BEGIN Solutions.YoungFourierZero
section p2mFlat_Solutions_YoungFourierZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def emptyYoungTableau : YoungTableau 0 :=
  ⟨Fin.elim0,by intro i;exact Fin.elim0 i,by
    intro m hm b a hab hb
    obtain ⟨i,hi,he⟩:=hb
    exact Fin.elim0 i⟩

lemma shape_zero_subsingleton : Subsingleton (Shape 0) := by
  refine ⟨fun lam mu => Subtype.ext (YoungDiagram.ext ?_)⟩
  exact (Finset.card_eq_zero.mp lam.property.1).trans (Finset.card_eq_zero.mp mu.property.1).symm

lemma spechtDim_zero (lam : Shape 0) : spechtDim lam=1 := by
  have hS : Subsingleton (SYT lam.val) := by
    refine ⟨fun T U => Subtype.ext (Subtype.ext ?_)⟩
    funext i
    have hi : i.val < 0 := i.isLt.trans_eq lam.property.1
    omega
  letI:=hS
  have hc : Fintype.card (SYT lam.val)=1 := Fintype.card_eq_one_iff.mpr
    ⟨rowStandardTableau lam.val,fun T => Subsingleton.elim _ _⟩
  have hcoord:=Fintype.card_congr (youngTableauCoordinates lam)
  simp only [Fintype.card_fin] at hcoord
  omega

lemma shape_zero_nonempty : Nonempty (Shape 0) := by
  refine ⟨⟨tableauShape emptyYoungTableau,tableauShape_card _,?_⟩⟩
  exact (diagram_colLen_le_card _ 0).trans_eq (tableauShape_card _)

def fourierIndex_zero_unique : Unique (FourierIndex (@spechtDim 0)) := by
  letI:=shape_zero_subsingleton
  letI:=shape_zero_nonempty
  let lam : Shape 0:=Classical.choice shape_zero_nonempty
  let p : FourierIndex (@spechtDim 0):=⟨lam,(⟨0,by rw [spechtDim_zero];omega⟩,⟨0,by rw [spechtDim_zero];omega⟩)⟩
  refine ⟨⟨p⟩,?_⟩
  rintro ⟨mu,P,R⟩
  have he : mu=lam:=Subsingleton.elim _ _
  cases he
  have hP : P=p.2.1:=Fin.ext (by have h:=P.isLt;have hd:=spechtDim_zero lam;change P.val=0;omega)
  have hR : R=p.2.2:=Fin.ext (by have h:=R.isLt;have hd:=spechtDim_zero lam;change R.val=0;omega)
  cases hP
  cases hR
  rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFourierZero
-- END Solutions.YoungFourierZero

-- BEGIN Solutions.StabilizerArenaPack
section p2mFlat_Solutions_StabilizerArenaPack

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The color word is retained while the existing Fourier arena contains a
permutation array and zero Fourier workspace. -/
def stabilizerArenaPack {N r q : ℕ} (x : Bits (N*r)) (array : Fin N → Bits q) : Bits (stabilizerArenaWidth N r q) :=
  Fin.addCases x (fourierStageWord q (Nat.zero_le N) emptyYoungTableau emptyYoungTableau array)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StabilizerArenaPack
-- END Solutions.StabilizerArenaPack

-- BEGIN Solutions.WordCosetArena
section p2mFlat_Solutions_WordCosetArena

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Raw word, canonical permutation, sorted word, group array, Fourier work,
and a temporary group array. The three group arrays use the same bit width. -/
abbrev WordCosetWire (n r q : ℕ) := Fin (n*r) ⊕ (Fin (n*q) ⊕
  (Fin (n*r) ⊕ (Fin (n*q) ⊕ (FourierWorkIndex n q ⊕ Fin (n*q)))))
abbrev wordCosetWidth (n r q : ℕ) := Fintype.card (WordCosetWire n r q)

def cosetRawWire {n r q : ℕ} (i : Fin (n*r)) : WordCosetWire n r q := .inl i
def cosetCanonicalWire {n r q : ℕ} (i : Fin (n*q)) : WordCosetWire n r q := .inr (.inl i)
def cosetSortedWire {n r q : ℕ} (i : Fin (n*r)) : WordCosetWire n r q := .inr (.inr (.inl i))
def cosetGroupWire {n r q : ℕ} (i : Fin (n*q)) : WordCosetWire n r q := .inr (.inr (.inr (.inl i)))
def cosetWorkWire {n r q : ℕ} (i : FourierWorkIndex n q) : WordCosetWire n r q := .inr (.inr (.inr (.inr (.inl i))))
def cosetTempWire {n r q : ℕ} (i : Fin (n*q)) : WordCosetWire n r q := .inr (.inr (.inr (.inr (.inr i))))

def wordCosetPack {n r q : ℕ} (y : Bits (n*r)) (R : Bits (n*q)) (beta : Bits (n*r))
    (g : Bits (n*q)) (work : FourierWorkIndex n q → Bool) (tmp : Bits (n*q)) : WordCosetWire n r q → Bool :=
  Sum.elim y (Sum.elim R (Sum.elim beta (Sum.elim g (Sum.elim work tmp))))

def wordCosetBits {n r q : ℕ} (y : Bits (n*r)) (R : Bits (n*q)) (beta : Bits (n*r))
    (g : Bits (n*q)) (work : FourierWorkIndex n q → Bool) (tmp : Bits (n*q)) : Bits (wordCosetWidth n r q) :=
  finiteWireEncoding (Fintype.equivFin _) (wordCosetPack y R beta g work tmp)

def wordCosetStabilizerWire {n r q : ℕ} (i : Fin (stabilizerArenaWidth n r q)) : WordCosetWire n r q :=
  match finSumFinEquiv.symm i with
  | .inl j => cosetSortedWire j
  | .inr j => match (fourierArenaEquiv n q).symm j with
    | .inl p => cosetGroupWire (finProdFinEquiv p)
    | .inr w => cosetWorkWire w

lemma wordCosetStabilizerWire_injective (n r q : ℕ) :
    Function.Injective (@wordCosetStabilizerWire n r q) := by
  intro i j hij
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl a => cases j with
    | inl b => simp only [wordCosetStabilizerWire,Equiv.symm_apply_apply,cosetSortedWire,Sum.inr.injEq,Sum.inl.injEq] at hij;subst b;rfl
    | inr b =>
      obtain ⟨b,rfl⟩ := (fourierArenaEquiv n q).surjective b
      cases b <;> simp [wordCosetStabilizerWire,cosetSortedWire,cosetGroupWire,cosetWorkWire] at hij
  | inr a =>
    obtain ⟨a,rfl⟩ := (fourierArenaEquiv n q).surjective a
    cases j with
    | inl b => cases a <;> simp [wordCosetStabilizerWire,cosetSortedWire,cosetGroupWire,cosetWorkWire] at hij
    | inr b =>
      obtain ⟨b,rfl⟩ := (fourierArenaEquiv n q).surjective b
      cases a with
      | inl a => cases b with
        | inl b =>
          simp only [wordCosetStabilizerWire,Equiv.symm_apply_apply,cosetGroupWire,Sum.inr.injEq,Sum.inl.injEq] at hij
          have he := finProdFinEquiv.injective hij
          subst b;rfl
        | inr b => simp [wordCosetStabilizerWire,cosetGroupWire,cosetWorkWire] at hij
      | inr a => cases b with
        | inl b => simp [wordCosetStabilizerWire,cosetGroupWire,cosetWorkWire] at hij
        | inr b =>
          simp only [wordCosetStabilizerWire,Equiv.symm_apply_apply,cosetWorkWire,Sum.inr.injEq,Sum.inl.injEq] at hij
          subst b;rfl

def wordCosetStabilizerSelection (n r q : ℕ) : Fin (stabilizerArenaWidth n r q) ↪ Fin (wordCosetWidth n r q) :=
  ⟨fun i => Fintype.equivFin _ (wordCosetStabilizerWire i),
    (Fintype.equivFin _).injective.comp (wordCosetStabilizerWire_injective n r q)⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetArena
-- END Solutions.WordCosetArena

-- BEGIN Solutions.SumWireFrames
section p2mFlat_Solutions_SumWireFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def sumFrameSelection {a b w : ℕ} (e : Fin a⊕Fin b ≃ Fin w) : Fin b ↪ Fin w :=
  Function.Embedding.inr.trans e.toEmbedding

def sumFramePack {a b w : ℕ} (e : Fin a⊕Fin b ≃ Fin w) (x : Bits a) (y : Bits b) : Bits w :=
  fun i=>Sum.elim x y (e.symm i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SumWireFrames
-- END Solutions.SumWireFrames

-- BEGIN Solutions.WordCosetFourierFrame
section p2mFlat_Solutions_WordCosetFourierFrame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev CosetOuterWire (n r q : ℕ) := Fin (n*r) ⊕ (Fin (n*q) ⊕ (Fin (n*r) ⊕ Fin (n*q)))
abbrev cosetOuterWidth (n r q : ℕ) := Fintype.card (CosetOuterWire n r q)

def wordCosetFourierSplit (n r q : ℕ) : WordCosetWire n r q ≃ CosetOuterWire n r q ⊕ FourierArenaIndex n q where
  toFun
    | .inl i => .inl (.inl i)
    | .inr (.inl i) => .inl (.inr (.inl i))
    | .inr (.inr (.inl i)) => .inl (.inr (.inr (.inl i)))
    | .inr (.inr (.inr (.inl i))) => .inr (.inl (finProdFinEquiv.symm i))
    | .inr (.inr (.inr (.inr (.inl i)))) => .inr (.inr i)
    | .inr (.inr (.inr (.inr (.inr i)))) => .inl (.inr (.inr (.inr i)))
  invFun
    | .inl (.inl i) => .inl i
    | .inl (.inr (.inl i)) => .inr (.inl i)
    | .inl (.inr (.inr (.inl i))) => .inr (.inr (.inl i))
    | .inl (.inr (.inr (.inr i))) => .inr (.inr (.inr (.inr (.inr i))))
    | .inr (.inl p) => .inr (.inr (.inr (.inl (finProdFinEquiv p))))
    | .inr (.inr w) => .inr (.inr (.inr (.inr (.inl w))))
  left_inv w := by
    rcases w with i|(i|(i|(i|(i|i)))) <;> simp only [Equiv.apply_symm_apply]
  right_inv w := by
    rcases w with (i|(i|(i|i)))|(p|w) <;> simp only [Equiv.symm_apply_apply]

def wordCosetFourierFrame (n r q : ℕ) : Fin (cosetOuterWidth n r q) ⊕ Fin (fourierArenaWidth n q) ≃ Fin (wordCosetWidth n r q) :=
  ((Equiv.sumCongr (Fintype.equivFin (CosetOuterWire n r q)).symm (fourierArenaEquiv n q).symm).trans
    (wordCosetFourierSplit n r q).symm).trans (Fintype.equivFin _)

def wordCosetOuterBits {n r q : ℕ} (y beta : Bits (n*r)) (R tmp : Bits (n*q)) : Bits (cosetOuterWidth n r q) :=
  finiteWireEncoding (Fintype.equivFin _) (Sum.elim y (Sum.elim R (Sum.elim beta tmp)))

def wordCosetFourierPack {n r q : ℕ} (y beta : Bits (n*r)) (R tmp : Bits (n*q))
    (s : Bits (fourierArenaWidth n q)) : Bits (wordCosetWidth n r q) :=
  sumFramePack (wordCosetFourierFrame n r q) (wordCosetOuterBits y beta R tmp) s

lemma sumFramePack_injective {a b w : ℕ} (e : Fin a⊕Fin b ≃ Fin w) :
    Function.Injective (fun p : Bits a×Bits b => sumFramePack e p.1 p.2) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  apply Prod.ext
  · funext i
    have H := congrFun h (e (.inl i))
    simpa only [sumFramePack,Equiv.symm_apply_apply,Sum.elim_inl] using H
  · funext i
    have H := congrFun h (e (.inr i))
    simpa only [sumFramePack,Equiv.symm_apply_apply,Sum.elim_inr] using H

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetFourierFrame
-- END Solutions.WordCosetFourierFrame

-- BEGIN Solutions.SymmetricFourierArenaSelections
section p2mFlat_Solutions_SymmetricFourierArenaSelections

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierCosetSelection {N : ℕ} (q : ℕ) (t : Fin N) : Fin (t.val*q+q) ↪ Fin (fourierArenaWidth N q) where
  toFun j := fourierArrayWire N q
    (Fin.castLE (Nat.succ_le_of_lt t.isLt)
      (finProdFinEquiv.symm (Fin.cast (by ring : t.val*q+q=(t.val+1)*q) j)).1)
    (finProdFinEquiv.symm (Fin.cast (by ring : t.val*q+q=(t.val+1)*q) j)).2
  inj' := by
    intro a b h
    have hp:=Sum.inl.inj ((fourierArenaEquiv N q).injective h)
    have h1:=Fin.castLE_injective (Nat.succ_le_of_lt t.isLt) (congrArg Prod.fst hp)
    have he : finProdFinEquiv.symm (Fin.cast (by ring : t.val*q+q=(t.val+1)*q) a)=
        finProdFinEquiv.symm (Fin.cast (by ring : t.val*q+q=(t.val+1)*q) b) :=
      Prod.ext h1 (congrArg (fun z : Fin N×Fin q => z.2) hp)
    exact (Fin.cast_injective _ ) ((finProdFinEquiv.symm).injective he)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricFourierArenaSelections
-- END Solutions.SymmetricFourierArenaSelections


-- BEGIN Solutions.InductionGlobalCleanCircuits
section p2mFlat_Solutions_InductionGlobalCleanCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def inductionGlobalCleanSizeBound (n m r : ℕ) : ℕ := inductionPhysicalWidth n m+
  (3*(n+1))*inductionFactorSizeBound n m
    (r+(inductionPhysicalWidth n m+2)*(3*(n+1)))

/-  A clean implementation can be embedded and composed within larger algorithms. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InductionGlobalCleanCircuits
-- END Solutions.InductionGlobalCleanCircuits


-- BEGIN Solutions.SymmetricFourierArenaCircuits
section p2mFlat_Solutions_SymmetricFourierArenaCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierArenaInductionUnitary {N m : ℕ} (t : Fin N) (hq : N < 2^qubits m) :
    Matrix.unitaryGroup (Bits (fourierArenaWidth N (qubits m))) ℂ :=
  liftWireUnitary (fourierInductionSelection t) (inductionGlobalBealsUnitary t.val m (by omega))

def fourierArenaInductionCost (N m r : ℕ) : ℕ := fourierArenaWidth N (qubits m)+
  Finset.univ.sup (fun t : Fin N => inductionGlobalCleanSizeBound t.val m r)

def fourierArenaCosetUnitary {N : ℕ} (q : ℕ) (t : Fin N) :
    Matrix.unitaryGroup (Bits (fourierArenaWidth N q)) ℂ :=
  basisPermutationUnitary (liftWireEquiv (fourierCosetSelection q t) (cosetWordPermutation t.val q))

def fourierArenaCosetCost (N q : ℕ) : ℕ := fourierArenaWidth N q+
  27*(N*q)+62*((N*q)*(3*q+q*(12*q+14)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricFourierArenaCircuits
-- END Solutions.SymmetricFourierArenaCircuits


-- BEGIN Solutions.StabilizerArenaSteps
section p2mFlat_Solutions_StabilizerArenaSteps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def stabilizerFourierSelection (N r q : ℕ) : Fin (fourierArenaWidth N q) ↪ Fin (stabilizerArenaWidth N r q) :=
  ⟨Fin.natAdd (N*r),Fin.natAdd_injective (fourierArenaWidth N q) (N*r)⟩

def stabilizerPrepareStep (N r : ℕ) (hN : 0 < N) (j : Fin N) :
    Matrix.unitaryGroup (Bits (stabilizerArenaWidth N r (qubits N+1))) ℂ :=
  liftWireUnitary (stabilizerPrepSelection r (qubits N+1) j) (colorPrefixControlled N r hN j)

def stabilizerCosetStep {N : ℕ} (r q : ℕ) (j : Fin N) :
    Matrix.unitaryGroup (Bits (stabilizerArenaWidth N r q)) ℂ :=
  liftWireUnitary (stabilizerFourierSelection N r q) (fourierArenaCosetUnitary q j)

def stabilizerPrefixUnitary (N r : ℕ) (hN : 0 < N) :
    (m : ℕ) → m ≤ N → Matrix.unitaryGroup (Bits (stabilizerArenaWidth N r (qubits N+1))) ℂ
  | 0,_ => 1
  | m+1,hm => stabilizerCosetStep r (qubits N+1) (⟨m,by omega⟩ : Fin N)*
      stabilizerPrepareStep N r hN ⟨m,by omega⟩*stabilizerPrefixUnitary N r hN m (by omega)

def stabilizerPrefixFactors (N r : ℕ) (hN : 0 < N) (m : ℕ) (hm : m ≤ N) :
    List (Matrix.unitaryGroup (Bits (stabilizerArenaWidth N r (qubits N+1))) ℂ) :=
  ((List.ofFn (fun j : Fin m =>
    [stabilizerCosetStep r (qubits N+1) (Fin.castLE hm j),stabilizerPrepareStep N r hN (Fin.castLE hm j)])).reverse).flatten

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StabilizerArenaSteps
-- END Solutions.StabilizerArenaSteps




-- BEGIN Solutions.FourierArrayEncodings
section p2mFlat_Solutions_FourierArrayEncodings

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierArrayWord {N q : ℕ} (a : Fin N → Bits q) : Bits (N*q) :=
  fun j => a (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

lemma fourierArrayWord_at {N q : ℕ} (a : Fin N → Bits q) (i : Fin N) (j : Fin q) :
    fourierArrayWord a (finProdFinEquiv (i,j))=a i j := by
  simp only [fourierArrayWord,Equiv.symm_apply_apply]

def groupBinaryEncoding (N q : ℕ) (hq : N ≤ 2^q) : Equiv.Perm (Fin N) ↪ Bits (N*q) where
  toFun g:=fourierArrayWord (fun i => constantWord q (g i).val)
  inj' := by
    intro g h he
    apply Equiv.ext
    intro i
    apply (finiteWordEncoding N q hq).injective
    funext j
    change constantWord q (g i).val j=constantWord q (h i).val j
    have hh:=congrFun he (finProdFinEquiv (i,j))
    simpa only [fourierArrayWord_at] using hh

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierArrayEncodings
-- END Solutions.FourierArrayEncodings

-- BEGIN Solutions.PermutationLehmerCoordinates
section p2mFlat_Solutions_PermutationLehmerCoordinates

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev LehmerCoordinates (n : ℕ) := (i : Fin n) → Fin (i.val+1)

/-  The same swap-last transversal used by the induction circuit determines
one bounded coset index at every level of the subgroup chain. -/
def permutationLehmerCoordinates : (n : ℕ) → Equiv.Perm (Fin n) → LehmerCoordinates n
  | 0,_ => fun i => Fin.elim0 i
  | n+1,g => Fin.lastCases ((lastCosetEquiv n).symm g).1
      (fun i => permutationLehmerCoordinates n ((lastCosetEquiv n).symm g).2 i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationLehmerCoordinates
-- END Solutions.PermutationLehmerCoordinates

-- BEGIN Solutions.PermutationLehmerArrays
section p2mFlat_Solutions_PermutationLehmerArrays

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def lehmerPrefixArray {N : ℕ} (q n : ℕ) (hn : n ≤ N) (g : Equiv.Perm (Fin n))
    (tail : Fin N → Bits q) : Fin N → Bits q := fun i =>
  if hi : i.val < n then constantWord q (permutationLehmerCoordinates n g ⟨i.val,hi⟩).val else tail i

def permutationPrefixArray {N : ℕ} (q n : ℕ) (hn : n ≤ N) (g : Equiv.Perm (Fin n))
    (tail : Fin N → Bits q) : Fin N → Bits q := fun i =>
  if hi : i.val < n then constantWord q (g ⟨i.val,hi⟩).val else tail i

def clearPrefixArray {N : ℕ} (q n : ℕ) (tail : Fin N → Bits q) : Fin N → Bits q :=
  fun i => if i.val < n then (fun _ => false) else tail i

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationLehmerArrays
-- END Solutions.PermutationLehmerArrays





-- BEGIN Solutions.UniformQubitProduct
section p2mFlat_Solutions_UniformQubitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A single allowed gate prepares an exactly balanced classical draw when
its output is retained as a sampling environment. -/
def balancedQubitUnitary : Matrix.unitaryGroup Bool ℂ:=realRotationUnitary (Real.pi/4)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UniformQubitProduct
-- END Solutions.UniformQubitProduct

-- BEGIN Solutions.UniformBitRegister
section p2mFlat_Solutions_UniformBitRegister

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def prefixBitEmbedding (q : ℕ) : Fin q ↪ Fin (q+1):=⟨Fin.castSucc,Fin.castSucc_injective q⟩

def balancedSnocBitsEquiv (q : ℕ) : (Bits q×Bool) ≃ Bits (q+1) where
  toFun p:=Fin.snoc p.1 p.2
  invFun x:=(fun j=>x j.castSucc,x (Fin.last q))
  left_inv p:=by apply Prod.ext <;> simp
  right_inv x:=by funext i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp

def balancedWordUnitary : (q : ℕ) → Matrix.unitaryGroup (Bits q) ℂ
  | 0=>1
  | q+1=>⟨gateMatrix (.one (Fin.last q) balancedQubitUnitary),gateMatrix_one_unitary _ _⟩*
      liftWireUnitary (prefixBitEmbedding q) (balancedWordUnitary q)

def uniformBitsColumn (q : ℕ) : Bits q → ℂ:=fun _=>(Real.sqrt 2/2 : ℝ)^q

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UniformBitRegister
-- END Solutions.UniformBitRegister


-- BEGIN Solutions.CircuitInputRestriction
section p2mFlat_Solutions_CircuitInputRestriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Initialize an additional logical suffix to zero while retaining the
original circuit's complete output register. -/
def restrictCircuitInput {a b c : ℕ} (C : Circuit b c) (h : a ≤ b) : Circuit a c where
  wires := C.wires
  input_fits := h.trans C.input_fits
  output := C.output
  gates := C.gates

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CircuitInputRestriction
-- END Solutions.CircuitInputRestriction

-- BEGIN Solutions.UniformSeedIsometry
section p2mFlat_Solutions_UniformSeedIsometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def seedBitEmbedding (a q : ℕ) : Fin q ↪ Fin (a+q):=⟨Fin.natAdd a,Fin.natAdd_injective q a⟩

def uniformSeedIsometry (a q : ℕ) : Matrix (Bits (a+q)) (Bits a) ℂ:=
  liftWireMatrix (seedBitEmbedding a q) (balancedWordUnitary q : Op (Bits q))*
    inclusionMatrix (zeroPadEmbedding a (a+q) (by omega))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UniformSeedIsometry
-- END Solutions.UniformSeedIsometry



-- BEGIN Solutions.PrefixColorFiberEquiv
section p2mFlat_Solutions_PrefixColorFiberEquiv

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def colorPrefixRestricted {N r : ℕ} (j : Fin N) (x : Bits (N*r)) : Fin (j.val+1) → Bits r :=
  fun i => colorWord x ⟨i.val,i.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩

def prefixColorFiberEquiv_last {N r : ℕ} (j : Fin N) (x : Bits (N*r)) :
    PrefixColorFiber j x ≃ {i : Fin (j.val+1) // colorPrefixRestricted j x i=colorPrefixRestricted j x (Fin.last j.val)} where
  toFun i := ⟨⟨i.val.val,Nat.lt_succ_of_le i.property.1⟩,i.property.2⟩
  invFun i := ⟨⟨i.val.val,i.val.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩,Nat.le_of_lt_succ i.val.isLt,i.property⟩
  left_inv i := by apply Subtype.ext;apply Fin.ext;rfl
  right_inv i := by apply Subtype.ext;apply Fin.ext;rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PrefixColorFiberEquiv
-- END Solutions.PrefixColorFiberEquiv

-- BEGIN Solutions.ColorStabilizerCosets
section p2mFlat_Solutions_ColorStabilizerCosets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev ColorStabilizer {n : ℕ} {A : Type} (color : Fin n → A) :=
  {g : Equiv.Perm (Fin n) // ∀ i,color (g i)=color i}

lemma color_swap_preserves {n : ℕ} {A : Type} (color : Fin n → A) (i j : Fin n)
    (hij : color i=color j) (k : Fin n) : color (Equiv.swap i j k)=color k := by
  exact Equiv.apply_swap_eq_self hij k

lemma color_prefix_preserves_iff {n : ℕ} {A : Type} (color : Fin (n+1) → A) (g : Equiv.Perm (Fin n)) :
    (∀ i,color (prefixPermutation n g i)=color i) ↔
      ∀ i : Fin n,color (g i).castSucc=color i.castSucc := by
  constructor
  · intro h i
    simpa only [prefixPermutation_castSucc] using h i.castSucc
  · intro h i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [prefixPermutation_last]
    · rw [prefixPermutation_castSucc]
      exact h j

lemma color_lastCoset_preserves_iff {n : ℕ} {A : Type} (color : Fin (n+1) → A)
    (i : Fin (n+1)) (g : Equiv.Perm (Fin n)) :
    (∀ j,color (lastCosetEquiv n (i,g) j)=color j) ↔
      color i=color (Fin.last n) ∧ ∀ j : Fin n,color (g j).castSucc=color j.castSucc := by
  have hlast : lastCosetEquiv n (i,g) (Fin.last n)=i := by
    change lastTransversal i (prefixPermutation n g (Fin.last n))=i
    rw [prefixPermutation_last,lastTransversal_last]
  constructor
  · intro h
    have hi : color i=color (Fin.last n) := hlast ▸ h (Fin.last n)
    refine ⟨hi,?_⟩
    apply (color_prefix_preserves_iff color g).mp
    intro j
    have hh := h j
    change color (lastTransversal i (prefixPermutation n g j))=color j at hh
    rw [show lastTransversal i=Equiv.swap i (Fin.last n) from rfl,color_swap_preserves color i (Fin.last n) hi] at hh
    exact hh
  · rintro ⟨hi,hg⟩ j
    change color (lastTransversal i (prefixPermutation n g j))=color j
    rw [show lastTransversal i=Equiv.swap i (Fin.last n) from rfl,color_swap_preserves color i (Fin.last n) hi]
    exact (color_prefix_preserves_iff color g).mpr hg j

def colorStabilizerCosetEquiv {n : ℕ} {A : Type} (color : Fin (n+1) → A) :
    {i : Fin (n+1) // color i=color (Fin.last n)} × ColorStabilizer (fun i : Fin n => color i.castSucc) ≃
      ColorStabilizer color where
  toFun p := ⟨lastCosetEquiv n (p.1.val,p.2.val),
    (color_lastCoset_preserves_iff color p.1.val p.2.val).mpr ⟨p.1.property,p.2.property⟩⟩
  invFun h :=
    let p := (lastCosetEquiv n).symm h.val
    have hp : color p.1=color (Fin.last n) ∧ ∀ j : Fin n,color (p.2 j).castSucc=color j.castSucc :=
      (color_lastCoset_preserves_iff color p.1 p.2).mp (by
        have he : lastCosetEquiv n (p.1,p.2)=h.val := (lastCosetEquiv n).apply_symm_apply h.val
        rw [he]
        exact h.property)
    (⟨p.1,hp.1⟩,⟨p.2,hp.2⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((lastCosetEquiv n).symm_apply_apply (p.1.val,p.2.val))
    · apply Subtype.ext
      exact congrArg Prod.snd ((lastCosetEquiv n).symm_apply_apply (p.1.val,p.2.val))
  right_inv h := by
    apply Subtype.ext
    exact (lastCosetEquiv n).apply_symm_apply h.val

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ColorStabilizerCosets
-- END Solutions.ColorStabilizerCosets


-- BEGIN Solutions.StabilizerPrefixStates
section p2mFlat_Solutions_StabilizerPrefixStates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def colorWordPrefix {N r : ℕ} (x : Bits (N*r)) (m : ℕ) (hm : m ≤ N) : Fin m → Bits r :=
  fun i => colorWord x (Fin.castLE hm i)

def stabilizerPrefixState {N r q : ℕ} (x : Bits (N*r)) (m : ℕ) (hm : m ≤ N) :
    Bits (stabilizerArenaWidth N r q) → ℂ :=
  ∑ g : ColorStabilizer (colorWordPrefix x m hm),
    uniformAmplitude (ColorStabilizer (colorWordPrefix x m hm)) •
      basisColumn (stabilizerArenaPack x (permutationPrefixArray q m hm g.val (fun _ _ => false)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StabilizerPrefixStates
-- END Solutions.StabilizerPrefixStates

-- BEGIN Solutions.PrefixColorStabilizerEquiv
section p2mFlat_Solutions_PrefixColorStabilizerEquiv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def prefixColorStabilizerEquiv {N r : ℕ} (x : Bits (N*r)) (m : ℕ) (hm : m < N) :
    ColorStabilizer (colorWordPrefix x m hm.le) × PrefixColorFiber (⟨m,hm⟩ : Fin N) x ≃
      ColorStabilizer (colorWordPrefix x (m+1) (Nat.succ_le_of_lt hm)) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (prefixColorFiberEquiv_last (⟨m,hm⟩ : Fin N) x) (Equiv.refl _)).trans
      (colorStabilizerCosetEquiv (colorWordPrefix x (m+1) (Nat.succ_le_of_lt hm))))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PrefixColorStabilizerEquiv
-- END Solutions.PrefixColorStabilizerEquiv






-- BEGIN Solutions.BooleanWordLookup
section p2mFlat_Solutions_BooleanWordLookup

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

/-  A bounded classical table lookup; unused index encodings return zero. -/
def lookupWord {N q L : ℕ} (a : Fin N×Fin L → Bool) (i : Fin q → Bool) : Fin L → Bool :=
  fun t=>∑ j : Fin N,if bitsEqual i (fun k : Fin q=>Nat.testBit j.val k.val) then a (j,t) else false

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanWordLookup
-- END Solutions.BooleanWordLookup

-- BEGIN Solutions.WordBitsActions
section p2mFlat_Solutions_WordBitsActions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma bits_eq_of_colorWords {n r : ℕ} {x y : Bits (n*r)} (h : ∀ i : Fin n,colorWord x i=colorWord y i) : x=y := by
  funext j
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv : Fin n×Fin r ≃ Fin (n*r)).surjective j
  exact congrFun (h i) k

def wordBitsAction {n r : ℕ} (g : Equiv.Perm (Fin n)) (x : Bits (n*r)) : Bits (n*r) :=
  fourierArrayWord (fun i => colorWord x (g.symm i))

lemma colorWord_action {n r : ℕ} (g : Equiv.Perm (Fin n)) (x : Bits (n*r)) (i : Fin n) :
    colorWord (wordBitsAction g x) i=colorWord x (g.symm i) := by
  funext k
  exact fourierArrayWord_at (fun j : Fin n => colorWord x (g.symm j)) i k

lemma wordBitsAction_one {n r : ℕ} (x : Bits (n*r)) : wordBitsAction (1 : Equiv.Perm (Fin n)) x=x := by
  apply bits_eq_of_colorWords
  intro i
  exact colorWord_action 1 x i

lemma wordBitsAction_mul {n r : ℕ} (g h : Equiv.Perm (Fin n)) (x : Bits (n*r)) :
    wordBitsAction (g*h) x=wordBitsAction g (wordBitsAction h x) := by
  apply bits_eq_of_colorWords
  intro i
  rw [colorWord_action,colorWord_action,colorWord_action]
  rfl

lemma wordBitsAction_fixed_iff {n r : ℕ} (g : Equiv.Perm (Fin n)) (x : Bits (n*r)) :
    wordBitsAction g x=x ↔ ∀ i : Fin n,colorWord x (g i)=colorWord x i := by
  constructor
  · intro h i
    have H := congrArg (fun z : Bits (n*r) => colorWord z (g i)) h
    rw [colorWord_action,Equiv.symm_apply_apply] at H
    exact H.symm
  · intro h
    apply bits_eq_of_colorWords
    intro i
    rw [colorWord_action]
    have H := h (g.symm i)
    rw [Equiv.apply_symm_apply] at H
    exact H.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordBitsActions
-- END Solutions.WordBitsActions

-- BEGIN Solutions.PermutationArrayOperations
section p2mFlat_Solutions_PermutationArrayOperations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def permutationArrayProduct {n q : ℕ} (z : Bits (n*q+n*q)) : Bits (n*q) := fun p =>
  lookupWord (fun a : Fin n×Fin q => z ((finProdFinEquiv a).castAdd (n*q)))
    (fun k : Fin q => z ((finProdFinEquiv ((finProdFinEquiv.symm p).1,k)).natAdd (n*q)))
    (finProdFinEquiv.symm p).2

def permutationArrayProductCost (n q : ℕ) : ℕ := n*q*(q*(n*(2*q+14)+3))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationArrayOperations
-- END Solutions.PermutationArrayOperations

-- BEGIN Solutions.WordCosetFourierPacking
section p2mFlat_Solutions_WordCosetFourierPacking

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def cosetOuterValue {n r q : ℕ} (y beta : Bits (n*r)) (R tmp : Bits (n*q)) : CosetOuterWire n r q → Bool :=
  Sum.elim y (Sum.elim R (Sum.elim beta tmp))

lemma wordCosetFourierPack_at {n r q : ℕ} (y beta : Bits (n*r)) (R tmp : Bits (n*q))
    (s : Bits (fourierArenaWidth n q)) (w : WordCosetWire n r q) :
    wordCosetFourierPack y beta R tmp s (Fintype.equivFin _ w)=
      Sum.elim (cosetOuterValue y beta R tmp) (fun z => s (fourierArenaEquiv n q z)) (wordCosetFourierSplit n r q w) := by
  unfold wordCosetFourierPack sumFramePack wordCosetFourierFrame
  simp only [Equiv.symm_trans_apply,Equiv.symm_apply_apply]
  cases hw : wordCosetFourierSplit n r q w with
  | inl v =>
    simp only [hw,Equiv.sumCongr_symm,Equiv.symm_symm,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Sum.elim_inl,
      wordCosetOuterBits,finiteWireEncoding,Equiv.coe_fn_mk,Equiv.symm_apply_apply,cosetOuterValue]
  | inr v =>
    simp only [hw,Equiv.sumCongr_symm,Equiv.symm_symm,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Sum.elim_inr]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetFourierPacking
-- END Solutions.WordCosetFourierPacking

-- BEGIN Solutions.FourierClassicalPrefix
section p2mFlat_Solutions_FourierClassicalPrefix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierClassicalPrefixUnitary (N q : ℕ) :
    (n : ℕ) → n ≤ N → Matrix.unitaryGroup (Bits (fourierArenaWidth N q)) ℂ
  | 0,_ => 1
  | n+1,hn => fourierClassicalPrefixUnitary N q n (by omega)*
      fourierArenaCosetUnitary q (⟨n,by omega⟩ : Fin N)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierClassicalPrefix
-- END Solutions.FourierClassicalPrefix

-- BEGIN Solutions.FourierShapeCopySources
section p2mFlat_Solutions_FourierShapeCopySources

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Copy the interior of the previous shape grid; the new boundary is zero. -/
def fourierShapeCopyAt {N q : ℕ} (i : Fin N) (j : Fin ((i.val+1)*(i.val+1))) :
    Option (FourierArenaIndex N q) :=
  if hi : 0 < i.val then
    let rc : Fin (i.val+1)×Fin (i.val+1):=finProdFinEquiv.symm j
    if hr : rc.1.val < i.val ∧ rc.2.val < i.val then
      let old : Fin N:=⟨i.val-1,by omega⟩
      some (.inr (.inr (.inr (.inr (.inl ⟨old,finProdFinEquiv
        ((⟨rc.1.val,by dsimp only [old];omega⟩ : Fin (old.val+1)),
         (⟨rc.2.val,by dsimp only [old];omega⟩ : Fin (old.val+1)))⟩)))))
    else none
  else none

def fourierShapeCopyIndexSource {N q : ℕ} (t : Fin N) :
    FourierArenaIndex N q → Option (FourierArenaIndex N q)
  | .inr (.inr (.inr (.inl ⟨i,j⟩))) => if i=t then fourierShapeCopyAt i j else none
  | .inr (.inr (.inr (.inr (.inl ⟨i,j⟩)))) => if i=t then fourierShapeCopyAt i j else none
  | _ => none

lemma fourierShapeCopyAt_level {N q : ℕ} (i : Fin N) (j : Fin ((i.val+1)*(i.val+1)))
    (a : FourierArenaIndex N q) (h : fourierShapeCopyAt i j=some a) :
    ∃ (s : Fin N) (k : Fin ((s.val+1)*(s.val+1))),s.val < i.val ∧
      a=.inr (.inr (.inr (.inr (.inl ⟨s,k⟩)))) := by
  by_cases hi : 0 < i.val
  · simp only [fourierShapeCopyAt,dif_pos hi] at h
    by_cases hr : (finProdFinEquiv.symm j : Fin (i.val+1)×Fin (i.val+1)).1.val < i.val ∧
        (finProdFinEquiv.symm j : Fin (i.val+1)×Fin (i.val+1)).2.val < i.val
    · simp only [dif_pos hr] at h
      have ha:=Option.some.inj h
      subst a
      exact ⟨_,_,by dsimp;omega,rfl⟩
    · simp only [dif_neg hr] at h
      contradiction
  · simp only [fourierShapeCopyAt,dif_neg hi] at h
    contradiction

lemma fourierShapeCopyIndexSource_level {N q : ℕ} (t : Fin N) (a b : FourierArenaIndex N q)
    (h : fourierShapeCopyIndexSource t a=some b) :
    ∃ (s : Fin N) (k : Fin ((s.val+1)*(s.val+1))),s.val < t.val ∧
      b=.inr (.inr (.inr (.inr (.inl ⟨s,k⟩)))) := by
  rcases a with ⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩))))
  all_goals simp only [fourierShapeCopyIndexSource] at h
  all_goals try contradiction
  all_goals split_ifs at h with hi
  all_goals try contradiction
  all_goals subst i
  all_goals exact fourierShapeCopyAt_level t j b h

lemma fourierShapeCopyIndexSource_clean {N q : ℕ} (t : Fin N) :
    ∀ a b : FourierArenaIndex N q,fourierShapeCopyIndexSource t a=some b →
      fourierShapeCopyIndexSource t b=none := by
  intro a b h
  obtain ⟨s,k,hst,rfl⟩:=fourierShapeCopyIndexSource_level t a b h
  have hne : s≠t := fun he => by have hv:=congrArg Fin.val he;omega
  simp only [fourierShapeCopyIndexSource,if_neg hne]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierShapeCopySources
-- END Solutions.FourierShapeCopySources

-- BEGIN Solutions.ParallelXorWires
section p2mFlat_Solutions_ParallelXorWires

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

/-  A parallel CNOT network described by a static source for each target wire. -/
def parallelXorWireMap {w : ℕ} (src : Fin w → Option (Fin w)) (x : Bits w) : Bits w :=
  fun i => match src i with | none => x i | some j => Bool.xor (x i) (x j)

lemma parallelXorWireMap_involutive {w : ℕ} (src : Fin w → Option (Fin w))
    (hs : ∀ i j,src i=some j → src j=none) : Function.Involutive (parallelXorWireMap src) := by
  intro x
  funext i
  cases hi : src i with
  | none => simp only [parallelXorWireMap,hi]
  | some j =>
    have hj:=hs i j hi
    simp only [parallelXorWireMap,hi,hj]
    cases x i <;> cases x j <;> rfl

def parallelXorWirePermutation {w : ℕ} (src : Fin w → Option (Fin w))
    (hs : ∀ i j,src i=some j → src j=none) : Bits w ≃ Bits w :=
  (parallelXorWireMap_involutive src hs).toPerm _

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ParallelXorWires
-- END Solutions.ParallelXorWires

-- BEGIN Solutions.ReindexedXorWires
section p2mFlat_Solutions_ReindexedXorWires

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def reindexWireSource {a : Type} {w : ℕ} (e : a ≃ Fin w) (src : a → Option a) :
    Fin w → Option (Fin w) := fun i => (src (e.symm i)).map e

lemma reindexWireSource_at {a : Type} {w : ℕ} (e : a ≃ Fin w) (src : a → Option a) (i : a) :
    reindexWireSource e src (e i)=(src i).map e := by
  simp only [reindexWireSource,Equiv.symm_apply_apply]

lemma reindexWireSource_clean {a : Type} {w : ℕ} (e : a ≃ Fin w) (src : a → Option a)
    (hs : ∀ i j,src i=some j → src j=none) :
    ∀ i j,reindexWireSource e src i=some j → reindexWireSource e src j=none := by
  intro i j h
  cases hi : src (e.symm i) with
  | none => simp only [reindexWireSource,hi,Option.map_none] at h;contradiction
  | some k =>
    simp only [reindexWireSource,hi,Option.map_some,Option.some.injEq] at h
    subst j
    rw [reindexWireSource_at,hs _ _ hi,Option.map_none]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ReindexedXorWires
-- END Solutions.ReindexedXorWires

-- BEGIN Solutions.FourierShapeCopyCircuits
section p2mFlat_Solutions_FourierShapeCopyCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierShapeCopyWireSource {N q : ℕ} (t : Fin N) :
    Fin (fourierArenaWidth N q) → Option (Fin (fourierArenaWidth N q)) :=
  reindexWireSource (fourierArenaEquiv N q) (fourierShapeCopyIndexSource t)

lemma fourierShapeCopyWireSource_clean {N q : ℕ} (t : Fin N) :
    ∀ i j,fourierShapeCopyWireSource (q:=q) t i=some j → fourierShapeCopyWireSource t j=none :=
  reindexWireSource_clean _ _ (fourierShapeCopyIndexSource_clean t)

def fourierShapeCopyPermutation {N q : ℕ} (t : Fin N) :
    Bits (fourierArenaWidth N q) ≃ Bits (fourierArenaWidth N q) :=
  parallelXorWirePermutation (fourierShapeCopyWireSource t) (fourierShapeCopyWireSource_clean t)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierShapeCopyCircuits
-- END Solutions.FourierShapeCopyCircuits


-- BEGIN Solutions.SymmetricFourierStageEnvironments
section p2mFlat_Solutions_SymmetricFourierStageEnvironments

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierStageEnvironment {N m : ℕ} (t : Fin N) (R : YoungTableau t.val)
    (array : Fin N → Bits (qubits m)) : Unselected (fourierInductionSelection (m:=m) t) → Bool :=
  fun u => fourierStageWord (qubits m) (Nat.le_of_lt t.isLt) R R array u.val

def fourierPreparedInputFrame {N m : ℕ} (t : Fin N) (hq : t.val ≤ 2^qubits m)
    (R : YoungTableau t.val) (array : Fin N → Bits (qubits m)) :
    Fin (t.val+1)×InductionSourceIndex t.val ↪ Bits (fourierArenaWidth N (qubits m)) :=
  (inductionGlobalJointInputFrame m hq).trans
    (attachBits (fourierInductionSelection t) (fourierStageEnvironment t R array))

def fourierPreparedOutputFrame {N m : ℕ} (t : Fin N) (hm : t.val+1 ≤ m)
    (R : YoungTableau t.val) (array : Fin N → Bits (qubits m)) :
    InductionGlobalOutputIndex t.val ↪ Bits (fourierArenaWidth N (qubits m)) :=
  (inductionGlobalOutputFrame m hm).trans
    (attachBits (fourierInductionSelection t) (fourierStageEnvironment t R array))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricFourierStageEnvironments
-- END Solutions.SymmetricFourierStageEnvironments


-- BEGIN Solutions.FourierArrayMoveWires
section p2mFlat_Solutions_FourierArrayMoveWires

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierArrayEmbedding {N q : ℕ} (t : Fin N) : Fin q ↪ Fin (fourierArenaWidth N q) where
  toFun j:=fourierArrayWire N q t j
  inj' a b h:=congrArg (fun p : Fin N×Fin q => p.2) (Sum.inl.inj ((fourierArenaEquiv N q).injective h))

def fourierCandidateEmbedding {N q : ℕ} (t : Fin N) :
    Fin (successorCandidateWidth (t.val+1)) ↪ Fin (fourierArenaWidth N q) where
  toFun j:=fourierCandidateWire N q t j
  inj' := by
    intro a b h
    have hh:=(fourierArenaEquiv N q).injective h
    simp only [Sum.inr.injEq] at hh
    exact eq_of_heq (Sigma.mk.inj hh).2

def fourierMoveArrayWire {N q : ℕ} (t : Fin N) :
    Fin (min q (successorCandidateWidth (t.val+1))) ↪ Fin (fourierArenaWidth N q) :=
  ⟨fun j => fourierArrayEmbedding t (Fin.castLE (Nat.min_le_left _ _) j),by
    intro a b h
    exact Fin.castLE_injective _ ((fourierArrayEmbedding t).injective h)⟩

def fourierMoveCandidateWire {N q : ℕ} (t : Fin N) :
    Fin (min q (successorCandidateWidth (t.val+1))) ↪ Fin (fourierArenaWidth N q) :=
  ⟨fun j => fourierCandidateEmbedding t (Fin.castLE (Nat.min_le_right _ _) j),by
    intro a b h
    exact Fin.castLE_injective _ ((fourierCandidateEmbedding t).injective h)⟩

lemma fourierMoveWire_disjoint {N q : ℕ} (t : Fin N) :
    ∀ i j,fourierMoveArrayWire (q:=q) t i≠fourierMoveCandidateWire t j := by
  intro i j he
  simp only [fourierMoveArrayWire,fourierMoveCandidateWire,fourierArrayEmbedding,
    fourierCandidateEmbedding,Function.Embedding.coeFn_mk,fourierArrayWire,fourierCandidateWire] at he
  have h:=(fourierArenaEquiv N q).injective he
  exact Sum.inl_ne_inr h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierArrayMoveWires
-- END Solutions.FourierArrayMoveWires

-- BEGIN Solutions.DisjointSwapCircuits
section p2mFlat_Solutions_DisjointSwapCircuits

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma exists_cleanDisjointSwapCircuit {n w : ℕ} (u v : Fin n ↪ Fin w) (hd : ∀ i j,u i≠v j) :
    ∃ (p : Bits w ≃ Bits w) (C : Circuit w w),circuitSize C ≤ w+15*n ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(basisPermutationUnitary p : Op (Bits w)) ∧
      (∀ x i,p x (u i)=x (v i)) ∧ (∀ x i,p x (v i)=x (u i)) ∧
      (∀ x k,(∀ i,u i≠k) → (∀ i,v i≠k) → p x k=x k) := by
  obtain ⟨ops,hl,hu,hv,ho⟩:=exists_disjointWireSwaps u v hd
  refine ⟨evaluateReversibleProgram ops,reversibleProgramCircuit ops,?_,fun _ => rfl,?_,hu,hv,ho⟩
  · exact (reversibleProgramCircuit_size ops).trans (by omega)
  · change circuitUnitary (gateListCircuit (ops.flatMap compileReversibleOp))*
        inputEmbedding (gateListCircuit (ops.flatMap compileReversibleOp))=_
    rw [gateListCircuit_input,Matrix.mul_one,Matrix.one_mul]
    exact reversibleProgramCircuit_unitary ops

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DisjointSwapCircuits
-- END Solutions.DisjointSwapCircuits

-- BEGIN Solutions.FourierArrayMoveCircuits
section p2mFlat_Solutions_FourierArrayMoveCircuits

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierArrayMovePermutation {N q : ℕ} (t : Fin N) :
    Bits (fourierArenaWidth N q) ≃ Bits (fourierArenaWidth N q) :=
  (exists_cleanDisjointSwapCircuit (fourierMoveArrayWire (q:=q) t) (fourierMoveCandidateWire t)
    (fourierMoveWire_disjoint t)).choose

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierArrayMoveCircuits
-- END Solutions.FourierArrayMoveCircuits

-- BEGIN Solutions.FourierPrepareCircuits
section p2mFlat_Solutions_FourierPrepareCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierPreparePermutation {N q : ℕ} (t : Fin N) : Bits (fourierArenaWidth N q) ≃ Bits (fourierArenaWidth N q) :=
  (fourierShapeCopyPermutation (q:=q) t).trans (fourierArrayMovePermutation (q:=q) t)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierPrepareCircuits
-- END Solutions.FourierPrepareCircuits

-- BEGIN Solutions.FourierQuantumStepCircuits
section p2mFlat_Solutions_FourierQuantumStepCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierQuantumStepUnitary {N m : ℕ} (t : Fin N) (hq : N < 2^qubits m) :
    Matrix.unitaryGroup (Bits (fourierArenaWidth N (qubits m))) ℂ :=
  fourierArenaInductionUnitary t hq*basisPermutationUnitary (fourierPreparePermutation (q:=qubits m) t)

def fourierQuantumStepCost (N m r : ℕ) : ℕ := fourierArenaInductionCost N m r+
  276*fourierArenaWidth N (qubits m)+15*qubits m

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierQuantumStepCircuits
-- END Solutions.FourierQuantumStepCircuits

-- BEGIN Solutions.FourierArenaAlgorithm
section p2mFlat_Solutions_FourierArenaAlgorithm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Matrix factors are written in reverse temporal order: first decompose the
permutation down the subgroup chain, then apply the induction steps upwards. -/
def fourierArenaAlgorithmFactors (N m : ℕ) (hq : N < 2^qubits m) :
    List (Matrix.unitaryGroup (Bits (fourierArenaWidth N (qubits m))) ℂ) :=
  ((List.finRange N).reverse.map (fun t => fourierQuantumStepUnitary t hq))++
    ((List.finRange N).map (fun t => fourierArenaCosetUnitary (qubits m) t))

def fourierArenaAlgorithmUnitary (N m : ℕ) (hq : N < 2^qubits m) :
    Matrix.unitaryGroup (Bits (fourierArenaWidth N (qubits m))) ℂ :=
  (fourierArenaAlgorithmFactors N m hq).prod

def fourierArenaAlgorithmFactorCost (N m r : ℕ) : ℕ :=
  fourierQuantumStepCost N m r+fourierArenaCosetCost N (qubits m)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierArenaAlgorithm
-- END Solutions.FourierArenaAlgorithm

-- BEGIN Solutions.FourierQuantumPrefix
section p2mFlat_Solutions_FourierQuantumPrefix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierQuantumPrefixUnitary (N m : ℕ) (hq : N < 2^qubits m) :
    (n : ℕ) → n ≤ N → Matrix.unitaryGroup (Bits (fourierArenaWidth N (qubits m))) ℂ
  | 0,_ => 1
  | n+1,hn => fourierQuantumStepUnitary (⟨n,by omega⟩ : Fin N) hq*
      fourierQuantumPrefixUnitary N m hq n (by omega)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierQuantumPrefix
-- END Solutions.FourierQuantumPrefix













-- BEGIN Solutions.YoungFourierBranchCoordinates
section p2mFlat_Solutions_YoungFourierBranchCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Branching identifies the predecessor's tableau index with the larger
second-tableau index by appending its uniquely determined last box. -/
def youngFinitePredecessorEquiv (n : ℕ) (mu : Shape (n+1)) :
    ((lam : YoungPredecessor n mu.val)×Fin (spechtDim lam.val)) ≃ Fin (spechtDim mu) :=
  (((Equiv.sigmaCongr (Equiv.refl (YoungPredecessor n mu.val))
    (fun lam => (youngTableauCoordinates lam.val).symm)).trans
      (predecessorTableauxEquiv n mu.val mu.property.1)).trans (youngTableauCoordinates mu))

abbrev YoungFourierBranchIndex (n : ℕ) :=
  (lam : Shape n)×(Fin (spechtDim lam)×YoungInductionOutput lam)
abbrev YoungFourierIncomingIndex (n : ℕ) :=
  (mu : Shape (n+1))×(Fin (spechtDim mu)×((lam : YoungPredecessor n mu.val)×Fin (spechtDim lam.val)))

def youngFourierBranchReorder (n : ℕ) : YoungFourierBranchIndex n ≃ YoungFourierIncomingIndex n where
  toFun p:=⟨p.2.2.1.val,(p.2.2.2,⟨⟨p.1,p.2.2.1.property⟩,p.2.1⟩)⟩
  invFun p:=⟨p.2.2.1.val,(p.2.2.2,⟨⟨p.1,p.2.2.1.property⟩,p.2.1⟩)⟩
  left_inv p:=by rcases p with ⟨lam,R,⟨mu,h⟩,Q⟩;rfl
  right_inv p:=by rcases p with ⟨mu,Q,⟨lam,h⟩,R⟩;rfl

def youngFourierBranchEquiv (n : ℕ) : YoungFourierBranchIndex n ≃ FourierIndex (@spechtDim (n+1)) :=
  (youngFourierBranchReorder n).trans (Equiv.sigmaCongr (Equiv.refl (Shape (n+1)))
    (fun mu => Equiv.prodCongr (Equiv.refl (Fin (spechtDim mu))) (youngFinitePredecessorEquiv n mu)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFourierBranchCoordinates
-- END Solutions.YoungFourierBranchCoordinates




-- BEGIN Solutions.FourierQuantumCorrectness
section p2mFlat_Solutions_FourierQuantumCorrectness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierIndexStageWord {N n : ℕ} (m : ℕ) (hn : n ≤ N) (a : Fin N → Bits (qubits m))
    (p : FourierIndex (@spechtDim n)) : Bits (fourierArenaWidth N (qubits m)) :=
  fourierStageWord (qubits m) hn (youngFiniteTableau p.1 p.2.1) (youngFiniteTableau p.1 p.2.2) a

/-  Upward quantum induction transforms the actual Lehmer indices into the
normalized symmetric-group Fourier coefficients and clears the consumed array. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierQuantumCorrectness
-- END Solutions.FourierQuantumCorrectness

-- BEGIN Solutions.FourierOutputEncodings
section p2mFlat_Solutions_FourierOutputEncodings

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma castYoungTableau_injective {n m : ℕ} (h : n=m) : Function.Injective (castYoungTableau h) := by
  cases h
  exact fun T U he => he

lemma youngFiniteTableau_injective {n : ℕ} (lam : Shape n) : Function.Injective (youngFiniteTableau lam) := by
  intro P Q he
  have ht:=castYoungTableau_injective lam.property.1 he
  have hs : (youngTableauCoordinates lam).symm P=(youngTableauCoordinates lam).symm Q := Subtype.ext ht
  exact (youngTableauCoordinates lam).symm.injective hs

/-  The complete Fourier output encoding is fixed before selecting an error
tolerance, including every retained shape-history grid. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierOutputEncodings
-- END Solutions.FourierOutputEncodings



-- BEGIN Solutions.FourierArenaCleanCircuits
section p2mFlat_Solutions_FourierArenaCleanCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierArenaCleanCost (N m r : ℕ) : ℕ := fourierArenaWidth N (qubits m)+
  2*N*fourierArenaAlgorithmFactorCost N m (r+(fourierArenaWidth N (qubits m)+2)*(2*N))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierArenaCleanCircuits
-- END Solutions.FourierArenaCleanCircuits


-- BEGIN Solutions.MatchedFourierCapacity
section p2mFlat_Solutions_MatchedFourierCapacity

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma qubits_two_mul {n : ℕ} (hn : 0 < n) : qubits (2*n)=qubits n+1 := by
  unfold qubits
  rw [Nat.clog_of_two_le (by decide : 1 < 2) (by omega : 2 ≤ 2*n)]
  congr 1
  congr 1
  omega

lemma matchedFourierCapacity_fits {n : ℕ} (hn : 0 < n) : n ≤ 2*n ∧ n < 2^qubits (2*n) := by
  constructor
  · omega
  · have h := Nat.le_pow_clog (by decide : 1 < 2) n
    change n ≤ 2^qubits n at h
    rw [qubits_two_mul hn,pow_succ]
    omega

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_MatchedFourierCapacity
-- END Solutions.MatchedFourierCapacity

-- BEGIN Solutions.FourierArenaAtWidth
section p2mFlat_Solutions_FourierArenaAtWidth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierArenaAtWidth (N m q : ℕ) (h : qubits m=q) (hq : N < 2^qubits m) :
    Matrix.unitaryGroup (Bits (fourierArenaWidth N q)) ℂ :=
  h ▸ fourierArenaAlgorithmUnitary N m hq

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierArenaAtWidth
-- END Solutions.FourierArenaAtWidth

-- BEGIN Solutions.FourierOutputAtWidth
section p2mFlat_Solutions_FourierOutputAtWidth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierOutputAtWidth (n q : ℕ) (hq : n ≤ 2^q) : FourierIndex (@spechtDim n) ↪ Bits (fourierArenaWidth n q) where
  toFun p := fourierStageWord q le_rfl (youngFiniteTableau p.1 p.2.1) (youngFiniteTableau p.1 p.2.2) (fun _ _ => false)
  inj' := by
    rintro ⟨lam,P,R⟩ ⟨mu,Q,S⟩ he
    have hs := fourierStageWord_injective le_rfl hq he
    have hlam : lam=mu := Subtype.ext ((youngFiniteTableau_shape lam P).symm.trans
      ((congrArg tableauShape hs.1).trans (youngFiniteTableau_shape mu Q)))
    cases hlam
    have hP := youngFiniteTableau_injective lam hs.1
    have hR := youngFiniteTableau_injective lam hs.2.1
    cases hP
    cases hR
    rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierOutputAtWidth
-- END Solutions.FourierOutputAtWidth

-- BEGIN Solutions.StableFiniteSorting
section p2mFlat_Solutions_StableFiniteSorting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Distinct position codes break ties between equal letters. -/
def stableLetterKey {I : Type} {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) (i : I) : Fin (d*M) :=
  ⟨(label i).val*M+(index i).val,by
    have hi := (index i).isLt
    have hl := (label i).isLt
    have hm := Nat.mul_le_mul_right M (show (label i).val+1 ≤ d from hl)
    nlinarith⟩

lemma stableLetterKey_mod {I : Type} {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) (i : I) :
    (stableLetterKey index label i).val%M=(index i).val := by
  change ((label i).val*M+(index i).val)%M=(index i).val
  rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_eq_of_lt (index i).isLt,Nat.mod_eq_of_lt (index i).isLt]

lemma stableLetterKey_injective {I : Type} {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) :
    Function.Injective (stableLetterKey index label) := by
  intro i j he
  have hm := congrArg (fun z : Fin (d*M) => z.val%M) he
  rw [stableLetterKey_mod,stableLetterKey_mod] at hm
  exact index.injective (Fin.ext hm)

def stableLetterKeys {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) : Finset (Fin (d*M)) :=
  Finset.univ.image (stableLetterKey index label)

lemma stableLetterKeys_card {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) :
    (stableLetterKeys index label).card=Fintype.card I := by
  rw [stableLetterKeys,Finset.card_image_of_injective _ (stableLetterKey_injective index label),Finset.card_univ]

def stableLetterOrder {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) :
    Fin (Fintype.card I) ≃o stableLetterKeys index label :=
  (stableLetterKeys index label).orderIsoOfFin (stableLetterKeys_card index label)

def stableLetterRank {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) (i : I) : Fin (Fintype.card I) :=
  (stableLetterOrder index label).symm ⟨stableLetterKey index label i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

lemma stableLetterRank_injective {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) :
    Function.Injective (stableLetterRank index label) := by
  intro i j he
  apply stableLetterKey_injective index label
  exact congrArg Subtype.val ((stableLetterOrder index label).symm.injective he)

lemma stableLetterRank_bijective {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) :
    Function.Bijective (stableLetterRank index label) := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨stableLetterRank_injective index label,by simp⟩

lemma stableLetterRank_lt_iff {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) (i j : I) :
    stableLetterRank index label i < stableLetterRank index label j ↔
      stableLetterKey index label i < stableLetterKey index label j :=
  (stableLetterOrder index label).symm.lt_iff_lt

lemma stableLetterRank_count {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) (i : I) :
    (Finset.univ.filter (fun j : I => stableLetterKey index label j < stableLetterKey index label i)).card=
      (stableLetterRank index label i).val := by
  have he : (Finset.univ.filter (fun j : I => stableLetterKey index label j < stableLetterKey index label i)).card=
      (Finset.Iio (stableLetterRank index label i)).card := by
    apply Finset.card_bij (fun j _ => stableLetterRank index label j)
    · intro j hj
      rw [Finset.mem_Iio,stableLetterRank_lt_iff]
      exact (Finset.mem_filter.mp hj).2
    · intro j hj k hk he
      exact stableLetterRank_injective index label he
    · intro j hj
      obtain ⟨k,rfl⟩ := (stableLetterRank_bijective index label).2 j
      refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      exact (stableLetterRank_lt_iff index label k i).mp (Finset.mem_Iio.mp hj)
  rw [he,Fin.card_Iio]

def stableLetterRankEquiv {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) : I ≃ Fin (Fintype.card I) :=
  Equiv.ofBijective (stableLetterRank index label) (stableLetterRank_bijective index label)

def sortedLetters {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) :
    Fin (Fintype.card I) → Fin d := fun j => label ((stableLetterRankEquiv index label).symm j)

lemma stableLetterKey_lt_iff {I : Type} {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) (i j : I) :
    stableLetterKey index label i < stableLetterKey index label j ↔
      (label i).val < (label j).val ∨ (label i).val=(label j).val ∧ (index i).val < (index j).val := by
  have hi := (index i).isLt
  have hj := (index j).isLt
  change (label i).val*M+(index i).val < (label j).val*M+(index j).val ↔ _
  constructor
  · intro h
    by_cases hlt : (label i).val < (label j).val
    · exact Or.inl hlt
    · right
      have hle : (label j).val ≤ (label i).val := by omega
      have he : (label i).val=(label j).val := by
        by_contra hn
        have hgap : (label j).val+1 ≤ (label i).val := by omega
        have hm := Nat.mul_le_mul_right M hgap
        nlinarith
      refine ⟨he,?_⟩
      rw [he] at h
      omega
  · rintro (h|⟨he,hl⟩)
    · have hm := Nat.mul_le_mul_right M (show (label i).val+1 ≤ (label j).val from h)
      nlinarith
    · rw [he]
      omega

lemma sortedLetters_monotone {I : Type} [Fintype I] {d M : ℕ} (index : I ↪ Fin M) (label : I → Fin d) :
    Monotone (sortedLetters index label) := by
  intro i j hij
  let e := stableLetterRankEquiv index label
  let a := e.symm i
  let b := e.symm j
  change label a ≤ label b
  by_contra h
  have hl : (label b).val < (label a).val := lt_of_not_ge h
  have hk := (stableLetterKey_lt_iff index label b a).mpr (Or.inl hl)
  have hr := (stableLetterRank_lt_iff index label b a).mpr hk
  have ha : stableLetterRank index label a=i := e.apply_symm_apply i
  have hb : stableLetterRank index label b=j := e.apply_symm_apply j
  rw [ha,hb] at hr
  omega

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StableFiniteSorting
-- END Solutions.StableFiniteSorting

-- BEGIN Solutions.WordStableRank
section p2mFlat_Solutions_WordStableRank

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def wordStableLabel {n r : ℕ} (x : Bits (n*r)) : Fin n → Fin (2^r) := bitsWord (colorWord x)

def wordEarlier {n r : ℕ} (x : Bits (n*r)) (i j : Fin n) : Prop :=
  if j.val < i.val then binaryValue (colorWord x j) ≤ binaryValue (colorWord x i)
  else binaryValue (colorWord x j) < binaryValue (colorWord x i)

lemma wordEarlier_key {n r : ℕ} (x : Bits (n*r)) (i j : Fin n) :
    wordEarlier x i j ↔ stableLetterKey (Function.Embedding.refl (Fin n)) (wordStableLabel x) j <
      stableLetterKey (Function.Embedding.refl (Fin n)) (wordStableLabel x) i := by
  rw [stableLetterKey_lt_iff]
  change (if j.val < i.val then binaryValue (colorWord x j) ≤ binaryValue (colorWord x i)
    else binaryValue (colorWord x j) < binaryValue (colorWord x i)) ↔
    binaryValue (colorWord x j) < binaryValue (colorWord x i) ∨
      binaryValue (colorWord x j)=binaryValue (colorWord x i) ∧ j.val < i.val
  split_ifs <;> omega

def wordStableIndicators {n r : ℕ} (x : Bits (n*r)) (i : Fin n) : Fin n → Bool :=
  fun j => predicateBit (wordEarlier x i j)

def wordStableRankOneHot {n r : ℕ} (x : Bits (n*r)) (i : Fin n) : Fin (n+1) → Bool :=
  unaryCount (wordStableIndicators x i)

lemma wordStableIndicators_count {n r : ℕ} (x : Bits (n*r)) (i : Fin n) :
    countBits (wordStableIndicators x i)=
      (stableLetterRank (Function.Embedding.refl (Fin n)) (wordStableLabel x) i).val := by
  rw [countBits_eq_card]
  have hs : Finset.univ.filter (fun j : Fin n => wordStableIndicators x i j=true)=
      Finset.univ.filter (fun j : Fin n => stableLetterKey (Function.Embedding.refl (Fin n)) (wordStableLabel x) j <
        stableLetterKey (Function.Embedding.refl (Fin n)) (wordStableLabel x) i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,wordStableIndicators,predicateBit_true,wordEarlier_key]
  rw [hs,stableLetterRank_count]

lemma wordStableRankOneHot_correct {n r : ℕ} (x : Bits (n*r)) (i : Fin n) (j : Fin (n+1)) :
    wordStableRankOneHot x i j=true ↔
      (stableLetterRank (Function.Embedding.refl (Fin n)) (wordStableLabel x) i).val=j.val := by
  simp only [wordStableRankOneHot,unaryCount,decide_eq_true_eq,wordStableIndicators_count]

def wordStableRankCost (n r : ℕ) : ℕ := n*(11*r+4)+20*(n+1)^2

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordStableRank
-- END Solutions.WordStableRank

-- BEGIN Solutions.WordSortPermutation
section p2mFlat_Solutions_WordSortPermutation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wordRankPermutation {n r : ℕ} (x : Bits (n*r)) : Equiv.Perm (Fin n) :=
  (stableLetterRankEquiv (Function.Embedding.refl (Fin n)) (wordStableLabel x)).trans
    (finCongr (Fintype.card_fin n))

def wordSortPermutation {n r : ℕ} (x : Bits (n*r)) : Equiv.Perm (Fin n) := (wordRankPermutation x).symm

lemma wordStableRankOneHot_perm {n r : ℕ} (x : Bits (n*r)) (i j : Fin n) :
    wordStableRankOneHot x i j.castSucc=true ↔ wordRankPermutation x i=j := by
  rw [wordStableRankOneHot_correct]
  change (wordRankPermutation x i).val=j.val ↔ wordRankPermutation x i=j
  exact Fin.ext_iff.symm

lemma wordStableRankOneHot_unique {n r : ℕ} (x : Bits (n*r)) (i j : Fin n) :
    wordStableRankOneHot x i j.castSucc=true ↔ i=wordSortPermutation x j := by
  rw [wordStableRankOneHot_perm]
  constructor
  · intro h
    exact (wordRankPermutation x).injective (h.trans ((wordRankPermutation x).apply_symm_apply j).symm)
  · intro h
    rw [h]
    exact (wordRankPermutation x).apply_symm_apply j

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordSortPermutation
-- END Solutions.WordSortPermutation

-- BEGIN Solutions.WordStableSortProgram
section p2mFlat_Solutions_WordStableSortProgram

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def wordSortedBit {n r : ℕ} (x : Bits (n*r)) (j : Fin n) (k : Fin r) : Bool :=
  ∑ i : Fin n,wordStableRankOneHot x i j.castSucc*colorWord x i k

def wordSortPermutationBit {n r : ℕ} (q : ℕ) (x : Bits (n*r)) (j : Fin n) (k : Fin q) : Bool :=
  ∑ i : Fin n,wordStableRankOneHot x i j.castSucc*Nat.testBit i.val k.val

def wordSortedBitsCost (n r : ℕ) : ℕ := n*r*(n*(wordStableRankCost n r+5)+3)
def wordSortPermutationCost (n r q : ℕ) : ℕ := n*q*(n*(wordStableRankCost n r+8)+3)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordStableSortProgram
-- END Solutions.WordStableSortProgram

-- BEGIN Solutions.WordStableSortCorrectness
section p2mFlat_Solutions_WordStableSortCorrectness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

lemma wordStableSelect {n r : ℕ} (x : Bits (n*r)) (j : Fin n) (f : Fin n → Bool) :
    (∑ i : Fin n,wordStableRankOneHot x i j.castSucc*f i)=f (wordSortPermutation x j) := by
  rw [Finset.sum_eq_single (wordSortPermutation x j)]
  · rw [(wordStableRankOneHot_unique x _ j).mpr rfl]
    rfl
  · intro i hi hne
    have hh : wordStableRankOneHot x i j.castSucc=0 := Bool.eq_false_iff.mpr
      (fun h => hne ((wordStableRankOneHot_unique x i j).mp h))
    rw [hh,zero_mul]
  · simp

lemma wordSortedBit_correct {n r : ℕ} (x : Bits (n*r)) (j : Fin n) (k : Fin r) :
    wordSortedBit x j k=colorWord x (wordSortPermutation x j) k :=
  wordStableSelect x j (fun i => colorWord x i k)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordStableSortCorrectness
-- END Solutions.WordStableSortCorrectness

-- BEGIN Solutions.WordStableSortEncoding
section p2mFlat_Solutions_WordStableSortEncoding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wordSortedEncoding {n r : ℕ} (x : Bits (n*r)) : Bits (n*r) :=
  fun p => wordSortedBit x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

def wordSortPermutationEncoding {n r : ℕ} (q : ℕ) (x : Bits (n*r)) : Bits (n*q) :=
  fun p => wordSortPermutationBit q x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

lemma wordSortedEncoding_row {n r : ℕ} (x : Bits (n*r)) (j : Fin n) :
    colorWord (wordSortedEncoding x) j=colorWord x (wordSortPermutation x j) := by
  funext k
  change wordSortedBit x (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2=_
  rw [Equiv.symm_apply_apply]
  exact wordSortedBit_correct x j k

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordStableSortEncoding
-- END Solutions.WordStableSortEncoding

-- BEGIN Solutions.WordSortEncodingProperties
section p2mFlat_Solutions_WordSortEncodingProperties

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

lemma wordSortedEncoding_monotone {n r : ℕ} (x : Bits (n*r)) :
    Monotone (fun i : Fin n => binaryValue (colorWord (wordSortedEncoding x) i)) := by
  intro i j hij
  change binaryValue (colorWord (wordSortedEncoding x) i) ≤ binaryValue (colorWord (wordSortedEncoding x) j)
  rw [wordSortedEncoding_row,wordSortedEncoding_row]
  exact sortedLetters_monotone (Function.Embedding.refl (Fin n)) (wordStableLabel x)
    (show (finCongr (Fintype.card_fin n)).symm i ≤ (finCongr (Fintype.card_fin n)).symm j from hij)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordSortEncodingProperties
-- END Solutions.WordSortEncodingProperties

-- BEGIN Solutions.SortedFiniteLabelSums
section p2mFlat_Solutions_SortedFiniteLabelSums

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma list_count_map_sum {A : Type} [DecidableEq A] (a : A) (l : List A) :
    l.count a=(l.map (fun x => if x=a then (1 : ℕ) else 0)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    by_cases hx : x=a
    · subst x
      rw [List.count_cons_self,ih,if_pos rfl,Nat.add_comm]
    · rw [List.count_cons_of_ne hx,ih,if_neg hx,zero_add]

lemma sorted_functions_eq_of_test_sums {n : ℕ} {d : ℕ} (f g : Fin n → Fin d)
    (hf : Monotone f) (hg : Monotone g)
    (hsum : ∀ h : Fin d → ℕ,(∑ i,h (f i))=∑ i,h (g i)) : f=g := by
  apply List.ofFn_inj.mp
  apply List.Perm.eq_of_pairwise' (r:=(· ≤ ·))
  · exact (List.pairwise_ofFn.mpr (fun i j hij => hf hij.le))
  · exact (List.pairwise_ofFn.mpr (fun i j hij => hg hij.le))
  · apply List.perm_iff_count.mpr
    intro a
    rw [list_count_map_sum,list_count_map_sum,List.map_ofFn,List.map_ofFn,List.sum_ofFn,List.sum_ofFn]
    exact hsum (fun x => if x=a then 1 else 0)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SortedFiniteLabelSums
-- END Solutions.SortedFiniteLabelSums

-- BEGIN Solutions.WordSortedOrbits
section p2mFlat_Solutions_WordSortedOrbits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

lemma wordStableLabel_sorted {n r : ℕ} (x : Bits (n*r)) (i : Fin n) :
    wordStableLabel (wordSortedEncoding x) i=wordStableLabel x (wordSortPermutation x i) := by
  apply Fin.ext
  exact congrArg binaryValue (wordSortedEncoding_row x i)

lemma wordStableLabel_action {n r : ℕ} (g : Equiv.Perm (Fin n)) (x : Bits (n*r)) (i : Fin n) :
    wordStableLabel (wordBitsAction g x) i=wordStableLabel x (g.symm i) := by
  apply Fin.ext
  exact congrArg binaryValue (colorWord_action g x i)

lemma wordStableLabel_sorted_sum {n r : ℕ} (x : Bits (n*r)) (f : Fin (2^r) → ℕ) :
    (∑ i,f (wordStableLabel (wordSortedEncoding x) i))=∑ i,f (wordStableLabel x i) := by
  simp only [wordStableLabel_sorted]
  exact Equiv.sum_comp (wordSortPermutation x) (fun i => f (wordStableLabel x i))

lemma wordSortedEncoding_eq_of_test_sums {n r : ℕ} (x y : Bits (n*r))
    (hs : ∀ f : Fin (2^r) → ℕ,(∑ i,f (wordStableLabel x i))=∑ i,f (wordStableLabel y i)) :
    wordSortedEncoding x=wordSortedEncoding y := by
  have hm (z : Bits (n*r)) : Monotone (wordStableLabel (wordSortedEncoding z)) :=
    wordSortedEncoding_monotone z
  have he := sorted_functions_eq_of_test_sums (wordStableLabel (wordSortedEncoding x))
    (wordStableLabel (wordSortedEncoding y)) (hm x) (hm y) (by
      intro f;rw [wordStableLabel_sorted_sum,wordStableLabel_sorted_sum,hs f])
  apply bits_eq_of_colorWords
  intro i
  apply binaryValue_injective r
  exact congrArg Fin.val (congrFun he i)

lemma wordSortedEncoding_action {n r : ℕ} (g : Equiv.Perm (Fin n)) (x : Bits (n*r)) :
    wordSortedEncoding (wordBitsAction g x)=wordSortedEncoding x := by
  apply wordSortedEncoding_eq_of_test_sums
  intro f
  simp only [wordStableLabel_action]
  exact Equiv.sum_comp g.symm (fun i => f (wordStableLabel x i))

lemma wordSortedEncoding_idempotent {n r : ℕ} (x : Bits (n*r)) :
    wordSortedEncoding (wordSortedEncoding x)=wordSortedEncoding x := by
  apply wordSortedEncoding_eq_of_test_sums
  exact wordStableLabel_sorted_sum x

lemma wordSortedEncoding_eq_self_of_monotone {n r : ℕ} (x : Bits (n*r))
    (hx : Monotone (wordStableLabel x)) : wordSortedEncoding x=x := by
  have he := sorted_functions_eq_of_test_sums (wordStableLabel (wordSortedEncoding x))
    (wordStableLabel x) (wordSortedEncoding_monotone x) hx (wordStableLabel_sorted_sum x)
  apply bits_eq_of_colorWords
  intro i
  apply binaryValue_injective r
  exact congrArg Fin.val (congrFun he i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordSortedOrbits
-- END Solutions.WordSortedOrbits

-- BEGIN Solutions.BoundedWordBits
section p2mFlat_Solutions_BoundedWordBits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev BoundedWordBits (n r d : ℕ) := {x : Bits (n*r) // ∀ i : Fin n,binaryValue (colorWord x i) < d}

def physicalWordBits {n d : ℕ} (r : ℕ) (x : Word n d) : Bits (n*r) :=
  fourierArrayWord (fun i => constantWord r (x i).val)

lemma physicalWordBits_row {n d : ℕ} (r : ℕ) (x : Word n d) (i : Fin n) :
    colorWord (physicalWordBits r x) i=constantWord r (x i).val := by
  funext k
  exact fourierArrayWord_at (fun i => constantWord r (x i).val) i k

def physicalWordBitsEquiv (n r d : ℕ) (hd : d ≤ 2^r) : Word n d ≃ BoundedWordBits n r d where
  toFun x := ⟨physicalWordBits r x,by
    intro i
    rw [physicalWordBits_row,constantWord_value ((x i).isLt.trans_le hd)]
    exact (x i).isLt⟩
  invFun x := fun i => ⟨binaryValue (colorWord x.val i),x.property i⟩
  left_inv x := by
    funext i
    apply Fin.ext
    exact constantWord_value ((x i).isLt.trans_le hd) |> (fun h => (congrArg binaryValue (physicalWordBits_row r x i)).trans h)
  right_inv x := by
    apply Subtype.ext
    apply bits_eq_of_colorWords
    intro i
    rw [physicalWordBits_row]
    funext k
    exact binaryValue_testBit (colorWord x.val i) k

lemma boundedWordBits_action {n r d : ℕ} (x : BoundedWordBits n r d) (g : Equiv.Perm (Fin n)) (i : Fin n) :
    binaryValue (colorWord (wordBitsAction g x.val) i) < d := by
  rw [colorWord_action]
  exact x.property (g.symm i)

lemma boundedWordBits_sorted {n r d : ℕ} (x : BoundedWordBits n r d) (i : Fin n) :
    binaryValue (colorWord (wordSortedEncoding x.val) i) < d := by
  rw [wordSortedEncoding_row]
  exact x.property (wordSortPermutation x.val i)

abbrev SortedBoundedWordBits (n r d : ℕ) := {x : BoundedWordBits n r d // wordSortedEncoding x.val=x.val}

def sortedBoundedWord {n r d : ℕ} (x : BoundedWordBits n r d) : SortedBoundedWordBits n r d :=
  ⟨⟨wordSortedEncoding x.val,boundedWordBits_sorted x⟩,wordSortedEncoding_idempotent x.val⟩

def sortedBoundedOrbitMap {n r d : ℕ} (z : SortedBoundedWordBits n r d×Equiv.Perm (Fin n)) : BoundedWordBits n r d :=
  ⟨wordBitsAction z.2 z.1.val.val,boundedWordBits_action z.1.val z.2⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BoundedWordBits
-- END Solutions.BoundedWordBits

-- BEGIN Solutions.BoundedWordBitProperties
section p2mFlat_Solutions_BoundedWordBitProperties

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms

lemma physicalWordBits_monotone {n r d : ℕ} (hd : d ≤ 2^r) (x : Word n d) (hx : Monotone x) :
    Monotone (wordStableLabel (physicalWordBits r x)) := by
  intro i j hij
  change binaryValue (colorWord (physicalWordBits r x) i) ≤ binaryValue (colorWord (physicalWordBits r x) j)
  rw [physicalWordBits_row,physicalWordBits_row,constantWord_value ((x i).isLt.trans_le hd),
    constantWord_value ((x j).isLt.trans_le hd)]
  exact hx hij

lemma physicalWordBits_sorted {n r d : ℕ} (hd : d ≤ 2^r) (x : Word n d) (hx : Monotone x) :
    wordSortedEncoding (physicalWordBits r x)=physicalWordBits r x :=
  wordSortedEncoding_eq_self_of_monotone _ (physicalWordBits_monotone hd x hx)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BoundedWordBitProperties
-- END Solutions.BoundedWordBitProperties


-- BEGIN Solutions.WordCosetFibers
section p2mFlat_Solutions_WordCosetFibers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev WordCosetFiber {n r : ℕ} (beta y : Bits (n*r)) :=
  {g : Equiv.Perm (Fin n) // wordBitsAction g beta=y}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetFibers
-- END Solutions.WordCosetFibers

-- BEGIN Solutions.WordCosetFiberTarget
section p2mFlat_Solutions_WordCosetFiberTarget

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetFiberTargetEquiv {n r : ℕ} (beta y : Bits (n*r)) (r₀ : Equiv.Perm (Fin n))
    (he : wordBitsAction r₀ beta=y) : ColorStabilizer (colorWord beta) ≃ WordCosetFiber beta y where
  toFun h := ⟨r₀*h.val,by rw [wordBitsAction_mul,(wordBitsAction_fixed_iff h.val beta).mpr h.property];exact he⟩
  invFun g := ⟨r₀⁻¹*g.val,(wordBitsAction_fixed_iff (r₀⁻¹*g.val) beta).mp (by
    rw [wordBitsAction_mul,g.property,← he,← wordBitsAction_mul,inv_mul_cancel,wordBitsAction_one])⟩
  left_inv h := by apply Subtype.ext;simp only [inv_mul_cancel_left]
  right_inv g := by apply Subtype.ext;simp only [mul_inv_cancel_left]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetFiberTarget
-- END Solutions.WordCosetFiberTarget

-- BEGIN Solutions.BoundedWordFibers
section p2mFlat_Solutions_BoundedWordFibers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma sortedBoundedOrbitMap_label_raw {n r d : ℕ} (x : BoundedWordBits n r d)
    (z : SortedBoundedWordBits n r d×Equiv.Perm (Fin n)) (he : sortedBoundedOrbitMap z=x) :
    z.1.val.val=wordSortedEncoding x.val := by
  have h := congrArg (fun b : BoundedWordBits n r d => wordSortedEncoding b.val) he
  change wordSortedEncoding (wordBitsAction z.2 z.1.val.val)=wordSortedEncoding x.val at h
  rwa [wordSortedEncoding_action,z.1.property] at h

def sortedBoundedWordFiberEquiv {n r d : ℕ} (x : BoundedWordBits n r d) :
    {z : SortedBoundedWordBits n r d×Equiv.Perm (Fin n) // sortedBoundedOrbitMap z=x} ≃
      WordCosetFiber (wordSortedEncoding x.val) x.val where
  toFun z := ⟨z.val.2,by
    rw [← sortedBoundedOrbitMap_label_raw x z.val z.property]
    exact congrArg Subtype.val z.property⟩
  invFun g := ⟨(sortedBoundedWord x,g.val),Subtype.ext g.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact (sortedBoundedOrbitMap_label_raw x z.val z.property).symm
    · rfl
  right_inv g := by apply Subtype.ext;rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BoundedWordFibers
-- END Solutions.BoundedWordFibers

-- BEGIN Solutions.WordCosetStabilizerAction
section p2mFlat_Solutions_WordCosetStabilizerAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetStabilizerUnitary (n r : ℕ) (hn : 0 < n) : Matrix.unitaryGroup (Bits (wordCosetWidth n r (qubits n+1))) ℂ :=
  liftWireUnitary (wordCosetStabilizerSelection n r (qubits n+1)) (stabilizerPrefixUnitary n r hn n le_rfl)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetStabilizerAction
-- END Solutions.WordCosetStabilizerAction

-- BEGIN Solutions.FiniteComputedXor
section p2mFlat_Solutions_FiniteComputedXor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def finiteComputedXorMap {W : Type} {a b : ℕ} (input : Fin a → W)
    (target : W → Option (Fin b)) (f : Bits a → Bits b) (x : W → Bool) : W → Bool :=
  fun w => match target w with
    | none => x w
    | some j => Bool.xor (x w) (f (fun k => x (input k)) j)

def finiteComputedXorPermutation {W : Type} [Fintype W] {a b : ℕ}
    (input : Fin a → W) (target : W → Option (Fin b)) (f : Bits a → Bits b)
    (hd : ∀ k,target (input k)=none) : Bits (Fintype.card W) ≃ Bits (Fintype.card W) :=
  computedXorWirePermutation (fun k => Fintype.equivFin W (input k))
    (fun i => target ((Fintype.equivFin W).symm i)) f (by intro k;simpa using hd k)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteComputedXor
-- END Solutions.FiniteComputedXor

-- BEGIN Solutions.PermutationArrayInverse
section p2mFlat_Solutions_PermutationArrayInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def permutationArrayInverseBit {n q : ℕ} (x : Bits (n*q)) (i : Fin n) (k : Fin q) : Bool :=
  ∑ j : Fin n,bitsEqual (colorWord x j) (constantWord q i.val)*Nat.testBit j.val k.val

def permutationArrayInverse {n q : ℕ} (x : Bits (n*q)) : Bits (n*q) := fun p =>
  permutationArrayInverseBit x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

def permutationArrayInverseCost (n q : ℕ) : ℕ := n*q*(n*(2*q+11)+3)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationArrayInverse
-- END Solutions.PermutationArrayInverse

-- BEGIN Solutions.ArrayWordLookup
section p2mFlat_Solutions_ArrayWordLookup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def arrayWordLookup {n r q : ℕ} (z : Bits (n*r+n*q)) : Bits (n*r) := fun p =>
  lookupWord (fun a : Fin n×Fin r => z ((finProdFinEquiv a).castAdd (n*q)))
    (fun k : Fin q => z ((finProdFinEquiv ((finProdFinEquiv.symm p).1,k)).natAdd (n*r)))
    (finProdFinEquiv.symm p).2

def arrayWordLookupCost (n r q : ℕ) : ℕ := n*r*(r*(n*(2*q+14)+3))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ArrayWordLookup
-- END Solutions.ArrayWordLookup

-- BEGIN Solutions.BitBlockParts
section p2mFlat_Solutions_BitBlockParts

set_option autoImplicit false
namespace RandomDimReduction.Channel
open BooleanPrograms

def firstBits (a b : ℕ) (x : Bits (a+b)) : Bits a := fun i => x (i.castAdd b)
def lastBits (a b : ℕ) (x : Bits (a+b)) : Bits b := fun i => x (i.natAdd a)

end RandomDimReduction.Channel
end p2mFlat_Solutions_BitBlockParts
-- END Solutions.BitBlockParts

-- BEGIN Solutions.WordPermutationRecovery
section p2mFlat_Solutions_WordPermutationRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def permutationArrayLeftDivide {n q : ℕ} (z : Bits (n*q+n*q)) : Bits (n*q) :=
  permutationArrayProduct (Fin.addCases (permutationArrayInverse (firstBits (n*q) (n*q) z)) (lastBits (n*q) (n*q) z))

def wordPermutationAction {n r q : ℕ} (z : Bits (n*r+n*q)) : Bits (n*r) :=
  arrayWordLookup (Fin.addCases (firstBits (n*r) (n*q) z) (permutationArrayInverse (lastBits (n*r) (n*q) z)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordPermutationRecovery
-- END Solutions.WordPermutationRecovery

-- BEGIN Solutions.WordCosetOracles
section p2mFlat_Solutions_WordCosetOracles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] Fin.natAdd_eq_addNat

def cosetSortTarget {n r q : ℕ} : WordCosetWire n r q → Option (Fin (n*r+n*q))
  | .inr (.inl i) => some (i.natAdd (n*r))
  | .inr (.inr (.inl i)) => some (i.castAdd (n*q))
  | _ => none

def cosetGroupTarget {n r q : ℕ} : WordCosetWire n r q → Option (Fin (n*q))
  | .inr (.inr (.inr (.inl i))) => some i
  | _ => none

def cosetTempTarget {n r q : ℕ} : WordCosetWire n r q → Option (Fin (n*q))
  | .inr (.inr (.inr (.inr (.inr i)))) => some i
  | _ => none

def cosetCanonicalTarget {n r q : ℕ} : WordCosetWire n r q → Option (Fin (n*q))
  | .inr (.inl i) => some i
  | _ => none

def cosetRawTarget {n r q : ℕ} : WordCosetWire n r q → Option (Fin (n*r))
  | .inl i => some i
  | _ => none

def cosetProductInput {n r q : ℕ} : Fin (n*q+n*q) → WordCosetWire n r q :=
  Fin.addCases cosetCanonicalWire cosetGroupWire

def cosetDivideInput {n r q : ℕ} : Fin (n*q+n*q) → WordCosetWire n r q :=
  Fin.addCases cosetCanonicalWire cosetTempWire

def cosetActionInput {n r q : ℕ} : Fin (n*r+n*q) → WordCosetWire n r q :=
  Fin.addCases cosetSortedWire cosetGroupWire

lemma cosetSort_disjoint {n r q : ℕ} (i : Fin (n*r)) :
    cosetSortTarget (cosetRawWire (n:=n) (r:=r) (q:=q) i)=none := rfl
lemma cosetProduct_disjoint {n r q : ℕ} (i : Fin (n*q+n*q)) :
    cosetTempTarget (cosetProductInput (n:=n) (r:=r) (q:=q) i)=none := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [cosetProductInput,cosetCanonicalWire,cosetGroupWire,cosetTempTarget]
lemma cosetDivide_disjoint {n r q : ℕ} (i : Fin (n*q+n*q)) :
    cosetGroupTarget (cosetDivideInput (n:=n) (r:=r) (q:=q) i)=none := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [cosetDivideInput,cosetCanonicalWire,cosetTempWire,cosetGroupTarget]
lemma cosetCanonical_disjoint {n r q : ℕ} (i : Fin (n*r+n*q)) :
    cosetCanonicalTarget (cosetActionInput (n:=n) (r:=r) (q:=q) i)=none := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [cosetActionInput,cosetSortedWire,cosetGroupWire,cosetCanonicalTarget]
lemma cosetRaw_disjoint {n r q : ℕ} (i : Fin (n*r+n*q)) :
    cosetRawTarget (cosetActionInput (n:=n) (r:=r) (q:=q) i)=none := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [cosetActionInput,cosetSortedWire,cosetGroupWire,cosetRawTarget]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetOracles
-- END Solutions.WordCosetOracles

-- BEGIN Solutions.WordCosetOracleFunctions
section p2mFlat_Solutions_WordCosetOracleFunctions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetSort {n r q : ℕ} (x : Bits (n*r)) : Bits (n*r+n*q) :=
  Fin.addCases (wordSortedEncoding x) (wordSortPermutationEncoding q x)

def wordCosetRecoverCanonical {n r q : ℕ} (z : Bits (n*r+n*q)) : Bits (n*q) :=
  wordSortPermutationEncoding q (wordPermutationAction z)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetOracleFunctions
-- END Solutions.WordCosetOracleFunctions

-- BEGIN Solutions.WordCosetOracleActions
section p2mFlat_Solutions_WordCosetOracleActions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] Fin.natAdd_eq_addNat BooleanPrograms.bool_false BooleanPrograms.bool_true

def wordCosetSortPermutation (n r q : ℕ) :=
  finiteComputedXorPermutation (@cosetRawWire n r q) cosetSortTarget wordCosetSort cosetSort_disjoint

def wordCosetProductPermutation (n r q : ℕ) :=
  finiteComputedXorPermutation (@cosetProductInput n r q) cosetTempTarget permutationArrayProduct cosetProduct_disjoint

def wordCosetDividePermutation (n r q : ℕ) :=
  finiteComputedXorPermutation (@cosetDivideInput n r q) cosetGroupTarget permutationArrayLeftDivide cosetDivide_disjoint

def wordCosetCanonicalPermutation (n r q : ℕ) :=
  finiteComputedXorPermutation (@cosetActionInput n r q) cosetCanonicalTarget wordCosetRecoverCanonical cosetCanonical_disjoint

def wordCosetRawPermutation (n r q : ℕ) :=
  finiteComputedXorPermutation (@cosetActionInput n r q) cosetRawTarget wordPermutationAction cosetRaw_disjoint

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetOracleActions
-- END Solutions.WordCosetOracleActions

-- BEGIN Solutions.WordCosetSwap
section p2mFlat_Solutions_WordCosetSwap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetSwapWire {n r q : ℕ} : WordCosetWire n r q → WordCosetWire n r q
  | .inr (.inr (.inr (.inl i))) => cosetTempWire i
  | .inr (.inr (.inr (.inr (.inr i)))) => cosetGroupWire i
  | w => w

lemma wordCosetSwapWire_involutive (n r q : ℕ) : Function.Involutive (@wordCosetSwapWire n r q) := by
  intro w
  rcases w with i|(i|(i|(i|(i|i)))) <;> rfl

def wordCosetSwapBits (n r q : ℕ) (x : Bits (wordCosetWidth n r q)) : Bits (wordCosetWidth n r q) :=
  fun i => x (Fintype.equivFin _ (wordCosetSwapWire ((Fintype.equivFin _).symm i)))

lemma wordCosetSwapBits_involutive (n r q : ℕ) : Function.Involutive (wordCosetSwapBits n r q) := by
  intro x
  funext i
  simp only [wordCosetSwapBits,Equiv.symm_apply_apply]
  rw [wordCosetSwapWire_involutive n r q]
  exact congrArg x ((Fintype.equivFin _).apply_symm_apply i)

def wordCosetSwapPermutation (n r q : ℕ) : Bits (wordCosetWidth n r q) ≃ Bits (wordCosetWidth n r q) :=
  (wordCosetSwapBits_involutive n r q).toPerm _

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetSwap
-- END Solutions.WordCosetSwap

-- BEGIN Solutions.WordCosetCleanup
section p2mFlat_Solutions_WordCosetCleanup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetCleanupPermutation (n r q : ℕ) : Bits (wordCosetWidth n r q) ≃ Bits (wordCosetWidth n r q) :=
  ((((wordCosetProductPermutation n r q).trans (wordCosetDividePermutation n r q)).trans
    (wordCosetSwapPermutation n r q)).trans (wordCosetCanonicalPermutation n r q)).trans (wordCosetRawPermutation n r q)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetCleanup
-- END Solutions.WordCosetCleanup

-- BEGIN Solutions.WordCosetUnitary
section p2mFlat_Solutions_WordCosetUnitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetUnitary (n r : ℕ) (hn : 0 < n) : Matrix.unitaryGroup (Bits (wordCosetWidth n r (qubits n+1))) ℂ :=
  basisPermutationUnitary (wordCosetCleanupPermutation n r (qubits n+1))*
    wordCosetStabilizerUnitary n r hn*basisPermutationUnitary (wordCosetSortPermutation n r (qubits n+1))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetUnitary
-- END Solutions.WordCosetUnitary

-- BEGIN Solutions.CanonicalWordFibers
section p2mFlat_Solutions_CanonicalWordFibers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev SortedBitWords (n r : ℕ) := {beta : Bits (n*r) // wordSortedEncoding beta=beta}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CanonicalWordFibers
-- END Solutions.CanonicalWordFibers

-- BEGIN Solutions.WordCosetEmbeddings
section p2mFlat_Solutions_WordCosetEmbeddings

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma wordCosetBits_raw {n r q : ℕ} (y beta : Bits (n*r)) (R g tmp : Bits (n*q))
    (work : FourierWorkIndex n q → Bool) (i : Fin (n*r)) :
    wordCosetBits y R beta g work tmp (Fintype.equivFin _ (cosetRawWire i))=y i := by
  simp only [wordCosetBits,finiteWireEncoding,Equiv.coe_fn_mk,Equiv.symm_apply_apply,cosetRawWire,wordCosetPack,Sum.elim_inl]

lemma wordCosetBits_sorted {n r q : ℕ} (y beta : Bits (n*r)) (R g tmp : Bits (n*q))
    (work : FourierWorkIndex n q → Bool) (i : Fin (n*r)) :
    wordCosetBits y R beta g work tmp (Fintype.equivFin _ (cosetSortedWire i))=beta i := by
  simp only [wordCosetBits,finiteWireEncoding,Equiv.coe_fn_mk,Equiv.symm_apply_apply,cosetSortedWire,wordCosetPack,Sum.elim_inl,Sum.elim_inr]

lemma wordCosetBits_group {n r q : ℕ} (y beta : Bits (n*r)) (R g tmp : Bits (n*q))
    (work : FourierWorkIndex n q → Bool) (i : Fin (n*q)) :
    wordCosetBits y R beta g work tmp (Fintype.equivFin _ (cosetGroupWire i))=g i := by
  simp only [wordCosetBits,finiteWireEncoding,Equiv.coe_fn_mk,Equiv.symm_apply_apply,cosetGroupWire,wordCosetPack,Sum.elim_inl,Sum.elim_inr]

def wordCosetRawEmbedding (n r q : ℕ) : Bits (n*r) ↪ Bits (wordCosetWidth n r q) where
  toFun y := wordCosetBits y (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
  inj' := by
    intro x y he
    funext i
    have h := congrFun he (Fintype.equivFin _ (cosetRawWire i))
    simpa only [wordCosetBits_raw] using h

def wordCosetGroupEmbedding (n r q : ℕ) (hq : n ≤ 2^q) :
    (SortedBitWords n r×Equiv.Perm (Fin n)) ↪ Bits (wordCosetWidth n r q) where
  toFun z := wordCosetBits (fun _ => false) (fun _ => false) z.1.val (groupBinaryEncoding n q hq z.2) (fun _ => false) (fun _ => false)
  inj' := by
    intro x y he
    have hb : x.1.val=y.1.val := by
      funext i
      have h := congrFun he (Fintype.equivFin _ (cosetSortedWire i))
      simpa only [wordCosetBits_sorted] using h
    have hg : groupBinaryEncoding n q hq x.2=groupBinaryEncoding n q hq y.2 := by
      funext i
      have h := congrFun he (Fintype.equivFin _ (cosetGroupWire i))
      simpa only [wordCosetBits_group] using h
    exact Prod.ext (Subtype.ext hb) ((groupBinaryEncoding n q hq).injective hg)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetEmbeddings
-- END Solutions.WordCosetEmbeddings


-- BEGIN Solutions.FiniteFiberIsometry
section p2mFlat_Solutions_FiniteFiberIsometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Uniform coherent lifting along the fibers of a finite surjection. -/
def fiberCard {G X : Type} [Fintype G] (pi : G → X) (x : X) : ℕ :=
  (Finset.univ.filter (fun g=>pi g=x)).card

def fiberIsometry {G X : Type} [Fintype G] (pi : G → X) : Matrix G X ℂ :=
  fun g x=>if pi g=x then (Real.sqrt (fiberCard pi x : ℝ):ℂ)⁻¹ else 0

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteFiberIsometry
-- END Solutions.FiniteFiberIsometry


-- BEGIN Solutions.BoundedCosetRealization
section p2mFlat_Solutions_BoundedCosetRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def boundedCosetRawEmbedding (n r d q : ℕ) : BoundedWordBits n r d ↪ Bits (wordCosetWidth n r q) where
  toFun x := wordCosetRawEmbedding n r q x.val
  inj' := by
    intro x y he
    exact Subtype.ext ((wordCosetRawEmbedding n r q).injective he)

def boundedCosetGroupEmbedding (n r d q : ℕ) (hq : n ≤ 2^q) :
    (SortedBoundedWordBits n r d×Equiv.Perm (Fin n)) ↪ Bits (wordCosetWidth n r q) where
  toFun z := wordCosetGroupEmbedding n r q hq (⟨z.1.val.val,z.1.property⟩,z.2)
  inj' := by
    intro x y he
    have h := (wordCosetGroupEmbedding n r q hq).injective he
    have hb := congrArg (fun z : SortedBitWords n r×Equiv.Perm (Fin n) => z.1.val) h
    exact Prod.ext (Subtype.ext (Subtype.ext hb)) (congrArg (fun z : SortedBitWords n r×Equiv.Perm (Fin n) => z.2) h)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BoundedCosetRealization
-- END Solutions.BoundedCosetRealization

-- BEGIN Solutions.StripChainPositionColors
section p2mFlat_Solutions_StripChainPositionColors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The sorted word of strip labels, in increasing box-position order. -/
def stripChainPositionColor : {nu : YoungDiagram} → HorizontalStripChain nu → Fin nu.cells.card → ℕ
  | _,.empty,i=>Fin.elim0 i
  | _,.snoc (lam:=lam) p _ _,i=>
    if hi : i.val < lam.cells.card then stripChainPositionColor p ⟨i.val,hi⟩ else (stripChainWeights p).length

lemma stripChainPositionColor_lt {nu : YoungDiagram} (p : HorizontalStripChain nu) (i : Fin nu.cells.card) :
    stripChainPositionColor p i < (stripChainWeights p).length := by
  induction p with
  | empty=>exact Fin.elim0 i
  | @snoc lam nu p h hs ih=>
    dsimp only [stripChainPositionColor,stripChainWeights,List.length_cons]
    split_ifs with hi
    · exact (ih ⟨i.val,hi⟩).trans (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _

lemma stripChainPositionColor_monotone {nu : YoungDiagram} (p : HorizontalStripChain nu) :
    Monotone (stripChainPositionColor p) := by
  induction p with
  | empty=>intro i;exact Fin.elim0 i
  | @snoc lam nu p h hs ih=>
    intro i j hij
    dsimp only [stripChainPositionColor]
    split_ifs with hi hj
    · exact ih (show (⟨i.val,hi⟩ : Fin lam.cells.card) ≤ ⟨j.val,hj⟩ from hij)
    · exact (stripChainPositionColor_lt p ⟨i.val,hi⟩).le
    · have hij' : i.val ≤ j.val:=hij
      omega
    · exact le_rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripChainPositionColors
-- END Solutions.StripChainPositionColors



-- BEGIN Solutions.SemistandardRelabel
section p2mFlat_Solutions_SemistandardRelabel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma boundedSemistandardCells_row {nu : YoungDiagram} {d : ℕ}
    (T : BoundedSemistandard nu d) (a b : nu.cells)
    (hr : a.val.1=b.val.1) (hc : a.val.2 < b.val.2) :
    boundedSemistandardCells T a ≤ boundedSemistandardCells T b := by
  change T.val a.val.1 a.val.2 ≤ T.val b.val.1 b.val.2
  rw [hr]
  exact T.val.row_weak hc b.property

lemma boundedSemistandardCells_col {nu : YoungDiagram} {d : ℕ}
    (T : BoundedSemistandard nu d) (a b : nu.cells)
    (hc : a.val.2=b.val.2) (hr : a.val.1 < b.val.1) :
    boundedSemistandardCells T a < boundedSemistandardCells T b := by
  change T.val a.val.1 a.val.2 < T.val b.val.1 b.val.2
  rw [hc]
  exact T.val.col_strict hr b.property

/-  Increasing relabelling preserves semistandard tableaux. -/
def relabelSemistandard {nu : YoungDiagram} {t d : ℕ}
    (e : Fin t ↪o Fin d) (T : BoundedSemistandard nu t) : BoundedSemistandard nu d :=
  semistandardOfCells nu d (fun c=>e (boundedSemistandardCells T c))
    (fun a b hr hc=>e.monotone (boundedSemistandardCells_row T a b hr hc))
    (fun a b hc hr=>e.strictMono (boundedSemistandardCells_col T a b hc hr))

lemma relabelSemistandard_cells {nu : YoungDiagram} {t d : ℕ}
    (e : Fin t ↪o Fin d) (T : BoundedSemistandard nu t) :
    boundedSemistandardCells (relabelSemistandard e T)=e ∘ boundedSemistandardCells T :=
  semistandardOfCells_cells _ _ _ _ _

def semistandardAlphabet {nu : YoungDiagram} {d : ℕ} (T : BoundedSemistandard nu d) : Finset (Fin d) :=
  Finset.univ.image (boundedSemistandardCells T)

lemma semistandard_cell_mem_alphabet {nu : YoungDiagram} {d : ℕ}
    (T : BoundedSemistandard nu d) (c : nu.cells) :
    boundedSemistandardCells T c ∈ semistandardAlphabet T :=
  Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩

def semistandardRankCells {nu : YoungDiagram} {d : ℕ} (T : BoundedSemistandard nu d) :
    nu.cells → Fin (semistandardAlphabet T).card := fun c=>
  ((semistandardAlphabet T).orderIsoOfFin rfl).symm
    ⟨boundedSemistandardCells T c,semistandard_cell_mem_alphabet T c⟩

lemma semistandardRankCells_surjective {nu : YoungDiagram} {d : ℕ}
    (T : BoundedSemistandard nu d) : Function.Surjective (semistandardRankCells T) := by
  intro j
  let v:=((semistandardAlphabet T).orderIsoOfFin rfl) j
  obtain ⟨c,hc,he⟩:=Finset.mem_image.mp v.property
  refine ⟨c,?_⟩
  have hv : (⟨boundedSemistandardCells T c,semistandard_cell_mem_alphabet T c⟩ : semistandardAlphabet T)=v := Subtype.ext he
  simp only [semistandardRankCells,hv,v,OrderIso.symm_apply_apply]

lemma semistandardRankCells_row {nu : YoungDiagram} {d : ℕ}
    (T : BoundedSemistandard nu d) (a b : nu.cells)
    (hr : a.val.1=b.val.1) (hc : a.val.2 < b.val.2) :
    semistandardRankCells T a ≤ semistandardRankCells T b :=
  ((semistandardAlphabet T).orderIsoOfFin rfl).symm.monotone
    (boundedSemistandardCells_row T a b hr hc)

lemma semistandardRankCells_col {nu : YoungDiagram} {d : ℕ}
    (T : BoundedSemistandard nu d) (a b : nu.cells)
    (hc : a.val.2=b.val.2) (hr : a.val.1 < b.val.1) :
    semistandardRankCells T a < semistandardRankCells T b :=
  ((semistandardAlphabet T).orderIsoOfFin rfl).symm.strictMono
    (boundedSemistandardCells_col T a b hc hr)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SemistandardRelabel
-- END Solutions.SemistandardRelabel

-- BEGIN Solutions.StripChainPeeling
section p2mFlat_Solutions_StripChainPeeling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Deleting the last box either shortens the last strip or removes its
last remaining box. This operation describes the reverse GT path. -/
inductive StripChainPeel : {mu nu : YoungDiagram} → HorizontalStripChain nu → HorizontalStripChain mu → Prop
  | shorten {lam mu nu : YoungDiagram} (p : HorizontalStripChain lam)
      (hnu : OAI.Saxl.HorizontalStrip lam nu) (hsnu : lam.cells.card < nu.cells.card)
      (hmu : OAI.Saxl.HorizontalStrip lam mu) (hsmu : lam.cells.card < mu.cells.card) :
      StripChainPeel (.snoc p hnu hsnu) (.snoc p hmu hsmu)
  | finish {lam nu : YoungDiagram} (p : HorizontalStripChain lam)
      (h : OAI.Saxl.HorizontalStrip lam nu) (hs : lam.cells.card < nu.cells.card) :
      StripChainPeel (.snoc p h hs) p

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripChainPeeling
-- END Solutions.StripChainPeeling

-- BEGIN Solutions.StripChainBaseShapes
section p2mFlat_Solutions_StripChainBaseShapes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

/-  For each box position, the fixed diagram at the start of its strip. -/
def stripChainBase : {nu : YoungDiagram} → HorizontalStripChain nu → Fin nu.cells.card → YoungDiagram
  | _,.empty,i=>Fin.elim0 i
  | _,.snoc (lam:=lam) p _ _,i=>
    if hi : i.val < lam.cells.card then stripChainBase p ⟨i.val,hi⟩ else lam

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripChainBaseShapes
-- END Solutions.StripChainBaseShapes

-- BEGIN Solutions.SemistandardThresholds
section p2mFlat_Solutions_SemistandardThresholds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma semistandard_cell_mono {nu : YoungDiagram} (T : SemistandardYoungTableau nu)
    (a b : ℕ×ℕ) (hab : a ≤ b) (hb : b∈nu) : T a.1 a.2 ≤ T b.1 b.2 := by
  have hm : (b.1,a.2)∈nu:=nu.up_left_mem le_rfl hab.2 hb
  exact (T.col_weak hab.1 hm).trans (T.row_weak_of_le hab.2 hb)

/-  The cells carrying labels strictly below a threshold form a Young diagram. -/
def semistandardThreshold {nu : YoungDiagram} (T : SemistandardYoungTableau nu) (t : ℕ) : YoungDiagram where
  cells:=nu.cells.filter (fun c=>T c.1 c.2 < t)
  isLowerSet:=by
    intro b a hab hb
    obtain ⟨hbν,hbt⟩:=Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨nu.isLowerSet hab hbν,(semistandard_cell_mono T a b hab hbν).trans_lt hbt⟩

lemma semistandardThreshold_mem {nu : YoungDiagram} (T : SemistandardYoungTableau nu) (t : ℕ) (c : ℕ×ℕ) :
    c∈semistandardThreshold T t ↔ c∈nu ∧ T c.1 c.2 < t :=Finset.mem_filter

lemma semistandardThreshold_le {nu : YoungDiagram} (T : SemistandardYoungTableau nu) (t : ℕ) :
    semistandardThreshold T t ≤ nu :=fun _ h=>(semistandardThreshold_mem T t _).mp h |>.1

lemma semistandardThreshold_mono {nu : YoungDiagram} (T : SemistandardYoungTableau nu) {s t : ℕ} (hst : s ≤ t) :
    semistandardThreshold T s ≤ semistandardThreshold T t := by
  intro c hc
  obtain ⟨hν,hs⟩:=(semistandardThreshold_mem T s c).mp hc
  exact (semistandardThreshold_mem T t c).mpr ⟨hν,hs.trans_le hst⟩

lemma semistandardThreshold_full {nu : YoungDiagram} (T : SemistandardYoungTableau nu) (t : ℕ)
    (hb : ∀ i j,(i,j)∈nu → T i j < t) : semistandardThreshold T t=nu := by
  apply le_antisymm (semistandardThreshold_le T t)
  intro c hc
  exact (semistandardThreshold_mem T t c).mpr ⟨hc,hb c.1 c.2 hc⟩

lemma semistandardThreshold_horizontal {nu : YoungDiagram} (T : SemistandardYoungTableau nu) (t : ℕ) :
    OAI.Saxl.HorizontalStrip (semistandardThreshold T t) (semistandardThreshold T (t+1)) := by
  refine ⟨semistandardThreshold_mono T (Nat.le_succ t),?_⟩
  intro a ha hna b hb hnb hcol
  obtain ⟨haν,hat⟩:=(semistandardThreshold_mem T (t+1) a).mp ha
  obtain ⟨hbν,hbt⟩:=(semistandardThreshold_mem T (t+1) b).mp hb
  have hat' : ¬T a.1 a.2 < t:=fun hh=>hna ((semistandardThreshold_mem T t a).mpr ⟨haν,hh⟩)
  have hbt' : ¬T b.1 b.2 < t:=fun hh=>hnb ((semistandardThreshold_mem T t b).mpr ⟨hbν,hh⟩)
  have hA : T a.1 a.2=t:=by omega
  have hB : T b.1 b.2=t:=by omega
  have hrow : a.1=b.1 := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with hab|hba
    · have hs:=T.col_strict hab hbν
      rw [← hcol] at hs hB
      omega
    · have hs:=T.col_strict hba haν
      rw [hcol] at hs hA
      omega
  exact Prod.ext hrow hcol

/-  Restrict a semistandard tableau to a lower Young subdiagram. -/
def restrictSemistandard {lam nu : YoungDiagram} (T : SemistandardYoungTableau nu) (h : lam ≤ nu) :
    SemistandardYoungTableau lam where
  entry i j:=if (i,j)∈lam then T i j else 0
  row_weak':=by
    intro i a b hab hb
    have ha : (i,a)∈lam:=lam.up_left_mem le_rfl hab.le hb
    rw [if_pos ha,if_pos hb]
    exact T.row_weak hab (h hb)
  col_strict':=by
    intro a b j hab hb
    have ha : (a,j)∈lam:=lam.up_left_mem hab.le le_rfl hb
    rw [if_pos ha,if_pos hb]
    exact T.col_strict hab (h hb)
  zeros':=by intro i j hn;exact if_neg hn

lemma restrictSemistandard_of_mem {lam nu : YoungDiagram} (T : SemistandardYoungTableau nu) (h : lam ≤ nu)
    (i j : ℕ) (hc : (i,j)∈lam) : restrictSemistandard T h i j=T i j :=if_pos hc

lemma restrictSemistandard_threshold_bound {nu : YoungDiagram} (T : SemistandardYoungTableau nu) (t : ℕ) :
    ∀ i j,(i,j)∈semistandardThreshold T t →
      restrictSemistandard T (semistandardThreshold_le T t) i j < t := by
  intro i j hc
  rw [restrictSemistandard_of_mem T _ i j hc]
  exact ((semistandardThreshold_mem T t (i,j)).mp hc).2

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SemistandardThresholds
-- END Solutions.SemistandardThresholds

-- BEGIN Solutions.StripChainTableau
section p2mFlat_Solutions_StripChainTableau

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev stripChainTableau {nu : YoungDiagram} (p : HorizontalStripChain nu) : SemistandardYoungTableau nu :=
  (stripChainBoundedTableau p).val

lemma stripChainTableau_bound {nu : YoungDiagram} (p : HorizontalStripChain nu) :
    ∀ i j,(i,j)∈nu → stripChainTableau p i j < (stripChainWeights p).length :=
  (stripChainBoundedTableau p).property

lemma stripChainTableau_snoc {lam nu : YoungDiagram} (p : HorizontalStripChain lam)
    (h : OAI.Saxl.HorizontalStrip lam nu) (hs : lam.cells.card < nu.cells.card) (i j : ℕ) :
    stripChainTableau (.snoc p h hs) i j=
      if (i,j)∈lam then stripChainTableau p i j else if (i,j)∈nu then (stripChainWeights p).length else 0 :=rfl

/-  Every label used to number the strips occurs in the resulting tableau. -/
lemma stripChainTableau_gapless {nu : YoungDiagram} (p : HorizontalStripChain nu) :
    ∀ j : ℕ,j < (stripChainWeights p).length → ∃ c : ℕ×ℕ,c∈nu ∧ stripChainTableau p c.1 c.2=j := by
  induction p with
  | empty=>intro j hj;change j < 0 at hj;omega
  | @snoc lam nu p h hs ih=>
    intro j hj
    change j < (stripChainWeights p).length+1 at hj
    by_cases hjold : j < (stripChainWeights p).length
    · obtain ⟨c,hc,he⟩:=ih j hjold
      refine ⟨c,h.1 hc,?_⟩
      rw [stripChainTableau_snoc,if_pos hc]
      exact he
    · have hjlast : j=(stripChainWeights p).length:=by omega
      have hnsub : ¬nu.cells ⊆ lam.cells:=fun hh=>Nat.not_lt_of_ge (Finset.card_le_card hh) hs
      obtain ⟨c,hc,hnot⟩:=Finset.not_subset.mp hnsub
      change (c.1,c.2)∈nu at hc
      change (c.1,c.2)∉lam at hnot
      refine ⟨c,hc,?_⟩
      rw [stripChainTableau_snoc,if_neg hnot,if_pos hc]
      exact hjlast.symm

lemma stripChainTableau_previous_shape {lam nu : YoungDiagram} (p : HorizontalStripChain lam)
    (h : OAI.Saxl.HorizontalStrip lam nu) (hs : lam.cells.card < nu.cells.card) :
    semistandardThreshold (stripChainTableau (.snoc p h hs)) (stripChainWeights p).length=lam := by
  apply le_antisymm
  · intro c hc
    obtain ⟨hcν,hct⟩:=(semistandardThreshold_mem _ _ c).mp hc
    by_contra hnot
    rw [stripChainTableau_snoc,if_neg hnot,if_pos hcν] at hct
    exact (lt_irrefl _) hct
  · intro c hc
    apply (semistandardThreshold_mem _ _ c).mpr
    refine ⟨h.1 hc,?_⟩
    rw [stripChainTableau_snoc,if_pos hc]
    exact stripChainTableau_bound p c.1 c.2 hc

lemma restrict_extendHorizontalStripTableau {lam nu : YoungDiagram} (T : SemistandardYoungTableau lam)
    (t : ℕ) (hb : ∀ i j,(i,j)∈lam → T i j < t) (h : OAI.Saxl.HorizontalStrip lam nu) :
    restrictSemistandard (extendHorizontalStripTableau T t hb h) h.1=T := by
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i,j)∈lam
  · rw [restrictSemistandard_of_mem _ h.1 i j hc,extendHorizontalStripTableau_old T t hb h i j hc]
  · rw [SemistandardYoungTableau.zeros _ hc,SemistandardYoungTableau.zeros T hc]

lemma stripChainTableau_restrict_snoc {lam nu : YoungDiagram} (p : HorizontalStripChain lam)
    (h : OAI.Saxl.HorizontalStrip lam nu) (hs : lam.cells.card < nu.cells.card) :
    restrictSemistandard (stripChainTableau (.snoc p h hs)) h.1=stripChainTableau p :=
  restrict_extendHorizontalStripTableau (stripChainTableau p) (stripChainWeights p).length (stripChainTableau_bound p) h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripChainTableau
-- END Solutions.StripChainTableau


-- BEGIN Solutions.SemistandardRelabelThreshold
section p2mFlat_Solutions_SemistandardRelabelThreshold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def stripPhysicalColor {nu : YoungDiagram} {d : ℕ} (p : HorizontalStripChain nu)
    (e : Fin (stripChainWeights p).length ↪o Fin d) (i : Fin nu.cells.card) : Fin d :=
  e ⟨stripChainPositionColor p i,stripChainPositionColor_lt p i⟩

lemma stripPhysicalColor_monotone {nu : YoungDiagram} {d : ℕ} (p : HorizontalStripChain nu)
    (e : Fin (stripChainWeights p).length ↪o Fin d) : Monotone (stripPhysicalColor p e) := by
  intro i j hij
  apply e.monotone
  exact stripChainPositionColor_monotone p hij

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SemistandardRelabelThreshold
-- END Solutions.SemistandardRelabelThreshold

-- BEGIN Solutions.GaplessTableauChains
section p2mFlat_Solutions_GaplessTableauChains

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A bounded semistandard tableau in which each alphabet label occurs. -/
structure GaplessSemistandard (nu : YoungDiagram) (t : ℕ) where
  tableau : SemistandardYoungTableau nu
  bound : ∀ i j,(i,j)∈nu → tableau i j < t
  gapless : ∀ j : ℕ,j < t → ∃ c : ℕ×ℕ,c∈nu ∧ tableau c.1 c.2=j

lemma GaplessSemistandard.ext {nu : YoungDiagram} {t : ℕ} (T U : GaplessSemistandard nu t)
    (h : T.tableau=U.tableau) : T=U := by
  cases T
  cases U
  cases h
  rfl

lemma gaplessSemistandard_zero_shape {nu : YoungDiagram} (T : GaplessSemistandard nu 0) : nu=⊥ := by
  apply YoungDiagram.ext
  rw [YoungDiagram.cells_bot]
  apply Finset.eq_empty_of_forall_notMem
  intro c hc
  exact Nat.not_lt_zero _ (T.bound c.1 c.2 hc)

lemma gaplessLastHorizontal {nu : YoungDiagram} {t : ℕ} (T : GaplessSemistandard nu (t+1)) :
    OAI.Saxl.HorizontalStrip (semistandardThreshold T.tableau t) nu := by
  have hf:=semistandardThreshold_full T.tableau (t+1) T.bound
  simpa only [hf] using semistandardThreshold_horizontal T.tableau t

lemma gaplessLastStrict {nu : YoungDiagram} {t : ℕ} (T : GaplessSemistandard nu (t+1)) :
    (semistandardThreshold T.tableau t).cells.card < nu.cells.card := by
  have hle:=semistandardThreshold_le T.tableau t
  obtain ⟨c,hc,he⟩:=T.gapless t (Nat.lt_succ_self t)
  have hnot : c∉semistandardThreshold T.tableau t := by
    intro hh
    have hv:=((semistandardThreshold_mem T.tableau t c).mp hh).2
    rw [he] at hv
    exact (lt_irrefl _) hv
  by_contra hh
  have heq : (semistandardThreshold T.tableau t).cells=nu.cells :=
    Finset.eq_of_subset_of_card_le hle (by omega)
  exact hnot ((congrArg (fun s : Finset (ℕ×ℕ)=>c∈s) heq).mpr hc)

def gaplessStripPrefix {nu : YoungDiagram} {t : ℕ} (T : GaplessSemistandard nu (t+1)) :
    GaplessSemistandard (semistandardThreshold T.tableau t) t where
  tableau:=restrictSemistandard T.tableau (semistandardThreshold_le T.tableau t)
  bound:=restrictSemistandard_threshold_bound T.tableau t
  gapless:=by
    intro j hj
    obtain ⟨c,hc,he⟩:=T.gapless j (hj.trans (Nat.lt_succ_self t))
    have hmem : c∈semistandardThreshold T.tableau t :=
      (semistandardThreshold_mem T.tableau t c).mpr ⟨hc,by rw [he];exact hj⟩
    refine ⟨c,hmem,?_⟩
    rw [restrictSemistandard_of_mem T.tableau _ c.1 c.2 hmem]
    exact he

/-  Recover the horizontal-strip path by removing the largest used label. -/
def gaplessTableauChain : (t : ℕ) → {nu : YoungDiagram} → GaplessSemistandard nu t → HorizontalStripChain nu
  | 0,_,T=>(gaplessSemistandard_zero_shape T).symm ▸ HorizontalStripChain.empty
  | t+1,_,T=>HorizontalStripChain.snoc (gaplessTableauChain t (gaplessStripPrefix T))
      (gaplessLastHorizontal T) (gaplessLastStrict T)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GaplessTableauChains
-- END Solutions.GaplessTableauChains

-- BEGIN Solutions.GaplessChainCorrectness
section p2mFlat_Solutions_GaplessChainCorrectness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Removing labels and then adding the strips recovers the tableau, with
exactly one nonempty strip for each used label. -/
lemma gaplessTableauChain_correct (t : ℕ) {nu : YoungDiagram} (T : GaplessSemistandard nu t) :
    (stripChainWeights (gaplessTableauChain t T)).length=t ∧
      stripChainTableau (gaplessTableauChain t T)=T.tableau := by
  induction t generalizing nu with
  | zero=>
    have hnu:=gaplessSemistandard_zero_shape T
    subst nu
    have hc : gaplessTableauChain 0 T=HorizontalStripChain.empty :=rfl
    rw [hc]
    refine ⟨rfl,?_⟩
    apply SemistandardYoungTableau.ext
    intro i j
    rw [SemistandardYoungTableau.zeros _ (YoungDiagram.notMem_bot _),
      SemistandardYoungTableau.zeros _ (YoungDiagram.notMem_bot _)]
  | succ t ih=>
    let prev:=gaplessStripPrefix T
    let p:=gaplessTableauChain t prev
    have hprevL : (stripChainWeights p).length=t:=(ih prev).1
    have hprevT : stripChainTableau p=restrictSemistandard T.tableau (semistandardThreshold_le T.tableau t):=(ih prev).2
    change (stripChainWeights (.snoc p (gaplessLastHorizontal T) (gaplessLastStrict T))).length=t+1 ∧
      stripChainTableau (.snoc p (gaplessLastHorizontal T) (gaplessLastStrict T))=T.tableau
    constructor
    · change (stripChainWeights p).length+1=t+1
      rw [hprevL]
    · apply SemistandardYoungTableau.ext
      intro i j
      rw [stripChainTableau_snoc,hprevL,hprevT]
      by_cases hnu : (i,j)∈nu
      · by_cases hprev : (i,j)∈semistandardThreshold T.tableau t
        · rw [if_pos hprev,restrictSemistandard_of_mem T.tableau _ i j hprev]
        · rw [if_neg hprev,if_pos hnu]
          have hlt:=T.bound i j hnu
          have hnlt : ¬T.tableau i j < t:=fun hh=>hprev ((semistandardThreshold_mem T.tableau t (i,j)).mpr ⟨hnu,hh⟩)
          omega
      · have hprev : (i,j)∉semistandardThreshold T.tableau t:=fun hh=>hnu (semistandardThreshold_le T.tableau t hh)
        rw [if_neg hprev,if_neg hnu,SemistandardYoungTableau.zeros T.tableau hnu]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GaplessChainCorrectness
-- END Solutions.GaplessChainCorrectness

-- BEGIN Solutions.StripChainTableauInjective
section p2mFlat_Solutions_StripChainTableauInjective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The semistandard tableau uniquely determines a horizontal-strip path. -/
lemma stripChainTableau_injective_same_length {nu : YoungDiagram} (p q : HorizontalStripChain nu)
    (hL : (stripChainWeights p).length=(stripChainWeights q).length)
    (hT : stripChainTableau p=stripChainTableau q) : p=q := by
  induction p with
  | empty=>
    cases q with
    | empty=>rfl
    | snoc q h hs=>change 0=(stripChainWeights q).length+1 at hL;omega
  | @snoc lam nu p h hs ih=>
    cases q with
    | empty=>change (stripChainWeights p).length+1=0 at hL;omega
    | @snoc mu nu q hq hsq=>
      have hprevL : (stripChainWeights p).length=(stripChainWeights q).length :=by
        change (stripChainWeights p).length+1=(stripChainWeights q).length+1 at hL
        omega
      have hshape : lam=mu := by
        have hp:=stripChainTableau_previous_shape p h hs
        have hq':=stripChainTableau_previous_shape q hq hsq
        rw [hprevL,hT] at hp
        exact hp.symm.trans hq'
      subst mu
      have hprevT : stripChainTableau p=stripChainTableau q := by
        calc
          _ = restrictSemistandard (stripChainTableau (.snoc p h hs)) h.1 := (stripChainTableau_restrict_snoc p h hs).symm
          _ = restrictSemistandard (stripChainTableau (.snoc q hq hsq)) h.1 :=
            congrArg (fun T : SemistandardYoungTableau nu=>restrictSemistandard T h.1) hT
          _ = _ := stripChainTableau_restrict_snoc q hq hsq
      have hpq:=ih q hprevL hprevT
      cases hpq
      rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripChainTableauInjective
-- END Solutions.StripChainTableauInjective

-- BEGIN Solutions.GaplessChainEquivalence
section p2mFlat_Solutions_GaplessChainEquivalence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

instance gaplessSemistandardFinite (nu : YoungDiagram) (t : ℕ) : Finite (GaplessSemistandard nu t) :=
  Finite.of_injective (fun T : GaplessSemistandard nu t=>(⟨T.tableau,T.bound⟩ : BoundedSemistandard nu t))
    (fun T U he=>GaplessSemistandard.ext T U (congrArg Subtype.val he))
abbrev StripChainAtLength (nu : YoungDiagram) (t : ℕ) :=
  {p : HorizontalStripChain nu // (stripChainWeights p).length=t}

def stripChainAtLengthTableau {nu : YoungDiagram} {t : ℕ} (p : StripChainAtLength nu t) : GaplessSemistandard nu t where
  tableau:=stripChainTableau p.val
  bound:=fun i j hc=>(stripChainTableau_bound p.val i j hc).trans_eq p.property
  gapless:=fun j hj=>stripChainTableau_gapless p.val j (hj.trans_eq p.property.symm)

lemma stripChainAtLengthTableau_injective (nu : YoungDiagram) (t : ℕ) :
    Function.Injective (@stripChainAtLengthTableau nu t) := by
  intro p q he
  apply Subtype.ext
  exact stripChainTableau_injective_same_length p.val q.val (p.property.trans q.property.symm)
    (congrArg GaplessSemistandard.tableau he)

lemma stripChainAtLengthTableau_surjective (nu : YoungDiagram) (t : ℕ) :
    Function.Surjective (@stripChainAtLengthTableau nu t) := by
  intro T
  refine ⟨⟨gaplessTableauChain t T,(gaplessTableauChain_correct t T).1⟩,?_⟩
  apply GaplessSemistandard.ext
  exact (gaplessTableauChain_correct t T).2

/-  A constructive horizontal-strip path has exactly the same information
as a gapless semistandard tableau. -/
def stripChainEquivGapless (nu : YoungDiagram) (t : ℕ) : StripChainAtLength nu t ≃ GaplessSemistandard nu t :=
  Equiv.ofBijective stripChainAtLengthTableau
    ⟨stripChainAtLengthTableau_injective nu t,stripChainAtLengthTableau_surjective nu t⟩

instance stripChainAtLengthFinite (nu : YoungDiagram) (t : ℕ) : Finite (StripChainAtLength nu t) :=
  Finite.of_injective stripChainAtLengthTableau (stripChainAtLengthTableau_injective nu t)
instance stripChainAtLengthFintype (nu : YoungDiagram) (t : ℕ) : Fintype (StripChainAtLength nu t) :=Fintype.ofFinite _

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GaplessChainEquivalence
-- END Solutions.GaplessChainEquivalence



-- BEGIN Solutions.StripAlphabetWords
section p2mFlat_Solutions_StripAlphabetWords

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def stripAlphabetEmbedding {nu : YoungDiagram} {d : ℕ} (A : Finset (Fin d)) (p : StripChainAtLength nu A.card) :
    Fin (stripChainWeights p.val).length ↪o Fin d :=
  (Fin.castOrderIso p.property).toOrderEmbedding.trans (A.orderEmbOfFin rfl)

def stripAlphabetWord {nu : YoungDiagram} {d : ℕ} (A : Finset (Fin d)) (p : StripChainAtLength nu A.card) : Fin nu.cells.card → Fin d :=
  stripPhysicalColor p.val (stripAlphabetEmbedding A p)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripAlphabetWords
-- END Solutions.StripAlphabetWords




-- BEGIN Solutions.StripWordPathMatrices
section p2mFlat_Solutions_StripWordPathMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev AlphabetStripMultiplicity (nu : YoungDiagram) (d : ℕ) :=
  (A : Finset (Fin d)) × StripChainAtLength nu A.card

abbrev StripWordPaths (nu : YoungDiagram) (d : ℕ) (word : Fin nu.cells.card → Fin d) :=
  {a : AlphabetStripMultiplicity nu d // stripAlphabetWord a.1 a.2=word}

def stripWordPathMatrix {nu : YoungDiagram} {d : ℕ} (word : Fin nu.cells.card → Fin d)
    (B : ℕ) (hB : nu.cells.card ≤ B) : Matrix (SYT nu) (StripWordPaths nu d word) ℂ :=
  fun T p => stripChainVector p.val.2.val B hB T

/-  GT vectors with one fixed physical sorted word form orthonormal
multiplicity columns, even when the alphabet was initially stored explicitly. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripWordPathMatrices
-- END Solutions.StripWordPathMatrices

-- BEGIN Solutions.AlphabetStripMatrices
section p2mFlat_Solutions_AlphabetStripMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def alphabetStripMatrix (nu : YoungDiagram) (d B : ℕ) (hB : nu.cells.card ≤ B) :
    Matrix (SYT nu) (AlphabetStripMultiplicity nu d) ℂ :=
  fun T p => stripChainVector p.2.val B hB T

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_AlphabetStripMatrices
-- END Solutions.AlphabetStripMatrices

-- BEGIN Solutions.ShapeStripLabels
section p2mFlat_Solutions_ShapeStripLabels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def shapeStripWord {n d : ℕ} (lam : Shape n) (A : Finset (Fin d)) (p : StripChainAtLength lam.val A.card) : Word n d :=
  fun i => stripAlphabetWord A p (Fin.cast lam.property.1.symm i)

lemma shapeStripWord_monotone {n d : ℕ} (lam : Shape n) (A : Finset (Fin d)) (p : StripChainAtLength lam.val A.card) :
    Monotone (shapeStripWord lam A p) := by
  intro i j hij
  exact stripPhysicalColor_monotone p.val (stripAlphabetEmbedding A p) (show Fin.cast lam.property.1.symm i ≤ Fin.cast lam.property.1.symm j from hij)

def shapeStripLabel {n r d : ℕ} (hd : d ≤ 2^r) (lam : Shape n) (A : Finset (Fin d))
    (p : StripChainAtLength lam.val A.card) : SortedBoundedWordBits n r d :=
  ⟨physicalWordBitsEquiv n r d hd (shapeStripWord lam A p),
    physicalWordBits_sorted hd (shapeStripWord lam A p) (shapeStripWord_monotone lam A p)⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ShapeStripLabels
-- END Solutions.ShapeStripLabels

-- BEGIN Solutions.LabelledColumnMatrices
section p2mFlat_Solutions_LabelledColumnMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def labelledColumnMatrix {A B R : Type} [DecidableEq B] (label : A → B) (M : Matrix R A ℂ) : Matrix (B×R) A ℂ :=
  fun x a => if x.1=label a then M x.2 a else 0

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_LabelledColumnMatrices
-- END Solutions.LabelledColumnMatrices

-- BEGIN Solutions.FourierMultiplicityEmbedding
section p2mFlat_Solutions_FourierMultiplicityEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable

abbrev FourierMultiplicityIndex {L : Type} (d : L → ℕ) (A : L → Type) :=
  (l : L) × (Fin (d l) × A l)

def fourierMultiplicityEmbedding {L : Type} [DecidableEq L] (d : L → ℕ) (A : L → Type)
    (V : (l : L) → Matrix (Fin (d l)) (A l) ℂ) :
    Matrix (FourierIndex d) (FourierMultiplicityIndex d A) ℂ :=
  Matrix.blockDiagonal' (fun l=>Matrix.kronecker (1 : Op (Fin (d l))) ((V l).map (starRingEnd ℂ)))

/-  Orthogonal invariant vectors form orthogonal multiplicity columns in
Fourier space, while retaining the untouched left representation index. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierMultiplicityEmbedding
-- END Solutions.FourierMultiplicityEmbedding


-- BEGIN Solutions.LabelledFourierMultiplicity
section p2mFlat_Solutions_LabelledFourierMultiplicity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def labelledFourierMultiplicity {L B : Type} [DecidableEq L] [DecidableEq B] (d : L → ℕ) (A : L → Type)
    (label : (l : L) → A l → B) (V : (l : L) → Matrix (Fin (d l)) (A l) ℂ) :
    Matrix (B×FourierIndex d) (FourierMultiplicityIndex d A) ℂ :=
  labelledColumnMatrix (fun a => label a.1 a.2.2) (fourierMultiplicityEmbedding d A V)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_LabelledFourierMultiplicity
-- END Solutions.LabelledFourierMultiplicity

-- BEGIN Solutions.SemistandardAlphabet
section p2mFlat_Solutions_SemistandardAlphabet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Remove gaps in the used alphabet, without changing its relative order. -/
def compressSemistandard {nu : YoungDiagram} {d : ℕ} (T : BoundedSemistandard nu d) :
    GaplessSemistandard nu (semistandardAlphabet T).card := by
  let U:=semistandardOfCells nu (semistandardAlphabet T).card (semistandardRankCells T)
    (semistandardRankCells_row T) (semistandardRankCells_col T)
  refine ⟨U.val,U.property,?_⟩
  intro j hj
  obtain ⟨c,hc⟩:=semistandardRankCells_surjective T ⟨j,hj⟩
  refine ⟨c.val,c.property,?_⟩
  have he:=congrFun (semistandardOfCells_cells nu _ (semistandardRankCells T)
    (semistandardRankCells_row T) (semistandardRankCells_col T)) c
  exact congrArg Fin.val (he.trans hc)

lemma compressSemistandard_cells {nu : YoungDiagram} {d : ℕ} (T : BoundedSemistandard nu d) :
    boundedSemistandardCells (⟨(compressSemistandard T).tableau,(compressSemistandard T).bound⟩ :
      BoundedSemistandard nu (semistandardAlphabet T).card)=semistandardRankCells T :=
  semistandardOfCells_cells _ _ _ (semistandardRankCells_row T) (semistandardRankCells_col T)

/-  Choose an ordered subset of the physical alphabet and a gapless tableau. -/
abbrev AlphabetSemistandard (nu : YoungDiagram) (d : ℕ) :=
  (A : Finset (Fin d)) × GaplessSemistandard nu A.card

def expandSemistandard {nu : YoungDiagram} {d : ℕ} (p : AlphabetSemistandard nu d) :
    BoundedSemistandard nu d :=
  relabelSemistandard (p.1.orderEmbOfFin rfl) ⟨p.2.tableau,p.2.bound⟩

lemma expandSemistandard_cells {nu : YoungDiagram} {d : ℕ} (p : AlphabetSemistandard nu d)
    (c : nu.cells) :
    boundedSemistandardCells (expandSemistandard p) c=
      ((p.1.orderIsoOfFin rfl) (boundedSemistandardCells (⟨p.2.tableau,p.2.bound⟩ : BoundedSemistandard nu p.1.card) c)).val := by
  rw [expandSemistandard,relabelSemistandard_cells]
  rfl

lemma semistandardAlphabet_expand {nu : YoungDiagram} {d : ℕ} (p : AlphabetSemistandard nu d) :
    semistandardAlphabet (expandSemistandard p)=p.1 := by
  ext a
  constructor
  · intro ha
    obtain ⟨c,hc,he⟩:=Finset.mem_image.mp ha
    rw [expandSemistandard_cells] at he
    exact he ▸ ((p.1.orderIsoOfFin rfl) _).property
  · intro ha
    let j:=((p.1.orderIsoOfFin rfl).symm ⟨a,ha⟩)
    obtain ⟨c,hc,he⟩:=p.2.gapless j.val j.isLt
    let c' : nu.cells:=⟨c,hc⟩
    have hv : boundedSemistandardCells (⟨p.2.tableau,p.2.bound⟩ : BoundedSemistandard nu p.1.card) c'=j := Fin.ext he
    refine Finset.mem_image.mpr ⟨c',Finset.mem_univ _,?_⟩
    rw [expandSemistandard_cells,hv]
    exact congrArg Subtype.val ((p.1.orderIsoOfFin rfl).apply_symm_apply ⟨a,ha⟩)

lemma expand_compressSemistandard {nu : YoungDiagram} {d : ℕ} (T : BoundedSemistandard nu d) :
    expandSemistandard ⟨semistandardAlphabet T,compressSemistandard T⟩=T := by
  apply boundedSemistandardCells_injective nu d
  funext c
  rw [expandSemistandard_cells,compressSemistandard_cells]
  exact congrArg Subtype.val (((semistandardAlphabet T).orderIsoOfFin rfl).apply_symm_apply _)

lemma expandSemistandard_injective (nu : YoungDiagram) (d : ℕ) :
    Function.Injective (@expandSemistandard nu d) := by
  intro p q he
  have hA : p.1=q.1 := by
    rw [←semistandardAlphabet_expand p,←semistandardAlphabet_expand q,he]
  rcases p with ⟨A,T⟩
  rcases q with ⟨B,U⟩
  change A=B at hA
  subst B
  have hTU : T=U := by
    apply GaplessSemistandard.ext
    have hc : boundedSemistandardCells (⟨T.tableau,T.bound⟩ : BoundedSemistandard nu A.card)=
        boundedSemistandardCells (⟨U.tableau,U.bound⟩ : BoundedSemistandard nu A.card) := by
      funext c
      apply (A.orderIsoOfFin rfl).injective
      apply Subtype.ext
      have h:=congrFun (congrArg boundedSemistandardCells he) c
      rw [expandSemistandard_cells,expandSemistandard_cells] at h
      exact h
    exact congrArg Subtype.val (boundedSemistandardCells_injective nu A.card hc)
  subst U
  rfl

/-  Alphabet compression is a bijection, including empty shapes and alphabets. -/
def semistandardAlphabetEquiv (nu : YoungDiagram) (d : ℕ) :
    BoundedSemistandard nu d ≃ AlphabetSemistandard nu d :=
  (Equiv.ofBijective (@expandSemistandard nu d)
    ⟨expandSemistandard_injective nu d,fun T=>⟨⟨semistandardAlphabet T,compressSemistandard T⟩,
      expand_compressSemistandard T⟩⟩).symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SemistandardAlphabet
-- END Solutions.SemistandardAlphabet

-- BEGIN Solutions.SemistandardSchurDimensions
section p2mFlat_Solutions_SemistandardSchurDimensions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Internal tableau labels may retain the used alphabet instead of ranking
all Weyl basis elements into one compact integer. -/
abbrev TableauSchurIndex (n d : ℕ) :=
  (lam : Shape n) × SYT lam.val × BoundedSemistandard lam.val d

abbrev AlphabetStripSchurIndex (n d : ℕ) :=
  (lam : Shape n) × SYT lam.val × ((A : Finset (Fin d)) × StripChainAtLength lam.val A.card)

/-  GT strip paths, together with their ordered physical alphabet, give the
same finite labels as the Schur--Weyl multiplicity basis. -/
def tableauSchurEquivAlphabetStrip (n d : ℕ) : TableauSchurIndex n d ≃ AlphabetStripSchurIndex n d :=
  Equiv.sigmaCongrRight (fun lam=>Equiv.prodCongr (Equiv.refl _) ((semistandardAlphabetEquiv lam.val d).trans
    (Equiv.sigmaCongrRight fun A=>(stripChainEquivGapless lam.val A.card).symm)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SemistandardSchurDimensions
-- END Solutions.SemistandardSchurDimensions

-- BEGIN Solutions.ShapeStripMatrices
section p2mFlat_Solutions_ShapeStripMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def shapeStripMatrix {n : ℕ} (lam : Shape n) (d : ℕ) :
    Matrix (Fin (spechtDim lam)) (AlphabetStripMultiplicity lam.val d) ℂ :=
  Matrix.reindex (youngTableauCoordinates lam) (Equiv.refl _)
    (alphabetStripMatrix lam.val d n lam.property.1.le)

abbrev ShapeStripIndex (n d : ℕ) := FourierMultiplicityIndex (@spechtDim n) (fun lam => AlphabetStripMultiplicity lam.val d)

def shapeStripFourierColumns (n r d : ℕ) (hd : d ≤ 2^r) :
    Matrix (SortedBoundedWordBits n r d×FourierIndex (@spechtDim n)) (ShapeStripIndex n d) ℂ :=
  labelledFourierMultiplicity (@spechtDim n) (fun lam => AlphabetStripMultiplicity lam.val d)
    (fun lam p => shapeStripLabel hd lam p.1 p.2) (fun lam => shapeStripMatrix lam d)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ShapeStripMatrices
-- END Solutions.ShapeStripMatrices


-- BEGIN Solutions.FourierOrbitCoefficients
section p2mFlat_Solutions_FourierOrbitCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The inverse Fourier coefficient of one left row and a conjugated right
vector. In the real Young basis the conjugation changes no GT coefficients. -/
def inverseFourierRow {G L : Type} [Group G] [Fintype G] (d : L → ℕ)
    (r : (l : L) → G →* Matrix.unitaryGroup (Fin (d l)) ℂ)
    (l : L) (i : Fin (d l)) (v : Fin (d l) → ℂ) (g : G) : ℂ :=
  star (fourierNormalization (G:=G) (d l))*star (((r l g : Op (Fin (d l)))*ᵥv) i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierOrbitCoefficients
-- END Solutions.FourierOrbitCoefficients

-- BEGIN Solutions.FourierRowEmbedding
section p2mFlat_Solutions_FourierRowEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierRowEmbedding {L : Type} (d : L → ℕ) (l : L) (i : Fin (d l)) :
    Fin (d l) ↪ FourierIndex d where
  toFun j:=⟨l,(i,j)⟩
  inj' :=by intro j k he;exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp he).2)).2

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierRowEmbedding
-- END Solutions.FourierRowEmbedding


-- BEGIN Solutions.ShapeStripBlockFourier
section p2mFlat_Solutions_ShapeStripBlockFourier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def shapeStripBlockFourier (n r d : ℕ) :
    Matrix (SortedBoundedWordBits n r d×FourierIndex (@spechtDim n))
      (SortedBoundedWordBits n r d×Equiv.Perm (Fin n)) ℂ :=
  Matrix.kronecker (1 : Op (SortedBoundedWordBits n r d)) (youngFourierMatrix n)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ShapeStripBlockFourier
-- END Solutions.ShapeStripBlockFourier

-- BEGIN Solutions.WordCosetFourierUnitary
section p2mFlat_Solutions_WordCosetFourierUnitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetFourierUnitary (n r : ℕ) (hn : 0 < n) : Matrix.unitaryGroup (Bits (wordCosetWidth n r (qubits n+1))) ℂ :=
  liftWireUnitary (sumFrameSelection (wordCosetFourierFrame n r (qubits n+1)))
    (fourierArenaAtWidth n (2*n) (qubits n+1) (qubits_two_mul hn) (matchedFourierCapacity_fits hn).2)

def boundedCosetFourierEmbedding (n r d q : ℕ) (hq : n ≤ 2^q) :
    (SortedBoundedWordBits n r d×FourierIndex (@spechtDim n)) ↪ Bits (wordCosetWidth n r q) where
  toFun z := wordCosetFourierPack (fun _ => false) z.1.val.val (fun _ => false) (fun _ => false) (fourierOutputAtWidth n q hq z.2)
  inj' := by
    intro x y he
    have h := @sumFramePack_injective (cosetOuterWidth n r q) (fourierArenaWidth n q) (wordCosetWidth n r q)
      (wordCosetFourierFrame n r q)
      (wordCosetOuterBits (fun _ => false) x.1.val.val (fun _ => false) (fun _ => false),fourierOutputAtWidth n q hq x.2)
      (wordCosetOuterBits (fun _ => false) y.1.val.val (fun _ => false) (fun _ => false),fourierOutputAtWidth n q hq y.2) he
    have hb : x.1.val.val=y.1.val.val := by
      funext i
      have H := congrFun (congrArg Prod.fst h) (Fintype.equivFin (CosetOuterWire n r q) (.inr (.inr (.inl i))))
      simpa only [wordCosetOuterBits,finiteWireEncoding,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using H
    have hf : fourierOutputAtWidth n q hq x.2=fourierOutputAtWidth n q hq y.2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (Subtype.ext hb)) ((fourierOutputAtWidth n q hq).injective hf)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetFourierUnitary
-- END Solutions.WordCosetFourierUnitary

-- BEGIN Solutions.TableauPrefixGridProgram
section p2mFlat_Solutions_TableauPrefixGridProgram

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

/-  Prefix shape cells read directly from the standard tableau coordinates.
On arbitrary invalid words this remains a total Boolean computation. -/
def tableauPrefixGridBit {n q : ℕ} (t : ℕ) (c : ℕ×ℕ) (x : Bits (n*(q+q))) : Bool :=
  ∑ j : Fin n,decide (j.val < t)*bitsEqual (fun k => x (finProdFinEquiv (j,k))) (naturalCellBits q c)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauPrefixGridProgram
-- END Solutions.TableauPrefixGridProgram

-- BEGIN Solutions.TableauPrefixAddedCell
section p2mFlat_Solutions_TableauPrefixAddedCell

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26

lemma prefixYoungTableau_addedCell {n : ℕ} (T : YoungTableau n) (j : Fin n) (c : ℕ×ℕ) :
    (c∈(tableauShape (prefixYoungTableau T (j.val+1) (by omega))).cells ∧
      c∉(tableauShape (prefixYoungTableau T j.val (by omega))).cells) ↔ c=T.val j := by
  rw [prefixYoungTableau_cells,prefixYoungTableau_cells]
  constructor
  · rintro ⟨⟨i,hi,he⟩,hnot⟩
    have hij : i.val=j.val := by
      by_contra hne
      have hil : i.val < j.val := by omega
      exact hnot ⟨i,hil,he⟩
    have hij' : i=j := Fin.ext hij
    simpa only [hij'] using he.symm
  · rintro rfl
    refine ⟨⟨j,by omega,rfl⟩,?_⟩
    rintro ⟨i,hi,he⟩
    have hij := T.property.1 he
    have hv := congrArg Fin.val hij
    omega

lemma youngTableau_prefix_coordinate_bound {n : ℕ} (T : YoungTableau n) (j : Fin n) :
    (T.val j).1 < j.val+1 ∧ (T.val j).2 < j.val+1 := by
  have h := youngTableau_coordinate_bound (prefixYoungTableau T (j.val+1) (by omega))
    (⟨j.val,by omega⟩ : Fin (j.val+1))
  exact h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauPrefixAddedCell
-- END Solutions.TableauPrefixAddedCell

-- BEGIN Solutions.TableauDifferenceWord
section p2mFlat_Solutions_TableauDifferenceWord

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

abbrev TableauDifferenceInput (B : ℕ) := HookGrid B ⊕ HookGrid B

def tableauDifferenceCell {B : ℕ} (x : TableauDifferenceInput B → Bool) (c : HookGrid B) : Bool :=
  x (.inr c)*!(x (.inl c))

def tableauDifferenceWord {B : ℕ} (q : ℕ) (x : TableauDifferenceInput B → Bool) : Bits (q+q) :=
  fun k => ∑ c : HookGrid B,tableauDifferenceCell x c*naturalCellBits q (c.1.val,c.2.val) k

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauDifferenceWord
-- END Solutions.TableauDifferenceWord

-- BEGIN Solutions.TableauDifferenceCorrectness
section p2mFlat_Solutions_TableauDifferenceCorrectness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

lemma tableauDifferenceCell_tableau {n B : ℕ} (T : YoungTableau n) (j : Fin n) (c : HookGrid B) :
    tableauDifferenceCell
      (Sum.elim (diagramHookGrid B (tableauShape (prefixYoungTableau T j.val (by omega))))
        (diagramHookGrid B (tableauShape (prefixYoungTableau T (j.val+1) (by omega))))) c=
      decide ((c.1.val,c.2.val)=T.val j) := by
  apply Bool.eq_iff_iff.mpr
  change ((decide ((c.1.val,c.2.val)∈(tableauShape (prefixYoungTableau T (j.val+1) (by omega))).cells) &&
    !(decide ((c.1.val,c.2.val)∈(tableauShape (prefixYoungTableau T j.val (by omega))).cells)))=true) ↔ _
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  exact prefixYoungTableau_addedCell T j (c.1.val,c.2.val)

lemma tableauDifferenceWord_tableau {n B : ℕ} (T : YoungTableau n) (j : Fin n) (hB : j.val+1 ≤ B) (q : ℕ) :
    tableauDifferenceWord q
      (Sum.elim (diagramHookGrid B (tableauShape (prefixYoungTableau T j.val (by omega))))
        (diagramHookGrid B (tableauShape (prefixYoungTableau T (j.val+1) (by omega)))))=
      naturalCellBits q (T.val j) := by
  have hb := youngTableau_prefix_coordinate_bound T j
  let c₀ : HookGrid B := (⟨(T.val j).1,hb.1.trans_le hB⟩,⟨(T.val j).2,hb.2.trans_le hB⟩)
  have hcell (c : HookGrid B) : (c.1.val,c.2.val)=T.val j ↔ c=c₀ := by
    constructor
    · intro h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
    · rintro rfl;rfl
  funext k
  unfold tableauDifferenceWord
  simp only [tableauDifferenceCell_tableau]
  rw [Finset.sum_eq_single c₀]
  · simp only [hcell,decide_true]
    rfl
  · intro c hc hne
    have hz : decide ((c.1.val,c.2.val)=T.val j)=(0 : Bool) :=
      Bool.eq_false_iff.mpr (by intro hh;exact hne ((hcell c).mp (of_decide_eq_true hh)))
    rw [hz,zero_mul]
  · simp

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauDifferenceCorrectness
-- END Solutions.TableauDifferenceCorrectness

-- BEGIN Solutions.FourierTableauHistory
section p2mFlat_Solutions_FourierTableauHistory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev TableauFourierHistory (n : ℕ) := FourierGridIndex n ⊕ FourierGridIndex n

def tableauFourierHistory {n : ℕ} (q : ℕ) (x : Bits (n*(q+q))) : TableauFourierHistory n → Bool
  | .inl ⟨j,c⟩ => tableauPrefixGridBit j.val
      (((finProdFinEquiv : Fin (j.val+1)×Fin (j.val+1) ≃ _).symm c).1.val,
       ((finProdFinEquiv : Fin (j.val+1)×Fin (j.val+1) ≃ _).symm c).2.val) x
  | .inr ⟨j,c⟩ => tableauPrefixGridBit (j.val+1)
      (((finProdFinEquiv : Fin (j.val+1)×Fin (j.val+1) ≃ _).symm c).1.val,
       ((finProdFinEquiv : Fin (j.val+1)×Fin (j.val+1) ≃ _).symm c).2.val) x

def tableauFourierHistoryPack {n : ℕ} (T : YoungTableau n) : TableauFourierHistory n → Bool
  | .inl ⟨j,c⟩ => flattenHookGrid (diagramHookGrid (j.val+1) (tableauShape (prefixYoungTableau T j.val (by omega)))) c
  | .inr ⟨j,c⟩ => flattenHookGrid (diagramHookGrid (j.val+1) (tableauShape (prefixYoungTableau T (j.val+1) (by omega)))) c

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierTableauHistory
-- END Solutions.FourierTableauHistory

-- BEGIN Solutions.FourierTableauRecover
section p2mFlat_Solutions_FourierTableauRecover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def tableauFourierRecoverRow {n : ℕ} (q : ℕ) (x : TableauFourierHistory n → Bool) (j : Fin n) : Bits (q+q) :=
  tableauDifferenceWord q
    (Sum.elim (fun c : HookGrid (j.val+1) => x (.inl ⟨j,finProdFinEquiv c⟩))
      (fun c => x (.inr ⟨j,finProdFinEquiv c⟩)))

def tableauFourierRecover {n : ℕ} (q : ℕ) (x : TableauFourierHistory n → Bool) : Bits (n*(q+q)) :=
  fun p => tableauFourierRecoverRow q x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

lemma tableauFourierRecover_pack {n : ℕ} (q : ℕ) (T : YoungTableau n) :
    tableauFourierRecover q (tableauFourierHistoryPack T)=tableauBitWord q T := by
  funext p
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv : Fin n×Fin (q+q) ≃ _).surjective p
  simp only [tableauFourierRecover,Equiv.symm_apply_apply,tableauBitWord_cell]
  unfold tableauFourierRecoverRow
  have hp : (Sum.elim
      (fun c : HookGrid (j.val+1) => tableauFourierHistoryPack T (.inl ⟨j,finProdFinEquiv c⟩))
      (fun c => tableauFourierHistoryPack T (.inr ⟨j,finProdFinEquiv c⟩)))=
      Sum.elim (diagramHookGrid (j.val+1) (tableauShape (prefixYoungTableau T j.val (by omega))))
        (diagramHookGrid (j.val+1) (tableauShape (prefixYoungTableau T (j.val+1) (by omega)))) := by
    funext c
    cases c <;> simp only [Sum.elim_inl,Sum.elim_inr,tableauFourierHistoryPack,flattenHookGrid,Equiv.symm_apply_apply]
  rw [hp,tableauDifferenceWord_tableau T j le_rfl q]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierTableauRecover
-- END Solutions.FourierTableauRecover

-- BEGIN Solutions.WordCosetSpechtSelection
section p2mFlat_Solutions_WordCosetSpechtSelection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetTableauWire {n r q : ℕ} (i : Fin (n*(q+q))) : WordCosetWire n r q :=
  cosetWorkWire (.inl (finProdFinEquiv.symm i))

lemma wordCosetTableauWire_injective (n r q : ℕ) : Function.Injective (@wordCosetTableauWire n r q) := by
  intro i j h
  have he : finProdFinEquiv.symm i=finProdFinEquiv.symm j := by
    simpa only [wordCosetTableauWire,cosetWorkWire,Sum.inr.injEq,Sum.inl.injEq] using h
  exact (finProdFinEquiv.symm).injective he

def wordCosetTableauSelection (n r q : ℕ) : Fin (n*(q+q)) ↪ Fin (wordCosetWidth n r q) :=
  ⟨fun i => Fintype.equivFin _ (wordCosetTableauWire i),
    (Fintype.equivFin _).injective.comp (wordCosetTableauWire_injective n r q)⟩

def wordCosetTableauStage {n r q : ℕ} (beta : Bits (n*r)) (Q R : YoungTableau n) : Bits (wordCosetWidth n r q) :=
  wordCosetFourierPack (fun _ => false) beta (fun _ => false) (fun _ => false)
    (fourierStageWord q le_rfl Q R (fun _ _ => false))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetSpechtSelection
-- END Solutions.WordCosetSpechtSelection

-- BEGIN Solutions.YoungSpechtBitEncoding
section p2mFlat_Solutions_YoungSpechtBitEncoding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def youngSpechtTableauEmbedding (n : ℕ) : (Σ l : Shape n,Fin (spechtDim l)) ↪ YoungTableau n where
  toFun z := youngFiniteTableau z.1 z.2
  inj' := by
    rintro ⟨l,a⟩ ⟨m,b⟩ he
    have hl : l=m := Subtype.ext ((youngFiniteTableau_shape l a).symm.trans
      ((congrArg tableauShape he).trans (youngFiniteTableau_shape m b)))
    subst m
    have hab := youngFiniteTableau_injective l he
    change a=b at hab
    subst b
    rfl

def youngSpechtBitEncoding (n q : ℕ) (hq : n ≤ 2^q) : (Σ l : Shape n,Fin (spechtDim l)) ↪ Bits (n*(q+q)) :=
  (youngSpechtTableauEmbedding n).trans ⟨tableauBitWord q,tableauBitWord_injective hq⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungSpechtBitEncoding
-- END Solutions.YoungSpechtBitEncoding

-- BEGIN Solutions.WordCosetEnvironment
section p2mFlat_Solutions_WordCosetEnvironment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev FourierAuxIndex (n : ℕ) := (Fin n×Fin 2) ⊕
  (FourierGridIndex n ⊕ (FourierGridIndex n ⊕ FourierCandidateIndex n))

def cosetAuxEnvironment {n r q : ℕ} (v : FourierAuxIndex n) : Unselected (wordCosetTableauSelection n r q) :=
  ⟨Fintype.equivFin _ (cosetWorkWire (.inr v)),by
    intro i hi
    have H := (Fintype.equivFin (WordCosetWire n r q)).injective hi
    simp only [wordCosetTableauSelection,Function.Embedding.coeFn_mk,wordCosetTableauWire,
      cosetWorkWire,Sum.inr.injEq,Sum.inl.injEq,Sum.inl_ne_inr] at H⟩

def cosetSortedEnvironment {n r q : ℕ} (i : Fin (n*r)) : Unselected (wordCosetTableauSelection n r q) :=
  ⟨Fintype.equivFin _ (cosetSortedWire i),by
    intro j hj
    have H := (Fintype.equivFin (WordCosetWire n r q)).injective hj
    simp only [wordCosetTableauSelection,Function.Embedding.coeFn_mk,wordCosetTableauWire,
      cosetWorkWire,cosetSortedWire,Sum.inr.injEq,Sum.inl.injEq,Sum.inr_ne_inl] at H⟩

def cosetHistoryEnvironment {n r q : ℕ} : TableauFourierHistory n → Unselected (wordCosetTableauSelection n r q)
  | .inl v => cosetAuxEnvironment (.inr (.inl v))
  | .inr v => cosetAuxEnvironment (.inr (.inr (.inl v)))

def wordCosetEnvironmentBits {n r q : ℕ} (beta : Bits (n*r)) (R : YoungTableau n) :
    Unselected (wordCosetTableauSelection n r q) → Bool :=
  fun j => wordCosetTableauStage beta R R j.val

lemma wordCosetEnvironmentBits_sorted {n r q : ℕ} (beta : Bits (n*r)) (R : YoungTableau n) (i : Fin (n*r)) :
    wordCosetEnvironmentBits (q:=q) beta R (cosetSortedEnvironment i)=beta i := by
  simp only [wordCosetEnvironmentBits,cosetSortedEnvironment,wordCosetTableauStage,wordCosetFourierPack_at,
    cosetSortedWire,wordCosetFourierSplit,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,cosetOuterValue]

lemma wordCosetEnvironmentBits_history {n r q : ℕ} (beta : Bits (n*r)) (R : YoungTableau n) :
    (fun i => wordCosetEnvironmentBits (q:=q) beta R (cosetHistoryEnvironment i))=tableauFourierHistoryPack R := by
  funext i
  cases i with
  | inl v =>
    obtain ⟨j,c⟩ := v
    simp only [wordCosetEnvironmentBits,cosetHistoryEnvironment,cosetAuxEnvironment,wordCosetTableauStage,
      wordCosetFourierPack_at,cosetWorkWire,wordCosetFourierSplit,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,
      fourierStageWord_at,fourierStageIndexWord,dif_pos j.isLt,tableauFourierHistoryPack]
  | inr v =>
    obtain ⟨j,c⟩ := v
    simp only [wordCosetEnvironmentBits,cosetHistoryEnvironment,cosetAuxEnvironment,wordCosetTableauStage,
      wordCosetFourierPack_at,cosetWorkWire,wordCosetFourierSplit,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,
      fourierStageWord_at,fourierStageIndexWord,dif_pos j.isLt,tableauFourierHistoryPack]

lemma wordCosetEnvironmentBits_injective {n r q : ℕ} (hq : n ≤ 2^q) :
    Function.Injective (fun z : Bits (n*r)×YoungTableau n => wordCosetEnvironmentBits (q:=q) z.1 z.2) := by
  rintro ⟨beta,R⟩ ⟨gamma,S⟩ he
  apply Prod.ext
  · funext i
    have H := congrFun he (cosetSortedEnvironment i)
    simpa only [wordCosetEnvironmentBits_sorted] using H
  · have H := congrArg (fun f => fun i => f (cosetHistoryEnvironment i)) he
    rw [wordCosetEnvironmentBits_history,wordCosetEnvironmentBits_history] at H
    have HR := congrArg (tableauFourierRecover q) H
    rw [tableauFourierRecover_pack,tableauFourierRecover_pack] at HR
    exact tableauBitWord_injective hq HR

def wordCosetEnvironmentEmbedding (n r d q : ℕ) (hq : n ≤ 2^q) :
    (Σ l : Shape n,SortedBoundedWordBits n r d×Fin (spechtDim l)) ↪
      (Unselected (wordCosetTableauSelection n r q) → Bool) where
  toFun z := wordCosetEnvironmentBits z.2.1.val.val (youngFiniteTableau z.1 z.2.2)
  inj' := by
    rintro ⟨l,beta,R⟩ ⟨m,gamma,S⟩ he
    have H := @wordCosetEnvironmentBits_injective n r q hq
      (beta.val.val,youngFiniteTableau l R) (gamma.val.val,youngFiniteTableau m S) he
    have hbeta : beta=gamma := Subtype.ext (Subtype.ext (congrArg Prod.fst H))
    have hR : (⟨l,R⟩ : Σ l : Shape n,Fin (spechtDim l))=⟨m,S⟩ :=
      (youngSpechtTableauEmbedding n).injective (congrArg Prod.snd H)
    cases hR
    subst gamma
    rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetEnvironment
-- END Solutions.WordCosetEnvironment





-- BEGIN Solutions.InterlacingAbsoluteWeights
section p2mFlat_Solutions_InterlacingAbsoluteWeights

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def interlacingIntegerNumerator {a : Type*} [Fintype a] (x y : a → ℕ) (i : a) : ℕ :=
  ∏ j : a,Nat.dist (y j) (x i)

def interlacingIntegerDenominator {a : Type*} [Fintype a] (x : a → ℕ) (i : a) : ℕ :=
  ∏ j ∈ Finset.univ.erase i,Nat.dist (x j) (x i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InterlacingAbsoluteWeights
-- END Solutions.InterlacingAbsoluteWeights

-- BEGIN Solutions.HorizontalStripIntegerNodes
section p2mFlat_Solutions_HorizontalStripIntegerNodes

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def horizontalStripIntegerNode (B : ℕ) (lam : YoungDiagram) (i : Fin B) : ℕ :=
  B+i.val-lam.rowLen i.val

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_HorizontalStripIntegerNodes
-- END Solutions.HorizontalStripIntegerNodes

-- BEGIN Solutions.StripGridNodes
section p2mFlat_Solutions_StripGridNodes

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def stripGridRowCount {B : ℕ} (x : HookGrid B → Bool) (i : Fin B) : ℕ :=
  countBits (fun j=>x (i,j))

def stripGridNode {B : ℕ} (x : HookGrid B → Bool) (i : Fin B) : ℕ := B+i.val-stripGridRowCount x i

def stripGridRowWord {B L : ℕ} (x : HookGrid B → Bool) (i : Fin B) : Fin L → Bool :=
  fun t=>Nat.testBit (stripGridRowCount x i) t.val

def stripGridNodeWord {B L : ℕ} (x : HookGrid B → Bool) (i : Fin B) : Fin L → Bool :=
  WordOp.subtract.wordValue (constantWord L (B+i.val)) (stripGridRowWord x i)

def stripGridNodeWordCost (B L : ℕ) : ℕ := 3*L+20*(B+1)^2+L*(7*(B+1)+3)+wordOperationCost L

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripGridNodes
-- END Solutions.StripGridNodes

-- BEGIN Solutions.RationalFamilyWeights
section p2mFlat_Solutions_RationalFamilyWeights

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Clear all row denominators without integer division. -/
def rationalFamilyWeight {a : Type*} [Fintype a] (N D : a → ℕ) (i : a) : ℕ :=
  N i*∏ j ∈ Finset.univ.erase i,D j

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RationalFamilyWeights
-- END Solutions.RationalFamilyWeights

-- BEGIN Solutions.HorizontalStripIntegerWeights
section p2mFlat_Solutions_HorizontalStripIntegerWeights

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def horizontalStripIntegerWeight (lam nu : YoungDiagram) (B : ℕ) (i : Fin B) : ℕ :=
  rationalFamilyWeight (interlacingIntegerNumerator (horizontalStripIntegerNode B nu) (horizontalStripIntegerNode B lam))
    (interlacingIntegerDenominator (horizontalStripIntegerNode B nu)) i

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_HorizontalStripIntegerWeights
-- END Solutions.HorizontalStripIntegerWeights

-- BEGIN Solutions.StripGridIntegerWeights
section p2mFlat_Solutions_StripGridIntegerWeights

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev StripGridInput (B : ℕ) := Sum (HookGrid B) (HookGrid B)
def stripLowerNodes {B : ℕ} (x : StripGridInput B → Bool) : Fin B → ℕ :=stripGridNode (fun c=>x (.inl c))
def stripUpperNodes {B : ℕ} (x : StripGridInput B → Bool) : Fin B → ℕ :=stripGridNode (fun c=>x (.inr c))

def stripGridIntegerWeight {B : ℕ} (x : StripGridInput B → Bool) (i : Fin B) : ℕ :=
  rationalFamilyWeight (interlacingIntegerNumerator (stripUpperNodes x) (stripLowerNodes x))
    (interlacingIntegerDenominator (stripUpperNodes x)) i

def stripGridWeightFactor {B : ℕ} (x : StripGridInput B → Bool) (i : Fin B)
    (p : Fin (B+1)×Fin B) : ℕ :=
  Fin.cases (Nat.dist (stripLowerNodes x p.2) (stripUpperNodes x i))
    (fun k=>if k=i ∨ p.2=k then 1 else Nat.dist (stripUpperNodes x p.2) (stripUpperNodes x k)) p.1

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripGridIntegerWeights
-- END Solutions.StripGridIntegerWeights

-- BEGIN Solutions.BooleanAbsoluteDifference
section p2mFlat_Solutions_BooleanAbsoluteDifference

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def maxWord {q : ℕ} (a b : Fin q → Bool) : Fin q → Bool :=
  fun j => if binaryLess a b then b j else a j

def absoluteDifferenceWord {q : ℕ} (a b : Fin q → Bool) : Fin q → Bool :=
  WordOp.subtract.wordValue (maxWord a b) (minWord a b)

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanAbsoluteDifference
-- END Solutions.BooleanAbsoluteDifference


-- BEGIN Solutions.StripWeightFactorWords
section p2mFlat_Solutions_StripWeightFactorWords

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def stripLowerNodeWord {B L : ℕ} (x : StripGridInput B → Bool) (i : Fin B) : Fin L → Bool :=
  stripGridNodeWord (fun c=>x (.inl c)) i

def stripUpperNodeWord {B L : ℕ} (x : StripGridInput B → Bool) (i : Fin B) : Fin L → Bool :=
  stripGridNodeWord (fun c=>x (.inr c)) i

def stripWeightFactorWord {B L : ℕ} (x : StripGridInput B → Bool) (i : Fin B)
    (p : Fin (B+1)×Fin B) : Fin L → Bool :=
  Fin.cases (absoluteDifferenceWord (stripLowerNodeWord x p.2) (stripUpperNodeWord x i))
    (fun k=>if k=i ∨ p.2=k then constantWord L 1 else
      absoluteDifferenceWord (stripUpperNodeWord x p.2) (stripUpperNodeWord x k)) p.1

def stripWeightFactorWordCost (B L : ℕ) : ℕ :=
  3*L+2*stripGridNodeWordCost B L+2*(L*(11*L+7))+wordOperationCost L

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripWeightFactorWords
-- END Solutions.StripWeightFactorWords


-- BEGIN Solutions.StripWeightPrecision
section p2mFlat_Solutions_StripWeightPrecision

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def stripWeightWordWidth (B : ℕ) : ℕ := (2*B+1)*(B*(B+1)+1)+1

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripWeightPrecision
-- END Solutions.StripWeightPrecision

-- BEGIN Solutions.StripIntegerWeightWords
section p2mFlat_Solutions_StripIntegerWeightWords

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev StripWeightFactorIndex (B : ℕ) := Fin ((B+1)*B)

def stripIntegerWeightFactors {B : ℕ} (x : StripGridInput B → Bool) (i : Fin B) :
    (StripWeightFactorIndex B×Fin (stripWeightWordWidth B)) → Bool :=
  fun p=>stripWeightFactorWord x i (finProdFinEquiv.symm p.1) p.2

def stripIntegerWeightWord {B : ℕ} (x : StripGridInput B → Bool) (i : Fin B) : Fin (stripWeightWordWidth B) → Bool :=
  productWord (stripIntegerWeightFactors x i)

def stripIntegerWeightWordCost (B : ℕ) : ℕ :=
  (((B+1)*B)*stripWeightWordWidth B)*stripWeightFactorWordCost B (stripWeightWordWidth B)+
    productWordCost ((B+1)*B) (stripWeightWordWidth B)

def stripPartialWeightWord {B : ℕ} (S : Finset (Fin B)) (x : StripGridInput B → Bool) : Fin (stripWeightWordWidth B) → Bool :=
  subsetWordSum S (fun p=>stripIntegerWeightWord x p.1 p.2)

def stripPartialWeightWordCost (B : ℕ) : ℕ :=
  (B*stripWeightWordWidth B)*stripIntegerWeightWordCost B+subsetWordSumCost B (stripWeightWordWidth B)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripIntegerWeightWords
-- END Solutions.StripIntegerWeightWords

-- BEGIN Solutions.StripColumnPreparation
section p2mFlat_Solutions_StripColumnPreparation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A unitary completion of the positive row-removal F-symbol column. -/
def stripColumnPreparation (B : ℕ) (hB : 0 < B) (x : StripGridInput B → Bool) :
    Matrix.unitaryGroup (Bits (qubits B+1)) ℂ :=
  encodedNaturalPreparationUnitary B hB (stripGridIntegerWeight x)

def stripGridInputWire (B : ℕ) : StripGridInput B → Fin (B*B+B*B) :=
  Sum.elim (fun c=>(finProdFinEquiv c).castAdd (B*B)) (fun c=>Fin.natAdd (B*B) (finProdFinEquiv c))

def unflattenStripGrids {B : ℕ} (x : Bits (B*B+B*B)) : StripGridInput B → Bool :=fun c=>x (stripGridInputWire B c)

def flattenedStripWeights {B : ℕ} (x : Bits (B*B+B*B)) : Fin B → ℕ :=stripGridIntegerWeight (unflattenStripGrids x)

def flattenedStripPartialWord {B : ℕ} (S : Finset (Fin B)) (x : Bits (B*B+B*B)) : Bits (stripWeightWordWidth B) :=
  stripPartialWeightWord S (unflattenStripGrids x)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripColumnPreparation
-- END Solutions.StripColumnPreparation

-- BEGIN Solutions.StripColumnCircuits
section p2mFlat_Solutions_StripColumnCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate ENNReal
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev stripColumnRegisterWidth (B : ℕ) : ℕ := (B*B+B*B)+(qubits B+1)

def stripColumnControlled (B : ℕ) (hB : 0 < B) : Matrix.unitaryGroup (Bits (stripColumnRegisterWidth B)) ℂ :=
  registerControlledUnitary (fun x=>stripColumnPreparation B hB (unflattenStripGrids x))

def stripColumnCircuitCost (B r : ℕ) : ℕ := stripColumnRegisterWidth B+
  (B-1)*parameterTwoLevelRotationCost (B*B+B*B) (qubits B) (stripWeightWordWidth B)
    (stripPartialWeightWordCost B) (stripPartialWeightWordCost B) (r+(stripColumnRegisterWidth B+2)*(B-1))

/-  The special F-symbol column is coherently implemented using explicit
integer products and static subset sums. The circuit includes a unitary
completion on all invalid diagram encodings. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripColumnCircuits
-- END Solutions.StripColumnCircuits


-- BEGIN Solutions.StripEndpointWords
section p2mFlat_Solutions_StripEndpointWords

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

lemma dimension_extra_bit_bound (B : ℕ) : B < 2^(qubits B+1) := by
  have hh : B ≤ 2^qubits B:=Nat.le_pow_clog (by decide) B
  rw [pow_succ]
  have hp : 0 < 2^qubits B:=Nat.two_pow_pos _
  omega

abbrev StripEndpointInput (B q : ℕ) := Sum (HookGrid B) (Fin q)

def stripEndpointRowArray {B q : ℕ} (x : StripEndpointInput B q → Bool) : Fin B×Fin q → Bool :=
  fun p=>Nat.testBit (stripGridRowCount (fun c=>x (.inl c)) p.1) p.2.val

def stripEndpointRowLengthWord {B q : ℕ} (x : StripEndpointInput B q → Bool) : Fin q → Bool :=
  lookupWord (stripEndpointRowArray x) (fun t=>x (.inr t))

def stripEndpointColumnWord {B q : ℕ} (x : StripEndpointInput B q → Bool) : Fin q → Bool :=
  WordOp.subtract.wordValue (stripEndpointRowLengthWord x) (constantWord q 1)

def stripEndpointRowArrayCost (B q : ℕ) : ℕ :=
  (B*q)*(20*(B+1)^2+q*(7*(B+1)+3))
def stripEndpointRowLengthCost (B q : ℕ) : ℕ :=
  stripEndpointRowArrayCost B q+q*(B*(2*q+14)+3)
def stripEndpointColumnCost (B q : ℕ) : ℕ :=
  stripEndpointRowLengthCost B q+3*q+wordOperationCost q

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripEndpointWords
-- END Solutions.StripEndpointWords

-- BEGIN Solutions.StripRemovalLayout
section p2mFlat_Solutions_StripRemovalLayout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev stripRowWidth (B : ℕ) : ℕ := qubits B+1
abbrev stripStepWidth (B : ℕ) : ℕ := ((B*B+B*B)+stripRowWidth B)+(stripRowWidth B+stripRowWidth B)
abbrev StripStepIndex (B : ℕ) := FourRegisterIndex (B*B+B*B) (stripRowWidth B) (stripRowWidth B) (stripRowWidth B)
def stripStepIndexEquiv (B : ℕ) : StripStepIndex B ≃ Fin (stripStepWidth B) :=
  fourIndexEquiv (B*B+B*B) (stripRowWidth B) (stripRowWidth B) (stripRowWidth B)

def stripStepPack {B : ℕ} (lam nu : Bits (B*B)) (candidate row col : Bits (stripRowWidth B)) : Bits (stripStepWidth B) :=
  packFour (registerFiberEmbedding lam nu) candidate row col

def stripStepLamWire (B : ℕ) (i : Fin (B*B)) : Fin (stripStepWidth B) :=
  fourWireA (B*B+B*B) (stripRowWidth B) (stripRowWidth B) (stripRowWidth B) (i.castAdd (B*B))
def stripStepNuWire (B : ℕ) (i : Fin (B*B)) : Fin (stripStepWidth B) :=
  fourWireA (B*B+B*B) (stripRowWidth B) (stripRowWidth B) (stripRowWidth B) (i.natAdd (B*B))
def stripStepCandidateWire (B : ℕ) : Fin (stripRowWidth B) → Fin (stripStepWidth B) :=
  fourWireB (B*B+B*B) (stripRowWidth B) (stripRowWidth B) (stripRowWidth B)
def stripStepRowWire (B : ℕ) : Fin (stripRowWidth B) → Fin (stripStepWidth B) :=
  fourWireC (B*B+B*B) (stripRowWidth B) (stripRowWidth B) (stripRowWidth B)
def stripStepColWire (B : ℕ) : Fin (stripRowWidth B) → Fin (stripStepWidth B) :=
  fourWireD (B*B+B*B) (stripRowWidth B) (stripRowWidth B) (stripRowWidth B)

def stripStepColumnInput (B : ℕ) : Fin (B*B+stripRowWidth B) → Fin (stripStepWidth B) :=
  Fin.addCases (stripStepNuWire B) (stripStepCandidateWire B)

def stripStepColumnTarget (B : ℕ) (i : Fin (stripStepWidth B)) : Option (Fin (stripRowWidth B)) :=
  match (stripStepIndexEquiv B).symm i with
  | .inr (.inr j)=>some j
  | _=>none

lemma stripStepColumn_disjoint (B : ℕ) (k : Fin (B*B+stripRowWidth B)) :
    stripStepColumnTarget B (stripStepColumnInput B k)=none := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) k <;>
    simp only [stripStepColumnInput,Fin.addCases_left,Fin.addCases_right,stripStepNuWire,stripStepCandidateWire,
      fourWireA,fourWireB,stripStepColumnTarget,stripStepIndexEquiv,Equiv.symm_apply_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripRemovalLayout
-- END Solutions.StripRemovalLayout

-- BEGIN Solutions.StripCleanupFunction
section p2mFlat_Solutions_StripCleanupFunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev StripCleanupControl (N q r : ℕ) := Fin N×Fin (r+(q+q))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripCleanupFunction
-- END Solutions.StripCleanupFunction


-- BEGIN Solutions.PrefixArraySelection
section p2mFlat_Solutions_PrefixArraySelection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def prefixArraySumEmbedding (a b N : ℕ) (j : Fin N) : Fin a⊕Fin b ↪ Fin a⊕Fin (N*b) where
  toFun:=Sum.elim Sum.inl (fun k=>Sum.inr (finProdFinEquiv (j,k)))
  inj' := by
    intro x y h
    cases x with
    | inl x=>cases y with
      | inl y=>exact congrArg Sum.inl (Sum.inl.inj h)
      | inr y=>cases h
    | inr x=>cases y with
      | inl y=>cases h
      | inr y=>exact congrArg Sum.inr (congrArg Prod.snd (finProdFinEquiv.injective (Sum.inr.inj h)))

def prefixArraySelection (a b N : ℕ) (j : Fin N) : Fin (a+b) ↪ Fin (a+N*b) :=
  (finSumFinEquiv.symm.toEmbedding.trans (prefixArraySumEmbedding a b N j)).trans finSumFinEquiv.toEmbedding

def prefixArrayPack {a b N : ℕ} (A : Bits a) (D : Fin N → Bits b) : Bits (a+N*b) :=
  registerFiberEmbedding A (fun k=>D (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PrefixArraySelection
-- END Solutions.PrefixArraySelection


-- BEGIN Solutions.PrefixArrayReindexed
section p2mFlat_Solutions_PrefixArrayReindexed

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def prefixArrayReindexedSelection {v : ℕ} (a b N : ℕ) (j : Fin N) (p : Fin v ≃ Fin (a+b)) : Fin v ↪ Fin (a+N*b) :=
  p.toEmbedding.trans (prefixArraySelection a b N j)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PrefixArrayReindexed
-- END Solutions.PrefixArrayReindexed

-- BEGIN Solutions.StripPathFrame
section p2mFlat_Solutions_StripPathFrame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev StripExpandedIndex (B : ℕ) :=
  ((Fin (B*B)⊕Fin (B*B))⊕Fin (stripRowWidth B))⊕(Fin (stripRowWidth B)⊕Fin (stripRowWidth B))
abbrev StripFrameIndex (B : ℕ) :=
  (Fin (B*B)⊕Fin (stripRowWidth B))⊕(Fin (B*B)⊕(Fin (stripRowWidth B)⊕Fin (stripRowWidth B)))
abbrev stripSharedWidth (B : ℕ) : ℕ:=B*B+stripRowWidth B
abbrev stripSlotWidth (B : ℕ) : ℕ:=B*B+(stripRowWidth B+stripRowWidth B)

def stripStepExpand (B : ℕ) : StripStepIndex B ≃ StripExpandedIndex B :=
  Equiv.sumCongr (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)) (Equiv.refl _)

def stripFrameReorder (B : ℕ) : StripExpandedIndex B ≃ StripFrameIndex B where
  toFun
    | .inl (.inl (.inl i))=>.inr (.inl i)
    | .inl (.inl (.inr i))=>.inl (.inl i)
    | .inl (.inr i)=>.inl (.inr i)
    | .inr (.inl i)=>.inr (.inr (.inl i))
    | .inr (.inr i)=>.inr (.inr (.inr i))
  invFun
    | .inl (.inl i)=>.inl (.inl (.inr i))
    | .inl (.inr i)=>.inl (.inr i)
    | .inr (.inl i)=>.inl (.inl (.inl i))
    | .inr (.inr (.inl i))=>.inr (.inl i)
    | .inr (.inr (.inr i))=>.inr (.inr i)
  left_inv :=by intro x;rcases x with ((i|i)|i)|(i|i) <;> rfl
  right_inv :=by intro x;rcases x with (i|i)|(i|(i|i)) <;> rfl

def stripFrameIndexEquiv (B : ℕ) : StripFrameIndex B ≃ Fin (stripSharedWidth B+stripSlotWidth B) :=
  (Equiv.sumCongr finSumFinEquiv
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

/-  Move the active block's fixed smaller diagram into a per-step array slot;
the mutable endpoint diagram and candidate are shared between all steps. -/
def stripFrameWireEquiv (B : ℕ) : Fin (stripStepWidth B) ≃ Fin (stripSharedWidth B+stripSlotWidth B) :=
  (((stripStepIndexEquiv B).symm.trans (stripStepExpand B)).trans (stripFrameReorder B)).trans (stripFrameIndexEquiv B)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripPathFrame
-- END Solutions.StripPathFrame

-- BEGIN Solutions.StripStepColumnOracle
section p2mFlat_Solutions_StripStepColumnOracle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def stripStepEndpointFunction (B : ℕ) (x : Bits (B*B+stripRowWidth B)) : Bits (stripRowWidth B) :=
  stripEndpointColumnWord (Sum.elim (fun c=>x ((finProdFinEquiv c).castAdd (stripRowWidth B)))
    (fun j=>x (j.natAdd (B*B))))

def stripStepColumnPermutation (B : ℕ) : Bits (stripStepWidth B) ≃ Bits (stripStepWidth B) :=
  computedXorWirePermutation (stripStepColumnInput B) (stripStepColumnTarget B)
    (stripStepEndpointFunction B) (stripStepColumn_disjoint B)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripStepColumnOracle
-- END Solutions.StripStepColumnOracle

-- BEGIN Solutions.StripGridRemoval
section p2mFlat_Solutions_StripGridRemoval

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def boundedGridCellEncoding (B q : ℕ) (hq : B ≤ 2^q) : Fin (B*B) ↪ Bits (q+q) where
  toFun j:=cellCoordinateBits q (finProdFinEquiv.symm j)
  inj' := by
    intro i j he
    let a : Fin B×Fin B:=finProdFinEquiv.symm i
    let b : Fin B×Fin B:=finProdFinEquiv.symm j
    have hc : (a.1.val,a.2.val)=(b.1.val,b.2.val) :=
      naturalCellBits_injective ⟨a.1.isLt.trans_le hq,a.2.isLt.trans_le hq⟩
        ⟨b.1.isLt.trans_le hq,b.2.isLt.trans_le hq⟩ he
    have hab : a=b:=Prod.ext (Fin.ext (congrArg Prod.fst hc)) (Fin.ext (congrArg Prod.snd hc))
    exact finProdFinEquiv.symm.injective hab

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripGridRemoval
-- END Solutions.StripGridRemoval

-- BEGIN Solutions.StripStepGridOracle
section p2mFlat_Solutions_StripStepGridOracle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def stripStepCellEncoding (B : ℕ) : Fin (B*B) ↪ Bits (stripRowWidth B+stripRowWidth B) :=
  boundedGridCellEncoding B (stripRowWidth B) (dimension_extra_bit_bound B).le

def stripStepCellInput (B : ℕ) : Fin (stripRowWidth B+stripRowWidth B) → Fin (stripStepWidth B) :=
  Fin.addCases (stripStepRowWire B) (stripStepColWire B)

def stripStepGridTarget (B : ℕ) (i : Fin (stripStepWidth B)) : Option (Fin (B*B)) :=
  match (stripStepIndexEquiv B).symm i with
  | .inl (.inl j)=>Fin.addCases (fun _ : Fin (B*B)=>none) (fun k : Fin (B*B)=>some k) j
  | _=>none

lemma stripStepGridTarget_row (B : ℕ) (i : Fin (stripRowWidth B)) : stripStepGridTarget B (stripStepRowWire B i)=none :=by
  simp only [stripStepGridTarget,stripStepRowWire,stripStepIndexEquiv,fourWireC,Equiv.symm_apply_apply]
lemma stripStepGridTarget_col (B : ℕ) (i : Fin (stripRowWidth B)) : stripStepGridTarget B (stripStepColWire B i)=none :=by
  simp only [stripStepGridTarget,stripStepColWire,stripStepIndexEquiv,fourWireD,Equiv.symm_apply_apply]

lemma stripStepGrid_disjoint (B : ℕ) (k : Fin (stripRowWidth B+stripRowWidth B)) :
    stripStepGridTarget B (stripStepCellInput B k)=none := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) k <;>
    simp only [stripStepCellInput,Fin.addCases_left,Fin.addCases_right,stripStepGridTarget_row,stripStepGridTarget_col]

def stripStepGridPermutation (B : ℕ) : Bits (stripStepWidth B) ≃ Bits (stripStepWidth B) :=
  computedXorWirePermutation (stripStepCellInput B) (stripStepGridTarget B)
    (oneHotWord (stripStepCellEncoding B)) (stripStepGrid_disjoint B)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripStepGridOracle
-- END Solutions.StripStepGridOracle

-- BEGIN Solutions.StripStepRowCopies
section p2mFlat_Solutions_StripStepRowCopies

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def stripStepRowCopySource (B : ℕ) : StripStepIndex B → Option (StripStepIndex B)
  | .inr (.inl i)=>some (.inl (.inr i))
  | _=>none

def stripStepRowClearSource (B : ℕ) : StripStepIndex B → Option (StripStepIndex B)
  | .inl (.inr i)=>some (.inr (.inl i))
  | _=>none

lemma stripStepRowCopySource_clean (B : ℕ) :
    ∀ i j,stripStepRowCopySource B i=some j → stripStepRowCopySource B j=none := by
  intro i j h
  rcases i with (i|i)|(i|i) <;> simp_all [stripStepRowCopySource]
  all_goals subst j; rfl
lemma stripStepRowClearSource_clean (B : ℕ) :
    ∀ i j,stripStepRowClearSource B i=some j → stripStepRowClearSource B j=none := by
  intro i j h
  rcases i with (i|i)|(i|i) <;> simp_all [stripStepRowClearSource]
  all_goals subst j; rfl

def stripStepRowCopyPermutation (B : ℕ) : Bits (stripStepWidth B) ≃ Bits (stripStepWidth B) :=
  parallelXorWirePermutation (reindexWireSource (stripStepIndexEquiv B) (stripStepRowCopySource B))
    (reindexWireSource_clean _ _ (stripStepRowCopySource_clean B))

def stripStepRowClearPermutation (B : ℕ) : Bits (stripStepWidth B) ≃ Bits (stripStepWidth B) :=
  parallelXorWirePermutation (reindexWireSource (stripStepIndexEquiv B) (stripStepRowClearSource B))
    (reindexWireSource_clean _ _ (stripStepRowClearSource_clean B))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripStepRowCopies
-- END Solutions.StripStepRowCopies

-- BEGIN Solutions.StripStepClassical
section p2mFlat_Solutions_StripStepClassical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Store the sampled removable cell, erase it, and clear the temporary row. -/
def stripStepClassicalPermutation (B : ℕ) : Bits (stripStepWidth B) ≃ Bits (stripStepWidth B) :=
  (((stripStepRowCopyPermutation B).trans (stripStepColumnPermutation B)).trans
    (stripStepGridPermutation B)).trans (stripStepRowClearPermutation B)

def stripStepClassicalFactorCost (B : ℕ) : ℕ :=
  275*stripStepWidth B+
    (27*stripStepWidth B+62*(stripStepWidth B*(stripEndpointColumnCost B (stripRowWidth B)+4)))+
    (27*stripStepWidth B+62*(stripStepWidth B*((B*B)*(2*(stripRowWidth B+stripRowWidth B)+3)+4)))

def stripStepClassicalCircuitCost (B : ℕ) : ℕ:=stripStepWidth B+4*stripStepClassicalFactorCost B

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripStepClassical
-- END Solutions.StripStepClassical


-- BEGIN Solutions.StripPathStep
section p2mFlat_Solutions_StripPathStep

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev StripActiveRow (lam nu : YoungDiagram) (B : ℕ) :=
  {i : Fin B // lam.rowLen i.val < nu.rowLen i.val}

def stripPathStepUnitary (B : ℕ) (hB : 0 < B) : Matrix.unitaryGroup (Bits (stripStepWidth B)) ℂ :=
  basisPermutationUnitary (stripStepClassicalPermutation B)*
    liftWireUnitary (fourPrepSelection (B*B+B*B) (stripRowWidth B) (stripRowWidth B) (stripRowWidth B))
      (stripColumnControlled B hB)

/-  A single reverse Young-path step has precisely the positive F-column
amplitudes and records the removed cell while clearing its temporary row. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripPathStep
-- END Solutions.StripPathStep

-- BEGIN Solutions.StripPathStepCircuits
section p2mFlat_Solutions_StripPathStepCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate ENNReal
namespace RandomDimReduction.Channel

def stripPathStepCircuitCost (B r : ℕ) : ℕ :=
  stripStepWidth B+stripColumnCircuitCost B r+stripStepClassicalCircuitCost B

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripPathStepCircuits
-- END Solutions.StripPathStepCircuits


-- BEGIN Solutions.StripPathArenaCircuits
section p2mFlat_Solutions_StripPathArenaCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev stripPathArenaWidth (B N : ℕ) : ℕ:=stripSharedWidth B+N*stripSlotWidth B

def stripPathArenaSelection {B N : ℕ} (j : Fin N) : Fin (stripStepWidth B) ↪ Fin (stripPathArenaWidth B N) :=
  prefixArrayReindexedSelection (stripSharedWidth B) (stripSlotWidth B) N j (stripFrameWireEquiv B)

def stripPathArenaStep {B N : ℕ} (hB : 0 < B) (j : Fin N) : Matrix.unitaryGroup (Bits (stripPathArenaWidth B N)) ℂ :=
  liftWireUnitary (stripPathArenaSelection j) (stripPathStepUnitary B hB)

/-  Products act from right to left, so the final path box is removed first. -/
def stripPathArenaFactors (B N : ℕ) (hB : 0 < B) : List (Matrix.unitaryGroup (Bits (stripPathArenaWidth B N)) ℂ) :=
  List.ofFn (fun j : Fin N=>stripPathArenaStep hB j)

def stripPathArenaUnitary (B N : ℕ) (hB : 0 < B) : Matrix.unitaryGroup (Bits (stripPathArenaWidth B N)) ℂ :=
  (stripPathArenaFactors B N hB).prod

def stripPathArenaCircuitCost (B N r : ℕ) : ℕ:=stripPathArenaWidth B N+
  N*(stripPathArenaWidth B N+stripPathStepCircuitCost B (r+(stripPathArenaWidth B N+2)*N))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripPathArenaCircuits
-- END Solutions.StripPathArenaCircuits


-- BEGIN Solutions.StripCleanupCircuits
section p2mFlat_Solutions_StripCleanupCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev StripCleanupWire (N B q r : ℕ) :=
  BlockXorWire (StripCleanupControl N q r) (Fin N×HookGrid B) (Fin (stripSharedWidth B))
abbrev stripCleanupWidth (N B q r : ℕ) : ℕ:=Fintype.card (StripCleanupWire N B q r)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripCleanupCircuits
-- END Solutions.StripCleanupCircuits

-- BEGIN Solutions.StripPathArenaAction
section p2mFlat_Solutions_StripPathArenaAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def stripPathArenaPack {B N : ℕ} (nu : Bits (B*B)) (candidate : Bits (stripRowWidth B))
    (base : Fin N → Bits (B*B)) (history : Fin N → Bits (stripRowWidth B+stripRowWidth B)) : Bits (stripPathArenaWidth B N) :=
  prefixArrayPack (registerFiberEmbedding nu candidate) (fun j=>registerFiberEmbedding (base j) (history j))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripPathArenaAction
-- END Solutions.StripPathArenaAction

-- BEGIN Solutions.StripPathArenaPrefix
section p2mFlat_Solutions_StripPathArenaPrefix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def stripPathArenaPrefix (B N : ℕ) (hB : 0 < B) :
    (n : ℕ) → n ≤ N → Matrix.unitaryGroup (Bits (stripPathArenaWidth B N)) ℂ
  | 0,_=>1
  | n+1,hn=>stripPathArenaPrefix B N hB n (by omega)*stripPathArenaStep hB (⟨n,by omega⟩ : Fin N)

def stripCellWord (B : ℕ) (c : ℕ×ℕ) : Bits (stripRowWidth B+stripRowWidth B) :=
  registerFiberEmbedding (constantWord (stripRowWidth B) c.1) (constantWord (stripRowWidth B) c.2)

def stripTableauHistory {B N n : ℕ} (T : YoungTableau n) (hn : n ≤ N)
    (H : Fin N → Bits (stripRowWidth B+stripRowWidth B)) : Fin N → Bits (stripRowWidth B+stripRowWidth B) :=
  fun j=>if hj : j.val < n then stripCellWord B (T.val ⟨j.val,hj⟩) else H j

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripPathArenaPrefix
-- END Solutions.StripPathArenaPrefix

-- BEGIN Solutions.StripCleanupWireLayout
section p2mFlat_Solutions_StripCleanupWireLayout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev StripCleanupRawWire (N B r : ℕ) :=
  (Fin N×Fin r) ⊕ (Fin (stripSharedWidth B) ⊕
    ((Fin N×Fin (B*B)) ⊕ (Fin N×Fin (stripRowWidth B+stripRowWidth B))))

def stripCleanupRawEquiv (N B r : ℕ) : StripCleanupRawWire N B r ≃ StripCleanupWire N B (stripRowWidth B) r where
  toFun
    | .inl (i,k)=>.inl (i,k.castAdd (stripRowWidth B+stripRowWidth B))
    | .inr (.inl s)=>.inr (.inr s)
    | .inr (.inr (.inl (i,b)))=>.inr (.inl (i,finProdFinEquiv.symm b))
    | .inr (.inr (.inr (i,h)))=>.inl (i,h.natAdd r)
  invFun
    | .inl (i,k)=>Fin.addCases (fun k=>.inl (i,k))
        (fun k=>.inr (.inr (.inr (i,k)))) k
    | .inr (.inl (i,c))=>.inr (.inr (.inl (i,finProdFinEquiv c)))
    | .inr (.inr s)=>.inr (.inl s)
  left_inv:=by
    intro w
    cases w with
    | inl w=>rcases w with ⟨i,k⟩;simp only [Fin.addCases_left]
    | inr w=>cases w with
      | inl s=>rfl
      | inr w=>cases w with
        | inl w=>rcases w with ⟨i,b⟩;simp only [Equiv.apply_symm_apply]
        | inr w=>rcases w with ⟨i,h⟩;simp only [Fin.addCases_right]
  right_inv:=by
    intro w
    cases w with
    | inl w=>
      rcases w with ⟨i,k⟩
      refine Fin.addCases (fun k=>?_) (fun k=>?_) k
      · simp only [Fin.addCases_left]
      · simp only [Fin.addCases_right]
    | inr w=>cases w with
      | inl w=>rcases w with ⟨i,c⟩;simp only [Equiv.symm_apply_apply]
      | inr s=>rfl

def stripArenaWireSumEquiv (N B : ℕ) : Fin (stripPathArenaWidth B N) ≃
    Fin (stripSharedWidth B) ⊕ ((Fin N×Fin (B*B)) ⊕ (Fin N×Fin (stripRowWidth B+stripRowWidth B))) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
    (finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm).trans
      (Equiv.prodSumDistrib _ _ _))))

/-  A static wire identification places the original arena alongside its
color register in the cleanup circuit's control/target/rest layout. -/
def stripArenaCleanupSelection (N B r : ℕ) : Fin (stripPathArenaWidth B N) ↪
    Fin (stripCleanupWidth N B (stripRowWidth B) r) :=
  ((Function.Embedding.inr : Fin (stripPathArenaWidth B N) ↪ Fin (N*r)⊕Fin (stripPathArenaWidth B N)).trans
    ((Equiv.sumCongr finProdFinEquiv.symm (stripArenaWireSumEquiv N B)).trans
      (stripCleanupRawEquiv N B r)).toEmbedding).trans (Fintype.equivFin _).toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripCleanupWireLayout
-- END Solutions.StripCleanupWireLayout

-- BEGIN Solutions.StripCleanupPackedLayout
section p2mFlat_Solutions_StripCleanupPackedLayout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def stripCleanupSumFrame (N B r : ℕ) : Fin (N*r)⊕Fin (stripPathArenaWidth B N) ≃
    Fin (stripCleanupWidth N B (stripRowWidth B) r) :=
  ((Equiv.sumCongr finProdFinEquiv.symm (stripArenaWireSumEquiv N B)).trans
    (stripCleanupRawEquiv N B r)).trans (Fintype.equivFin _)

def stripCleanupPacked {N B r : ℕ} (color : Fin N → Bits r)
    (shared : Bits (stripSharedWidth B)) (base : Fin N → Bits (B*B))
    (history : Fin N → Bits (stripRowWidth B+stripRowWidth B)) :
    Bits (stripCleanupWidth N B (stripRowWidth B) r) :=
  finiteWireEncoding (Fintype.equivFin _)
    (blockXorPack (fun p : StripCleanupControl N (stripRowWidth B) r=>Fin.addCases (color p.1) (history p.1) p.2)
      (fun jc : Fin N×HookGrid B=>base jc.1 (finProdFinEquiv jc.2)) shared)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripCleanupPackedLayout
-- END Solutions.StripCleanupPackedLayout

-- BEGIN Solutions.StripArenaPreparationEmpty
section p2mFlat_Solutions_StripArenaPreparationEmpty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def stripZeroCell (B : ℕ) : Bits (stripRowWidth B+stripRowWidth B):=
  registerFiberEmbedding (fun _=>false) (fun _=>false)

def stripArenaPreparedVector {B N : ℕ} {nu : YoungDiagram} (p : HorizontalStripChain nu)
    (hB : nu.cells.card ≤ B) (hn : nu.cells.card ≤ N)
    (base : Fin N → Bits (B*B)) (history : Fin N → Bits (stripRowWidth B+stripRowWidth B)) :
    Bits (stripPathArenaWidth B N) → ℂ :=
  ∑ T : SYT nu,stripChainVector p B hB T • basisColumn
    (stripPathArenaPack (flattenHookGrid (diagramHookGrid B ⊥)) (fun _=>false) base
      (stripTableauHistory T.val hn history))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripArenaPreparationEmpty
-- END Solutions.StripArenaPreparationEmpty

-- BEGIN Solutions.StripRowTableaux
section p2mFlat_Solutions_StripRowTableaux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def stripRemovedDiagram {lam nu : YoungDiagram} {B : ℕ} (h : OAI.Saxl.HorizontalStrip lam nu)
    (i : StripActiveRow lam nu B) : YoungDiagram :=
  eraseYoungCorner nu (i.val.val,nu.rowLen i.val.val-1) (horizontalStrip_row_corner h i.val.val i.property)

def stripRemovedEdge {lam nu : YoungDiagram} {B : ℕ} (h : OAI.Saxl.HorizontalStrip lam nu)
    (i : StripActiveRow lam nu B) : YoungEdge (stripRemovedDiagram h i) nu :=eraseYoungCorner_edge nu _ _

abbrev StripRowTableau {lam nu : YoungDiagram} {B : ℕ} (h : OAI.Saxl.HorizontalStrip lam nu) :=
  (i : StripActiveRow lam nu B) × SYT (stripRemovedDiagram h i)

def appendStripRowTableau {lam nu : YoungDiagram} {B : ℕ} (h : OAI.Saxl.HorizontalStrip lam nu)
    (p : StripRowTableau (B:=B) h) : SYT nu:=appendStandardTableau (stripRemovedEdge h p.1) p.2

lemma appendStripRowTableau_last {lam nu : YoungDiagram} {B : ℕ} (h : OAI.Saxl.HorizontalStrip lam nu)
    (hp : 0 < nu.cells.card) (p : StripRowTableau (B:=B) h) :
    (appendStripRowTableau h p).val.val ⟨nu.cells.card-1,by omega⟩=
      (p.1.val.val,nu.rowLen p.1.val.val-1) := by
  have he:=appendStandardTableau_last (stripRemovedEdge h p.1) p.2
  have hc:=youngEdge_card (stripRemovedEdge h p.1)
  have hi : (⟨nu.cells.card-1,by omega⟩ : Fin nu.cells.card)=
      Fin.cast (youngEdge_card (stripRemovedEdge h p.1)).symm (Fin.last (stripRemovedDiagram h p.1).cells.card) := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_last]
    omega
  rw [hi]
  exact he.trans (youngEdgeCorner_erase nu _ _)

lemma appendStripRowTableau_injective {lam nu : YoungDiagram} {B : ℕ}
    (h : OAI.Saxl.HorizontalStrip lam nu) (hp : 0 < nu.cells.card) :
    Function.Injective (appendStripRowTableau (B:=B) h) := by
  rintro ⟨i,T⟩ ⟨j,U⟩ he
  have hlast:=congrArg (fun V : SYT nu=>V.val.val ⟨nu.cells.card-1,by omega⟩) he
  rw [appendStripRowTableau_last h hp,appendStripRowTableau_last h hp] at hlast
  have hij : i=j:=Subtype.ext (Fin.ext (congrArg Prod.fst hlast))
  subst j
  have hTU : T=U:=appendStandardTableau_injective (stripRemovedEdge h i) he
  subst U
  rfl

def stripRowTableauEmbedding {lam nu : YoungDiagram} {B : ℕ}
    (h : OAI.Saxl.HorizontalStrip lam nu) (hp : 0 < nu.cells.card) : StripRowTableau (B:=B) h ↪ SYT nu :=
  ⟨appendStripRowTableau h,appendStripRowTableau_injective h hp⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripRowTableaux
-- END Solutions.StripRowTableaux

-- BEGIN Solutions.StripRowExpansion
section p2mFlat_Solutions_StripRowExpansion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def shapeCastStandardTableau {mu nu : YoungDiagram} (he : mu=nu) (T : SYT mu) : SYT nu:=he ▸ T

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripRowExpansion
-- END Solutions.StripRowExpansion






-- BEGIN Solutions.FiniteBlockRecover
section p2mFlat_Solutions_FiniteBlockRecover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def blockRecoverInput {I J K : Type} [Fintype I] [Fintype J] [Fintype K] :
    Fin (Fintype.card J) → BlockXorWire I J K :=
  fun j => .inr (.inl ((Fintype.equivFin J).symm j))

def blockRecoverTarget {I J K : Type} [Fintype I] : BlockXorWire I J K → Option (Fin (Fintype.card I))
  | .inl i => some (Fintype.equivFin I i)
  | _ => none

lemma blockRecover_disjoint {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (i : Fin (Fintype.card J)) : blockRecoverTarget (blockRecoverInput (I:=I) (J:=J) (K:=K) i)=none := rfl

def blockRecoverPermutation {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (g : (J → Bool) → I → Bool) : Bits (Fintype.card (BlockXorWire I J K)) ≃ Bits (Fintype.card (BlockXorWire I J K)) :=
  finiteComputedXorPermutation blockRecoverInput blockRecoverTarget (blockXorBooleanFunction g) blockRecover_disjoint

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteBlockRecover
-- END Solutions.FiniteBlockRecover

-- BEGIN Solutions.FiniteEncodingSwitch
section p2mFlat_Solutions_FiniteEncodingSwitch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def finiteEncodingSwitch {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : (I → Bool) → J → Bool) (g : (J → Bool) → I → Bool) :
    Bits (Fintype.card (BlockXorWire I J K)) ≃ Bits (Fintype.card (BlockXorWire I J K)) :=
  (blockXorFinitePermutation (K:=K) f).trans (blockRecoverPermutation (K:=K) g)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteEncodingSwitch
-- END Solutions.FiniteEncodingSwitch


-- BEGIN Solutions.FourierTableauFormat
section p2mFlat_Solutions_FourierTableauFormat

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev TableauFormatWire (n q : ℕ) := BlockXorWire (Fin (n*(q+q))) (TableauFourierHistory n) PEmpty
abbrev tableauFormatWidth (n q : ℕ) := Fintype.card (TableauFormatWire n q)

def tableauFormatPermutation (n q : ℕ) : Bits (tableauFormatWidth n q) ≃ Bits (tableauFormatWidth n q) :=
  finiteEncodingSwitch (K:=PEmpty) (tableauFourierHistory q) (tableauFourierRecover q)

def tableauFormatInput {n : ℕ} (q : ℕ) (T : YoungTableau n) : Bits (tableauFormatWidth n q) :=
  finiteWireEncoding (Fintype.equivFin _) (blockXorPack (tableauBitWord q T) (fun _ => false) (fun i : PEmpty => nomatch i))

def tableauFormatOutput {n : ℕ} (q : ℕ) (T : YoungTableau n) : Bits (tableauFormatWidth n q) :=
  finiteWireEncoding (Fintype.equivFin _) (blockXorPack (fun _ => false) (tableauFourierHistoryPack T) (fun i : PEmpty => nomatch i))

def tableauFormatCircuitCost (n q : ℕ) : ℕ :=
  (27*tableauFormatWidth n q+62*(tableauFormatWidth n q*(Fintype.card (TableauFourierHistory n)*(n*(4*q+11)+3)+4)))+
  (27*tableauFormatWidth n q+62*(tableauFormatWidth n q*(n*(q+q)*((q+q)*(n*n*10+3))+4)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierTableauFormat
-- END Solutions.FourierTableauFormat

-- BEGIN Solutions.SchurOutputArena
section p2mFlat_Solutions_SchurOutputArena

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev SchurOutputExtra (n : ℕ) := Fin (stripSharedWidth n) ⊕
  ((Fin n×Fin (n*n)) ⊕ (Fin n×Fin ((qubits n+1)+(qubits n+1))))
abbrev SchurOutputWire (n r : ℕ) := WordCosetWire n r (qubits n+1) ⊕ SchurOutputExtra n
abbrev schurOutputWidth (n r : ℕ) := Fintype.card (SchurOutputWire n r)

def schurOutputCosetSelection (n r : ℕ) : Fin (wordCosetWidth n r (qubits n+1)) ↪ Fin (schurOutputWidth n r) :=
  (((Fintype.equivFin _).symm.toEmbedding).trans Function.Embedding.inl).trans (Fintype.equivFin _).toEmbedding

def schurOutputGTWire {n r : ℕ} : StripCleanupRawWire n n r → SchurOutputWire n r
  | .inl (i,k) => .inl (cosetSortedWire (finProdFinEquiv (i,k)))
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl p)) => .inr (.inr (.inl p))
  | .inr (.inr (.inr p)) => .inr (.inr (.inr p))

lemma schurOutputGTWire_injective (n r : ℕ) : Function.Injective (@schurOutputGTWire n r) := by
  intro a b he
  rcases a with a|(a|(a|a)) <;> rcases b with b|(b|(b|b)) <;>
    simp only [schurOutputGTWire,cosetSortedWire,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at he
  all_goals try contradiction
  · have h : a=b := (finProdFinEquiv : Fin n×Fin r ≃ _).injective he
    subst b
    rfl
  all_goals cases he;rfl

def schurOutputGTSelection (n r : ℕ) :
    Fin (stripCleanupWidth n n (stripRowWidth n) r) ↪ Fin (schurOutputWidth n r) :=
  (((Fintype.equivFin _).symm.toEmbedding.trans (stripCleanupRawEquiv n n r).symm.toEmbedding).trans
    ⟨schurOutputGTWire,schurOutputGTWire_injective n r⟩).trans (Fintype.equivFin _).toEmbedding

def schurOutputFormatWire {n r : ℕ} : TableauFormatWire n (qubits n+1) → SchurOutputWire n r
  | .inl i => .inr (.inr (.inr (finProdFinEquiv.symm i)))
  | .inr (.inl (.inl p)) => .inl (cosetWorkWire (.inr (.inr (.inl p))))
  | .inr (.inl (.inr p)) => .inl (cosetWorkWire (.inr (.inr (.inr (.inl p)))))
  | .inr (.inr p) => nomatch p

lemma schurOutputFormatWire_injective (n r : ℕ) : Function.Injective (@schurOutputFormatWire n r) := by
  intro a b he
  rcases a with a|((a|a)|a) <;> rcases b with b|((b|b)|b)
  all_goals try exact PEmpty.elim a
  all_goals try exact PEmpty.elim b
  all_goals simp only [schurOutputFormatWire,cosetWorkWire,Sum.inl.injEq,Sum.inr.injEq,
    Sum.inl_ne_inr,Sum.inr_ne_inl] at he
  all_goals try contradiction
  · have h := (finProdFinEquiv.symm).injective he;cases h;rfl
  all_goals cases he;rfl

def schurOutputFormatSelection (n r : ℕ) :
    Fin (tableauFormatWidth n (qubits n+1)) ↪ Fin (schurOutputWidth n r) :=
  (((Fintype.equivFin _).symm.toEmbedding).trans
    ⟨schurOutputFormatWire,schurOutputFormatWire_injective n r⟩).trans (Fintype.equivFin _).toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputArena
-- END Solutions.SchurOutputArena

-- BEGIN Solutions.SchurOutputStates
section p2mFlat_Solutions_SchurOutputStates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputIndexBits {n r : ℕ} (beta : Bits (n*r)) (Q : Bits (n*((qubits n+1)+(qubits n+1))))
    (F : TableauFourierHistory n → Bool) (shared : Bits (stripSharedWidth n))
    (base : Fin n → Bits (n*n)) (H : Fin n → Bits ((qubits n+1)+(qubits n+1))) : SchurOutputWire n r → Bool
  | .inl (.inl _) => false
  | .inl (.inr (.inl _)) => false
  | .inl (.inr (.inr (.inl i))) => beta i
  | .inl (.inr (.inr (.inr (.inl _)))) => false
  | .inl (.inr (.inr (.inr (.inr (.inl (.inl p)))))) => Q (finProdFinEquiv p)
  | .inl (.inr (.inr (.inr (.inr (.inl (.inr (.inl _))))))) => true
  | .inl (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inl p)))))))) => F (.inl p)
  | .inl (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl p))))))))) => F (.inr p)
  | .inl (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr _))))))))) => false
  | .inl (.inr (.inr (.inr (.inr (.inr _))))) => false
  | .inr (.inl i) => shared i
  | .inr (.inr (.inl p)) => base p.1 p.2
  | .inr (.inr (.inr p)) => H p.1 p.2

def schurOutputBits {n r : ℕ} (beta : Bits (n*r)) (Q : Bits (n*((qubits n+1)+(qubits n+1))))
    (F : TableauFourierHistory n → Bool) (shared : Bits (stripSharedWidth n))
    (base : Fin n → Bits (n*n)) (H : Fin n → Bits ((qubits n+1)+(qubits n+1))) : Bits (schurOutputWidth n r) :=
  finiteWireEncoding (Fintype.equivFin _) (schurOutputIndexBits beta Q F shared base H)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputStates
-- END Solutions.SchurOutputStates

-- BEGIN Solutions.HookContentWordOutputResources
section p2mFlat_Solutions_HookContentWordOutputResources

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent

def wordOutputCost (B q : ℕ) : ℕ:=wordTableauCost B q+B*B*q*(2*q^2+10*q+10)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentWordOutputResources
-- END Solutions.HookContentWordOutputResources

-- BEGIN Solutions.HookContentSlotFrame
section p2mFlat_Solutions_HookContentSlotFrame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

abbrev SlotFrameInput (B q : ℕ) := HookGrid B ⊕ (HookGrid B×Fin q)
def slotOffset {B : ℕ} (c : HookGrid B) : ℕ := B+1+c.1.val-c.2.val

def slotFrame {B q : ℕ} (x : SlotFrameInput B q → Bool) : WordFrame B q → Bool :=
  framePack (fun c => x (.inl c))
    (fun c => if x (.inl c) then WordOp.wordValue .add (fun j => x (.inr (c,j)))
      (constantWord q (slotOffset c)) else constantWord q B) (fun _ => false)

def slotsInput {B b : ℕ} (q : ℕ) (grid : HookGrid B → Bool) (x : StaticContentSlots B b) : SlotFrameInput B q → Bool :=
  Sum.elim grid (fun p => constantWord q (x p.1).val p.2)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentSlotFrame
-- END Solutions.HookContentSlotFrame

-- BEGIN Solutions.MaskedTableauRank
section p2mFlat_Solutions_MaskedTableauRank

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def sortCellValue {B q : ℕ} (x : SlotFrameInput B q → Bool) (c : HookGrid B) : ℕ :=
  binaryValue (fun j => x (.inr (c,j)))

def maskedEarlier {B q : ℕ} (x : SlotFrameInput B q → Bool) (c d : HookGrid B) : Prop :=
  x (.inl d)=true ∧ (if cellCode d < cellCode c then sortCellValue x d ≤ sortCellValue x c
    else sortCellValue x d < sortCellValue x c)

def maskedRankIndicators {B q : ℕ} (x : SlotFrameInput B q → Bool) (c : HookGrid B) : Fin (B*B) → Bool :=
  fun j => predicateBit (maskedEarlier x c (codeCell j))

def maskedRankOneHot {B q : ℕ} (x : SlotFrameInput B q → Bool) (c : HookGrid B) : Fin (B*B+1) → Bool :=
  unaryCount (maskedRankIndicators x c)

def maskedRankCost (B q : ℕ) : ℕ := B*B*(11*q+5)+20*(B*B+1)^2

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_MaskedTableauRank
-- END Solutions.MaskedTableauRank

-- BEGIN Solutions.SortedTableauWordProgram
section p2mFlat_Solutions_SortedTableauWordProgram

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

/-  A fixed grid of sorted letters. Every present cell contributes at its
unique stable rank; unused positions have the all-zero word. -/
def sortedTableauWord {B q : ℕ} (x : SlotFrameInput B q → Bool) (j : Fin (B*B)) : Fin q → Bool :=
  fun k => ∑ c : HookGrid B,x (.inl c)*maskedRankOneHot x c j.castSucc*x (.inr (c,k))

def sortedTableauWordCost (B q : ℕ) : ℕ := B*B*q*(B*B*(maskedRankCost B q+6)+3)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_SortedTableauWordProgram
-- END Solutions.SortedTableauWordProgram

-- BEGIN Solutions.TableauWeylDataProgram
section p2mFlat_Solutions_TableauWeylDataProgram

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

abbrev WeylComparisonInput (B q : ℕ) := SlotFrameInput B q ⊕ (Fin (B*B)×Fin q)

def weylBasePredicate {B q : ℕ} (x : WeylComparisonInput B q → Bool) (p : Fin (B*B)×HookGrid B) : Prop :=
  x (.inl (.inl p.2))=true ∧
    binaryValue (fun k => x (.inl (.inr (p.2,k)))) < binaryValue (fun k => x (.inr (p.1,k)))

abbrev TableauWeylOutput (B q : ℕ) := (Fin (B*B)×Fin q) ⊕ (Fin (B*B)×HookGrid B)

def tableauWeylData {B q : ℕ} (x : SlotFrameInput B q → Bool) : TableauWeylOutput B q → Bool :=
  Sum.elim (fun p => sortedTableauWord x p.1 p.2)
    (fun p => predicateBit (weylBasePredicate (Sum.elim x (fun p => sortedTableauWord x p.1 p.2)) p))

def tableauWeylDataCost (B q : ℕ) : ℕ :=
  sortedTableauWordCost B q+(B*B)*(B*B)*(11*q+4)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_TableauWeylDataProgram
-- END Solutions.TableauWeylDataProgram

-- BEGIN Solutions.TableauOutputPreparationData
section p2mFlat_Solutions_TableauOutputPreparationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def outputTableauPosition {n : ℕ} (hn : 0 < n) (j : Fin n) : Fin (n*n) :=
  ⟨j.val,j.isLt.trans_le (by nlinarith : n ≤ n*n)⟩

def tableauOutputPreparationData {n r : ℕ} (hn : 0 < n) (x : HookContent.SlotFrameInput n r → Bool) :
    SchurOutputWire n r → Bool :=
  schurOutputIndexBits
    (fun i => HookContent.tableauWeylData x
      (.inl (outputTableauPosition hn (finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2)))
    (fun _ => false) (fun _ => false)
    (Fin.addCases (fun i => x (.inl (finProdFinEquiv.symm i))) (fun _ => false))
    (fun j i => HookContent.tableauWeylData x (.inr (outputTableauPosition hn j,finProdFinEquiv.symm i)))
    (fun _ _ => false)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauOutputPreparationData
-- END Solutions.TableauOutputPreparationData

-- BEGIN Solutions.AlphabetStripCoordinates
section p2mFlat_Solutions_AlphabetStripCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def alphabetStripTableauEquiv (nu : YoungDiagram) (d : ℕ) : AlphabetStripMultiplicity nu d ≃ BoundedSemistandard nu d :=
  (Equiv.sigmaCongrRight (fun A : Finset (Fin d) => stripChainEquivGapless nu A.card)).trans (semistandardAlphabetEquiv nu d).symm

lemma alphabetStripMultiplicity_card {n d : ℕ} (lam : Shape n) :
    Fintype.card (AlphabetStripMultiplicity lam.val d)=weylDim d lam :=
  (Fintype.card_congr (alphabetStripTableauEquiv lam.val d)).trans (weylDim_eq_card_boundedSemistandard lam).symm

def alphabetStripWeylCoordinates {n d : ℕ} (lam : Shape n) : AlphabetStripMultiplicity lam.val d ≃ Fin (weylDim d lam) :=
  (Fintype.equivFin _).trans (finCongr (alphabetStripMultiplicity_card lam))

def shapeStripSchurCoordinates (n d : ℕ) : ShapeStripIndex n d ≃ SchurIndex n d :=
  Equiv.sigmaCongrRight (fun lam => Equiv.prodCongr (Equiv.refl _) (alphabetStripWeylCoordinates lam))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_AlphabetStripCoordinates
-- END Solutions.AlphabetStripCoordinates

-- BEGIN Solutions.TableauStableCellIndex
section p2mFlat_Solutions_TableauStableCellIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def diagramStableCellIndex {nu : YoungDiagram} {B : ℕ} (hB : nu.cells.card ≤ B) : nu.cells ↪ Fin (B*B) where
  toFun c := ⟨cellCode (diagramCellGrid hB c),cellCode_bound _⟩
  inj' := by
    intro c d he
    have hg := cellCode_injective B (congrArg Fin.val he)
    apply Subtype.ext
    exact congrArg (fun c : HookGrid B => (c.1.val,c.2.val)) hg

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_TableauStableCellIndex
-- END Solutions.TableauStableCellIndex

-- BEGIN Solutions.MaskedTableauRankCorrectness
section p2mFlat_Solutions_MaskedTableauRankCorrectness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def tableauSortInput {nu : YoungDiagram} {b B : ℕ} (q : ℕ) (T : BoundedSemistandard nu b) : SlotFrameInput B q → Bool :=
  Sum.elim (diagramHookGrid B nu) (tableauGridCode (B:=B) q T)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_MaskedTableauRankCorrectness
-- END Solutions.MaskedTableauRankCorrectness






-- BEGIN Solutions.TableauWeylStripEncoding
section p2mFlat_Solutions_TableauWeylStripEncoding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def padTableauPosition {nu : YoungDiagram} {B : ℕ} (hB : nu.cells.card ≤ B) (i : Fin nu.cells.card) : Fin (B*B) :=
  ⟨i.val,by
    have hi := i.isLt
    have hpos : 0 < B := (Nat.zero_le i.val).trans_lt (hi.trans_le hB)
    have hBB : B ≤ B*B := by nlinarith
    exact hi.trans_le (hB.trans hBB)⟩

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_TableauWeylStripEncoding
-- END Solutions.TableauWeylStripEncoding



-- BEGIN Solutions.SchurOutputGTPreparation
section p2mFlat_Solutions_SchurOutputGTPreparation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputGTUnitary (n r : ℕ) (hn : 0 < n) : Matrix.unitaryGroup (Bits (schurOutputWidth n r)) ℂ :=
  liftWireUnitary (schurOutputGTSelection n r)
    (liftWireUnitary (stripArenaCleanupSelection n n r) (stripPathArenaUnitary n n hn))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputGTPreparation
-- END Solutions.SchurOutputGTPreparation


-- BEGIN Solutions.SchurOutputFormatter
section p2mFlat_Solutions_SchurOutputFormatter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputFormatUnitary (n r : ℕ) : Matrix.unitaryGroup (Bits (schurOutputWidth n r)) ℂ :=
  liftWireUnitary (schurOutputFormatSelection n r)
    (basisPermutationUnitary (tableauFormatPermutation n (qubits n+1)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputFormatter
-- END Solutions.SchurOutputFormatter

-- BEGIN Solutions.SchurOutputGTFormat
section p2mFlat_Solutions_SchurOutputGTFormat

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputGTFormatUnitary (n r : ℕ) (hn : 0 < n) : Matrix.unitaryGroup (Bits (schurOutputWidth n r)) ℂ :=
  schurOutputFormatUnitary n r*schurOutputGTUnitary n r hn

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputGTFormat
-- END Solutions.SchurOutputGTFormat

-- BEGIN Solutions.SchurOutputCosetStates
section p2mFlat_Solutions_SchurOutputCosetStates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputCosetPack {n r : ℕ} (x : Bits (wordCosetWidth n r (qubits n+1)))
    (shared : Bits (stripSharedWidth n)) (base : Fin n → Bits (n*n))
    (H : Fin n → Bits ((qubits n+1)+(qubits n+1))) : Bits (schurOutputWidth n r) :=
  finiteWireEncoding (Fintype.equivFin _) (Sum.elim (fun w => x (Fintype.equivFin _ w))
    (Sum.elim shared (Sum.elim (fun p => base p.1 p.2) (fun p => H p.1 p.2))))

lemma schurOutputCosetSelection_at {n r : ℕ} (w : WordCosetWire n r (qubits n+1)) :
    schurOutputCosetSelection n r (Fintype.equivFin _ w)=Fintype.equivFin _ (.inl w : SchurOutputWire n r) := by
  simp only [schurOutputCosetSelection,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Function.Embedding.inl_apply,Equiv.symm_apply_apply]

lemma schurOutputCosetPack_selected {n r : ℕ} (x : Bits (wordCosetWidth n r (qubits n+1)))
    (shared : Bits (stripSharedWidth n)) (base : Fin n → Bits (n*n))
    (H : Fin n → Bits ((qubits n+1)+(qubits n+1))) :
    (fun i => schurOutputCosetPack x shared base H (schurOutputCosetSelection n r i))=x := by
  funext i
  obtain ⟨w,rfl⟩ := (Fintype.equivFin (WordCosetWire n r (qubits n+1))).surjective i
  rw [schurOutputCosetSelection_at]
  simp only [schurOutputCosetPack,finiteWireEncoding,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Sum.elim_inl]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputCosetStates
-- END Solutions.SchurOutputCosetStates




-- BEGIN Solutions.SchurOutputCosetIsometry
section p2mFlat_Solutions_SchurOutputCosetIsometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputCosetEmbedding {n r : ℕ} (shared : Bits (stripSharedWidth n)) (base : Fin n → Bits (n*n))
    (H : Fin n → Bits ((qubits n+1)+(qubits n+1))) :
    Bits (wordCosetWidth n r (qubits n+1)) ↪ Bits (schurOutputWidth n r) where
  toFun x := schurOutputCosetPack x shared base H
  inj' := by
    intro x y he
    have h := congrArg (fun z => fun i => z (schurOutputCosetSelection n r i)) he
    simpa only [schurOutputCosetPack_selected] using h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputCosetIsometry
-- END Solutions.SchurOutputCosetIsometry

-- BEGIN Solutions.SchurOutputColumnPreparation
section p2mFlat_Solutions_SchurOutputColumnPreparation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputColumnInput {n r d : ℕ} (hfit : d ≤ 2^r) (l : Shape n)
    (Q : Fin (spechtDim l)) (p : AlphabetStripMultiplicity l.val d) : Bits (schurOutputWidth n r) :=
  schurOutputBits (shapeStripLabel hfit l p.1 p.2).val.val
    (tableauBitWord (qubits n+1) (youngFiniteTableau l Q)) (fun _ => false)
    (registerFiberEmbedding (flattenHookGrid (diagramHookGrid n l.val)) (fun _ => false))
    (fun j => flattenHookGrid (diagramHookGrid n (stripChainBase p.2.val (Fin.cast l.property.1.symm j))))
    (fun _ => stripZeroCell n)

def schurOutputColumnEmbedding {n r d : ℕ} (l : Shape n) (p : AlphabetStripMultiplicity l.val d) :
    Bits (wordCosetWidth n r (qubits n+1)) ↪ Bits (schurOutputWidth n r) :=
  schurOutputCosetEmbedding
    (registerFiberEmbedding (flattenHookGrid (diagramHookGrid n ⊥)) (fun _ => false))
    (fun j => flattenHookGrid (diagramHookGrid n (stripChainBase p.2.val (Fin.cast l.property.1.symm j))))
    (fun _ _ => false)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputColumnPreparation
-- END Solutions.SchurOutputColumnPreparation


-- BEGIN Solutions.SharedRegisterWires
section p2mFlat_Solutions_SharedRegisterWires

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def unselectedComplementEquiv {v w : ℕ} (e : Fin v ↪ Fin w) :
    Unselected e ≃ {j : Fin w // j∉Set.range e} :=
  Equiv.subtypeEquivRight (fun _ => by simp only [Set.mem_range,not_exists])

def selectedWireSumEquiv {v w : ℕ} (e : Fin v ↪ Fin w) : Fin v⊕Unselected e ≃ Fin w :=
  (Equiv.sumCongr e.toEquivRange (unselectedComplementEquiv e)).trans (Equiv.sumCompl (fun j => j∈Set.range e))

abbrev SharedRegisterWire {v w₀ w₁ : ℕ} (e₀ : Fin v ↪ Fin w₀) (_e₁ : Fin v ↪ Fin w₁) := Fin w₁⊕Unselected e₀
abbrev sharedRegisterWidth {v w₀ w₁ : ℕ} (e₀ : Fin v ↪ Fin w₀) (e₁ : Fin v ↪ Fin w₁) :=
  Fintype.card (SharedRegisterWire e₀ e₁)

def sharedInputSelection {v w₀ w₁ : ℕ} (e₀ : Fin v ↪ Fin w₀) (e₁ : Fin v ↪ Fin w₁) :
    Fin w₀ ↪ Fin (sharedRegisterWidth e₀ e₁) :=
  (((selectedWireSumEquiv e₀).symm.toEmbedding).trans
    (Function.Embedding.sumMap e₁ (Function.Embedding.refl _))).trans (Fintype.equivFin _).toEmbedding

def sharedOutputSelection {v w₀ w₁ : ℕ} (e₀ : Fin v ↪ Fin w₀) (e₁ : Fin v ↪ Fin w₁) :
    Fin w₁ ↪ Fin (sharedRegisterWidth e₀ e₁) :=
  Function.Embedding.inl.trans (Fintype.equivFin _).toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SharedRegisterWires
-- END Solutions.SharedRegisterWires

-- BEGIN Solutions.SchurOutputSpechtInitialization
section p2mFlat_Solutions_SchurOutputSpechtInitialization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputSpechtSelection (n r : ℕ) : Fin (n*((qubits n+1)+(qubits n+1))) ↪ Fin (schurOutputWidth n r) :=
  (wordCosetTableauSelection n r (qubits n+1)).trans (schurOutputCosetSelection n r)

def schurOutputSpechtIndexBits {n r : ℕ} (Q : Bits (n*((qubits n+1)+(qubits n+1)))) : SchurOutputWire n r → Bool
  | .inl (.inr (.inr (.inr (.inr (.inl (.inl p)))))) => Q (finProdFinEquiv p)
  | _ => false

def schurOutputSpechtBits {n r : ℕ} (Q : Bits (n*((qubits n+1)+(qubits n+1)))) : Bits (schurOutputWidth n r) :=
  finiteWireEncoding (Fintype.equivFin _) (schurOutputSpechtIndexBits Q)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputSpechtInitialization
-- END Solutions.SchurOutputSpechtInitialization

-- BEGIN Solutions.TableauOutputInitializer
section p2mFlat_Solutions_TableauOutputInitializer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev TableauOutputInitWire (n r : ℕ) :=
  BlockXorWire (HookContent.SlotFrameInput n r) (SchurOutputWire n r) PEmpty
abbrev tableauOutputInitWidth (n r : ℕ) := Fintype.card (TableauOutputInitWire n r)

def tableauOutputInitPermutation (n r : ℕ) (hn : 0 < n) : Bits (tableauOutputInitWidth n r) ≃ Bits (tableauOutputInitWidth n r) :=
  blockXorFinitePermutation (K:=PEmpty) (tableauOutputPreparationData (r:=r) hn)

def tableauOutputInitCircuitCost (n r : ℕ) : ℕ :=
  27*tableauOutputInitWidth n r+62*(tableauOutputInitWidth n r*(schurOutputWidth n r*(HookContent.tableauWeylDataCost n r+3)+4))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauOutputInitializer
-- END Solutions.TableauOutputInitializer



-- BEGIN Solutions.StripWeightPathMatrices
section p2mFlat_Solutions_StripWeightPathMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev StripWeightPaths (nu : YoungDiagram) (weights : List ℕ) :=
  {p : HorizontalStripChain nu // stripChainWeights p=weights}

def stripWeightPathMatrix (nu : YoungDiagram) (weights : List ℕ) (B : ℕ) (hB : nu.cells.card ≤ B) :
    Matrix (SYT nu) (StripWeightPaths nu weights) ℂ:=fun T p=>stripChainVector p.val B hB T

def stripWeightPathFiniteMatrix {n : ℕ} (lam : Shape n) (weights : List ℕ) (B : ℕ) (hB : n ≤ B) :
    Matrix (Fin (spechtDim lam)) (StripWeightPaths lam.val weights) ℂ :=
  Matrix.reindex (youngTableauCoordinates lam) (Equiv.refl _) (stripWeightPathMatrix lam.val weights B (lam.property.1.le.trans hB))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StripWeightPathMatrices
-- END Solutions.StripWeightPathMatrices








-- BEGIN Solutions.ShapeStripSynthesis
section p2mFlat_Solutions_ShapeStripSynthesis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Physical Schur synthesis via normalized word fibers, inverse symmetric
Fourier transformation, and the labelled GT multiplicity columns. -/
def shapeStripSynthesis (n r d : ℕ) (hd : d ≤ 2^r) :
    Matrix (BoundedWordBits n r d) (ShapeStripIndex n d) ℂ :=
  (fiberIsometry (@sortedBoundedOrbitMap n r d))ᴴ*(shapeStripBlockFourier n r d)ᴴ*
    shapeStripFourierColumns n r d hd

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ShapeStripSynthesis
-- END Solutions.ShapeStripSynthesis

-- BEGIN Solutions.WordCosetSchurRealization
section p2mFlat_Solutions_WordCosetSchurRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetSchurUnitary (n r : ℕ) (hn : 0 < n) : Matrix.unitaryGroup (Bits (wordCosetWidth n r (qubits n+1))) ℂ :=
  wordCosetFourierUnitary n r hn*wordCosetUnitary n r hn

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetSchurRealization
-- END Solutions.WordCosetSchurRealization

-- BEGIN Solutions.SchurOutputInversePreparation
section p2mFlat_Solutions_SchurOutputInversePreparation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputPreparationUnitary (n r : ℕ) (hn : 0 < n) : Matrix.unitaryGroup (Bits (schurOutputWidth n r)) ℂ :=
  liftWireUnitary (schurOutputCosetSelection n r) (star (wordCosetSchurUnitary n r hn))*
    schurOutputGTFormatUnitary n r hn

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputInversePreparation
-- END Solutions.SchurOutputInversePreparation

-- BEGIN Solutions.TableauOutputProcessor
section p2mFlat_Solutions_TableauOutputProcessor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def tableauOutputProcessorUnitary (n r : ℕ) (hn : 0 < n) : Matrix.unitaryGroup (Bits (tableauOutputInitWidth n r)) ℂ :=
  liftWireUnitary (blockTargetSelection (HookContent.SlotFrameInput n r) (SchurOutputWire n r) PEmpty)
    (schurOutputPreparationUnitary n r hn)*basisPermutationUnitary (tableauOutputInitPermutation n r hn)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauOutputProcessor
-- END Solutions.TableauOutputProcessor

-- BEGIN Solutions.ImplementationDataArena
section p2mFlat_Solutions_ImplementationDataArena

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev ImplementationDataWire (n r : ℕ) := (ImplementationChoice n×Fin r)⊕(Unit⊕TableauOutputInitWire n r)
abbrev implementationDataWidth (n r : ℕ) := Fintype.card (ImplementationDataWire n r)

def dataChoiceWire {n r : ℕ} (i : ImplementationChoice n×Fin r) : ImplementationDataWire n r := .inl i
def dataValidWire (n r : ℕ) : ImplementationDataWire n r := .inr (.inl ())
def dataProcessorWire {n r : ℕ} (w : TableauOutputInitWire n r) : ImplementationDataWire n r := .inr (.inr w)
def dataShapeWire {n r : ℕ} (c : HookGrid n) : ImplementationDataWire n r := dataProcessorWire (.inl (.inl c))
def dataOutputWire {n r : ℕ} (w : SchurOutputWire n r) : ImplementationDataWire n r := dataProcessorWire (.inr (.inl w))
def dataSpechtWire {n r : ℕ} (i : Fin (n*((qubits n+1)+(qubits n+1)))) : ImplementationDataWire n r :=
  dataOutputWire (.inl (wordCosetTableauWire i))
def dataRawOutputWire {n r : ℕ} (i : Fin (n*r)) : ImplementationDataWire n r :=
  dataOutputWire (.inl (cosetRawWire i))

lemma dataSpechtWire_injective (n r : ℕ) : Function.Injective (@dataSpechtWire n r) := by
  intro i j he
  have H : wordCosetTableauWire (r:=r) i=wordCosetTableauWire (r:=r) j := by
    simpa only [dataSpechtWire,dataOutputWire,dataProcessorWire,Sum.inr.injEq,Sum.inl.injEq] using he
  exact wordCosetTableauWire_injective n r (qubits n+1) H

def dataSpechtSelection (n r : ℕ) : Fin (n*((qubits n+1)+(qubits n+1))) ↪ Fin (implementationDataWidth n r) :=
  ⟨fun i => Fintype.equivFin _ (dataSpechtWire i),
    (Fintype.equivFin _).injective.comp (dataSpechtWire_injective n r)⟩

def dataFlagProcessorWire {n r : ℕ} (i : Fin (1+tableauOutputInitWidth n r)) : ImplementationDataWire n r :=
  Fin.addCases (fun _ => dataValidWire n r) (fun j => dataProcessorWire ((Fintype.equivFin _).symm j)) i

lemma dataFlagProcessorWire_injective (n r : ℕ) : Function.Injective (@dataFlagProcessorWire n r) := by
  intro i j he
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 1⊕Fin (tableauOutputInitWidth n r) ≃ _).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin 1⊕Fin (tableauOutputInitWidth n r) ≃ _).surjective j
  cases i with
  | inl i => cases j with
    | inl j => have h : i=j := Subsingleton.elim _ _;cases h;rfl
    | inr j => simpa only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,dataFlagProcessorWire,
        Fin.addCases_left,Fin.addCases_right,dataValidWire,dataProcessorWire,Sum.inr.injEq,Sum.inl_ne_inr] using he
  | inr i => cases j with
    | inl j => simpa only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,dataFlagProcessorWire,
        Fin.addCases_left,Fin.addCases_right,dataValidWire,dataProcessorWire,Sum.inr.injEq,Sum.inr_ne_inl] using he
    | inr j =>
      have h : (Fintype.equivFin (TableauOutputInitWire n r)).symm i=(Fintype.equivFin _).symm j := by
        simpa only [finSumFinEquiv_apply_right,dataFlagProcessorWire,Fin.addCases_right,dataProcessorWire,
          Sum.inr.injEq] using he
      have hij := (Fintype.equivFin (TableauOutputInitWire n r)).symm.injective h
      cases hij
      rfl

def dataFlagProcessorSelection (n r : ℕ) : Fin (1+tableauOutputInitWidth n r) ↪ Fin (implementationDataWidth n r) :=
  ⟨fun i => Fintype.equivFin _ (dataFlagProcessorWire i),
    (Fintype.equivFin _).injective.comp (dataFlagProcessorWire_injective n r)⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataArena
-- END Solutions.ImplementationDataArena


-- BEGIN Solutions.ImplementationDataStates
section p2mFlat_Solutions_ImplementationDataStates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def dataFullBits {n r : ℕ} (choices : ImplementationChoice n×Fin r → Bool) (valid : Bool)
    (processor : Bits (tableauOutputInitWidth n r)) : Bits (implementationDataWidth n r) :=
  finiteWireEncoding (Fintype.equivFin _) (Sum.elim choices
    (Sum.elim (fun _ : Unit => valid) ((finiteWireEncoding (Fintype.equivFin (TableauOutputInitWire n r))).symm processor)))

def dataStageBits {n r : ℕ} (choices : ImplementationChoice n×Fin r → Bool) (valid : Bool)
    (shape : HookGrid n → Bool) (tableau : HookGrid n×Fin r → Bool) (output : Bits (schurOutputWidth n r)) :
    Bits (implementationDataWidth n r) :=
  dataFullBits choices valid (blockTargetBits (J:=SchurOutputWire n r) (Sum.elim shape tableau) (fun i : PEmpty => nomatch i) output)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataStates
-- END Solutions.ImplementationDataStates

-- BEGIN Solutions.ImplementationDataStageValues
section p2mFlat_Solutions_ImplementationDataStageValues

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def dataStageIndexBits {n r : ℕ} (choices : ImplementationChoice n×Fin r → Bool) (valid : Bool)
    (shape : HookGrid n → Bool) (tableau : HookGrid n×Fin r → Bool) (output : Bits (schurOutputWidth n r)) :
    ImplementationDataWire n r → Bool :=
  Sum.elim choices (Sum.elim (fun _ : Unit => valid)
    (blockXorPack (Sum.elim shape tableau) (fun w => output (Fintype.equivFin (SchurOutputWire n r) w))
      (fun i : PEmpty => nomatch i)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataStageValues
-- END Solutions.ImplementationDataStageValues

-- BEGIN Solutions.SchurShapeControl
section p2mFlat_Solutions_SchurShapeControl

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def schurShapeGrid {n q : ℕ} (x : Bits (n*(q+q))) : HookGrid n → Bool :=
  fun c => tableauPrefixGridBit n (c.1.val,c.2.val) x

def schurHighLabelFlag (n k : ℕ) (x : HookGrid n → Bool) : Bool :=
  if hk : k < n then x (⟨k,hk⟩,⟨0,(Nat.zero_le k).trans_lt hk⟩) else false

def schurValidLabelFlag (n k : ℕ) (x : HookGrid n → Bool) : Bool :=
  !(schurHighLabelFlag n k x)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurShapeControl
-- END Solutions.SchurShapeControl

-- BEGIN Solutions.HookContentSlotDecoder
section p2mFlat_Solutions_HookContentSlotDecoder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def slotTableauGridOutput {B q : ℕ} (x : SlotFrameInput B q → Bool) : HookGrid B×Fin q → Bool :=
  wordTableauOutput (slotFrame x)

def slotTableauGridCost (B q : ℕ) : ℕ :=
  Fintype.card (WordFrame B q)*(2*q^2+12*q+10)+wordOutputCost B q

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentSlotDecoder
-- END Solutions.HookContentSlotDecoder

-- BEGIN Solutions.ImplementationDataClassical
section p2mFlat_Solutions_ImplementationDataClassical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def dataShapeTarget {n r : ℕ} : ImplementationDataWire n r → Option (Fin (n*n))
  | .inr (.inr (.inl (.inl c))) => some (finProdFinEquiv c)
  | _ => none

def dataShapeFunction (n : ℕ) (x : Bits (n*((qubits n+1)+(qubits n+1)))) : Bits (n*n) :=
  flattenHookGrid (schurShapeGrid x)

lemma dataShape_disjoint (n r : ℕ) (i : Fin (n*((qubits n+1)+(qubits n+1)))) :
    dataShapeTarget (dataSpechtWire (r:=r) i)=none := rfl

def dataShapePermutation (n r : ℕ) : Bits (implementationDataWidth n r) ≃ Bits (implementationDataWidth n r) :=
  finiteComputedXorPermutation dataSpechtWire dataShapeTarget (dataShapeFunction n) (dataShape_disjoint n r)

def dataValidInput {n r : ℕ} (i : Fin (n*n)) : ImplementationDataWire n r := dataShapeWire (finProdFinEquiv.symm i)

def dataValidTarget {n r : ℕ} : ImplementationDataWire n r → Option (Fin 1)
  | .inr (.inl _) => some 0
  | _ => none

def dataValidFunction (n k : ℕ) (x : Bits (n*n)) : Bits 1 :=
  fun _ => schurValidLabelFlag n k (unflattenHookGrid x)

lemma dataValid_disjoint (n r : ℕ) (i : Fin (n*n)) : dataValidTarget (dataValidInput (r:=r) i)=none := rfl

def dataValidPermutation (n k r : ℕ) : Bits (implementationDataWidth n r) ≃ Bits (implementationDataWidth n r) :=
  finiteComputedXorPermutation dataValidInput dataValidTarget (dataValidFunction n k) (dataValid_disjoint n r)

def dataTableauInput {n r : ℕ} (i : Fin (Fintype.card (HookContent.SlotFrameInput n r))) : ImplementationDataWire n r :=
  match (Fintype.equivFin (HookContent.SlotFrameInput n r)).symm i with
  | .inl c => dataShapeWire c
  | .inr (c,b) => dataChoiceWire (.inl c,b)

def dataTableauTarget {n r : ℕ} : ImplementationDataWire n r → Option (Fin ((n*n)*r))
  | .inr (.inr (.inl (.inr (c,b)))) => some (finProdFinEquiv (finProdFinEquiv c,b))
  | _ => none

def dataTableauFunction (n r : ℕ) (x : Bits (Fintype.card (HookContent.SlotFrameInput n r))) : Bits ((n*n)*r) :=
  fun j => HookContent.slotTableauGridOutput (fun i => x (Fintype.equivFin (HookContent.SlotFrameInput n r) i))
    ((finProdFinEquiv : Fin n×Fin n ≃ _).symm (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2)

lemma dataTableau_disjoint (n r : ℕ) (i : Fin (Fintype.card (HookContent.SlotFrameInput n r))) :
    dataTableauTarget (dataTableauInput i)=none := by
  unfold dataTableauInput
  cases (Fintype.equivFin (HookContent.SlotFrameInput n r)).symm i <;> rfl

def dataTableauPermutation (n r : ℕ) : Bits (implementationDataWidth n r) ≃ Bits (implementationDataWidth n r) :=
  finiteComputedXorPermutation dataTableauInput dataTableauTarget (dataTableauFunction n r) (dataTableau_disjoint n r)

def dataHighWordInput {n r : ℕ} (i : Fin (1+n*r)) : ImplementationDataWire n r :=
  Fin.addCases (fun _ => dataValidWire n r)
    (fun j => dataChoiceWire (.inr (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2)) i

def dataHighWordTarget {n r : ℕ} : ImplementationDataWire n r → Option (Fin (n*r))
  | .inr (.inr (.inr (.inl (.inl (.inl i))))) => some i
  | _ => none

def dataHighWordFunction (n r : ℕ) (x : Bits (1+n*r)) : Bits (n*r) :=
  fun j => if x 0 then false else x (j.natAdd 1)

lemma dataHighWord_disjoint (n r : ℕ) (i : Fin (1+n*r)) : dataHighWordTarget (dataHighWordInput i)=none := by
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
  all_goals simp only [dataHighWordInput,Fin.addCases_left,Fin.addCases_right]
  all_goals rfl

def dataHighWordPermutation (n r : ℕ) : Bits (implementationDataWidth n r) ≃ Bits (implementationDataWidth n r) :=
  finiteComputedXorPermutation dataHighWordInput dataHighWordTarget (dataHighWordFunction n r) (dataHighWord_disjoint n r)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataClassical
-- END Solutions.ImplementationDataClassical

-- BEGIN Solutions.ImplementationDataClassicalCircuits
section p2mFlat_Solutions_ImplementationDataClassicalCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel

def dataClassicalOracleCost (n r size : ℕ) : ℕ :=
  27*implementationDataWidth n r+62*(implementationDataWidth n r*(size+4))

def dataShapeProgramCost (n : ℕ) : ℕ := n*n*(n*(2*((qubits n+1)+(qubits n+1))+11)+3)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataClassicalCircuits
-- END Solutions.ImplementationDataClassicalCircuits

-- BEGIN Solutions.SchurOutputGTFormatCircuits
section p2mFlat_Solutions_SchurOutputGTFormatCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputGTFormatCircuitCost (n r accuracy : ℕ) : ℕ :=
  let w := schurOutputWidth n r
  let p := accuracy+(w+2)*2
  w+2*((w+tableauFormatCircuitCost n (qubits n+1))+
    (w+stripCleanupWidth n n (stripRowWidth n) r+stripPathArenaCircuitCost n n p))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputGTFormatCircuits
-- END Solutions.SchurOutputGTFormatCircuits

-- BEGIN Solutions.WordCosetOracleCircuits
section p2mFlat_Solutions_WordCosetOracleCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetOracleCost (n r q : ℕ) : ℕ :=
  27*wordCosetWidth n r q+62*(wordCosetWidth n r q*
    (wordSortedBitsCost n r+wordSortPermutationCost n r q+permutationArrayProductCost n q+
      permutationArrayInverseCost n q+arrayWordLookupCost n r q+4))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetOracleCircuits
-- END Solutions.WordCosetOracleCircuits

-- BEGIN Solutions.WordCosetCleanupCircuit
section p2mFlat_Solutions_WordCosetCleanupCircuit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetCleanupFactors (n r q : ℕ) : List (Matrix.unitaryGroup (Bits (wordCosetWidth n r q)) ℂ) :=
  [basisPermutationUnitary (wordCosetRawPermutation n r q),
   basisPermutationUnitary (wordCosetCanonicalPermutation n r q),
   basisPermutationUnitary (wordCosetSwapPermutation n r q),
   basisPermutationUnitary (wordCosetDividePermutation n r q),
   basisPermutationUnitary (wordCosetProductPermutation n r q)]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetCleanupCircuit
-- END Solutions.WordCosetCleanupCircuit

-- BEGIN Solutions.StabilizerPrimitiveCircuits
section p2mFlat_Solutions_StabilizerPrimitiveCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def stabilizerPrimitiveCost (N r accuracy : ℕ) : ℕ :=
  stabilizerArenaWidth N r (qubits N+1)+colorPrefixPreparationCost N r accuracy+
    stabilizerArenaWidth N r (qubits N+1)+fourierArenaCosetCost N (qubits N+1)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StabilizerPrimitiveCircuits
-- END Solutions.StabilizerPrimitiveCircuits

-- BEGIN Solutions.StabilizerPrefixCircuits
section p2mFlat_Solutions_StabilizerPrefixCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def stabilizerPrefixCircuitCost (N r m accuracy : ℕ) : ℕ :=
  stabilizerArenaWidth N r (qubits N+1)+2*m*stabilizerPrimitiveCost N r
    (accuracy+(stabilizerArenaWidth N r (qubits N+1)+2)*(2*m))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_StabilizerPrefixCircuits
-- END Solutions.StabilizerPrefixCircuits

-- BEGIN Solutions.WordCosetCircuits
section p2mFlat_Solutions_WordCosetCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetPrimitiveCost (n r accuracy : ℕ) : ℕ :=
  wordCosetWidth n r (qubits n+1)+5*wordCosetOracleCost n r (qubits n+1)+
    stabilizerPrefixCircuitCost n r n accuracy

def wordCosetFactors (n r : ℕ) (hn : 0 < n) :
    List (Matrix.unitaryGroup (Bits (wordCosetWidth n r (qubits n+1))) ℂ) :=
  [basisPermutationUnitary (wordCosetCleanupPermutation n r (qubits n+1)),
   wordCosetStabilizerUnitary n r hn,basisPermutationUnitary (wordCosetSortPermutation n r (qubits n+1))]

def wordCosetCircuitCost (n r accuracy : ℕ) : ℕ :=
  wordCosetWidth n r (qubits n+1)+3*wordCosetPrimitiveCost n r
    (accuracy+(wordCosetWidth n r (qubits n+1)+2)*3)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetCircuits
-- END Solutions.WordCosetCircuits

-- BEGIN Solutions.WordCosetSchurCircuits
section p2mFlat_Solutions_WordCosetSchurCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetSchurCircuitCost (n r accuracy : ℕ) : ℕ :=
  let w := wordCosetWidth n r (qubits n+1)
  let p := accuracy+(w+2)*2
  w+2*(wordCosetCircuitCost n r p+(w+fourierArenaCleanCost n (2*n) p))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WordCosetSchurCircuits
-- END Solutions.WordCosetSchurCircuits

-- BEGIN Solutions.SchurOutputPreparationCircuits
section p2mFlat_Solutions_SchurOutputPreparationCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def schurOutputPreparationCircuitCost (n r accuracy : ℕ) : ℕ :=
  let w := schurOutputWidth n r
  let p := accuracy+(w+2)*2
  w+2*((w+wordCosetSchurCircuitCost n r p)+schurOutputGTFormatCircuitCost n r p)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurOutputPreparationCircuits
-- END Solutions.SchurOutputPreparationCircuits












-- BEGIN Solutions.TableauOutputProcessorCircuits
section p2mFlat_Solutions_TableauOutputProcessorCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def tableauOutputProcessorCircuitCost (n r accuracy : ℕ) : ℕ :=
  let w := tableauOutputInitWidth n r
  let p := accuracy+(w+2)*2
  w+2*((w+schurOutputPreparationCircuitCost n r p)+tableauOutputInitCircuitCost n r)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TableauOutputProcessorCircuits
-- END Solutions.TableauOutputProcessorCircuits

-- BEGIN Solutions.ImplementationDataUnitary
section p2mFlat_Solutions_ImplementationDataUnitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def dataControlledProcessor (n r : ℕ) (hn : 0 < n) : Matrix.unitaryGroup (Bits (implementationDataWidth n r)) ℂ :=
  liftWireUnitary (dataFlagProcessorSelection n r) (flagControlledUnitary (tableauOutputProcessorUnitary n r hn))

def implementationDataFactors (n k r : ℕ) (hn : 0 < n) : List (Matrix.unitaryGroup (Bits (implementationDataWidth n r)) ℂ) :=
  [basisPermutationUnitary (dataHighWordPermutation n r),dataControlledProcessor n r hn,
   basisPermutationUnitary (dataTableauPermutation n r),basisPermutationUnitary (dataValidPermutation n k r),
   basisPermutationUnitary (dataShapePermutation n r)]

def implementationDataUnitary (n k r : ℕ) (hn : 0 < n) : Matrix.unitaryGroup (Bits (implementationDataWidth n r)) ℂ :=
  (implementationDataFactors n k r hn).prod

def dataPrimitiveCircuitCost (n r accuracy : ℕ) : ℕ :=
  implementationDataWidth n r+
    (tableauOutputProcessorCircuitCost n r accuracy+1)*(tableauOutputProcessorCircuitCost n r accuracy+80002)+
    dataClassicalOracleCost n r (n*r*7)+dataClassicalOracleCost n r (HookContent.slotTableauGridCost n r)+
    dataClassicalOracleCost n r 4+dataClassicalOracleCost n r (dataShapeProgramCost n)

def implementationDataCircuitCost (n r accuracy : ℕ) : ℕ :=
  implementationDataWidth n r+5*dataPrimitiveCircuitCost n r (accuracy+(implementationDataWidth n r+2)*5)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataUnitary
-- END Solutions.ImplementationDataUnitary

-- BEGIN Solutions.ImplementationDataControlledAction
section p2mFlat_Solutions_ImplementationDataControlledAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def dataFlagEnvironment {n r : ℕ} (choices : ImplementationChoice n×Fin r → Bool) :
    Unselected (dataFlagProcessorSelection n r) → Bool :=
  fun j => dataFullBits choices false (fun _ => false) j.val

def dataFullEmbedding {n r : ℕ} (choices : ImplementationChoice n×Fin r → Bool) (valid : Bool) :
    Bits (tableauOutputInitWidth n r) ↪ Bits (implementationDataWidth n r) :=
  (registerFiberEmbedding (fun _ : Fin 1 => valid)).trans
    (attachBits (dataFlagProcessorSelection n r) (dataFlagEnvironment choices))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataControlledAction
-- END Solutions.ImplementationDataControlledAction

-- BEGIN Solutions.ImplementationDataClassicalAction
section p2mFlat_Solutions_ImplementationDataClassicalAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def dataDecodedTableau {n r : ℕ} (choices : ImplementationChoice n×Fin r → Bool)
    (shape : HookGrid n → Bool) : HookGrid n×Fin r → Bool :=
  HookContent.slotTableauGridOutput (Sum.elim shape (fun p => choices (.inl p.1,p.2)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataClassicalAction
-- END Solutions.ImplementationDataClassicalAction


-- BEGIN Solutions.ImplementationDataHighColumn
section p2mFlat_Solutions_ImplementationDataHighColumn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def dataRawSelection (n r : ℕ) : Fin (n*r) ↪ Fin (implementationDataWidth n r) where
  toFun i := Fintype.equivFin _ (dataRawOutputWire i)
  inj' i j h := by
    have H := (Fintype.equivFin (ImplementationDataWire n r)).injective h
    simpa only [dataRawOutputWire,dataOutputWire,dataProcessorWire,cosetRawWire,
      Sum.inr.injEq,Sum.inl.injEq] using H

def dataSpechtStageEmbedding {n r : ℕ} (choices : ImplementationChoice n×Fin r → Bool)
    (valid : Bool) (shape : HookGrid n → Bool) (tableau : HookGrid n×Fin r → Bool) :
    Bits (n*((qubits n+1)+(qubits n+1))) ↪ Bits (implementationDataWidth n r) :=
  ((attachBits (schurOutputSpechtSelection n r) (fun _ => false)).trans
    (blockTargetEmbedding (J:=SchurOutputWire n r) (Sum.elim shape tableau) (fun i : PEmpty => nomatch i))).trans
      (dataFullEmbedding choices valid)

def dataHighEmbedding {n r : ℕ} (choices : ImplementationChoice n×Fin r → Bool)
    (shape : HookGrid n → Bool) (tableau : HookGrid n×Fin r → Bool) :
    Bits (n*((qubits n+1)+(qubits n+1))) ↪ Bits (implementationDataWidth n r) :=
  (dataSpechtStageEmbedding choices false shape tableau).trans (dataHighWordPermutation n r).toEmbedding

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataHighColumn
-- END Solutions.ImplementationDataHighColumn

-- BEGIN Solutions.ImplementationChoiceTableau
section p2mFlat_Solutions_ImplementationChoiceTableau

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationValueWords {n k : ℕ} (r : ℕ) (x : ImplementationChoiceSpace n k) :
    ImplementationChoice n×Fin r → Bool := fun p => constantWord r (x p.1).val p.2

def implementationSampledTableau {n k : ℕ} (l : Shape n) (hheight : height l ≤ k)
    (x : ImplementationChoiceSpace n k) : BoundedSemistandard l.val k :=
  (HookContent.forward l.property.1.le
    (HookContent.contentFromSlots l.property.1.le hheight (implementationChoicesEquiv n k x).1)).1

def implementationSampledMultiplicity {n k : ℕ} (l : Shape n) (hheight : height l ≤ k)
    (x : ImplementationChoiceSpace n k) : AlphabetStripMultiplicity l.val k :=
  (alphabetStripTableauEquiv l.val k).symm (implementationSampledTableau l hheight x)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationChoiceTableau
-- END Solutions.ImplementationChoiceTableau


-- BEGIN Solutions.SigmaPartialTrace
section p2mFlat_Solutions_SigmaPartialTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def sigmaMatrixBlock {L : Type} (A : L → Type) (Y : Op (Σ l,A l)) (l : L) : Op (A l) :=
  fun x y => Y ⟨l,x⟩ ⟨l,y⟩

def sigmaPartialTrace {L : Type} [Fintype L] [DecidableEq L] (A B : L → Type)
    [∀ l,Fintype (A l)] [∀ l,Fintype (B l)] (Y : Op (Σ l,A l×B l)) : Op (Σ l,A l) :=
  Matrix.blockDiagonal' (fun l => WildeQIT.partialTraceRight (sigmaMatrixBlock (fun l => A l×B l) Y l))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SigmaPartialTrace
-- END Solutions.SigmaPartialTrace


-- BEGIN Solutions.SigmaPairPartialTrace
section p2mFlat_Solutions_SigmaPairPartialTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def sigmaPairEmbedding {L : Type} (A B : L → Type) :
    (Σ l,A l×B l) ↪ (Σ l,A l)×(Σ l,B l) where
  toFun z := (⟨z.1,z.2.1⟩,⟨z.1,z.2.2⟩)
  inj' := by
    rintro ⟨l,a,b⟩ ⟨m,c,d⟩ h
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    have hl : l=m := congrArg Sigma.fst hfst
    subst m
    have ha : a=c := eq_of_heq (Sigma.mk.inj_iff.mp hfst).2
    have hb : b=d := eq_of_heq (Sigma.mk.inj_iff.mp hsnd).2
    subst c
    subst d
    rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SigmaPairPartialTrace
-- END Solutions.SigmaPairPartialTrace


-- BEGIN Solutions.EncodedSigmaPartialTrace
section p2mFlat_Solutions_EncodedSigmaPartialTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def encodedSigmaPair {L Q E : Type} (A B : L → Type)
    (q : (Σ l,A l) ↪ Q) (e : (Σ l,B l) ↪ E) : (Σ l,A l×B l) ↪ Q×E :=
  (sigmaPairEmbedding A B).trans (Function.Embedding.prodMap q e)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_EncodedSigmaPartialTrace
-- END Solutions.EncodedSigmaPartialTrace

-- BEGIN Solutions.LabelledFourierRegroup
section p2mFlat_Solutions_LabelledFourierRegroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def labelledFourierRegroup {L B : Type} (d : L → ℕ) :
    B×FourierIndex d ≃ (l : L)×(Fin (d l)×(B×Fin (d l))) where
  toFun x := ⟨x.2.1,(x.2.2.1,(x.1,x.2.2.2))⟩
  invFun x := (x.2.2.1,⟨x.1,(x.2.1,x.2.2.2)⟩)
  left_inv x := by rcases x with ⟨b,l,i,j⟩;rfl
  right_inv x := by rcases x with ⟨l,i,b,j⟩;rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_LabelledFourierRegroup
-- END Solutions.LabelledFourierRegroup




-- BEGIN Solutions.ImplementationDataHighChannel
section p2mFlat_Solutions_ImplementationDataHighChannel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def dataLabelBitEmbedding {n : ℕ} (hq : n ≤ 2^(qubits n+1)) (l : Shape n) :
    Fin (spechtDim l) ↪ Bits (n*((qubits n+1)+(qubits n+1))) :=
  (Function.Embedding.sigmaMk l).trans (youngSpechtBitEncoding n (qubits n+1) hq)

def dataInitialLabelEmbedding {n r : ℕ} (hq : n ≤ 2^(qubits n+1))
    (choices : ImplementationChoice n×Fin r → Bool) (l : Shape n) :
    Fin (spechtDim l) ↪ Bits (implementationDataWidth n r) :=
  (dataLabelBitEmbedding hq l).trans
    (dataSpechtStageEmbedding choices false (fun _ => false) (fun _ => false))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataHighChannel
-- END Solutions.ImplementationDataHighChannel


-- BEGIN Solutions.PreparedWireEmbedding
section p2mFlat_Solutions_PreparedWireEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def PreparedWireEmbedding {v w : ℕ} (wires : Fin v ↪ Fin w) (E : Bits v ↪ Bits w) : Prop :=
  (∀ x,(fun i => E x (wires i))=x) ∧
    (∀ x y,(fun j : Unselected wires => E x j.val)=(fun j : Unselected wires => E y j.val))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PreparedWireEmbedding
-- END Solutions.PreparedWireEmbedding

-- BEGIN Solutions.ImplementationDataPreparedOutput
section p2mFlat_Solutions_ImplementationDataPreparedOutput

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def wordCosetRawSelection (n r q : ℕ) : Fin (n*r) ↪ Fin (wordCosetWidth n r q) where
  toFun i := Fintype.equivFin _ (cosetRawWire i)
  inj' i j h := by
    have H := (Fintype.equivFin (WordCosetWire n r q)).injective h
    exact Sum.inl_injective H

def dataProcessorSelection (n r : ℕ) : Fin (tableauOutputInitWidth n r) ↪ Fin (implementationDataWidth n r) where
  toFun i := Fintype.equivFin _ (dataProcessorWire ((Fintype.equivFin (TableauOutputInitWire n r)).symm i))
  inj' i j h := by
    have H := (Fintype.equivFin (ImplementationDataWire n r)).injective h
    apply (Fintype.equivFin (TableauOutputInitWire n r)).symm.injective
    simpa only [dataProcessorWire,Sum.inr.injEq] using H

def dataPreparedRawEmbedding {n r : ℕ} (choices : ImplementationChoice n×Fin r → Bool)
    (ctrl : HookContent.SlotFrameInput n r → Bool) (shared : Bits (stripSharedWidth n))
    (base : Fin n → Bits (n*n)) (H : Fin n → Bits ((qubits n+1)+(qubits n+1))) :
    Bits (n*r) ↪ Bits (implementationDataWidth n r) :=
  (((wordCosetRawEmbedding n r (qubits n+1)).trans (schurOutputCosetEmbedding shared base H)).trans
    (blockTargetEmbedding (J:=SchurOutputWire n r) ctrl (fun i : PEmpty => nomatch i))).trans
      (dataFullEmbedding choices true)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataPreparedOutput
-- END Solutions.ImplementationDataPreparedOutput

-- BEGIN Solutions.ImplementationDataValidIsometry
section p2mFlat_Solutions_ImplementationDataValidIsometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def shapeStripFixedMultiplicity {n k : ℕ} (l : Shape n) (p : AlphabetStripMultiplicity l.val k) :
    Fin (spechtDim l) ↪ ShapeStripIndex n k :=
  (⟨fun Q => (Q,p),by intro a b h;exact congrArg Prod.fst h⟩ : Fin (spechtDim l) ↪
    Fin (spechtDim l)×AlphabetStripMultiplicity l.val k).trans (Function.Embedding.sigmaMk (β:=fun l : Shape n => Fin (spechtDim l)×AlphabetStripMultiplicity l.val k) l)

def dataOutputColumnEmbedding {n k r : ℕ} (choices : ImplementationChoice n×Fin r → Bool)
    (l : Shape n) (p : AlphabetStripMultiplicity l.val k) : Bits (n*r) ↪ Bits (implementationDataWidth n r) :=
  (((wordCosetRawEmbedding n r (qubits n+1)).trans (schurOutputColumnEmbedding (r:=r) l p)).trans
    (blockTargetEmbedding (J:=SchurOutputWire n r)
      (HookContent.tableauSortInput (B:=n) r (alphabetStripTableauEquiv l.val k p)) (fun i : PEmpty => nomatch i))).trans
        (dataFullEmbedding choices true)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataValidIsometry
-- END Solutions.ImplementationDataValidIsometry

-- BEGIN Solutions.ImplementationDataValidChannel
section p2mFlat_Solutions_ImplementationDataValidChannel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def boundedWordBitsInclusion (n r k : ℕ) : BoundedWordBits n r k ↪ Bits (n*r) :=
  Function.Embedding.subtype _

def shapeStripPhysicalColumn {n k r : ℕ} (hfit : k ≤ 2^r) (l : Shape n)
    (p : AlphabetStripMultiplicity l.val k) : Matrix (Bits (n*r)) (Fin (spechtDim l)) ℂ :=
  inclusionMatrix (boundedWordBitsInclusion n r k)*
    (shapeStripSynthesis n r k hfit*inclusionMatrix (shapeStripFixedMultiplicity l p))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataValidChannel
-- END Solutions.ImplementationDataValidChannel


-- BEGIN Solutions.LogicalDiscardChannels
section p2mFlat_Solutions_LogicalDiscardChannels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev wireDiscardCircuit {b c : ℕ} (e : Fin c ↪ Fin b) : Circuit b c where
  wires:=b
  input_fits:=le_rfl
  output:=e
  gates:=[]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_LogicalDiscardChannels
-- END Solutions.LogicalDiscardChannels


-- BEGIN Solutions.ImplementationDataChannel
section p2mFlat_Solutions_ImplementationDataChannel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationDataInput {n r : ℕ} (choices : ImplementationChoice n×Fin r → Bool) :
    Bits (n*((qubits n+1)+(qubits n+1))) ↪ Bits (implementationDataWidth n r) :=
  dataSpechtStageEmbedding choices false (fun _ => false) (fun _ => false)

def implementationDataChannel {n k r : ℕ} (hn : 0 < n) (choices : ImplementationChoice n×Fin r → Bool) :
    Op (Bits (n*((qubits n+1)+(qubits n+1)))) →ₗ[ℂ] Op (Bits (n*r)) :=
  (circuitLinearMap (wireDiscardCircuit (dataRawSelection n r))).comp
    (sandwichLinearMap ((implementationDataUnitary n k r hn : Op (Bits (implementationDataWidth n r)))*
      inclusionMatrix (implementationDataInput choices)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataChannel
-- END Solutions.ImplementationDataChannel

-- BEGIN Solutions.UnitaryBasisChannels
section p2mFlat_Solutions_UnitaryBasisChannels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def unitaryBasisChannel {A : Type} [Fintype A] {w b : ℕ}
    (U : Matrix.unitaryGroup (Bits w) ℂ) (input : A ↪ Bits w) (output : Fin b ↪ Fin w) :
    Op A →ₗ[ℂ] Op (Bits b) :=
  (circuitLinearMap (wireDiscardCircuit output)).comp (sandwichLinearMap ((U : Op (Bits w))*inclusionMatrix input))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UnitaryBasisChannels
-- END Solutions.UnitaryBasisChannels

-- BEGIN Solutions.SharedRegisterStates
section p2mFlat_Solutions_SharedRegisterStates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def sharedRegisterBitsEquiv {v w₀ w₁ : ℕ} (e₀ : Fin v ↪ Fin w₀) (e₁ : Fin v ↪ Fin w₁) :
    Bits (sharedRegisterWidth e₀ e₁) ≃ Bits w₁×(Unselected e₀ → Bool) :=
  (finiteWireEncoding (Fintype.equivFin _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SharedRegisterStates
-- END Solutions.SharedRegisterStates

-- BEGIN Solutions.SharedRegisterEnvironment
section p2mFlat_Solutions_SharedRegisterEnvironment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def sharedPrivateEnvironmentIndex {v w₀ w₁ : ℕ} (e₀ : Fin v ↪ Fin w₀) (e₁ : Fin v ↪ Fin w₁)
    (j : Unselected e₀) : Unselected (sharedOutputSelection e₀ e₁) :=
  ⟨Fintype.equivFin _ (.inr j : SharedRegisterWire e₀ e₁),by
    intro i hi
    have he := (Fintype.equivFin (SharedRegisterWire e₀ e₁)).injective hi
    exact Sum.inl_ne_inr he⟩

def sharedPrivateEnvironmentBits {v w₀ w₁ : ℕ} (e₀ : Fin v ↪ Fin w₀) (e₁ : Fin v ↪ Fin w₁) :
    (Unselected e₀ → Bool) ↪ (Unselected (sharedOutputSelection e₀ e₁) → Bool) where
  toFun f z := Sum.elim (fun _ => false) f ((Fintype.equivFin (SharedRegisterWire e₀ e₁)).symm z.val)
  inj' := by
    intro f g he
    funext j
    have H := congrFun he (sharedPrivateEnvironmentIndex e₀ e₁ j)
    simpa only [sharedPrivateEnvironmentIndex,Equiv.symm_apply_apply,Sum.elim_inr] using H

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SharedRegisterEnvironment
-- END Solutions.SharedRegisterEnvironment



-- BEGIN Solutions.SelectedOutputEnvironment
section p2mFlat_Solutions_SelectedOutputEnvironment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev selectCircuitOutput {a b c : ℕ} (C : Circuit a b) (e : Fin c ↪ Fin b) : Circuit a c where
  wires:=C.wires
  input_fits:=C.input_fits
  output:=e.trans C.output
  gates:=C.gates

def outputEnvironmentAssemble {a b c : ℕ} (C : Circuit a b) (e : Fin c ↪ Fin b) :
    Unselected e ⊕ Environment C → Environment (selectCircuitOutput C e)
  | .inl j=>⟨C.output j.val,fun i h=>j.property i (C.output.injective h)⟩
  | .inr j=>⟨j.val,fun i h=>j.property (e i) h⟩

lemma outputEnvironmentAssemble_bijective {a b c : ℕ} (C : Circuit a b) (e : Fin c ↪ Fin b) :
    Function.Bijective (outputEnvironmentAssemble C e) := by
  constructor
  · intro x y h
    have hv:=congrArg Subtype.val h
    cases x with
    | inl x=>cases y with
      | inl y=>
        apply congrArg Sum.inl
        apply Subtype.ext
        exact C.output.injective hv
      | inr y=>exact (y.property x.val hv).elim
    | inr x=>cases y with
      | inl y=>exact (x.property y.val hv.symm).elim
      | inr y=>exact congrArg Sum.inr (Subtype.ext hv)
  · intro w
    by_cases h : ∃ i,C.output i=w.val
    · obtain ⟨j,hj⟩:=h
      have he : ∀ i,e i≠j:=by
        intro i hi
        apply w.property i
        change C.output (e i)=w.val
        rw [hi,hj]
      exact ⟨.inl ⟨j,he⟩,Subtype.ext hj⟩
    · have he : ∀ i,C.output i≠w.val:=by simpa only [not_exists] using h
      exact ⟨.inr ⟨w.val,he⟩,Subtype.ext rfl⟩

def outputEnvironmentIndexEquiv {a b c : ℕ} (C : Circuit a b) (e : Fin c ↪ Fin b) :
    Unselected e ⊕ Environment C ≃ Environment (selectCircuitOutput C e):=
  Equiv.ofBijective (outputEnvironmentAssemble C e) (outputEnvironmentAssemble_bijective C e)

def outputEnvironmentSplit {a b c : ℕ} (C : Circuit a b) (e : Fin c ↪ Fin b) :
    (Environment (selectCircuitOutput C e) → Bool) ≃ (Unselected e → Bool)×(Environment C → Bool) where
  toFun s:=(fun i=>s (outputEnvironmentAssemble C e (.inl i)),fun i=>s (outputEnvironmentAssemble C e (.inr i)))
  invFun p w:=Sum.elim p.1 p.2 ((outputEnvironmentIndexEquiv C e).symm w)
  left_inv s:=by
    funext w
    obtain ⟨t,rfl⟩:=(outputEnvironmentIndexEquiv C e).surjective w
    dsimp only
    rw [Equiv.symm_apply_apply]
    cases t <;> rfl
  right_inv p:=by
    apply Prod.ext
    · funext i
      dsimp only
      change Sum.elim p.1 p.2 ((outputEnvironmentIndexEquiv C e).symm ((outputEnvironmentIndexEquiv C e) (.inl i)))=p.1 i
      rw [Equiv.symm_apply_apply]
      rfl
    · funext i
      dsimp only
      change Sum.elim p.1 p.2 ((outputEnvironmentIndexEquiv C e).symm ((outputEnvironmentIndexEquiv C e) (.inr i)))=p.2 i
      rw [Equiv.symm_apply_apply]
      rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SelectedOutputEnvironment
-- END Solutions.SelectedOutputEnvironment



-- BEGIN Solutions.SharedUnitaryChannelComposition
section p2mFlat_Solutions_SharedUnitaryChannelComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def sharedUnitaryComposition {q w₀ w₁ : ℕ} (e₀ : Fin q ↪ Fin w₀) (e₁ : Fin q ↪ Fin w₁)
    (U₀ : Matrix.unitaryGroup (Bits w₀) ℂ) (U₁ : Matrix.unitaryGroup (Bits w₁) ℂ) :
    Matrix.unitaryGroup (Bits (sharedRegisterWidth e₀ e₁)) ℂ :=
  liftWireUnitary (sharedOutputSelection e₀ e₁) U₁*liftWireUnitary (sharedInputSelection e₀ e₁) U₀

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SharedUnitaryChannelComposition
-- END Solutions.SharedUnitaryChannelComposition




-- BEGIN Solutions.ImplementationInputChannel
section p2mFlat_Solutions_ImplementationInputChannel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationInputWordEmbedding (n r d : ℕ) (hfit : d ≤ 2^r) :
    Word n d ↪ Bits (wordCosetWidth n r (qubits n+1)) :=
  (physicalWordBitsEquiv n r d hfit).toEmbedding.trans (boundedCosetRawEmbedding n r d (qubits n+1))

def implementationInputChannel {n r d : ℕ} (hn : 0 < n) (hfit : d ≤ 2^r) :
    Op (Word n d) →ₗ[ℂ] Op (Bits (n*((qubits n+1)+(qubits n+1)))) :=
  unitaryBasisChannel (wordCosetSchurUnitary n r hn) (implementationInputWordEmbedding n r d hfit)
    (wordCosetTableauSelection n r (qubits n+1))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationInputChannel
-- END Solutions.ImplementationInputChannel


-- BEGIN Solutions.ImplementationRejectionSampler
section p2mFlat_Solutions_ImplementationRejectionSampler

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ENNReal
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationTrials (n accuracy : ℕ) : ℕ := rejectionTrials (Fintype.card (ImplementationChoice n)) accuracy
abbrev implementationSeedWidth (n k accuracy : ℕ) := RejectionSeedWidth (implementationChoiceBound n k) (implementationTrials n accuracy)

def implementationSeedIndex {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (accuracy : ℕ) : Fin (implementationSeedWidth n k accuracy) :=
  rejectionTrialBit (implementationChoiceBound n k) (implementationTrials n accuracy)
    (.inr ⟨0,hn⟩) ⟨0,by unfold implementationTrials rejectionTrials;omega⟩
    ⟨0,rejectionWidth_pos (implementationChoiceBound_pos hk (.inr ⟨0,hn⟩))⟩

def implementationSamples {n k : ℕ} (hk : 1 ≤ k) (accuracy : ℕ)
    (seed : Bits (implementationSeedWidth n k accuracy)) : ImplementationChoiceSpace n k :=
  rejectionBitSamples (implementationChoiceBound_pos hk) (implementationTrials n accuracy) seed

def implementationChoiceWords (n k r accuracy : ℕ) (seed : Bits (implementationSeedWidth n k accuracy)) :
    ImplementationChoice n×Fin r → Bool :=
  rejectionBitWords (implementationChoiceBound n k) (implementationTrials n accuracy) r seed

def implementationChoiceWordsCost (n r accuracy : ℕ) : ℕ :=
  (n*n+n)*r*(6*r+implementationTrials n accuracy*(18*r+3))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationRejectionSampler
-- END Solutions.ImplementationRejectionSampler

-- BEGIN Solutions.ImplementationSeedDecoder
section p2mFlat_Solutions_ImplementationSeedDecoder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

abbrev implementationSeededWidth (n k r accuracy : ℕ) := implementationDataWidth n r+implementationSeedWidth n k accuracy

def dataSeedDecoderTarget (n r q : ℕ) : Fin (implementationDataWidth n r+q) → Option (Fin (Fintype.card (ImplementationChoice n)*r)) :=
  Fin.addCases (fun i => match (Fintype.equivFin (ImplementationDataWire n r)).symm i with
    | .inl (c,b) => some (finProdFinEquiv (Fintype.equivFin (ImplementationChoice n) c,b))
    | _ => none) (fun _ => none)

def dataSeedDecoderFunction (n k r accuracy : ℕ) : Bits (implementationSeedWidth n k accuracy) → Bits (Fintype.card (ImplementationChoice n)*r) :=
  fun seed j => implementationChoiceWords n k r accuracy seed
    ((Fintype.equivFin (ImplementationChoice n)).symm (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2)

lemma dataSeedDecoder_disjoint (n r q : ℕ) (i : Fin q) :
    dataSeedDecoderTarget n r q (seedBitEmbedding (implementationDataWidth n r) q i)=none := by
  change dataSeedDecoderTarget n r q (i.natAdd (implementationDataWidth n r))=none
  simp only [dataSeedDecoderTarget,Fin.addCases_right]

def dataSeedDecoderPermutation (n k r accuracy : ℕ) :
    Bits (implementationSeededWidth n k r accuracy) ≃ Bits (implementationSeededWidth n k r accuracy) :=
  computedXorWirePermutation (seedBitEmbedding (implementationDataWidth n r) (implementationSeedWidth n k accuracy))
    (dataSeedDecoderTarget n r (implementationSeedWidth n k accuracy)) (dataSeedDecoderFunction n k r accuracy)
    (dataSeedDecoder_disjoint n r (implementationSeedWidth n k accuracy))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationSeedDecoder
-- END Solutions.ImplementationSeedDecoder

-- BEGIN Solutions.ImplementationSeededUnitary
section p2mFlat_Solutions_ImplementationSeededUnitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationSeededFactors (n k r a : ℕ) (hn : 0 < n) :
    List (Matrix.unitaryGroup (Bits (implementationSeededWidth n k r a)) ℂ) :=
  [liftWireUnitary (prefixEmbedding (implementationDataWidth n r) (implementationSeedWidth n k a))
      (implementationDataUnitary n k r hn),
    basisPermutationUnitary (dataSeedDecoderPermutation n k r a),
    liftWireUnitary (seedBitEmbedding (implementationDataWidth n r) (implementationSeedWidth n k a))
      (balancedWordUnitary (implementationSeedWidth n k a))]

def implementationSeededUnitary (n k r a : ℕ) (hn : 0 < n) :
    Matrix.unitaryGroup (Bits (implementationSeededWidth n k r a)) ℂ :=
  (implementationSeededFactors n k r a hn).prod

def implementationSeedPrimitiveCost (n k r a precision : ℕ) : ℕ :=
  implementationSeededWidth n k r a+
    implementationDataCircuitCost n r precision+
    (27*implementationSeededWidth n k r a+
      62*(implementationSeededWidth n k r a*(implementationChoiceWordsCost n r a+4)))+
    (implementationSeededWidth n k r a+5*(implementationSeedWidth n k a+1)^2)

def implementationSeededCircuitCost (n k r a precision : ℕ) : ℕ :=
  implementationSeededWidth n k r a+3*implementationSeedPrimitiveCost n k r a
    (precision+(implementationSeededWidth n k r a+2)*3)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationSeededUnitary
-- END Solutions.ImplementationSeededUnitary


-- BEGIN Solutions.UniformSeedQuantumMixture
section p2mFlat_Solutions_UniformSeedQuantumMixture

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def coherentSeedMatrix {S X Y : Type} (alpha : ℂ) (M : S → Matrix Y X ℂ) : Matrix (S×Y) X ℂ :=
  fun z x => alpha*M z.1 z.2 x

def traceSeedRegister {S Y : Type} [Fintype S] (Z : Op (S×Y)) : Op Y :=
  fun y y' => ∑ s : S,Z (s,y) (s,y')

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UniformSeedQuantumMixture
-- END Solutions.UniformSeedQuantumMixture

-- BEGIN Solutions.UniformSeedColumns
section p2mFlat_Solutions_UniformSeedColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def seedFirstBitsEquiv (v q : ℕ) : Bits (v+q) ≃ Bits q×Bits v :=
  (appendBitsEquiv v q).trans (Equiv.prodComm _ _)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UniformSeedColumns
-- END Solutions.UniformSeedColumns

-- BEGIN Solutions.AppendedRegisterEmbedding
section p2mFlat_Solutions_AppendedRegisterEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def appendedRegisterEmbedding {v q : ℕ} (seed : Bits q) : Bits v ↪ Bits (v+q) where
  toFun x := Fin.addCases x seed
  inj' x y h := by
    funext i
    have H := congrFun h (i.castAdd q)
    simpa only [Fin.addCases_left] using H

def constantLeftEmbedding {S A : Type} (s : S) : A ↪ S×A :=
  ⟨fun a => (s,a),fun _ _ h => congrArg Prod.snd h⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_AppendedRegisterEmbedding
-- END Solutions.AppendedRegisterEmbedding

-- BEGIN Solutions.ImplementationSeededSource
section p2mFlat_Solutions_ImplementationSeededSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationSeededInput (n k r a : ℕ) : Bits (n*((qubits n+1)+(qubits n+1))) ↪
    Bits (implementationSeededWidth n k r a) :=
  (implementationDataInput (fun _ : ImplementationChoice n×Fin r => false)).trans
    (zeroPadEmbedding (implementationDataWidth n r) (implementationSeededWidth n k r a) (Nat.le_add_right _ _))

def implementationSeededColumns (n k r a : ℕ) (hn : 0 < n) (seed : Bits (implementationSeedWidth n k a)) :
    Matrix (Bits (implementationDataWidth n r)) (Bits (n*((qubits n+1)+(qubits n+1)))) ℂ :=
  (implementationDataUnitary n k r hn : Op (Bits (implementationDataWidth n r)))*
    inclusionMatrix (implementationDataInput (implementationChoiceWords n k r a seed))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationSeededSource
-- END Solutions.ImplementationSeededSource

-- BEGIN Solutions.ImplementationInputZeros
section p2mFlat_Solutions_ImplementationInputZeros

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationSeededSpechtSelection (n k r a : ℕ) :
    Fin (n*((qubits n+1)+(qubits n+1))) ↪ Fin (implementationSeededWidth n k r a) :=
  (dataSpechtSelection n r).trans (prefixEmbedding (implementationDataWidth n r) (implementationSeedWidth n k a))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationInputZeros
-- END Solutions.ImplementationInputZeros

-- BEGIN Solutions.KeepPrefixDiscard
section p2mFlat_Solutions_KeepPrefixDiscard

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma prefix_unselected_ge {v q : ℕ} (j : Unselected (prefixEmbedding v q)) : v ≤ j.val.val := by
  by_contra h
  have hlt : j.val.val < v := Nat.lt_of_not_ge h
  exact j.property ⟨j.val.val,hlt⟩ (Fin.ext rfl)

def prefixUnselectedEquiv (v q : ℕ) : Unselected (prefixEmbedding v q) ≃ Fin q where
  toFun j := ⟨j.val.val-v,by have hj := j.val.isLt;have hge := prefix_unselected_ge j;omega⟩
  invFun k := ⟨k.natAdd v,by
    intro j h
    have H := congrArg Fin.val h
    have hj := j.isLt
    change j.val=v+k.val at H
    omega⟩
  left_inv j := by
    apply Subtype.ext;apply Fin.ext
    have hge := prefix_unselected_ge j
    change v+(j.val.val-v)=j.val.val
    omega
  right_inv k := by apply Fin.ext;change v+k.val-v=k.val;omega

def suffixEnvironmentEquiv (v q : ℕ) :
    (Environment (embeddingCircuit (prefixEmbedding v q)) → Bool) ≃ Bits q :=
  Equiv.arrowCongr (prefixUnselectedEquiv v q) (Equiv.refl Bool)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_KeepPrefixDiscard
-- END Solutions.KeepPrefixDiscard

-- BEGIN Solutions.ImplementationSeededMixture
section p2mFlat_Solutions_ImplementationSeededMixture

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationSeededRawSelection (n k r a : ℕ) : Fin (n*r) ↪ Fin (implementationSeededWidth n k r a) :=
  (dataRawSelection n r).trans (prefixEmbedding (implementationDataWidth n r) (implementationSeedWidth n k a))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationSeededMixture
-- END Solutions.ImplementationSeededMixture

-- BEGIN Solutions.FixedRightBasisMixture
section p2mFlat_Solutions_FixedRightBasisMixture

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fixedRightBasisEmbedding {A B : Type} (b : B) : A ↪ A×B :=
  ⟨fun a => (a,b),fun _ _ h => congrArg Prod.fst h⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FixedRightBasisMixture
-- END Solutions.FixedRightBasisMixture


-- BEGIN Solutions.ImplementationDataBranchMatrices
section p2mFlat_Solutions_ImplementationDataBranchMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def shapeStripPhysicalSector {n k r : ℕ} (hfit : k ≤ 2^r) (l : Shape n) :
    Matrix (Bits (n*r)) (Fin (spechtDim l)×AlphabetStripMultiplicity l.val k) ℂ :=
  inclusionMatrix (boundedWordBitsInclusion n r k)*
    (shapeStripSynthesis n r k hfit*inclusionMatrix (sigmaFiberEmbedding
      (fun l : Shape n => Fin (spechtDim l)×AlphabetStripMultiplicity l.val k) l))

def shapeStripPhysicalBranch {n k r : ℕ} (hfit : k ≤ 2^r) (l : Shape n) (X : Op (Fin (spechtDim l))) :
    Op (Bits (n*r)) :=
  shapeStripPhysicalSector hfit l*
    Matrix.kronecker X ((Fintype.card (AlphabetStripMultiplicity l.val k) : ℂ)⁻¹ •
      (1 : Op (AlphabetStripMultiplicity l.val k)))*(shapeStripPhysicalSector hfit l)ᴴ

def physicalWordEmbedding {n d : ℕ} (r : ℕ) (hfit : d ≤ 2^r) : Word n d ↪ Bits (n*r) :=
  (physicalWordBitsEquiv n r d hfit).toEmbedding.trans (boundedWordBitsInclusion n r d)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataBranchMatrices
-- END Solutions.ImplementationDataBranchMatrices

-- BEGIN Solutions.FiniteFourierLeftAction
section p2mFlat_Solutions_FiniteFourierLeftAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fourierLeftRowMatrix {G L : Type} [Group G] [DecidableEq L] (d : L → ℕ)
    (r : (l : L) → G →* Matrix.unitaryGroup (Fin (d l)) ℂ) (g : G) : Op (FourierIndex d) :=
  Matrix.blockDiagonal' (fun l => Matrix.kronecker (r l g : Op (Fin (d l))) (1 : Op (Fin (d l))))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteFourierLeftAction
-- END Solutions.FiniteFourierLeftAction


-- BEGIN Solutions.FourierMultiplicityActions
section p2mFlat_Solutions_FourierMultiplicityActions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def multiplicityLeftMatrix {G L : Type} [Group G] [DecidableEq L] (d : L → ℕ)
    (r : (l : L) → G →* Matrix.unitaryGroup (Fin (d l)) ℂ) (A : L → Type) [∀ l,DecidableEq (A l)] (g : G) :
    Op (FourierMultiplicityIndex d A) :=
  Matrix.blockDiagonal' (fun l => Matrix.kronecker (r l g : Op (Fin (d l))) (1 : Op (A l)))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FourierMultiplicityActions
-- END Solutions.FourierMultiplicityActions


-- BEGIN Solutions.BoundedWordActions
section p2mFlat_Solutions_BoundedWordActions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def boundedWordAction {n r d : ℕ} (g : Equiv.Perm (Fin n)) : BoundedWordBits n r d ≃ BoundedWordBits n r d where
  toFun x := ⟨wordBitsAction g x.val,boundedWordBits_action x g⟩
  invFun x := ⟨wordBitsAction g⁻¹ x.val,boundedWordBits_action x g⁻¹⟩
  left_inv x := by
    apply Subtype.ext
    change wordBitsAction g⁻¹ (wordBitsAction g x.val)=x.val
    rw [← wordBitsAction_mul,inv_mul_cancel,wordBitsAction_one]
  right_inv x := by
    apply Subtype.ext
    change wordBitsAction g (wordBitsAction g⁻¹ x.val)=x.val
    rw [← wordBitsAction_mul,mul_inv_cancel,wordBitsAction_one]

def sortedBoundedGroupLeft {n r d : ℕ} (g : Equiv.Perm (Fin n)) :
    (SortedBoundedWordBits n r d×Equiv.Perm (Fin n)) ≃ (SortedBoundedWordBits n r d×Equiv.Perm (Fin n)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BoundedWordActions
-- END Solutions.BoundedWordActions


-- BEGIN Solutions.FiberIsometryEquivariance
section p2mFlat_Solutions_FiberIsometryEquivariance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fiberEquivOfEquiv {G X : Type} (pi : G → X) (s : G ≃ G) (t : X ≃ X)
    (hpi : ∀ z,pi (s z)=t (pi z)) (x : X) : {z : G // pi z=x} ≃ {z : G // pi z=t x} where
  toFun z := ⟨s z.val,(hpi z.val).trans (congrArg t z.property)⟩
  invFun z := ⟨s.symm z.val,by
    apply t.injective
    rw [← hpi,s.apply_symm_apply,z.property]⟩
  left_inv z := by apply Subtype.ext;exact s.symm_apply_apply z.val
  right_inv z := by apply Subtype.ext;exact s.apply_symm_apply z.val

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiberIsometryEquivariance
-- END Solutions.FiberIsometryEquivariance

-- BEGIN Solutions.ShapeStripActions
section p2mFlat_Solutions_ShapeStripActions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def shapeStripRowAction {n : ℕ} (r d : ℕ) (g : Equiv.Perm (Fin n)) :
    Op (SortedBoundedWordBits n r d×FourierIndex (@spechtDim n)) :=
  Matrix.kronecker (1 : Op (SortedBoundedWordBits n r d))
    (fourierLeftRowMatrix (@spechtDim n) (fun l => youngFiniteUnitary l) g)

def shapeStripMultiplicityAction {n : ℕ} (d : ℕ) (g : Equiv.Perm (Fin n)) : Op (ShapeStripIndex n d) :=
  multiplicityLeftMatrix (@spechtDim n) (fun l => youngFiniteUnitary l) (fun l => AlphabetStripMultiplicity l.val d) g

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ShapeStripActions
-- END Solutions.ShapeStripActions




-- BEGIN Solutions.MultiplicityReindex
section p2mFlat_Solutions_MultiplicityReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def multiplicityCoordinateEquiv {L : Type} (d : L → ℕ) (A B : L → Type) (E : (l : L) → A l ≃ B l) :
    FourierMultiplicityIndex d A ≃ FourierMultiplicityIndex d B :=
  Equiv.sigmaCongrRight (fun l => Equiv.prodCongr (Equiv.refl _) (E l))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_MultiplicityReindex
-- END Solutions.MultiplicityReindex



-- BEGIN Solutions.SchurSwap
section p2mFlat_Solutions_SchurSwap

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def sigmaSwap {L : Type} (a b : L → Type) : (Σ l, a l × b l) ≃ (Σ l, b l × a l) where
  toFun x := ⟨x.1, (x.2.2,x.2.1)⟩
  invFun x := ⟨x.1, (x.2.2,x.2.1)⟩
  left_inv := by rintro ⟨l,x,y⟩; rfl
  right_inv := by rintro ⟨l,x,y⟩; rfl

abbrev schurSwap (n d : ℕ) : SchurIndex n d ≃
    RepIndex (fun lam : Shape n => weylDim d lam) (fun lam => spechtDim lam) :=
  sigmaSwap (fun lam => Fin (spechtDim lam)) (fun lam => Fin (weylDim d lam))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurSwap
-- END Solutions.SchurSwap


-- BEGIN Solutions.ShapeStripSchurMatrix
section p2mFlat_Solutions_ShapeStripSchurMatrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The physical Fourier--GT Schur matrix, with arbitrary finite indexing of
the Weyl labels and the same Young Specht coordinates in every dimension. -/
def shapeStripSchurMatrix (n r d : ℕ) (hfit : d ≤ 2^r) : Matrix (SchurIndex n d) (Word n d) ℂ :=
  Matrix.reindex (shapeStripSchurCoordinates n d) (physicalWordBitsEquiv n r d hfit).symm
    (shapeStripSynthesis n r d hfit)ᴴ

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ShapeStripSchurMatrix
-- END Solutions.ShapeStripSchurMatrix



-- BEGIN Solutions.ImplementationDataSchurChannel
section p2mFlat_Solutions_ImplementationDataSchurChannel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationSchurFinish {n k r : ℕ} (hfit : k ≤ 2^r) (l : Shape n)
    (X : Op (Fin (spechtDim l))) : Op (Bits (n*r)) :=
  if k < height l then
    inclusionMatrix (physicalWordEmbedding (n:=n) r hfit)*((X.trace / (k^n : ℕ)) • (1 : Op (Word n k)))*
      (inclusionMatrix (physicalWordEmbedding (n:=n) r hfit))ᴴ
  else shapeStripPhysicalBranch hfit l X

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationDataSchurChannel
-- END Solutions.ImplementationDataSchurChannel






-- BEGIN Solutions.ImplementationJointChannel
section p2mFlat_Solutions_ImplementationJointChannel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev implementationJointWidth (n k rd rk a : ℕ) :=
  sharedRegisterWidth (wordCosetTableauSelection n rd (qubits n+1)) (implementationSeededSpechtSelection n k rk a)

def implementationJointUnitary (n k rd rk a : ℕ) (hn : 0 < n) :
    Matrix.unitaryGroup (Bits (implementationJointWidth n k rd rk a)) ℂ :=
  sharedUnitaryComposition (wordCosetTableauSelection n rd (qubits n+1)) (implementationSeededSpechtSelection n k rk a)
    (wordCosetSchurUnitary n rd hn) (implementationSeededUnitary n k rk a hn)

def implementationJointInput {n d : ℕ} (k rd rk a : ℕ) (hfit : d ≤ 2^rd) :
    Word n d ↪ Bits (implementationJointWidth n k rd rk a) :=
  (implementationInputWordEmbedding n rd d hfit).trans
    (attachBits (sharedInputSelection (wordCosetTableauSelection n rd (qubits n+1))
      (implementationSeededSpechtSelection n k rk a)) (fun _ => false))

def implementationJointRawSelection (n k rd rk a : ℕ) : Fin (n*rk) ↪ Fin (implementationJointWidth n k rd rk a) :=
  (implementationSeededRawSelection n k rk a).trans
    (sharedOutputSelection (wordCosetTableauSelection n rd (qubits n+1)) (implementationSeededSpechtSelection n k rk a))

def implementationJointChannel {n d : ℕ} (k rd rk a : ℕ) (hn : 0 < n) (hfit : d ≤ 2^rd) :
    Op (Word n d) →ₗ[ℂ] Op (Bits (n*rk)) :=
  unitaryBasisChannel (implementationJointUnitary n k rd rk a hn) (implementationJointInput k rd rk a hfit)
    (implementationJointRawSelection n k rd rk a)

def implementationChoiceChannel {n k d rd rk : ℕ} (hn : 0 < n) (hfit : d ≤ 2^rd)
    (x : ImplementationChoiceSpace n k) : Op (Word n d) →ₗ[ℂ] Op (Bits (n*rk)) :=
  (implementationDataChannel (k:=k) hn (implementationValueWords rk x)).comp (implementationInputChannel hn hfit)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationJointChannel
-- END Solutions.ImplementationJointChannel



-- BEGIN Solutions.PhysicalWordBitPadding
section p2mFlat_Solutions_PhysicalWordBitPadding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wordBitSelection (n q r : ℕ) (h : q ≤ r) : Fin (n*q) ↪ Fin (n*r) :=
  ((finProdFinEquiv : Fin n×Fin q ≃ _).symm.toEmbedding.trans
    (Function.Embedding.prodMap (Function.Embedding.refl (Fin n))
      (⟨Fin.castLE h,by intro a b he;exact Fin.ext (congrArg (fun z : Fin r => z.val) he)⟩ : Fin q ↪ Fin r))).trans
        (finProdFinEquiv : Fin n×Fin r ≃ _).toEmbedding

def encodedWordEmbedding (n d : ℕ) : Word n d ↪ Bits (inputQubits n d) :=
  ⟨encodedWord,encodedWord_injective n d⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PhysicalWordBitPadding
-- END Solutions.PhysicalWordBitPadding

-- BEGIN Solutions.ImplementationPhysicalWires
section p2mFlat_Solutions_ImplementationPhysicalWires

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationPhysicalInputSelection (n k d rd rk a : ℕ) (h : qubits d ≤ rd) :
    Fin (inputQubits n d) ↪ Fin (implementationJointWidth n k rd rk a) :=
  ((wordBitSelection n (qubits d) rd h).trans (wordCosetRawSelection n rd (qubits n+1))).trans
    (sharedInputSelection (wordCosetTableauSelection n rd (qubits n+1)) (implementationSeededSpechtSelection n k rk a))

def implementationPhysicalOutputSelection (n k rd rk a : ℕ) (h : qubits k ≤ rk) :
    Fin (inputQubits n k) ↪ Fin (implementationJointWidth n k rd rk a) :=
  (wordBitSelection n (qubits k) rk h).trans (implementationJointRawSelection n k rd rk a)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationPhysicalWires
-- END Solutions.ImplementationPhysicalWires

-- BEGIN Solutions.ImplementationPhysicalSampling
section p2mFlat_Solutions_ImplementationPhysicalSampling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationPhysicalChannel {n d : ℕ} (k rd rk a : ℕ) (hn : 0 < n) (hfit : d ≤ 2^rd)
    (hbits : qubits k ≤ rk) : Op (Word n d) →ₗ[ℂ] Op (Bits (inputQubits n k)) :=
  unitaryBasisChannel (implementationJointUnitary n k rd rk a hn) (implementationJointInput k rd rk a hfit)
    (implementationPhysicalOutputSelection n k rd rk a hbits)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationPhysicalSampling
-- END Solutions.ImplementationPhysicalSampling

-- BEGIN Solutions.ImplementationJointCircuits
section p2mFlat_Solutions_ImplementationJointCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def implementationJointPrimitiveCost (n k rd rk a precision : ℕ) : ℕ :=
  implementationJointWidth n k rd rk a+wordCosetSchurCircuitCost n rd precision+
    implementationSeededCircuitCost n k rk a precision

def implementationJointCircuitCost (n k rd rk a precision : ℕ) : ℕ :=
  implementationJointWidth n k rd rk a+2*implementationJointPrimitiveCost n k rd rk a
    (precision+(implementationJointWidth n k rd rk a+2)*2)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationJointCircuits
-- END Solutions.ImplementationJointCircuits



-- BEGIN Solutions.DyadicAccuracyChoice
section p2mFlat_Solutions_DyadicAccuracyChoice

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

noncomputable def dyadicAccuracy (eps : ℝ) : ℕ :=
  ⌈Real.log (2/eps)/Real.log 2⌉₊

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DyadicAccuracyChoice
-- END Solutions.DyadicAccuracyChoice

-- BEGIN Solutions.ImplementationResourceScale
section p2mFlat_Solutions_ImplementationResourceScale

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

def implementationResourceScale : ℝ := 4+2/Real.log 2

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationResourceScale
-- END Solutions.ImplementationResourceScale

-- BEGIN Solutions.ImplementationJointResources
section p2mFlat_Solutions_ImplementationJointResources

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

def implementationFinalCircuitCost (n k rd rk a : ℕ) : ℕ :=
  27*implementationJointWidth n k rd rk a+implementationJointCircuitCost n k rd rk a
    (a+10*implementationJointWidth n k rd rk a+1)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ImplementationJointResources
-- END Solutions.ImplementationJointResources


-- BEGIN Solutions.WirePermutationInput
section p2mFlat_Solutions_WirePermutationInput

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq

def wirePermutationBits {w : ℕ} (s : Equiv.Perm (Fin w)) : Bits w ≃ Bits w where
  toFun x := fun i => x (s.symm i)
  invFun x := fun i => x (s i)
  left_inv x := by funext i;simp only [Equiv.symm_apply_apply]
  right_inv x := by funext i;simp only [Equiv.apply_symm_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WirePermutationInput
-- END Solutions.WirePermutationInput


