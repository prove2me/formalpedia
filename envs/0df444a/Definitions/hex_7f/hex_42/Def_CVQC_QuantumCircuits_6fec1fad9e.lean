-- Prove2me | Definitions.hex_7f.hex_42.Def_CVQC_QuantumCircuits_6fec1fad9e
-- name    : CVQC_QuantumCircuits_6fec1fad9e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:50:58.114559+00:00
-- url     : https://prove2.me/theorems/7f4246f1-c31d-5ca1-8fe4-cecac14524c8
-- title:
--   Compiled consistency and native evaluation program loading
-- statement:
--   - **Compiled Consistency.** A report sign differs from its prescribed value by twice the projection onto the disagreeing raw outcomes. The squared norm is four times their mass.
--   - **Circuit Choice.** Select two arbitrary Clifford+T circuits coherently with one control and a single reusable scratch qubit.
--   - **Copy Serialization.** Uniformly serialize the copy circuit when the number of copies and both addresses of every copy are given by certified unary programs.
--   - **Eval Program Loading.** The compiler's ordered output bits feed two disjoint native program banks. The source bank occupies wires outside the two interpreters.
--
--   The corresponding formal source files are [Lem_QSampVerif_CompiledConsistency](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledConsistency.lean), [Lem_QSampVerif_NativeCircuitChoice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeCircuitChoice.lean), [Lem_QSampVerif_NativeCopySerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeCopySerialization.lean), [Lem_QSampVerif_NativeEvalProgramLoading](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeEvalProgramLoading.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledConsistency.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_35.hex_04.Def_CVQC_QuantumCircuits_624fbfab21


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CompiledConsistency


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem cvqcPrivate1_bornWeight_real_smul {A : Type*} [Fintype A] (r : ℝ) (ψ : A → ℂ) :
    bornWeight (r • ψ) = r ^ 2 * bornWeight ψ := by
  simp only [bornWeight, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

/-- A report sign differs from its prescribed value by twice the projection
onto the disagreeing raw outcomes. The squared norm is four times their mass. -/
theorem RoundStep.responseSign_consistency {n : ℕ} (s : RoundStep n) (m : Str)
    (read : Str → Bool) (expected : Bool) (ψ : QState n) :
    let fixed : ℝ := if expected then -1 else 1
    let agrees (r : Str) := decide (read r = expected)
    bornWeight ((s.responseSign m read - fixed • (1 : Matrix (Qubits n) (Qubits n) ℂ)) *ᵥ ψ) =
      4 * bornWeight ((1 - s.responseEffect m agrees) *ᵥ ψ) := by
  have hTrue : (fun r => decide (read r = true)) = read := by funext r; cases read r <;> rfl
  have hFalse : (fun r => decide (read r = false)) = fun r => !read r := by funext r; cases read r <;> rfl
  cases expected
  · simp only [Bool.false_eq_true, if_false, one_smul, hFalse, s.responseEffect_compl]
    have hEq : s.responseSign m read - 1 = (-2 : ℝ) • (1 - (1 - s.responseEffect m read)) := by
      unfold RoundStep.responseSign
      module
    rw [hEq, Matrix.smul_mulVec, cvqcPrivate1_bornWeight_real_smul]
    norm_num
  · simp only [if_true, hTrue]
    have hEq : s.responseSign m read - (-1 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) =
        (2 : ℝ) • (1 - s.responseEffect m read) := by
      unfold RoundStep.responseSign
      module
    rw [hEq, Matrix.smul_mulVec, cvqcPrivate1_bornWeight_real_smul]
    norm_num

/-- Coarsening a report to a derived bit can only reduce the consistency error. -/
theorem RoundStep.responseSign_label_consistency_le {n : ℕ} (s : RoundStep n) (m : Str)
    (label : Str) (read : Str → Bool) (ψ : QState n) :
    bornWeight ((1 - s.responseEffect m (fun r => decide (read r = read label))) *ᵥ ψ) ≤
      bornWeight ((1 - s.responseEffect m (fun r => decide (r = label))) *ᵥ ψ) := by
  rw [s.responseConsistency_sq, s.responseConsistency_sq]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : List.ofFn a = label
  · simp [ha]
  · simp only [ha, decide_false, Bool.not_false, if_true]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The information-theoretic part of the compiled cross-consistency comparison.
For each recorded label, the two signed observables are close on the retained
post-response state whenever the full label and the second sign are reliable. -/
theorem compiledConsistency_observable_le {n : ℕ} (A B : RoundStep n) (a b label : Str)
    (readA readB : Str → Bool) (ψ : QState n) :
    bornWeight ((A.responseSign a readA - B.responseSign b readB) *ᵥ ψ) ≤
      8 * bornWeight ((1 - A.responseEffect a (fun r => decide (r = label))) *ᵥ ψ) +
      8 * bornWeight ((1 - B.responseEffect b (fun r => decide (readB r = readA label))) *ᵥ ψ) := by
  let expected := readA label
  let sgn : ℝ := if expected then -1 else 1
  let I : Matrix (Qubits n) (Qubits n) ℂ := sgn • (1 : Matrix (Qubits n) (Qubits n) ℂ)
  let S₁ := A.responseSign a readA
  let S₂ := B.responseSign b readB
  have hSplit : (S₁ - S₂) *ᵥ ψ = ((S₁ - I) *ᵥ ψ) + -((S₂ - I) *ᵥ ψ) := by
    rw [← Matrix.neg_mulVec, ← Matrix.add_mulVec]
    congr 1
    abel
  have hNeg (v : QState n) : bornWeight (-v) = bornWeight v := by
    simp only [bornWeight, Pi.neg_apply, norm_neg]
  have hA := A.responseSign_consistency a readA expected ψ
  have hB := B.responseSign_consistency b readB expected ψ
  have h := bornWeight_add_le ((S₁ - I) *ᵥ ψ) (-((S₂ - I) *ᵥ ψ))
  rw [← hSplit, hNeg] at h
  change bornWeight ((S₁ - I) *ᵥ ψ) =
    4 * bornWeight ((1 - A.responseEffect a (fun r => decide (readA r = expected))) *ᵥ ψ) at hA
  change bornWeight ((S₂ - I) *ᵥ ψ) =
    4 * bornWeight ((1 - B.responseEffect b (fun r => decide (readB r = expected))) *ᵥ ψ) at hB
  rw [hA, hB] at h
  have hCoarse := A.responseSign_label_consistency_le a label readA ψ
  change bornWeight ((S₁ - S₂) *ᵥ ψ) ≤
      8 * bornWeight ((1 - A.responseEffect a (fun r => decide (r = label))) *ᵥ ψ) +
      8 * bornWeight ((1 - B.responseEffect b (fun r => decide (readB r = expected))) *ᵥ ψ)
  linarith

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeCircuitChoice


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeControlledGates NativePacket

private def cvqcPrivate2_choiceLayout (n : ℕ) : ControlledWordLayout n (n + 1 + 1) where
  data := (afterControl n).trans (coreWire (n + 1) 1)
  control := coreWire (n + 1) 1 0
  scratch := packetWire (n + 1) 1 0
  controlOffData i h := (Fin.succ_ne_zero i) ((coreWire (n + 1) 1).injective h).symm
  scratchOffData i h := by
    have hVal := congrArg Fin.val h
    change n + 1 + 0 = i.val + 1 at hVal
    have hi := i.isLt
    omega
  distinct h := by
    have hVal := congrArg Fin.val h
    change 0 = n + 1 + 0 at hVal
    omega

private def cvqcPrivate2_selectTrue {n : ℕ} (c : Layered n) : Layered (n + 1 + 1) := (cvqcPrivate2_choiceLayout n).circuit c.flatten

noncomputable def choiceFresh {n : ℕ} (ψ : QState (n + 1)) : QState (n + 1 + 1) :=
  withPacket ψ (fun _ => false)

private noncomputable def cvqcPrivate2_chooseData {n : ℕ} (c : Layered n) (ψ : QState (n + 1)) : QState (n + 1) :=
  fun x => if x 0 then runLayered (Steane.embedCircuit (afterControl n) c) ψ x else ψ x

private theorem cvqcPrivate2_chooseData_fiber {n : ℕ} (c : Layered n) (ψ : QState (n + 1)) (b : Bool) (x : Qubits n) :
    cvqcPrivate2_chooseData c ψ (controlCons b x) =
      if b then runLayered c (fun y => ψ (controlCons b y)) x else ψ (controlCons b x) := by
  have h := congrFun (embedAfterControl_fiber c ψ b) x
  cases b
  · rfl
  · exact h

private theorem cvqcPrivate2_flatten_embedTwice {n p m : ℕ} (u : Fin n ↪ Fin p) (v : Fin p ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit v (Steane.embedCircuit u c)).flatten = c.flatten.map (Steane.embedInstr (u.trans v)) := by
  have h (g : Instr n) : Steane.embedInstr v (Steane.embedInstr u g) = Steane.embedInstr (u.trans v) g := by
    cases g <;> rfl
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change ((l.map (Steane.embedInstr u)).map (Steane.embedInstr v)) ++
      (Steane.embedCircuit v (Steane.embedCircuit u ls)).flatten =
      (l ++ ls.flatten).map (Steane.embedInstr (u.trans v))
    rw [ih, List.map_append, List.map_map]
    rw [show (Steane.embedInstr v ∘ Steane.embedInstr u) = Steane.embedInstr (u.trans v) from funext h]

private theorem cvqcPrivate2_packetOne_blank {n : ℕ} (x : Qubits (n + 1)) :
    (x ∘ packetWire n 1 = fun _ => false) ↔ x (packetWire n 1 0) = false := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext j
    exact (congrArg x (congrArg (packetWire n 1) (Subsingleton.elim j 0))).trans h

private theorem cvqcPrivate2_selectTrue_run {n : ℕ} (c : Layered n) (ψ : QState (n + 1)) :
    runLayered (cvqcPrivate2_selectTrue c) (choiceFresh ψ) = choiceFresh (cvqcPrivate2_chooseData c ψ) := by
  funext x
  let L := cvqcPrivate2_choiceLayout n
  let D := coreWire (n + 1) 1
  by_cases h : x L.scratch = false
  · have hBlank : x ∘ packetWire (n + 1) 1 = fun _ => false := (cvqcPrivate2_packetOne_blank x).mpr h
    rw [cvqcPrivate2_selectTrue, L.run c.flatten _ x h]
    change (if x (D 0) then runLayer (c.flatten.map (Steane.embedInstr ((afterControl n).trans D))) (choiceFresh ψ) x
      else choiceFresh ψ x) = _
    rw [← cvqcPrivate2_flatten_embedTwice (afterControl n) D c, ← runLayered_eq_runLayer_flatten]
    unfold choiceFresh
    rw [withPacket_embed]
    simp only [withPacket, hBlank, if_true, cvqcPrivate2_chooseData]
    rfl
  · have hOne : x L.scratch = true := Bool.eq_true_of_not_eq_false h
    have hDirty (y : Qubits (n + 1 + 1)) (hy : y L.scratch = true) : choiceFresh ψ y = 0 := by
      have hN : ¬ y ∘ packetWire (n + 1) 1 = (fun _ => false) := by
        intro hn
        have hz := (cvqcPrivate2_packetOne_blank y).mp hn
        change y L.scratch = false at hz
        simp [hy] at hz
      exact if_neg hN
    rw [cvqcPrivate2_selectTrue, L.clean c.flatten _ hDirty _ hOne]
    have hN : ¬ x ∘ packetWire (n + 1) 1 = (fun _ => false) := fun hp => h ((cvqcPrivate2_packetOne_blank x).mp hp)
    exact (if_neg hN).symm

private def cvqcPrivate2_controlFlip {n : ℕ} : Layered (n + 1 + 1) := Steane.embedCircuit (coreWire (n + 1) 1) [[.x 0]]

private theorem cvqcPrivate2_controlFlip_run {n : ℕ} (ψ : QState (n + 1)) :
    runLayered cvqcPrivate2_controlFlip (choiceFresh ψ) = choiceFresh (runLayered [[.x 0]] ψ) :=
  withPacket_embed _ _ _

private theorem cvqcPrivate2_flip_fiber {n : ℕ} (ψ : QState (n + 1)) (b : Bool) (x : Qubits n) :
    runLayered [[.x 0]] ψ (controlCons b x) = ψ (controlCons (!b) x) := by
  rw [show runLayered [[.x 0]] ψ (controlCons b x) = (Instr.x 0).apply ψ (controlCons b x) from rfl, x_apply_update]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    rfl

private theorem cvqcPrivate2_run_append {n : ℕ} (u v : Layered n) (ψ : QState n) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

/-- Select two arbitrary Clifford+T circuits coherently with one control
and a single reusable scratch qubit. -/
def nativeCircuitChoice {n : ℕ} (whenFalse whenTrue : Layered n) : Layered (n + 1 + 1) :=
  cvqcPrivate2_controlFlip ++ cvqcPrivate2_selectTrue whenFalse ++ cvqcPrivate2_controlFlip ++ cvqcPrivate2_selectTrue whenTrue

/-- Extend a placement of the data to a choice's leading control and trailing scratch. -/
def nativeChoicePlacement {n m : ℕ} (e : Fin n ↪ Fin m) : Fin (n + 1 + 1) ↪ Fin (m + 1 + 1) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((((finSuccEquiv n).toEmbedding.trans (e.optionMap.trans (finSuccEquiv m).symm.toEmbedding)).sumMap
      (Function.Embedding.refl (Fin 1))).trans finSumFinEquiv.toEmbedding)

theorem nativeChoicePlacement_core {n m : ℕ} (e : Fin n ↪ Fin m) (i : Fin n) :
    nativeChoicePlacement e (coreWire (n + 1) 1 i.succ) = coreWire (m + 1) 1 (e i).succ := by
  simp only [nativeChoicePlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,coreWire,
    Fin.castAddEmb_apply,finSumFinEquiv_symm_apply_castAdd]
  change Fin.castAdd 1 ((finSuccEquiv m).symm (e.optionMap ((finSuccEquiv n) i.succ))) =
    Fin.castAdd 1 (e i).succ
  rw [finSuccEquiv_succ]
  rfl

theorem nativeChoicePlacement_control {n m : ℕ} (e : Fin n ↪ Fin m) :
    nativeChoicePlacement e (coreWire (n + 1) 1 0) = coreWire (m + 1) 1 0 := by
  simp only [nativeChoicePlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,coreWire,
    Fin.castAddEmb_apply,finSumFinEquiv_symm_apply_castAdd]
  change Fin.castAdd 1 ((finSuccEquiv m).symm (e.optionMap ((finSuccEquiv n) 0))) = Fin.castAdd 1 0
  rw [finSuccEquiv_zero]
  rfl

theorem nativeChoicePlacement_scratch {n m : ℕ} (e : Fin n ↪ Fin m) :
    nativeChoicePlacement e (packetWire (n + 1) 1 0) = packetWire (m + 1) 1 0 := by
  simp only [nativeChoicePlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,packetWire,
    Fin.natAddEmb_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem nativeCircuitChoice_place {n m : ℕ} (e : Fin n ↪ Fin m) (a b : Layered n) :
    nativeCircuitChoice (Steane.embedCircuit e a) (Steane.embedCircuit e b) =
      Steane.embedCircuit (nativeChoicePlacement e) (nativeCircuitChoice a b) := by
  have hFlat (c : Layered n) : (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
    induction c with
    | nil => rfl
    | cons l ls ih =>
      change l.map (Steane.embedInstr e) ++ (Steane.embedCircuit e ls).flatten =
        (l ++ ls.flatten).map (Steane.embedInstr e)
      rw [ih,List.map_append]
  have hSelect (c : Layered n) : cvqcPrivate2_selectTrue (Steane.embedCircuit e c) =
      Steane.embedCircuit (nativeChoicePlacement e) (cvqcPrivate2_selectTrue c) := by
    simp only [cvqcPrivate2_selectTrue,hFlat]
    exact (cvqcPrivate2_choiceLayout n).circuit_place (cvqcPrivate2_choiceLayout m) e (nativeChoicePlacement e)
      (fun i => (nativeChoicePlacement_core e i).symm) (nativeChoicePlacement_control e).symm
      (nativeChoicePlacement_scratch e).symm _
  have hFlip : (cvqcPrivate2_controlFlip : Layered (m + 1 + 1)) =
      Steane.embedCircuit (nativeChoicePlacement e) (cvqcPrivate2_controlFlip : Layered (n + 1 + 1)) := by
    change [[Instr.x (coreWire (m + 1) 1 0)]] =
      [[Instr.x (nativeChoicePlacement e (coreWire (n + 1) 1 0))]]
    rw [nativeChoicePlacement_control]
  simp only [nativeCircuitChoice,native_embedCircuit_append,← hSelect,← hFlip]

theorem nativeCircuitChoice_numInstr_le {n : ℕ} (a b : Layered n) :
    numInstr (nativeCircuitChoice a b) ≤ 75 * (numInstr a + numInstr b) + 2 := by
  have hApp (u v : Layered (n + 1 + 1)) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have hA := (cvqcPrivate2_choiceLayout n).circuit_numInstr_le a.flatten
  have hB := (cvqcPrivate2_choiceLayout n).circuit_numInstr_le b.flatten
  have hFlat (c : Layered n) : c.flatten.length = numInstr c := by simp [numInstr, List.length_flatten]
  rw [hFlat] at hA hB
  simp only [nativeCircuitChoice, cvqcPrivate2_selectTrue, cvqcPrivate2_controlFlip, hApp, NativeRoutedLookup.embedCircuit_numInstr]
  have hOne : numInstr ([[Instr.x (0 : Fin (n + 1))]] : Layered (n + 1)) = 1 := rfl
  rw [hOne]
  omega

theorem nativeCircuitChoice_run {n : ℕ} (whenFalse whenTrue : Layered n) (ψ : QState (n + 1)) :
    runLayered (nativeCircuitChoice whenFalse whenTrue) (choiceFresh ψ) = choiceFresh (fun z =>
      runLayered (if z 0 then whenTrue else whenFalse) (fun x => ψ (controlCons (z 0) x)) (Fin.tail z)) := by
  simp only [nativeCircuitChoice, cvqcPrivate2_run_append, cvqcPrivate2_controlFlip_run, cvqcPrivate2_selectTrue_run]
  apply congrArg choiceFresh
  funext z
  have hz : controlCons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
  let b := z 0
  let x := Fin.tail z
  have h (c : Bool) (y : Qubits n) :
      cvqcPrivate2_chooseData whenTrue (runLayered [[.x 0]] (cvqcPrivate2_chooseData whenFalse (runLayered [[.x 0]] ψ))) (controlCons c y) =
        runLayered (if c then whenTrue else whenFalse) (fun q => ψ (controlCons c q)) y := by
    cases c <;> simp only [cvqcPrivate2_chooseData_fiber, cvqcPrivate2_flip_fiber, Bool.false_eq_true, if_false, if_true,
      Bool.not_false, Bool.not_true]
  exact (congrArg (cvqcPrivate2_chooseData whenTrue (runLayered [[.x 0]] (cvqcPrivate2_chooseData whenFalse (runLayered [[.x 0]] ψ)))) hz).symm.trans
    (h b x)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeCopySerialization


set_option autoImplicit false

namespace QSampVerif.NativeCopySerialization

open QAlgorithms.Complexity NativeRoundSerializer UnaryTupleArithmetic

/-- An ordered list of fixed two-wire copies. -/
def circuit {n m : ℕ} (wires : Fin m → Fin 2 ↪ Fin n) : Layered n :=
  (List.finRange m).flatMap (fun i => Steane.embedCircuit (wires i) NativeWireGather.copyTemplate)

theorem circuit_eq_gather_map {n k m : ℕ} (L : NativeWireGather.Layout n k m) (route : Fin m → Fin k)
    (h : ∀ i, L.route i = some (route i)) :
    circuit (fun i => NativeWireGather.pairEmbedding (L.input (route i)) (L.output i) (L.disjoint (route i) i)) =
      NativeWireGather.circuit L := by
  rw [NativeWireGather.circuit_eq_templates, circuit]
  simp only [h]

theorem circuit_eq_gather {n m : ℕ} (L : NativeWireGather.Layout n m m) (h : ∀ i, L.route i = some i) :
    circuit (fun i => NativeWireGather.pairEmbedding (L.input i) (L.output i) (L.disjoint i i)) =
      NativeWireGather.circuit L :=
  circuit_eq_gather_map L id h

/-- Uniformly serialize the copy circuit when the number of copies and both
addresses of every copy are given by certified unary programs. -/
theorem circuit_polytime {D : Type} {k : ℕ} {width : D → ℕ}
    (args : D → Fin k → ℕ) {count : (Fin k → ℕ) → ℕ} (hCount : HasProgram count)
    (wires : ∀ d, Fin (count (args d)) → Fin 2 ↪ Fin (width d))
    (value : Fin 2 → (Fin (k + 1) → ℕ) → ℕ) (hValue : ∀ j, HasProgram (value j))
    (he : ∀ d i j, value j (Fin.snoc (args d) i.val) = (wires d i j).val) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = encCirc (singletonLayers (circuit (wires d))) := by
  let rows := Σ d, Fin (count (args d))
  let rowArgs (r : rows) : Fin (k + 1) → ℕ := Fin.snoc (args r.1) r.2.val
  let rowWires (r : rows) := wires r.1 r.2
  let options (_ : Fin 1) := [NativeWireGather.copyTemplate]
  obtain ⟨emit, hEmit, hEmitted⟩ := NativeTemplateStream.jobs_polytime rowArgs rowWires value hValue
    (fun r j => he r.1 r.2 j) options (index := fun _ => 0) (constant 0) (fun _ => by decide)
  obtain ⟨allRows, hRows, hRowsSpec⟩ := NativeTemplateStream.indexedTupleRows_polytime hEmit hCount
  obtain ⟨build, hBuild, hBuilt⟩ := instantiateCircuitTemplates_polytime
  refine ⟨build ∘ allRows, hBuild.comp hRows, fun d => ?_⟩
  let jobs : List (CircuitTemplate (width d)) :=
    (List.finRange (count (args d))).map (fun i => ⟨2, wires d i, NativeWireGather.copyTemplate⟩)
  have hJobs : allRows (input (args d)) = tup (jobs.map CircuitTemplate.input) := by
    rw [hRowsSpec, ← TicketRows.finRange_values, List.flatMap_map]
    simp only [jobs, List.map_map, tup, List.flatMap_map, Function.comp_def]
    apply List.flatMap_congr
    intro i hi
    have h := hEmitted ⟨d, i⟩
    simpa [rowArgs, rowWires, options, NativeTemplateStream.jobs, tup] using h
  change build (allRows (input (args d))) = _
  rw [hJobs, hBuilt]
  simp only [jobs, circuit, List.map_map, List.flatMap_def, Function.comp_def,
    CircuitTemplate.instantiated]

end QSampVerif.NativeCopySerialization

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeEvalProgramLoading


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeProgramEncoding

variable {m n gates reports : ℕ}

private abbrev cvqcPrivate4_gateBits (n gates : ℕ) := gates * NativeProgramCode.recordWidth n
private abbrev cvqcPrivate4_addressBits (n reports : ℕ) := reports * n

/-- The compiler's ordered output bits feed two disjoint native program banks.
The source bank occupies wires outside the two interpreters. -/
structure Loader (m n gates reports : ℕ) where
  eval : Layout m n gates reports
  source : Fin (cvqcPrivate4_gateBits n gates + cvqcPrivate4_addressBits n reports) ↪ Fin m
  sourceOffGate : ∀ i j, source i ≠ eval.program j
  sourceOffReadout : ∀ i j, source i ≠ eval.readout j

def gateLoad (L : Loader m n gates reports) :
    NativeWireGather.Layout m (cvqcPrivate4_gateBits n gates + cvqcPrivate4_addressBits n reports) (cvqcPrivate4_gateBits n gates) where
  input := L.source
  output := gateProgramWires L.eval
  route i := some (Fin.castAdd (cvqcPrivate4_addressBits n reports) i)
  disjoint i _ := L.sourceOffGate i _

def addressLoad (L : Loader m n gates reports) :
    NativeWireGather.Layout m (cvqcPrivate4_gateBits n gates + cvqcPrivate4_addressBits n reports) (cvqcPrivate4_addressBits n reports) where
  input := L.source
  output := readoutProgramWires L.eval
  route i := some (Fin.natAdd (cvqcPrivate4_gateBits n gates) i)
  disjoint i _ := L.sourceOffReadout i _

private theorem cvqcPrivate4_programBanks_disjoint (L : Loader m n gates reports) (i : Fin (cvqcPrivate4_gateBits n gates))
    (j : Fin (cvqcPrivate4_addressBits n reports)) :
    gateProgramWires L.eval i ≠ readoutProgramWires L.eval j := by
  intro h
  obtain ⟨k, hGate, _⟩ := L.eval.disjointBanks _ _ h
  have he := congrArg Fin.val hGate
  change n + (finProdFinEquiv.symm i).1.val * NativeProgramCode.recordWidth n + (finProdFinEquiv.symm i).2.val =
    k.val at he
  have hk := k.isLt
  omega

/-- Native CNOTs transfer the ordered output of the classical circuit into
the gate and readout-address banks. -/
def Loader.circuit (L : Loader m n gates reports) : Layered m :=
  NativeWireGather.circuit (gateLoad L) ++ NativeWireGather.circuit (addressLoad L)

noncomputable def Loader.loaded (L : Loader m n gates reports) (x : Qubits m) : Qubits m :=
  NativeWireGather.gatherBasis (addressLoad L) (NativeWireGather.gatherBasis (gateLoad L) x)

/-- On any complex amplitudes, the transfer applies the two reversible wire gathers. -/
theorem Loader.run (L : Loader m n gates reports) (ψ : QState m) (x : Qubits m) :
    runLayered L.circuit ψ x = ψ (NativeWireGather.gatherBasis (gateLoad L)
      (NativeWireGather.gatherBasis (addressLoad L) x)) := by
  rw [Loader.circuit, show ∀ (a b : Layered m), runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) from
    fun _ _ => List.foldl_append .., NativeWireGather.run_circuit, NativeWireGather.run_circuit]

/-- The basis assignment before the transfer, for any assignment afterward. -/
noncomputable def Loader.before (L : Loader m n gates reports) (x : Qubits m) : Qubits m :=
  NativeWireGather.gatherBasis (gateLoad L) (NativeWireGather.gatherBasis (addressLoad L) x)

theorem Loader.run_before (L : Loader m n gates reports) (ψ : QState m) (x : Qubits m) :
    runLayered L.circuit ψ x = ψ (L.before x) := L.run ψ x

theorem Loader.loaded_before (L : Loader m n gates reports) (x : Qubits m) :
    L.loaded (L.before x) = x := by
  unfold Loader.loaded Loader.before
  rw [NativeWireGather.gatherBasis_involution, NativeWireGather.gatherBasis_involution]

theorem Loader.run_basis (L : Loader m n gates reports) (x : Qubits m) :
    runLayered L.circuit (basisAmplitudes x) = basisAmplitudes (L.loaded x) := by
  rw [Loader.circuit, show ∀ (a b : Layered m),
    runLayered (a ++ b) (basisAmplitudes x) = runLayered b (runLayered a (basisAmplitudes x)) from
    fun _ _ => List.foldl_append .., NativeWireGather.run_basis, NativeWireGather.run_basis]
  rfl

theorem Loader.outside (L : Loader m n gates reports) (x : Qubits m) (j : Fin m)
    (hg : ¬∃ i, gateProgramWires L.eval i = j)
    (hr : ¬∃ i, readoutProgramWires L.eval i = j) :
    L.loaded x j = x j := by
  unfold Loader.loaded
  rw [NativeWireGather.gatherBasis_outside _ _ _ hr, NativeWireGather.gatherBasis_outside _ _ _ hg]

/-- The classical source bits remain available after transferring them. -/
theorem Loader.source_unchanged (L : Loader m n gates reports) (x : Qubits m)
    (i : Fin (cvqcPrivate4_gateBits n gates + cvqcPrivate4_addressBits n reports)) : L.loaded x (L.source i) = x (L.source i) := by
  unfold Loader.loaded
  exact (NativeWireGather.gatherBasis_input (addressLoad L) _ i).trans
    (NativeWireGather.gatherBasis_input (gateLoad L) _ i)

/-- Initialized instruction registers receive exactly the emitted opcode and
operand record bits, in their prescribed order. -/
theorem Loader.gateBits_loaded (L : Loader m n gates reports) (x : Qubits m)
    (hZero : ∀ i, x (gateProgramWires L.eval i) = false) (i : Fin (cvqcPrivate4_gateBits n gates)) :
    L.loaded x (gateProgramWires L.eval i) = x (L.source (Fin.castAdd (cvqcPrivate4_addressBits n reports) i)) := by
  unfold Loader.loaded
  have hd : ¬∃ j, (addressLoad L).output j = gateProgramWires L.eval i :=
    fun ⟨j, h⟩ => cvqcPrivate4_programBanks_disjoint L i j h.symm
  rw [NativeWireGather.gatherBasis_outside _ _ _ hd]
  change NativeWireGather.gatherBasis (gateLoad L) x ((gateLoad L).output i) = _
  rw [NativeWireGather.gatherBasis_output]
  exact show xor (x (gateProgramWires L.eval i)) (x (L.source (Fin.castAdd (cvqcPrivate4_addressBits n reports) i))) = _ by
    rw [hZero, Bool.false_xor]

/-- Initialized address registers receive exactly the emitted output-wire code. -/
theorem Loader.addressBits_loaded (L : Loader m n gates reports) (x : Qubits m)
    (hZero : ∀ i, x (readoutProgramWires L.eval i) = false) (i : Fin (cvqcPrivate4_addressBits n reports)) :
    L.loaded x (readoutProgramWires L.eval i) = x (L.source (Fin.natAdd (cvqcPrivate4_gateBits n gates) i)) := by
  let y := NativeWireGather.gatherBasis (gateLoad L) x
  have hd : ¬∃ j, (gateLoad L).output j = readoutProgramWires L.eval i :=
    fun ⟨j, h⟩ => cvqcPrivate4_programBanks_disjoint L j i h
  have hs : y (L.source (Fin.natAdd (cvqcPrivate4_gateBits n gates) i)) = x (L.source (Fin.natAdd (cvqcPrivate4_gateBits n gates) i)) :=
    NativeWireGather.gatherBasis_input (gateLoad L) x _
  have hz : y (readoutProgramWires L.eval i) = false :=
    (NativeWireGather.gatherBasis_outside (gateLoad L) x _ hd).trans (hZero i)
  change NativeWireGather.gatherBasis (addressLoad L) y ((addressLoad L).output i) = _
  rw [NativeWireGather.gatherBasis_output]
  change xor (y (readoutProgramWires L.eval i)) (y (L.source (Fin.natAdd (cvqcPrivate4_gateBits n gates) i))) = _
  rw [hz, Bool.false_xor, hs]

/-- The fixed transfer installs the program invariants checked by the native
Eval circuit from the compiler's two ordered payloads. -/
theorem Loader.installs (L : Loader m n gates reports) (E : EvalCircuit) (fits : E.N ≤ n) (x : Qubits m)
    (hGateZero : ∀ i, x (gateProgramWires L.eval i) = false)
    (hReadoutZero : ∀ i, x (readoutProgramWires L.eval i) = false)
    (hGate : ∀ i, x (L.source (Fin.castAdd (cvqcPrivate4_addressBits n reports) i)) =
      (gateProgram (evalWord E fits) gates).getD i.val false)
    (hReadout : ∀ i, x (L.source (Fin.natAdd (cvqcPrivate4_gateBits n gates) i)) =
      (readoutProgram (E.outW.map (Fin.castLEEmb fits)) reports).getD i.val false) :
    hasGateCode L.eval (evalWord E fits) (L.loaded x) ∧
      hasReadout L.eval (evalRoute reports E fits) (L.loaded x) :=
  ⟨hasGateCode_of_loaded _ _ _ (fun i => (L.gateBits_loaded x hGateZero i).trans (hGate i)),
    hasReadout_of_loaded _ _ _ _ (fun i => (L.addressBits_loaded x hReadoutZero i).trans (hReadout i))⟩

theorem Loader.circuit_valid (L : Loader m n gates reports) : ∀ layer ∈ L.circuit, LayerOk layer := by
  intro layer hl
  rcases List.mem_append.mp hl with h | h
  · exact NativeWireGather.circuit_valid _ _ h
  · exact NativeWireGather.circuit_valid _ _ h

theorem Loader.circuit_numInstr_le (L : Loader m n gates reports) :
    numInstr L.circuit ≤ cvqcPrivate4_gateBits n gates + cvqcPrivate4_addressBits n reports := by
  have h (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  rw [Loader.circuit, h]
  exact Nat.add_le_add (NativeWireGather.circuit_numInstr_le _) (NativeWireGather.circuit_numInstr_le _)

end QSampVerif.NativeEvalProgram

end


