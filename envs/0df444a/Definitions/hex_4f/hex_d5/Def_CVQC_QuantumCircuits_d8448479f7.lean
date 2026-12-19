-- Prove2me | Definitions.hex_4f.hex_d5.Def_CVQC_QuantumCircuits_d8448479f7
-- name    : CVQC_QuantumCircuits_d8448479f7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:35:40.440332+00:00
-- url     : https://prove2.me/theorems/4fd57c1f-3d38-55ee-8a79-df67b6dc136c
-- title:
--   Four Original Tree Schedule
-- statement:
--   - **Four Original Tree Schedule.** The live analytical columns at an actual original Four tree prefix. The quantum spectator outside this tree is kept separately.
--   - **Synthetic Suffix Budget.** One pair of fixed polynomials bounds the complete native arena and all its gates as a function of the public input, prover, and horizon budgets. The controller machines remain independent of these budgets.
--   - **Synthetic Suffix Physical.** The exact live-core and copied header inputs to the compiled suffix. The verifier work, distinguisher, and answer wire start clean.
--   - **Grouped Window Switch.** When fewer than the cutoff number of sites were retained, the same binomial bound holds because the unavailable subset sizes contribute zero.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeFourOriginalTreeSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalTreeSchedule.lean), [Lem_QSampVerif_NativeSyntheticSuffixBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSyntheticSuffixBudget.lean), [Lem_QSampVerif_NativeSyntheticSuffixPhysical](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSyntheticSuffixPhysical.lean), [Lem_QSampVerif_NativeGroupedWindowSwitch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeGroupedWindowSwitch.lean), [Lem_QSampVerif_NativeGroupedSourceAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeGroupedSourceAverage.lean), [Lem_QSampVerif_NativeAdaptivePairedCommands](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptivePairedCommands.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalTreeSchedule.lean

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

import Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827
import Definitions.hex_98.hex_7f.Def_CVQC_FourState_71e8c8eced
import Definitions.hex_cb.hex_f8.Def_CVQC_StatePreparation_71260a9ae4
import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_f9.hex_64.Def_CVQC_QuantumCircuits_20253a0c3d
import Definitions.hex_67.hex_80.Def_CVQC_Protocol_a13f9c49e3
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_6e.hex_91.Def_CVQC_GraphState_5ef79d6287


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalTreeSchedule


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Matrix Classical

private abbrev cvqcPrivate1_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate1_Copies (n : ℕ) := Fin 4 → cvqcPrivate1_Word n

instance {depth : ℕ} (before : List (FourTreeNode depth)) : Finite (FourOriginalLiveLeaf before) := by
  unfold FourOriginalLiveLeaf
  infer_instance

noncomputable instance {depth : ℕ} (before : List (FourTreeNode depth)) : Fintype (FourOriginalLiveLeaf before) :=
  Fintype.ofFinite _

/-- The live analytical columns at an actual original Four tree prefix.
The quantum spectator outside this tree is kept separately. -/
abbrev FourOriginalTreeWords (depth n k : ℕ) :=
  FourOriginalLiveLeaf ((fourTreeNodeOrder depth).take k) → cvqcPrivate1_Word n

/-- The same spectator words occur before and after the actual node at
this clock. Only valid Four clocks use the live spectator basis. -/
def FourOriginalTreeSpectators (depth n k : ℕ) : Type :=
  match (fourTreeNodeOrder depth)[k]? with
  | some node => FourOriginalUntouched ((fourTreeNodeOrder depth).take k) node → cvqcPrivate1_Word n
  | none => Unit

noncomputable instance (depth n k : ℕ) : Fintype (FourOriginalTreeSpectators depth n k) := by
  unfold FourOriginalTreeSpectators
  split
  · exact Fintype.ofFinite _
  · infer_instance

noncomputable instance (depth n k : ℕ) : DecidableEq (FourOriginalTreeSpectators depth n k) :=
  Classical.decEq _

theorem fourOriginalTree_prefix {depth k : ℕ} (hk : k < (fourTreeNodeOrder depth).length) :
    fourTreeNodeOrder depth = (fourTreeNodeOrder depth).take k ++
      (fourTreeNodeOrder depth)[k]::(fourTreeNodeOrder depth).drop (k+1) := by
  conv_lhs => rw [← List.take_append_drop k (fourTreeNodeOrder depth)]
  rw [List.drop_eq_getElem_cons hk]

/-- The actual before chart at a native tree clock uses its own four
physical children in command order. -/
noncomputable def fourOriginalTreeBefore (depth n k : ℕ) (hk : k < (fourTreeNodeOrder depth).length) :
    FourOriginalTreeWords depth n k ≃ cvqcPrivate1_Copies n × FourOriginalTreeSpectators depth n k := by
  unfold FourOriginalTreeSpectators
  rw [List.getElem?_eq_getElem hk]
  exact fourOriginalBeforeWords (fourOriginalTree_prefix hk) n

/-- The next live chart drops the three measured words and keeps the
survivor on its literal original input wire. -/
noncomputable def fourOriginalTreeAfter (depth n k : ℕ) (hk : k < (fourTreeNodeOrder depth).length) :
    FourOriginalTreeWords depth n (k+1) ≃ cvqcPrivate1_Word n × FourOriginalTreeSpectators depth n k := by
  unfold FourOriginalTreeSpectators FourOriginalTreeWords
  rw [List.getElem?_eq_getElem hk,List.take_succ_eq_append_getElem hk]
  exact fourOriginalAfterWords (fourOriginalTree_prefix hk) n

/-- Reference budget for the exact original bottom-up Four schedule.
Every raw native reply has its literal clipped word and complete record;
arbitrary preceding resource banks and memory can travel as `S`. -/
theorem nativeFourOriginalTreeHistory_reference {ambient : ℕ} (depth n cap : ℕ)
    {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (pattern : Fin n → Bool) (bad : ℕ → Transcript → Fin 4 → Bool)
    (next : Transcript → Str) (initial : Transcript) (G : Matrix (Qubits ambient) (FourOriginalTreeWords depth n 0 × S) ℂ)
    (Ω : Matrix S S ℂ) (k : ℕ) (hk : k ≤ (fourTreeNodeOrder depth).length) :
    let operator := nativeFourLiveHistoryOperator (rounds := (fourTreeNodeOrder depth).length)
      (fun _ => n) step (fourOriginalTreeBefore depth n) (fourOriginalTreeAfter depth n)
      (fun _ => pattern) bad (fun _ _ => fourClippedWord n cap) next initial G
    (∑ history : NativePacketPauliHistory (fun _ => 3*n) step k,
      refMass (liveReference (FourOriginalTreeWords depth n k) Ω) (operator k hk history)) =
      refMass (liveReference (FourOriginalTreeWords depth n 0) Ω) G :=
  nativeFourLiveHistory_reference (fun _ => n) step (fourOriginalTreeBefore depth n) (fourOriginalTreeAfter depth n)
    (fun _ => pattern) bad (fun _ _ => fourClippedWord n cap) next initial G Ω k hk

/-- The terminal original chart is exactly the first disclosed leaf. -/
noncomputable def fourOriginalTreeRoot (depth n : ℕ) :
    FourOriginalTreeWords depth n (fourTreeNodeOrder depth).length ≃ cvqcPrivate1_Word n :=
  (Equiv.arrowCongr ((Equiv.cast (congrArg (fun t => FourOriginalLiveLeaf t)
    (List.take_length (l := fourTreeNodeOrder depth)))).trans (fourOriginalLiveLeaf_done depth))
    (Equiv.refl (cvqcPrivate1_Word n))).trans (Equiv.funUnique Unit (cvqcPrivate1_Word n))

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSyntheticSuffixBudget


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7700

namespace QSampVerif.HNTest.SyntheticSuffixData

open QAlgorithms QAlgorithms.Complexity Turing
open NativeFixedTranscript BoundedStackExecution E261Clock AdaptiveArena
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- One pair of fixed polynomials bounds the complete native arena and
all its gates as a function of the public input, prover, and horizon
budgets. The controller machines remain independent of these budgets. -/
theorem suffixBudget_polynomial {clipped output : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (F : TM2ComputableInPolyTime (id : Str → Str) id output) [∀ k, Fintype (F.tm.Γ k)] :
    ∃ wires gates : Polynomial ℕ, ∀ {header : ℕ} (A : SyntheticSuffixData header) (P : Prover)
      (D : QDistinguisher) (rounds N : ℕ), P.steps.length ≤ rounds →
      header ≤ N → P.size ≤ N → D.size ≤ N → rounds ≤ N → A.messageCap ≤ N → (A.stageInput P 0).length ≤ N →
      let cap := A.stackCapacity P M rounds
      let t := A.stackTime P M rounds
      let tF := F.time.eval (A.inputBudget P rounds)
      let capF := A.inputBudget P rounds+tF*pushMax F.tm.m+D.inW.length+1
      let wF := Padded.width F.toTM2ComputableAux capF tF
      let block := Padded.width M.toTM2ComputableAux cap t+(P.size+4+wF)
      D.n+(P.n+tapeWidth P header block)+1 ≤ wires.eval N ∧
      rounds*stageGateBound P cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t))+
        (4*capF+numInstr (Padded.circuit F.toTM2ComputableAux capF tF))+
        D.inW.length+numInstr D.circ+37 ≤ gates.eval N := by
  obtain ⟨MW,MG,hM⟩ := Padded.boundedCircuit_polynomials M
  obtain ⟨FW,FG,hF⟩ := Padded.boundedCircuit_polynomials F
  let X : Polynomial ℕ := Polynomial.X
  let B := X+4*(X*(2*X+2))
  let TM := M.time.comp B
  let TF := F.time.comp B
  let CM := B+TM*Polynomial.C (pushMax M.tm.m)+X+1
  let CF := B+TF*Polynomial.C (pushMax F.tm.m)+X+1
  let largest := CM+CF+TM+TF
  let blk := MW.comp largest+(X+4+FW.comp largest)
  let wires := X+(X+(X+X+(X+1)*blk))+1
  let gates := X*(4*largest+MG.comp largest+X*(3+35*(126*(X+1)+92))+X)+
    (4*largest+FG.comp largest)+X+X+37
  refine ⟨wires,gates,?_⟩
  intro header A P D rounds N hHorizon hHeader hP hD hRound hMsg hInput cap t tF capF wF block
  have hDn : D.n ≤ N := (by unfold QDistinguisher.size at hD; omega)
  have hDin : D.inW.length ≤ N := (by unfold QDistinguisher.size at hD; omega)
  have hDg : numInstr D.circ ≤ N := (by unfold QDistinguisher.size at hD; omega)
  have hPn : P.n ≤ N := (by unfold Prover.size at hP; omega)
  have hb : A.inputBudget P rounds ≤ B.eval N := by
    simp only [B,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    unfold inputBudget
    gcongr
  have ht : t ≤ TM.eval N := by
    simpa only [t,stackTime,TM,Polynomial.eval_comp] using time_monotone M.time hb
  have htF : tF ≤ TF.eval N := by
    simpa only [tF,TF,Polynomial.eval_comp] using time_monotone F.time hb
  have hcap : cap ≤ CM.eval N := by
    change A.inputBudget P rounds+t*pushMax M.tm.m+P.size+1 ≤ _
    simp only [CM,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
    gcongr
  have hcapF : capF ≤ CF.eval N := by
    change A.inputBudget P rounds+tF*pushMax F.tm.m+D.inW.length+1 ≤ _
    simp only [CF,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
    gcongr
  let L := largest.eval N
  have hL : L = CM.eval N+CF.eval N+TM.eval N+TF.eval N := by simp only [L,largest,Polynomial.eval_add]
  have hMWidth := (hM L cap t (by omega) (by omega)).1
  have hMGates := (hM L cap t (by omega) (by omega)).2
  have hFWidth := (hF L capF tF (by omega) (by omega)).1
  have hFGates := (hF L capF tF (by omega) (by omega)).2
  have hBlk : block ≤ blk.eval N := by
    change Padded.width M.toTM2ComputableAux cap t+(P.size+4+Padded.width F.toTM2ComputableAux capF tF) ≤ _
    simp only [blk,X,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_comp]
    change _ ≤ MW.eval L+(N+4+FW.eval L)
    gcongr
  constructor
  · have hTape := scheduledSuffix_tape_le (header := header) P rounds block hHorizon
    refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left hTape P.n) D.n) 1).trans ?_
    simp only [wires,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one]
    gcongr
  · simp only [gates,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
    change rounds*(4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap t)+P.size*(3+35*(126*(P.size+1)+92))+P.size)+
      (4*capF+numInstr (Padded.circuit F.toTM2ComputableAux capF tF))+D.inW.length+numInstr D.circ+37 ≤
      N*(4*L+MG.eval L+N*(3+35*(126*(N+1)+92))+N)+(4*L+FG.eval L)+N+N+37
    have hcapL : cap ≤ L := by omega
    have hcapFL : capF ≤ L := by omega
    gcongr

end QSampVerif.HNTest.SyntheticSuffixData

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSyntheticSuffixPhysical


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.SyntheticSuffixData

open QAlgorithms QAlgorithms.Complexity Turing
open NativeFixedTranscript BoundedStackExecution E261Clock NativeTapeTemplate NativePacket AdaptiveArena
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem cvqcPrivate3_header_le_arena (P : Prover) (header block : ℕ) : header ≤ tapeWidth P header block :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

private def cvqcPrivate3_protectedCoreHeader (P : Prover) (header block : ℕ) :
    Fin (P.n+header) ↪ Fin (P.n+tapeWidth P header block) :=
  Fin.castLEEmb (Nat.add_le_add_left (cvqcPrivate3_header_le_arena P header block) P.n)

/-- The exact live-core and copied header inputs to the compiled
suffix. The verifier work, distinguisher, and answer wire start clean. -/
def protectedSuffixInputPlacement (P : Prover) (header block d : ℕ) :
    Fin (P.n+header) ↪ Fin (d+(P.n+tapeWidth P header block)+1) :=
  (cvqcPrivate3_protectedCoreHeader P header block).trans ((packetWire d (P.n+tapeWidth P header block)).trans
    (coreWire (d+(P.n+tapeWidth P header block)) 1))

private theorem cvqcPrivate3_protectedCoreHeader_onRegister {header : ℕ} (P : Prover) (block : ℕ)
    (a : Qubits header) (ψ : QState P.n) :
    withPacket ψ (cleanTape P block a) = Steane.onRegister (cvqcPrivate3_protectedCoreHeader P header block) (withPacket ψ a) := by
  classical
  let e := cvqcPrivate3_protectedCoreHeader P header block
  let t := tapeWidth P header block
  funext x
  have hCore : x ∘ coreWire P.n t = (x ∘ e) ∘ coreWire P.n header := rfl
  have hHead (j : Fin header) : e (packetWire P.n header j) = packetWire P.n t ⟨j.val,j.isLt.trans_le (cvqcPrivate3_header_le_arena P header block)⟩ := rfl
  have hRange (i : Fin (P.n+t)) : i ∈ Set.range e ↔ i.val < P.n+header := by
    constructor
    · rintro ⟨j,rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  have hRecord : x ∘ packetWire P.n t = cleanTape P block a ↔
      Steane.outsideZero e x ∧ (x ∘ e) ∘ packetWire P.n header = a := by
    constructor
    · intro h
      constructor
      · intro i hi
        have hBound := Nat.le_of_not_gt (fun hz => hi ((hRange i).mpr hz))
        let j : Fin t := ⟨i.val-P.n,by have := i.isLt; omega⟩
        have hj : packetWire P.n t j = i := by apply Fin.ext; change P.n+(i.val-P.n)=i.val; omega
        have hBit := congrFun h j
        change x (packetWire P.n t j) = _ at hBit
        rw [hj] at hBit
        change x i = (if h : j.val < header then a ⟨j.val,h⟩ else false) at hBit
        exact hBit.trans (dif_neg (by change ¬i.val-P.n < header; omega))
      · funext j
        change x (e (packetWire P.n header j)) = a j
        rw [hHead]
        have hBit := congrFun h (⟨j.val,j.isLt.trans_le (cvqcPrivate3_header_le_arena P header block)⟩ : Fin t)
        exact hBit.trans (dif_pos j.isLt)
    · rintro ⟨hZero,hHeadRecord⟩
      funext j
      by_cases hj : j.val < header
      · have h := congrFun hHeadRecord (⟨j.val,hj⟩ : Fin header)
        change x (e (packetWire P.n header ⟨j.val,hj⟩)) = a ⟨j.val,hj⟩ at h
        rw [hHead] at h
        change x (packetWire P.n t j) = if h : j.val < header then a ⟨j.val,h⟩ else false
        rw [dif_pos hj]
        exact h
      · change x (packetWire P.n t j) = if h : j.val < header then a ⟨j.val,h⟩ else false
        rw [dif_neg hj]
        apply hZero
        intro hi
        have hh := (hRange _).mp hi
        change P.n+j.val < P.n+header at hh
        exact hj (by omega)
  change (if x ∘ packetWire P.n t = cleanTape P block a then ψ (x ∘ coreWire P.n t) else 0) =
    (if Steane.outsideZero e x then withPacket ψ a (x ∘ e) else 0)
  simp only [hRecord,hCore,withPacket,ite_and]

/-- The input used in the physical suffix proof is exactly the original
live state and protected header installed at the stated addresses. -/
theorem protectedSuffixInputPlacement_init {header : ℕ} (P : Prover) (block d : ℕ)
    (a : Qubits header) (ψ : QState P.n) :
    withPacket (Steane.onRegister (packetWire d (P.n+tapeWidth P header block)) (withPacket ψ (cleanTape P block a)))
      (fun _ : Fin 1 => false) = Steane.onRegister (protectedSuffixInputPlacement P header block d) (withPacket ψ a) := by
  rw [Steane.withPacket_zero_onRegister,cvqcPrivate3_protectedCoreHeader_onRegister,Steane.onRegister_comp,Steane.onRegister_comp]
  rfl

private theorem cvqcPrivate3_scheduledSuffix_read_initial {header : ℕ} (A : SyntheticSuffixData header) (P : Prover)
    {send clipped : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (rounds reserve : ℕ) (hRounds : P.steps.length ≤ rounds) (a : Qubits header) :
    let block := Padded.width M.toTM2ComputableAux (A.stackCapacity P M rounds) (A.stackTime P M rounds)+(P.size+4+reserve)
    (A.scheduledSuffix P M hClip rounds reserve hRounds).read 0 (cleanTape P block a) =
      protectedInitialRecord A.measured A.bell a := by
  intro block
  change protectedInitialRecord (A.measuredTape P block) (A.bellTape P block) (cleanTape P block a) = _
  have h : cleanTape P block a ∘ headerTape (header := header) P block = a := by
    funext j
    change (if hj : j.val < header then a ⟨j.val,hj⟩ else false) = a j
    exact dif_pos j.isLt
  simp only [protectedInitialRecord,measuredTape,bellTape,instantiate_liftSyntheticTemplate,h]

/-- A single native circuit implements the complete post-Bell physical
continuation from the protected retained records and original prover
core. Its circuit, address space and initial layout are uniform over
the original transcript, private tape and incoming quantum state. -/
theorem compile_original_suffix_uniformTape {header : ℕ} (A : SyntheticSuffixData header)
    {send clipped finish normalized : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (MF : TM2ComputableInPolyTime (id : Str → Str) id normalized) [∀ k, Fintype (MF.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (hFinish : ∀ request, normalized request = encOpt (targetVerifierOption (finish request)))
    (D : QDistinguisher) (hD : D.inW.Nodup) (V : ClassicalVerifier) (P : Prover)
    (start rounds width : ℕ) :
    let Q := boundedRelativeProver P start rounds
    let endTime := MF.time.eval (A.inputBudget Q rounds)
    let endCap := A.inputBudget Q rounds+endTime*pushMax MF.tm.m+D.inW.length+1
    let cap := A.stackCapacity Q M rounds
    let t := A.stackTime Q M rounds
    let block := Padded.width M.toTM2ComputableAux cap t+(Q.size+4+Padded.width MF.toTM2ComputableAux endCap endTime)
    let n := tapeWidth Q header block
    let full := D.n+(Q.n+n)+1
    let finishWire := packetWire (D.n+(Q.n+n)) 1 0
    let init (a : Qubits header) (ψ : QState P.n) : QState full :=
      withPacket (Steane.onRegister (packetWire D.n (Q.n+n)) (withPacket ψ (cleanTape Q block a))) (fun _ => false)
    ∃ G : Layered full,
      (∀ l ∈ G, LayerOk l) ∧
      numInstr G ≤ rounds*stageGateBound Q cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t))+
        (4*endCap+numInstr (Padded.circuit MF.toTM2ComputableAux endCap endTime))+
        D.inW.length+numInstr D.circ+37 ∧
      ∀ (x tape : Str) (a : Qubits header) (left : Transcript) (ψ : QState P.n),
        let right := protectedInitialRecord A.measured A.bell a
        (∀ tail : Transcript, tail.length < rounds →
          (∃ extra : Transcript, (tail++extra).length = rounds ∧ (V.output (V.view x tape (left++tail++extra))).isSome = true) →
          (V.next (V.view x tape (left++tail))).take (V.msgBound x) =
            syntheticReplayNext send A.common A.later A.row A.padding A.messageCap (right++tail)) →
        (∀ tail : Transcript, tail.length = rounds → V.output (V.view x tape (left++tail)) = A.terminalDecision finish (right++tail)) →
        (∀ tail : Transcript, tail.length = rounds → ∀ s, V.output (V.view x tape (left++tail)) = some s → s.length = width) →
        (∑ y : Qubits full, if y finishWire then ‖runLayered G (init a ψ) y‖^2 else 0) =
          acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x tape start rounds left (Matrix.vecMulVec ψ (star ψ)) s).re) := by
  intro Q endTime endCap cap t block n full finishWire init
  let endWork := Padded.width MF.toTM2ComputableAux endCap endTime
  have hRound := boundedRelativeProver_steps_le P start rounds
  let T := A.scheduledSuffix Q M hClip rounds endWork hRound
  let L := terminalLayout Q header block endWork (by dsimp only [block,endWork]; omega)
  let terminal := A.terminalInput Q rounds
  have hPos : 0 < endCap := by dsimp only [endCap]; omega
  have hFit : D.inW.length ≤ 2*endCap := by dsimp only [endCap]; omega
  let place := packetWire D.n (Q.n+n)
  let stages := T.circuit 0 rounds ++ Steane.embedCircuit (packetWire Q.n n) (programCircuit MF endCap endTime L terminal)
  let mid := Steane.embedCircuit place stages ++ packedDistinguisher D hD (AdaptiveTapeSchedule.distinguisherBank (P := Q) MF D endCap endTime L hFit)
  let testV := place (packetWire Q.n n (AdaptiveTapeSchedule.terminalAnswer MF endCap endTime L hPos))
  let testD := coreWire D.n (Q.n+n) D.outWire
  have hOff : testV ≠ testD := by
    intro he
    have hv := congrArg Fin.val he
    change D.n+_ = D.outWire.val at hv
    omega
  let cmp := Steane.embedCircuit (coreWire (D.n+(Q.n+n)) 1) mid ++ jointReadoutFlag testV testD hOff
  refine ⟨singletonLayers cmp,singletonLayers_layerOk _,?_,?_⟩
  · rw [singletonLayers_numInstr]
    exact (A.scheduledSuffix_terminal_distinguisher Q M MF hClip hFinish D hD rounds hRound (fun _ => false) 0).1
  intro x tape a left ψ right hSend hOutput hWidth
  have hRaw := (A.scheduledSuffix_terminal_distinguisher Q M MF hClip hFinish D hD rounds hRound a ψ).2
  change (∑ y : Qubits full, if y finishWire then ‖runLayered cmp (init a ψ) y‖^2 else 0) =
    ∑ p : Path Q 0 rounds, let leaf := adaptivePath Q T.next 0 rounds p (T.read 0 (cleanTape Q block a)) ψ
      let o := A.terminalDecision finish leaf.1
      if o.isSome then D.accept o * bornWeight leaf.2 else 0 at hRaw
  have hInit : T.read 0 (cleanTape Q block a) = right := A.cvqcPrivate3_scheduledSuffix_read_initial Q M hClip rounds endWork hRound a
  rw [hInit] at hRaw
  have hOut := acceptedExpectation_relativeDistinguisher D V P x tape start rounds width left right ψ
    (syntheticReplayNext send A.common A.later A.row A.padding A.messageCap) (A.terminalDecision finish) hSend hOutput hWidth
  rw [singletonLayers_run]
  exact hRaw.trans hOut.symm

/-- Specialize the uniform circuit to one original source tape. -/
theorem compile_original_suffix {header : ℕ} (A : SyntheticSuffixData header)
    {send clipped finish normalized : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (MF : TM2ComputableInPolyTime (id : Str → Str) id normalized) [∀ k, Fintype (MF.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (hFinish : ∀ request, normalized request = encOpt (targetVerifierOption (finish request)))
    (D : QDistinguisher) (hD : D.inW.Nodup) (V : ClassicalVerifier) (P : Prover)
    (x tape : Str) (start rounds width : ℕ) :
    let Q := boundedRelativeProver P start rounds
    let endTime := MF.time.eval (A.inputBudget Q rounds)
    let endCap := A.inputBudget Q rounds+endTime*pushMax MF.tm.m+D.inW.length+1
    let cap := A.stackCapacity Q M rounds
    let t := A.stackTime Q M rounds
    let block := Padded.width M.toTM2ComputableAux cap t+(Q.size+4+Padded.width MF.toTM2ComputableAux endCap endTime)
    let n := tapeWidth Q header block
    let full := D.n+(Q.n+n)+1
    let finishWire := packetWire (D.n+(Q.n+n)) 1 0
    let init (a : Qubits header) (ψ : QState P.n) : QState full :=
      withPacket (Steane.onRegister (packetWire D.n (Q.n+n)) (withPacket ψ (cleanTape Q block a))) (fun _ => false)
    ∃ G : Layered full,
      (∀ l ∈ G, LayerOk l) ∧
      numInstr G ≤ rounds*stageGateBound Q cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t))+
        (4*endCap+numInstr (Padded.circuit MF.toTM2ComputableAux endCap endTime))+
        D.inW.length+numInstr D.circ+37 ∧
      ∀ (a : Qubits header) (left : Transcript) (ψ : QState P.n),
        let right := protectedInitialRecord A.measured A.bell a
        (∀ tail : Transcript, tail.length < rounds →
          (∃ extra : Transcript, (tail++extra).length = rounds ∧ (V.output (V.view x tape (left++tail++extra))).isSome = true) →
          (V.next (V.view x tape (left++tail))).take (V.msgBound x) =
            syntheticReplayNext send A.common A.later A.row A.padding A.messageCap (right++tail)) →
        (∀ tail : Transcript, tail.length = rounds → V.output (V.view x tape (left++tail)) = A.terminalDecision finish (right++tail)) →
        (∀ tail : Transcript, tail.length = rounds → ∀ s, V.output (V.view x tape (left++tail)) = some s → s.length = width) →
        (∑ y : Qubits full, if y finishWire then ‖runLayered G (init a ψ) y‖^2 else 0) =
          acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x tape start rounds left (Matrix.vecMulVec ψ (star ψ)) s).re) := by
  dsimp only
  obtain ⟨G,hValid,hSize,hRun⟩ := A.compile_original_suffix_uniformTape M MF hClip hFinish D hD V P start rounds width
  exact ⟨G,hValid,hSize,hRun x tape⟩

end QSampVerif.HNTest.SyntheticSuffixData

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeGroupedWindowSwitch


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- When fewer than the cutoff number of sites were retained, the same
binomial bound holds because the unavailable subset sizes contribute zero. -/
theorem sourceSwitchBudget_low_any (K d : ℕ) (base η : ℝ) :
    (∑ A ∈ (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < d),
      ∑ _ ∈ A, base^(A.card-1) * η) =
      ∑ j ∈ Finset.range d, (K.choose j : ℝ) * (j : ℝ) * base^(j-1) * η := by
  let cutoff := min d (K+1)
  have hSets : (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < d) =
      (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < cutoff) := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    have hSize : A.card ≤ K := by simpa only [Fintype.card_fin] using Finset.card_le_univ A
    dsimp only [cutoff]
    omega
  rw [hSets,sourceSwitchBudget_low K cutoff (Nat.min_le_right ..) base η]
  apply Finset.sum_subset
  · exact Finset.range_subset_range.mpr (Nat.min_le_left ..)
  · intro j hj hj'
    have hjd := Finset.mem_range.mp hj
    have hjc := fun hc : j < cutoff => hj' (Finset.mem_range.mpr hc)
    have hh : min d (K+1) ≤ j := Nat.le_of_not_gt hjc
    have hjK : K < j := by omega
    simp [Nat.choose_eq_zero_of_lt hjK]

/-- Evaluate the complete physically chronological stopped source
expansion after switching all selected residuals to the finite families.
Only the exact single-residual contexts at selected positions need a
computational bound. -/
theorem nativeSourceOriginalWindows_stopped_forward_abs_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] ℝ)
    (d : ℕ) (bound : ℝ) (hBound : 0 ≤ bound) :
    let K := windows.before.length
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (i : Fin K) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin K) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let family (i : Fin K) := nativeSourceFamilyTransform S κ L first next choose i.val
    let residual (i : Fin K) := nativeSourceResidualTransform S κ L first next choose i.val
    let realOutside (A : Finset (Fin K)) (i : Fin K) := decide (¬(A.card < d ∨ ∃ j ∈ A, i < j))
    let outside A (i : Fin K) := if realOutside A i then R i else I i
    let low := (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < d)
    let high := (Finset.univ : Finset (Fin K)).powersetCard d
    let switched (A : Finset (Fin K)) :=
      ∑ modes : (↥A → SourceDefectFamily), (∏ i : ↥A, sourceDefectCoefficient (modes i)) •
        F (fun i => if h : i ∈ A then family i (modes ⟨i,h⟩) else outside A i)
    (∀ A ∈ low ∪ high, ∀ i ∈ A, ∀ mode : ↥(A.erase i) → Bool ⊕ SourceDefectFamily,
      |F (fun j => if h : j ∈ A.erase i then Sum.elim (fun b => if b then R j else I j) (family j) (mode ⟨j,h⟩)
        else Function.update (outside A) i (residual i) j)| ≤ bound) →
    |F R - ((∑ A ∈ low, switched A)+(∑ A ∈ high, switched A))| ≤
      (∑ j ∈ Finset.range d, (K.choose j : ℝ) * (j : ℝ) * (63 : ℝ)^(j-1) * bound) +
      (K.choose d : ℝ) * (d : ℝ) * (63 : ℝ)^(d-1) * bound := by
  intro K F first next choose R I family residual realOutside outside low high switched hResidual
  let Δ (i : Fin K) := R i - I i
  let charge (A : Finset (Fin K)) := ∑ _ ∈ A, (63 : ℝ)^(A.card-1) * bound
  have hDisjoint : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro A hA hB
    have hlt := (Finset.mem_filter.mp hA).2
    have he := (Finset.mem_powersetCard.mp hB).2
    omega
  have hLowChoice (A : Finset (Fin K)) (h : A ∈ low) : outside A = I := by
    funext i
    have hlt := (Finset.mem_filter.mp h).2
    simp only [outside,realOutside,hlt,true_or,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
  have hStoppedChoice (A : Finset (Fin K)) :
      stoppedDefectInput Finset.univ A d R I Δ = A.piecewise Δ (outside A) := by
    funext i
    unfold stoppedDefectInput Finset.piecewise outside realOutside
    simp only [Finset.mem_univ,true_and]
    by_cases hi : i ∈ A
    · simp only [hi,if_pos]
    · by_cases h : A.card < d ∨ ∃ j ∈ A, i < j <;> simp only [hi,if_false,h,not_true_eq_false,not_false_eq_true,
        decide_false,decide_true,Bool.false_eq_true,if_true]
  have hExpanded : F R = (∑ A ∈ low, F (A.piecewise Δ I)) +
      ∑ A ∈ high, F (stoppedDefectInput Finset.univ A d R I Δ) :=
    nativeSourceOriginalWindows_expansion P S κ L ρ windows anchor decode request reference axes finish d
  have hLow : (∑ A ∈ low, F (A.piecewise Δ I)) = ∑ A ∈ low, F (A.piecewise Δ (outside A)) := by
    apply Finset.sum_congr rfl
    intro A hA
    rw [hLowChoice A hA]
  have hHigh : (∑ A ∈ high, F (stoppedDefectInput Finset.univ A d R I Δ)) =
      ∑ A ∈ high, F (A.piecewise Δ (outside A)) := by
    apply Finset.sum_congr rfl
    intro A _
    rw [hStoppedChoice A]
  have hCalls : F R = ∑ A ∈ low ∪ high, F (A.piecewise Δ (outside A)) :=
    hExpanded.trans ((congrArg₂ (·+·) hLow hHigh).trans (Finset.sum_union hDisjoint).symm)
  have hSwitch : |(∑ A ∈ low ∪ high, F (A.piecewise Δ (outside A))) -
      ∑ A ∈ low ∪ high, switched A| ≤ ∑ A ∈ low ∪ high, charge A :=
    nativeSourceWindows_familySwitch_uniform_abs_le P S κ L ρ windows anchor decode request reference axes
      (low ∪ high) realOutside (fun _ => finish) bound hBound hResidual
  rw [← hCalls,Finset.sum_union hDisjoint,Finset.sum_union hDisjoint] at hSwitch
  change _ ≤ (∑ A ∈ low, ∑ _ ∈ A, (63 : ℝ)^(A.card-1)*bound) +
    ∑ A ∈ high, ∑ _ ∈ A, (63 : ℝ)^(A.card-1)*bound at hSwitch
  have hLowBudget := sourceSwitchBudget_low_any K d 63 bound
  have hHighBudget := sourceSwitchBudget_high K d 63 bound
  change (∑ A ∈ low, ∑ _ ∈ A, (63 : ℝ)^(A.card-1)*bound) = _ at hLowBudget
  change (∑ A ∈ high, ∑ _ ∈ A, (63 : ℝ)^(A.card-1)*bound) = _ at hHighBudget
  rw [hLowBudget,hHighBudget] at hSwitch
  exact hSwitch

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeGroupedSourceAverage


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

/-- Uniform averaging over the independent later verifier tape and
source setup coins preserves a pointwise error bound. -/
theorem nativeSourceSetupAverage_abs_sub_le (W N bits : ℕ)
    (left right : Qubits W → (Fin N → RSPAttemptSetupCoins bits) → ℝ)
    (ε : ℝ) (h : ∀ extra base, |left extra base-right extra base| ≤ ε) :
    let setupWidth := bits+(bits+120)+tagSampleBits bits+2
    let probability := ((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹
    |probability * (∑ extra, ∑ base, left extra base) -
      probability * (∑ extra, ∑ base, right extra base)| ≤ ε := by
  intro setupWidth probability
  have hCount (n : ℕ) : Fintype.card (Qubits n) = 2^n := by
    simp only [Qubits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have hSetup : Fintype.card (RSPAttemptSetupCoins bits) = 2^setupWidth := by
    simp only [RSPAttemptSetupCoins,Fintype.card_prod,hCount,setupWidth,Nat.pow_add]
  have hAllSetup : Fintype.card (Fin N → RSPAttemptSetupCoins bits) = 2^(N*setupWidth) := by
    rw [Fintype.card_fun,Fintype.card_fin,hSetup,← pow_mul,Nat.mul_comm setupWidth]
  have hMass : probability * ((Fintype.card (Qubits W) : ℝ) * (Fintype.card (Fin N → RSPAttemptSetupCoins bits) : ℝ)) = 1 := by
    rw [hCount,hAllSetup]
    push_cast
    dsimp only [probability]
    field_simp
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (show 0 ≤ probability by positivity)]
  have hEach (extra : Qubits W) :
      |(∑ base, left extra base)-(∑ base, right extra base)| ≤ ∑ _ : Fin N → RSPAttemptSetupCoins bits, ε := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs (fun base => left extra base - right extra base) Finset.univ).trans
      (Finset.sum_le_sum fun base _ => h extra base)
  have hAll : |∑ extra : Qubits W, ((∑ base, left extra base)-(∑ base, right extra base))| ≤
      ∑ _ : Qubits W, ∑ _ : Fin N → RSPAttemptSetupCoins bits, ε :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun extra _ => hEach extra)
  calc
    _ ≤ probability * (∑ _ : Qubits W, ∑ _ : Fin N → RSPAttemptSetupCoins bits, ε) :=
      mul_le_mul_of_nonneg_left hAll (by positivity)
    _ = ε := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,hMass,one_mul]

/-- The high term is estimated after averaging the actual private source
setup. The signed per-setup comparison can retain that cancellation. -/
theorem nativeSourceSetupAverage_compensated_le (W N bits : ℕ)
    (actual low high : Qubits W → (Fin N → RSPAttemptSetupCoins bits) → ℝ) (ε δ : ℝ)
    (hCompare : ∀ extra setup, |actual extra setup-low extra setup-high extra setup| ≤ ε)
    (hHigh : ∀ extra, |∑ setup, (Fintype.card (Fin N → RSPAttemptSetupCoins bits) : ℝ)⁻¹ * high extra setup| ≤ δ) :
    let setupWidth := bits+(bits+120)+tagSampleBits bits+2
    let probability := ((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹
    |probability * (∑ extra, ∑ setup, actual extra setup) -
      probability * (∑ extra, ∑ setup, low extra setup)| ≤ ε+δ := by
  intro setupWidth probability
  let Setup := Fin N → RSPAttemptSetupCoins bits
  let mid (extra : Qubits W) (setup : Setup) := low extra setup+high extra setup
  let avg (v : Qubits W → Setup → ℝ) := probability * ∑ extra, ∑ setup, v extra setup
  have hForward : |avg actual-avg mid| ≤ ε :=
    nativeSourceSetupAverage_abs_sub_le W N bits actual mid ε (by
      intro extra setup
      simpa only [mid,sub_sub] using hCompare extra setup)
  let signed (extra : Qubits W) := ∑ setup : Setup, (Fintype.card Setup : ℝ)⁻¹ * high extra setup
  have hCard : (Fintype.card Setup : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAvg : (∑ extra : Qubits W, ∑ _ : Setup, signed extra) = ∑ extra : Qubits W, ∑ setup, high extra setup := by
    refine Finset.sum_congr rfl fun extra _ => ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,signed,← Finset.mul_sum,← mul_assoc,mul_inv_cancel₀ hCard,one_mul]
    rfl
  have hBound : |avg high| ≤ δ := by
    have h := nativeSourceSetupAverage_abs_sub_le W N bits (fun extra _ => signed extra) (fun _ _ => 0) δ (by
      intro extra setup
      simpa only [sub_zero] using hHigh extra)
    change |probability * (∑ extra : Qubits W, ∑ _ : Setup, signed extra) -
      probability * (∑ _ : Qubits W, ∑ _ : Setup, (0 : ℝ))| ≤ δ at h
    rw [hAvg] at h
    simpa only [avg,Finset.sum_const_zero,mul_zero,sub_zero] using h
  have hMid : avg mid = avg low+avg high := by
    simp only [avg,mid,Finset.sum_add_distrib,mul_add]
  change |avg actual-avg low| ≤ ε+δ
  have hDifference : avg actual-avg low = (avg actual-avg mid)+avg high := by rw [hMid]; ring
  rw [hDifference]
  exact (abs_add_le _ _).trans (add_le_add hForward hBound)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptivePairedCommands


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- The two adaptive records contain exactly the same raw reply at each common relative clock. -/
theorem adaptiveResourceHistory_reply_congr (P : Prover) (next other : Transcript → Str) (start count : ℕ)
    (a : Path P start count) (left right : Transcript) (k : ℕ) :
    let l := adaptiveResourceHistory P next start count a left
    let r := adaptiveResourceHistory P other start count a right
    (l[left.length+k]?.map Prod.snd).getD [] = (r[right.length+k]?.map Prod.snd).getD [] := by
  intro l r
  have hg (g : Transcript → Str) (past : Transcript) :
      ((adaptiveResourceHistory P g start count a past)[past.length+k]?.map Prod.snd).getD [] =
        ((adaptiveRecords P g start count a past).map (fun row => row.2.2))[k]?.getD [] := by
    unfold adaptiveResourceHistory
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_map,Option.map_map]
    rw [List.getElem?_map]
    rfl
  rw [hg next left,hg other right,adaptiveRecords_replies_congr P next other start count a left right]

/-- The original native quantum operator depends on the commands at the two paths'
respective prefixes. This version allows the two admitted prior transcripts to differ. -/
theorem adaptivePathKraus_eq_of_pairedCommands (P : Prover) (next other : Transcript → Str)
    (start count : ℕ) (a : Path P start count) (left right : Transcript) :
    let l := adaptiveResourceHistory P next start count a left
    let r := adaptiveResourceHistory P other start count a right
    (∀ j < count, next (l.take (left.length+j)) = other (r.take (right.length+j))) →
      adaptivePathKraus P next start count a left = adaptivePathKraus P other start count a right := by
  induction count generalizing start left right with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    obtain ⟨raw,tail⟩ := a
    intro l r h
    have h0 := h 0 (Nat.zero_lt_succ n)
    have hl : l.take (left.length+0) = left := by unfold l adaptiveResourceHistory; simp only [Nat.add_zero,List.take_append_length]
    have hr : r.take (right.length+0) = right := by unfold r adaptiveResourceHistory; simp only [Nat.add_zero,List.take_append_length]
    rw [hl,hr] at h0
    let L := left++[(next left,reply P.steps[start]? raw)]
    let R := right++[(other right,reply P.steps[start]? raw)]
    have hL : adaptiveResourceHistory P next (start+1) n tail L = l := by
      simp only [adaptiveResourceHistory,adaptiveRecords,List.map_cons,L,l,List.append_assoc,List.singleton_append]
    have hR : adaptiveResourceHistory P other (start+1) n tail R = r := by
      simp only [adaptiveResourceHistory,adaptiveRecords,List.map_cons,R,r,List.append_assoc,List.singleton_append]
    have hTail := ih (start+1) tail L R (fun j hj => by
      rw [hL,hR]
      have hLenL : L.length+j = left.length+(j+1) := by simp only [L,List.length_append,List.length_singleton]; omega
      have hLenR : R.length+j = right.length+(j+1) := by simp only [R,List.length_append,List.length_singleton]; omega
      rw [hLenL,hLenR]
      exact h (j+1) (Nat.succ_lt_succ hj))
    change adaptivePathKraus P next (start+1) n tail L * responseKraus P.steps[start]? (next left) raw =
      adaptivePathKraus P other (start+1) n tail R * responseKraus P.steps[start]? (other right) raw
    rw [hTail,h0]

end QSampVerif.NativeFixedTranscript

end


