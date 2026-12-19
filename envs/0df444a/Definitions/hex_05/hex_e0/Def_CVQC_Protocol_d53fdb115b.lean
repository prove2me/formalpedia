-- Prove2me | Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
-- name    : CVQC_Protocol_d53fdb115b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:44:52.271151+00:00
-- url     : https://prove2.me/theorems/05e08676-b53c-5648-a902-18757052d1df
-- title:
--   Distillation key banks and native node feedback
-- statement:
--   - **Distillation Key Bank.** Use the same wire table and matching Pauli slice as the selected resource record. In particular, neither bank is renumbered at handoff.
--   - **Distillation Feedback.** Section 7 checks one block or an endpoint pair. Section 8 uses all sixteen privately paired slots of the same publicly measured gadget.
--   - **Four Node Feedback.** The verifier runs this callback on a recorded physical reply. The gate address row and private terminal records refer to the same selected leaves that fed the native distillation circuit.
--   - **Verifier State Replay.** The replay record carries the original verifier context, chronological index and clipped response to the corresponding actual command.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolDistillationKeyBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolDistillationKeyBank.lean), [Lem_QSampVerif_ProtocolDistillationFeedback](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolDistillationFeedback.lean), [Lem_QSampVerif_ProtocolNativeFourNodeFeedback](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeFourNodeFeedback.lean), [Lem_QSampVerif_VerifierStateReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_VerifierStateReplay.lean), [Lem_QSampVerif_ProtocolFrontProver](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFrontProver.lean), [Lem_QSampVerif_ProtocolPreparationFrontLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationFrontLayout.lean), [Lem_QSampVerif_ProtocolGadgetTerminalExecution](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGadgetTerminalExecution.lean), [Lem_QSampVerif_VerifierReplayAt](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_VerifierReplayAt.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolDistillationKeyBank.lean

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

import Definitions.hex_4d.hex_5e.Def_CVQC_Cryptography_6de5d7a4e9
import Definitions.hex_2a.hex_73.Def_CVQC_QuantumCircuits_adf97e4abc
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
import Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e
import Definitions.hex_19.hex_41.Def_CVQC_StatePreparation_55c553447b
import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolDistillationKeyBank


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.PreparationLeafPlacement

open QAlgorithms QAlgorithms.Complexity Distillation

variable {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)

/-- Use the same wire table and matching Pauli slice as the selected
resource record. In particular, neither bank is renumbered at handoff. -/
noncomputable def distillationBank (keys : List Str) : List (Str × List Str) :=
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  List.ofFn fun j : Fin L.selected.length =>
    (wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (j,r)),
      (keys.drop (mbqcTerminalKeyIndex copies (L.copyIndex j).val 0)).take (k.resourceRows v))

@[simp] theorem distillationBank_length (keys : List Str) :
    (L.distillationBank keys).length = L.selected.length := List.length_ofFn

/-- The typed terminal pads are read directly from the serialized private
bank in the accepted preparation handoff. -/
theorem distillationBank_encode (keys : List Str) :
    distillationKeyRecords (L.distillationBank keys) =
      tup (preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected) := by
  apply congrArg tup
  apply List.ext_getElem
  · simp [preparationSelectedRunBank]
  · intro i hi hj
    let j : Fin L.selected.length := ⟨i,by simpa only [List.length_map,distillationBank_length] using hi⟩
    rw [List.getElem_map]
    have hI : i < (L.distillationBank keys).length := by
      simpa only [L.distillationBank_length] using j.isLt
    change tup [((L.distillationBank keys)[i]'hI).1,
      tup ((L.distillationBank keys)[i]'hI).2] = _
    simp only [distillationBank,List.getElem_ofFn]
    exact (L.record_eq keys j).symm

theorem distillationBank_enough (keys : List Str)
    (hKeys : ∀ j : Fin L.selected.length,
      mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0+k.resourceRows v ≤ keys.length) :
    ∀ leaf ∈ L.distillationBank keys, k.resourceRows v ≤ leaf.2.length := by
  intro leaf hLeaf
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hLeaf
  change k.resourceRows v ≤ ((keys.drop
    (mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0)).take (k.resourceRows v)).length
  rw [List.length_take,List.length_drop,Nat.min_eq_left]
  exact Nat.le_sub_of_add_le' (hKeys j)

theorem distillationBank_digits (keys : List Str) (hKeys : ∀ w ∈ keys, w.length ≤ 2) :
    ∀ leaf ∈ L.distillationBank keys, ∀ w ∈ leaf.2, w.length ≤ 2 := by
  intro leaf hLeaf
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hLeaf
  intro w hw
  exact hKeys w (List.mem_of_mem_drop (List.mem_of_mem_take hw))

/-- Replay the live X/Z pad at any coordinate of a selected subtree using
the terminal records actually emitted by MBQC. -/
theorem distillationKeyColumnFromRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement k v base ambient sourceRounds plans) (keys : List Str)
      (pattern : Fin (k.resourceRows v) → Bool) (first height : ℕ) (i : Fin (k.resourceRows v)),
      first+4^height ≤ L.selected.length →
      (∀ j : Fin L.selected.length,
        mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0+k.resourceRows v ≤ keys.length) →
      (∀ w ∈ keys, w.length ≤ 2) →
      let copies := mbqcVerifierCopies 0 0 sourceRounds plans
      let bank := preparationSelectedRunBank k v base L.first copies keys L.selected
      let key := distillationReplayKey pattern (terminalDistillationLeaves (L.distillationBank keys)) first height
      f (tup [unary first,unary (4^height),unary i.val,tup bank,[pattern i]]) =
        [decide (key.1 i = 1),decide (key.2 i = 1)] := by
  obtain ⟨f,hf,h⟩ := nativeDistillationReplayKeyColumn_polytime
  refine ⟨f,hf,?_⟩
  intro k v base ambient sourceRounds plans L keys pattern first height i hFit hKeys hDigits copies bank key
  have hEnc : distillationKeyRecords (L.distillationBank keys) = tup bank := L.distillationBank_encode keys
  have hLeaves : first+4^height ≤ (L.distillationBank keys).length := by rwa [L.distillationBank_length]
  rw [← hEnc]
  exact h pattern (L.distillationBank keys) first height i hLeaves
    (L.distillationBank_enough keys hKeys) (L.distillationBank_digits keys hDigits)

end QSampVerif.PreparationLeafPlacement

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Every real copy has all resource key rows inside the matching
terminal slice of the accepted preparation log. -/
theorem preparationRosterLeafPlacement_keyWidth (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) (i : Fin jobs.length) :
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
    ∀ j : Fin L.selected.length,
      mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes))
        (L.copyIndex j).val 0+jobs[i].resourceRows v ≤ keys.length := by
  intro L j
  have hSelected : L.selected[j] ∈ ((preparationRosterRevealRows v depth bits π jobs tapes).getD i.val ([],[])).2 :=
    List.getElem_mem j.isLt
  obtain ⟨hPos,hShape,_,hSize⟩ :=
    preparationRosterSelected_fits v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i _ hSelected
  have hWidth := (jobs[i].resourceRows_le v).trans_eq (congrArg Prod.fst hShape).symm
  exact (Nat.add_le_add_left hWidth _).trans hSize

/-- The selected wire and key record appears at that same job index in
the original accepted preparation roster. -/
theorem preparationRosterLeafPlacement_at (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) (i : Fin jobs.length) :
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
    let copies := mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    (preparationSelectedRosterBank v base jobs reveals copies keys)[i.val]? =
      some (tup (preparationSelectedRunBank jobs[i] v base L.first copies keys L.selected)) := by
  intro L copies reveals
  change ((List.range jobs.length).map _)[i.val]? = _
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa only [List.length_range] using i.isLt),
    List.getElem_range]
  change some (tup (preparationSelectedRunBank (jobs.getD i.val .zero) v base
    (preparationRevealCopyOffset reveals i.val) copies keys (reveals.getD i.val ([],[])).2)) = _
  rw [List.getD_eq_getElem _ _ i.isLt]
  rfl

theorem PreparationTreeKind.realCopies_of_four (k : PreparationTreeKind) (depth : ℕ) (h : k ≠ .ccz) :
    k.realCopies depth = 4^depth := by
  cases k <;> simp_all [PreparationTreeKind.realCopies,PreparationTreeKind.arity]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolDistillationFeedback


set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode HonestSourceEval UnaryTupleArithmetic

private abbrev cvqcPrivate2_Block (v : ℕ) := 3*7^v

/-- Section 7 checks one block or an endpoint pair. Section 8 uses all
sixteen privately paired slots of the same publicly measured gadget. -/
def distillationChecks : (k : PreparationTreeKind) → Bool →
    List (Sum (Fin k.logicalWires) (Fin 2 → Fin k.logicalWires))
  | .zero,_ => [.inl ⟨0,by decide⟩]
  | .plus,_ => [.inl ⟨0,by decide⟩]
  | .hadamard,_ => [.inr id]
  | .cnotPair,secret =>
    List.ofFn fun j : Fin 16 =>
      let slot := (cnotGadgetEndpoints.symm (finProdFinEquiv (j,(0 : Fin 2)))).1
      .inr fun q => cnotGadgetEndpoints (gadgetEndpointLayout secret (slot,q))
  | .ccz,_ => []

private def cvqcPrivate2_distillationCheckCode {blocks : ℕ} (orientation : Fin blocks → Bool) :
    Sum (Fin blocks) (Fin 2 → Fin blocks) → Str
  | .inl j => tup [[false],tup (List.ofFn fun i : Fin 3 => distillationPhysicalReportIndex orientation i j)]
  | .inr endpoints => tup [[true],tup (List.ofFn fun i : Fin (3*2) =>
    distillationPhysicalReportIndex orientation (finProdFinEquiv.symm i).1 (endpoints (finProdFinEquiv.symm i).2))]

private theorem cvqcPrivate2_distillationCheckCodes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : PreparationTreeKind) secret, f (k.code ++ [secret]) =
      tup ((k.distillationChecks secret).map (cvqcPrivate2_distillationCheckCode k.distillationBlockOrientation)) := by
  let read (input : Str) :=
    let k := if input.getD 0 false then PreparationTreeKind.ccz
      else if input.getD 1 false then (if input.getD 2 false then .cnotPair else .hadamard)
      else if input.getD 2 false then .plus else .zero
    let secret := input.getD 3 false
    tup ((k.distillationChecks secret).map (cvqcPrivate2_distillationCheckCode k.distillationBlockOrientation))
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 4 read
  refine ⟨f,hf,?_⟩
  intro k secret
  rw [h _ (by cases k <;> simp [code])]
  cases k <;> rfl

open Classical in
/-- The actual typed acceptance condition of one ciphertext bundle.
All checked readouts are decoded after removal of the correct updated
physical masks and with the common original secret permutation. -/
noncomputable def distillationCheckAccept {blocks v : ℕ} (π : Equiv.Perm (Positions v))
    (orientation : Fin blocks → Bool) (raw : Qubits (3*(blocks*cvqcPrivate2_Block v)))
    (x z : Fin 4 → Fin (blocks*cvqcPrivate2_Block v) → ZMod 2)
    (selection : Sum (Fin blocks) (Fin 2 → Fin blocks)) : Bool :=
  let read (i : Fin 3) (j : Fin blocks) :=
    let r := nativeDistillationBlockReport orientation raw x z i j
    r.basis.decode v π r.pad r.raw
  match selection with
  | .inl j => decide (acceptSingleDistillation fun i => read i j)
  | .inr e => decide (acceptPairDistillation fun i q => read i (e q))

private theorem cvqcPrivate2_checkList_polytime : PolyTimeComputable (fun w : Str => [w.all id]) := by
  have h (w : Str) (b : Bool) : w.foldl Bool.and b = (b && w.all id) := by
    induction w generalizing b with
    | nil => simp
    | cons w ws ih => simp [ih,Bool.and_assoc]
  have he : (fun w : Str => [w.foldl Bool.and true]) = fun w => [w.all id] := by
    funext w
    simp [h]
  exact he ▸ FiniteStateReadout.polytime Bool.and (fun b => [b]) true

/-- Apply the full Section 7 check to a genuine native report word and
the same pad columns used by the next tree node. Ordinary pairs have
one check and CNOT gadget pairs check every privately paired slot. -/
theorem nativeBundleDistillationFeedback_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : PreparationTreeKind) (secret : Bool) {v : ℕ} (π : Equiv.Perm (Positions v))
      (raw : Qubits (3*(k.logicalWires*cvqcPrivate2_Block v))) (x z : Fin 4 → Fin (k.logicalWires*cvqcPrivate2_Block v) → ZMod 2),
      f (tup [k.code ++ [secret],distillationPhysicalReportHeader π raw x z]) =
        [((k.distillationChecks secret).map (distillationCheckAccept π k.distillationBlockOrientation raw x z)).all id] := by
  obtain ⟨index,hIndex,hi⟩ := cvqcPrivate2_distillationCheckCodes_polytime
  obtain ⟨verify,hVerify,hOne,hTwo⟩ := nativeDistillationPhysicalFeedback_polytime
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let args (w : Str) := tup [pair 0 (pair 1 w),pair 0 w,pair 1 (pair 1 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [pair 0 ∘ pair 1,pair 0,pair 1 ∘ pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hPair 0).comp (hPair 1)
    · exact hPair 0
    · exact (hPair 1).comp (hPair 1)
  obtain ⟨read,hRead,hr⟩ := StackMachineComposition.TupleMap.map_polytime (hVerify.comp hArgs)
  let checks (w : Str) := share (selfDelim (pair 1 w) ++ index (pair 0 w))
  have hChecks : PolyTimeComputable checks := hShare.comp
    ((StringTransducers.selfDelim_polytime.comp (hPair 1)).append (hIndex.comp (hPair 0)))
  refine ⟨fun w => [((read (checks w))).all id],cvqcPrivate2_checkList_polytime.comp (hRead.comp hChecks),?_⟩
  intro k secret v π raw x z
  let hdr := distillationPhysicalReportHeader π raw x z
  let token := k.code ++ [secret]
  let w := tup [token,hdr]
  let tests := k.distillationChecks secret
  let codes := tests.map (cvqcPrivate2_distillationCheckCode k.distillationBlockOrientation)
  have hChecks' : checks w = tup (codes.map fun c => tup [hdr,c]) := by
    change share (selfDelim (pair 1 w) ++ index (pair 0 w)) = _
    rw [show pair 0 w = token from hP 0 ![token,hdr],show pair 1 w = hdr from hP 1 ![token,hdr],hi,hs]
  have hx (selection : Sum (Fin k.logicalWires) (Fin 2 → Fin k.logicalWires)) :
      (verify ∘ args) (tup [hdr,cvqcPrivate2_distillationCheckCode k.distillationBlockOrientation selection]) =
        [distillationCheckAccept π k.distillationBlockOrientation raw x z selection] := by
    cases selection with
    | inl j =>
      let rows := tup (List.ofFn fun i : Fin 3 => distillationPhysicalReportIndex k.distillationBlockOrientation i j)
      let r := tup [hdr,tup [[false],rows]]
      have h0 : pair 0 r = hdr := hP 0 ![hdr,tup [[false],rows]]
      have h1 : pair 1 r = tup [[false],rows] := hP 1 ![hdr,tup [[false],rows]]
      change verify (tup [pair 0 (pair 1 r),pair 0 r,pair 1 (pair 1 r)]) = _
      rw [h0,h1,show pair 0 (tup [[false],rows]) = [false] from hP 0 ![[false],rows],
        show pair 1 (tup [[false],rows]) = rows from hP 1 ![[false],rows]]
      exact hOne π k.distillationBlockOrientation raw x z j
    | inr e =>
      let rows := tup (List.ofFn fun i : Fin (3*2) => distillationPhysicalReportIndex k.distillationBlockOrientation
        (finProdFinEquiv.symm i).1 (e (finProdFinEquiv.symm i).2))
      let r := tup [hdr,tup [[true],rows]]
      have h0 : pair 0 r = hdr := hP 0 ![hdr,tup [[true],rows]]
      have h1 : pair 1 r = tup [[true],rows] := hP 1 ![hdr,tup [[true],rows]]
      change verify (tup [pair 0 (pair 1 r),pair 0 r,pair 1 (pair 1 r)]) = _
      rw [h0,h1,show pair 0 (tup [[true],rows]) = [true] from hP 0 ![[true],rows],
        show pair 1 (tup [[true],rows]) = rows from hP 1 ![[true],rows]]
      exact hTwo π k.distillationBlockOrientation raw x z e
  change [(read (checks w)).all id] = _
  rw [hChecks',hr,List.flatMap_map,show codes = tests.map (cvqcPrivate2_distillationCheckCode k.distillationBlockOrientation) from rfl,
    List.flatMap_map,List.flatMap_congr (fun selection _ => hx selection)]
  have hFlat :
      tests.flatMap (fun selection => [distillationCheckAccept π k.distillationBlockOrientation raw x z selection]) =
        tests.map (distillationCheckAccept π k.distillationBlockOrientation raw x z) := by
    simpa only [List.flatMap_map,Function.comp_def] using
      List.flatMap_singleton' (tests.map (distillationCheckAccept π k.distillationBlockOrientation raw x z))
  rw [hFlat]

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeFourNodeFeedback


set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode HonestSourceEval UnaryTupleArithmetic

/-- The verifier runs this callback on a recorded physical reply. The
gate address row and private terminal records refer to the same selected
leaves that fed the native distillation circuit. -/
def distillationNodeFeedbackInput {k : PreparationTreeKind} {depth v : ℕ} (node : FourTreeNode depth)
    (secret : Bool) (π : Equiv.Perm (Positions v))
    (raw : Qubits (3*(k.resourceRows v))) (bank : List (Str × List Str)) : Str :=
  tup [k.code ++ [secret],tup [unary (7^v),unary k.logicalWires,wireList (List.ofFn (flatTrapPermutation π)),List.ofFn raw],
    tup [unary (k.resourceRows v),tup (List.ofFn fun i => [k.distillationOrientation v i]),
      input (fun j : Fin 4 => (node.childLeaf j).val),distillationKeyRecords bank]]

/-- A genuine native node's verdict in polynomial time. Replay the
original child pads, update them through the real CNOT bank, and apply
the strict authenticated tests to the physical reply. -/
theorem nativeDistillationNodeFeedback_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : PreparationTreeKind) {depth v : ℕ} (node : FourTreeNode depth)
      (secret : Bool) (π : Equiv.Perm (Positions v))
      (raw : Qubits (3*(k.resourceRows v))) (bank : List (Str × List Str)),
      4^depth ≤ bank.length →
      (∀ leaf ∈ bank, k.resourceRows v ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      let key := node.replayedKeys (k.distillationOrientation v) (terminalDistillationLeaves bank)
      let updated := mixedDistillationPadUpdate (k.distillationOrientation v)
        ((fun j => (key j).1),(fun j => (key j).2))
      f (distillationNodeFeedbackInput node secret π raw bank) =
        [((k.distillationChecks secret).map (distillationCheckAccept π k.distillationBlockOrientation raw
          updated.1 updated.2)).all id] := by
  obtain ⟨getPads,hGetPads,hg⟩ := nativeDistillationNodePads_polytime
  obtain ⟨update,hUpdate,hu⟩ := distillationPadBankUpdate_polytime
  obtain ⟨check,hCheck,hs⟩ := nativeBundleDistillationFeedback_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let headers (w : Str) := field 1 w ++ selfDelim (update (getPads (field 2 w)))
  have hHeaders : PolyTimeComputable headers := (hField 1).append
    (StringTransducers.selfDelim_polytime.comp (hUpdate.comp (hGetPads.comp (hField 2))))
  refine ⟨fun w => check (tup [field 0 w,headers w]),hCheck.comp ((hField 0).tup2 hHeaders),?_⟩
  intro k depth v node secret π raw bank hFit hRows hSmall key updated
  let token := k.code ++ [secret]
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let hdr := tup [unary (7^v),unary k.logicalWires,perm,List.ofFn raw]
  let pattern := k.distillationOrientation v
  let padInput := tup [unary (k.resourceRows v),tup (List.ofFn fun i => [pattern i]),
    input (fun j : Fin 4 => (node.childLeaf j).val),distillationKeyRecords bank]
  let w := tup [token,hdr,padInput]
  have h0 : field 0 w = token := hF 0 ![token,hdr,padInput]
  have h1 : field 1 w = hdr := hF 1 ![token,hdr,padInput]
  have h2 : field 2 w = padInput := hF 2 ![token,hdr,padInput]
  have hKey : getPads padInput = distillationPadColumnBank pattern (fun j => (key j).1) (fun j => (key j).2) :=
    hg node pattern bank hFit hRows hSmall
  have hUpd : update (getPads padInput) = tup (distillationUpdatedColumns updated.1 updated.2) := by
    rw [hKey,hu]
    rfl
  have hHdr : headers w = distillationPhysicalReportHeader π raw updated.1 updated.2 := by
    change field 1 w ++ selfDelim (update (getPads (field 2 w))) = _
    rw [h1,h2,hUpd]
    simp [hdr,perm,distillationPhysicalReportHeader,tup,List.append_assoc]
    rfl
  change check (tup [field 0 w,headers w]) = _
  rw [h0,hHdr]
  exact hs k secret π raw updated.1 updated.2

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_VerifierStateReplay


set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation

/-- The replay record carries the original verifier context, chronological
index and clipped response to the corresponding actual command. -/
def verifierReplayRecord (context : Str) (i : ℕ) (reply : Str) : Str := tup [context,unary i,reply]

def verifierReplayTranscript (start horizon : ℕ) (seed context : Str) (cap : ℕ) (tr : List (Str × Str)) : List Str :=
  seed :: (List.range (min (tr.length-start) horizon)).map (fun i =>
    verifierReplayRecord context i ((((tr[start+i]?).map Prod.snd).getD []).take cap))

/-- Read the completed suffix's original clipped replies in order. The
initial record is constructed from the same original verifier view. -/
theorem verifierReplayTranscript_polytime {start horizon : Str → ℕ} {seed context : Str → Str}
    (hStart : PolyTimeComputable (fun x => unary (start x)))
    (hHorizon : PolyTimeComputable (fun x => unary (horizon x)))
    (hSeed : PolyTimeComputable seed) (hContext : PolyTimeComputable context) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) x tape (tr : List (Str × Str)),
        let view := V.view x tape tr
        f view = tup (verifierReplayTranscript (start x) (horizon x) (seed view) (context view) (V.msgBound x) tr) := by
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨raw,hRaw,hr⟩ := verifierClippedReply_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨minimum,hMinimum,hm⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (argument 0) (argument 1)
  obtain ⟨common,hCommon,hCommonAt⟩ := tupField_polytime (0 : Fin 3)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let first (w : Str) := unary (start (common w))
  let total (w : Str) := unary (horizon (common w))
  have hFirst : PolyTimeComputable first := hStart.comp hCommon
  have hTotal : PolyTimeComputable total := hHorizon.comp hCommon
  let offset (w : Str) := first (pair 0 w) ++ pair 1 w
  have hOffset : PolyTimeComputable offset := (hFirst.comp (hPair 0)).append (hPair 1)
  let reply (w : Str) := raw (tup [pair 0 w,offset w])
  have hReply : PolyTimeComputable reply := hRaw.comp ((hPair 0).tup2 hOffset)
  let fs := [context ∘ pair 0,pair 1,reply]
  let emit (w : Str) := selfDelim (tup (fs.map fun f => f w))
  have hEmit : PolyTimeComputable emit := by
    apply StringTransducers.selfDelim_polytime.comp
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hContext.comp (hPair 0)
    · exact hPair 1
    · exact hReply
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let relative (w : Str) := subtract (tup [count w,first w])
  have hRelative : PolyTimeComputable relative := hSubtract.comp (hCount.tup2 hFirst)
  let number (w : Str) := minimum (tup [relative w,total w])
  have hNumber : PolyTimeComputable number := hMinimum.comp (hRelative.tup2 hTotal)
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => selfDelim (seed w) ++ loop (tup [identity w,number w]),
    (StringTransducers.selfDelim_polytime.comp hSeed).append (hLoop.comp (hIdentity.tup2 hNumber)),?_⟩
  intro V x tape tr view
  let base := start x
  let completed := min (tr.length-base) (horizon x)
  let clipped := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have hx : common view = x := hCommonAt ![x,tape,clipped]
  have hFirst' : first view = unary base := congrArg (fun x => unary (start x)) hx
  have hTotal' : total view = unary (horizon x) := congrArg (fun x => unary (horizon x)) hx
  have hRelative' : relative view = unary (tr.length-base) := by
    change subtract (tup [count view,first view]) = _
    rw [show count view = unary tr.length from hc V x tape tr,hFirst']
    exact hs ![tr.length,base]
  have hNumber' : number view = unary completed := by
    change minimum (tup [relative view,total view]) = _
    rw [hRelative',hTotal']
    have ht := hm ![tr.length-base,horizon x]
    change minimum (tup [unary (tr.length-base),unary (horizon x)]) =
      unary (if tr.length-base < horizon x then tr.length-base else horizon x) at ht
    rw [ht]
    by_cases h : tr.length-base < horizon x
    · rw [if_pos h,show completed = tr.length-base from Nat.min_eq_left h.le]
    · rw [if_neg h,show completed = horizon x from Nat.min_eq_right (Nat.le_of_not_gt h)]
  have hEmit' (i : ℕ) (hi : i ∈ List.range completed) :
      emit (tup [view,unary i]) = selfDelim (verifierReplayRecord (context view) i
        ((((tr[base+i]?).map Prod.snd).getD []).take (V.msgBound x))) := by
    have hIndex : base+i < tr.length := by
      have h1 := (List.mem_range.mp hi).trans_le (Nat.min_le_left (tr.length-base) (horizon x))
      omega
    let w := tup [view,unary i]
    have h0 : pair 0 w = view := hP 0 ![view,unary i]
    have h1 : pair 1 w = unary i := hP 1 ![view,unary i]
    have hOffset' : offset w = unary (base+i) := by
      change first (pair 0 w) ++ pair 1 w = _
      rw [h0,h1,hFirst']
      exact (List.replicate_add base i true).symm
    have hRaw' : reply w = (tr[base+i]'hIndex).2.take (V.msgBound x) := by
      change raw (tup [pair 0 w,offset w]) = _
      rw [h0,hOffset']
      exact hr V x tape tr ⟨base+i,hIndex⟩
    change selfDelim (tup [context (pair 0 w),pair 1 w,reply w]) = _
    rw [h0,h1,hRaw',List.getElem?_eq_getElem hIndex]
    rfl
  have hId : identity view = view := by simp [identity,StringTransducers.rewriteBits]
  change selfDelim (seed view) ++ loop (tup [identity view,number view]) = _
  rw [hId,hNumber',hl,List.flatMap_congr hEmit']
  simp only [verifierReplayTranscript,tup,List.flatMap_cons,List.flatMap_map]
  rfl

/-- The bounded interpreter keeps a string state at most as long as its
current record. Semantic callers include enough storage in each record
for the exact keys and output addresses of a successful update. -/
def boundedVerifierStep (step : Str → Str) (record state : Str) : Str :=
  (step (tup [record,state])).take record.length

theorem boundedVerifierReplay_polytime {step : Str → Str} (hStep : PolyTimeComputable step) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ records : List Str,
        f (tup records) = records.foldl (fun state record => boundedVerifierStep step record state) [] := by
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨minimum,hMinimum,hm⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (argument 0) (argument 1)
  obtain ⟨record,hRecord,hr⟩ := tupField_polytime (0 : Fin 2)
  let room (w : Str) := unary (record w).length
  let used (w : Str) := unary (step w).length
  have hRoom : PolyTimeComputable room := unaryLength_polytime.comp hRecord
  have hUsed : PolyTimeComputable used := unaryLength_polytime.comp hStep
  let limit (w : Str) := minimum (tup [room w,used w])
  have hLimit : PolyTimeComputable limit := hMinimum.comp (hRoom.tup2 hUsed)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let boundStep (w : Str) := slice (tup [step w,zero w,limit w])
  have hBoundStep : PolyTimeComputable boundStep := by
    apply hSlice.comp
    apply tuple_polytime [step,zero,limit]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hStep
    · exact hZero
    · exact hLimit
  have hStepSpec (r s : Str) : boundStep (tup [r,s]) = boundedVerifierStep step r s := by
    let w := tup [r,s]
    have hRoom' : room w = unary r.length := congrArg (fun t : Str => unary t.length) (hr ![r,s])
    have hLimit' : limit w = unary (min r.length (step w).length) := by
      change minimum (tup [room w,unary (step w).length]) = _
      rw [hRoom']
      have ht := hm ![r.length,(step w).length]
      change minimum (tup [unary r.length,unary (step w).length]) = _ at ht
      rw [ht]
      by_cases h : r.length < (step w).length
      · simp [h,Nat.min_eq_left h.le]
      · simp [h,Nat.min_eq_right (Nat.le_of_not_gt h)]
    have hZero' : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
    change slice (tup [step w,zero w,limit w]) = (step w).take r.length
    rw [hZero',hLimit',hs _ _ _ (by simpa only [Nat.zero_add] using Nat.min_le_right r.length (step w).length),List.drop_zero]
    by_cases h : r.length ≤ (step w).length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h),List.take_length,List.take_of_length_le (Nat.le_of_not_ge h)]
  have hFieldLength (fields : List Str) (r : Str) (h : r ∈ fields) : r.length ≤ (tup fields).length := by
    induction fields with
    | nil => contradiction
    | cons x xs ih =>
      change r.length ≤ (selfDelim x ++ tup xs).length
      rw [List.length_append,selfDelim_length]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega
  have hFoldLength (fields : List Str) (cap : ℕ) (hcap : ∀ r ∈ fields, r.length ≤ cap)
      (state : Str) (hState : state.length ≤ cap) :
      (fields.foldl (fun s r => boundStep (tup [r,s])) state).length ≤ cap := by
    induction fields generalizing state with
    | nil => exact hState
    | cons r rs ih =>
      rw [List.foldl_cons]
      apply ih (fun q hq => hcap q (List.mem_cons_of_mem _ hq))
      rw [hStepSpec,boundedVerifierStep,List.length_take]
      exact (Nat.min_le_left _ _).trans (hcap r List.mem_cons_self)
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.boundedFoldl_polytime hBoundStep
    (id : List Str → List Str) Polynomial.X (fun records i _ => by
      rw [Polynomial.eval_X]
      exact hFoldLength (records.take i) (tup records).length
        (fun r mr => hFieldLength records r (List.mem_of_mem_take mr)) [] (Nat.zero_le _))
  refine ⟨f,hf,fun records => (h records).trans ?_⟩
  have hFunctions : (fun s r => boundStep (tup [r,s])) = fun s r => boundedVerifierStep step r s :=
    funext fun s => funext fun r => hStepSpec r s
  rw [hFunctions]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFrontProver


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeEvalProgram
open UnaryTupleArithmetic BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Compute the public padded size from the ordered roster geometry. -/
def protocolPreparationPublicSetup (lam : ℕ) (C : TargetCircuit) : RSPPublicSetup :=
  let μ := protocolScale lam C.encode.length
  rspSetupFromPublicGeometry μ (8*μ) 0 0 0 0 (protocolPreparationGeometry lam C) []

def protocolPreparationPublicAttempts (lam : ℕ) (C : TargetCircuit) : ℕ :=
  let p := protocolPreparationPublicSetup lam C
  rspAttemptCount p.calibration p.modes.length p.defect

theorem protocolPreparationPublicSetup_valid (lam : ℕ) (C : TargetCircuit) :
    (protocolPreparationPublicSetup lam C).Valid := by
  let μ := protocolScale lam C.encode.length
  have hμ : 1 ≤ μ := by dsimp only [μ,protocolScale]; omega
  exact rspSetupFromModes_valid μ (8*μ) 0 0 0 0 _ [] hμ (by omega)

theorem protocolPreparationGeometry_columns (lam : ℕ) (C : TargetCircuit) (d : MBQCDimensions)
    (h : d ∈ protocolPreparationGeometry lam C) : 0 < d.2 := by
  unfold protocolPreparationGeometry preparationGeometry at h
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
  rw [List.eq_of_mem_replicate hk]
  simp [PreparationTreeKind.dimensions]

private theorem cvqcPrivate5_setupSameCounts (C₀ d κ depth bits cap : ℕ) (ds : List MBQCDimensions)
    (modes : List RSPComputationMode) (code : Str) (hArea : modes.length = (ds.map MBQCDimensions.vertices).sum) :
    let pub := rspSetupFromPublicGeometry C₀ d 0 0 0 0 ds []
    let priv := rspSetupFromModes C₀ d κ depth bits cap modes code
    pub.side = priv.side ∧ rspAttemptCount pub.calibration pub.modes.length pub.defect =
      rspAttemptCount priv.calibration priv.modes.length priv.defect := by
  simp only [rspSetupFromPublicGeometry,rspSetupFromModes,rspPaddedModes_length,List.length_replicate,hArea,and_self]

/-- Neither the secret real/trap choices nor the terminal reveal affect
the honest prover's public padded side or number of source attempts. -/
theorem protocolPreparationPublicSetup_sameSizes (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan) (hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C) :
    let pub := protocolPreparationPublicSetup lam C
    let priv := protocolPreparationFrontSetup source b lam C suffixCap plans
    pub.side = priv.side ∧ protocolPreparationPublicAttempts lam C = rspAttemptCount priv.calibration priv.modes.length priv.defect := by
  intro pub priv
  let μ := protocolScale lam C.encode.length
  let modes := rspCopyModes (plans.map MBQCCopyPlan.shape)
  let area := mbqcVertexCount (protocolPreparationGeometry lam C)
  have hArea : modes.length = area := by
    calc
      _ = mbqcPlanVertices plans := by
        change (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = _
        rw [mbqcSourceModes_width]
        simp only [mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
      _ = _ := congrArg mbqcVertexCount hGeo
  have hMatch := cvqcPrivate5_setupSameCounts μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ)
    (protocolPreparationFrontCap source b lam C suffixCap) (protocolPreparationGeometry lam C) modes source.circuit.code hArea
  simpa only [pub,priv,protocolPreparationPublicSetup,protocolPreparationPublicAttempts,protocolPreparationFrontSetup] using hMatch

theorem protocolPreparationPublic_fits (lam : ℕ) (C : TargetCircuit) :
    mbqcVertexCount (protocolPreparationGeometry lam C) ≤ (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side := by
  let μ := protocolScale lam C.encode.length
  let m := mbqcVertexCount (protocolPreparationGeometry lam C)
  have hs : (protocolPreparationPublicSetup lam C).side = rspGridSide (max (8*μ) m) := by
    simp only [protocolPreparationPublicSetup,rspSetupFromPublicGeometry,rspSetupFromModes,List.length_replicate,μ,m,mbqcVertexCount]
  rw [hs]
  exact (Nat.le_max_right (8*μ) m).trans (rspGridSide_least _).1

private theorem cvqcPrivate5_protocolPreparationPublicSetup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = (protocolPreparationPublicSetup lam C).encode := by
  obtain ⟨setup,hSetup,hSet⟩ := rspSetupFromPublicGeometry_polytime
  obtain ⟨scale,hScale,hs⟩ := protocolScale_polytime
  obtain ⟨geometry,hGeometry,hg⟩ := protocolPreparationGeometry_polytime
  let mul8 := StringTransducers.rewriteBits [] [] (fun _ => unary 8)
  have hMul : PolyTimeComputable mul8 := StringTransducers.rewriteBits_polytime ..
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let args (w : Str) := tup [scale w,mul8 (scale w),empty w,empty w,empty w,empty w,geometry w,empty w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [scale,mul8 ∘ scale,empty,empty,empty,empty,geometry,empty]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hScale
    · exact hMul.comp hScale
    · exact hEmpty
    · exact hEmpty
    · exact hEmpty
    · exact hEmpty
    · exact hGeometry
    · exact hEmpty
  refine ⟨setup ∘ args,hSetup.comp hArgs,?_⟩
  intro lam C
  let μ := protocolScale lam C.encode.length
  let w := commonInput lam C
  have hEight : mul8 (unary μ) = unary (8*μ) := by
    have h (a : ℕ) : mul8 (unary a) = unary (8*a) := by
      induction a with
      | zero => rfl
      | succ a ih =>
        simp only [mul8,StringTransducers.rewriteBits,unary,List.replicate_succ,List.flatMap_cons,List.nil_append,List.append_nil] at ih ⊢
        rw [ih]
        change List.replicate 8 true ++ List.replicate (8*a) true = List.replicate (8*(a+1)) true
        rw [← List.replicate_add]
        congr 1
        omega
    exact h μ
  have hNull : empty w = [] := by simp [empty,StringTransducers.rewriteBits]
  change setup (args w) = _
  dsimp only [args]
  rw [hs,hEight,hNull,hg]
  exact hSet μ (8*μ) 0 0 0 0 (protocolPreparationGeometry lam C) []

theorem protocolPreparationRoutedInput_polytime (family : ℕ → TargetCircuit → PublicSource)
    {serialize : Str → Str} (hSerialize : PolyTimeComputable serialize)
    (hFamily : ∀ lam C, serialize (commonInput lam C) = (family lam C).serialInput) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      let p := protocolPreparationPublicSetup lam C
      f (commonInput lam C) = rspPublicRoutedInput (family lam C) p.side (protocolPreparationPublicAttempts lam C)
        (protocolPreparationGeometry lam C) := by
  obtain ⟨setup,hSetup,hS⟩ := cvqcPrivate5_protocolPreparationPublicSetup_polytime
  obtain ⟨geometry,hGeometry,hG⟩ := protocolPreparationGeometry_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let first : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0,fun a => a 1,fun a => a 2]
  have hFirst (j : Fin 3) : HasProgram (first j) := by
    fin_cases j
    · exact argument 0
    · exact argument 1
    · exact argument 2
  obtain ⟨count,hCount,hC⟩ := reindex rspAttemptCount_program first hFirst
  let side := field 1 ∘ setup
  let attempts := count ∘ field 0 ∘ setup
  have hSide : PolyTimeComputable side := (hField 1).comp hSetup
  have hAttempts : PolyTimeComputable attempts := hCount.comp ((hField 0).comp hSetup)
  refine ⟨fun w => tup [serialize w,side w,attempts w,geometry w],?_,?_⟩
  · apply tuple_polytime [serialize,side,attempts,geometry]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hSerialize
    · exact hSide
    · exact hAttempts
    · exact hGeometry
  · intro lam C p
    let w := commonInput lam C
    have hLoad : setup w = p.encode := hS lam C
    have hSideField (a : RSPPublicSetup) : field 1 a.encode = unary a.side := hF 1 a.fields
    have hHeaderField (a : RSPPublicSetup) : field 0 a.encode = input a.numerals := hF 0 a.fields
    have hNumerals (a : RSPPublicSetup) : count (input a.numerals) = unary (rspAttemptCount a.calibration a.modes.length a.defect) :=
      hC a.numerals
    have hR : side w = unary p.side := (congrArg (field 1) hLoad).trans (hSideField p)
    have hHeader : field 0 (setup w) = input p.numerals := (congrArg (field 0) hLoad).trans (hHeaderField p)
    have hN : attempts w = unary (protocolPreparationPublicAttempts lam C) :=
      (congrArg count hHeader).trans (hNumerals p)
    have hSrc := hFamily lam C
    have hGeo := hG lam C
    change tup [serialize w,side w,attempts w,geometry w] = tup [(family lam C).serialInput,unary p.side,
      unary (protocolPreparationPublicAttempts lam C),tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code)]
    rw [hSrc,hR,hN,hGeo]

variable {f tagFn : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

private theorem cvqcPrivate5_sourceWidth (params : PublicSource) (h : params.circuit = sourceCircuit) : 11 ≤ params.circuit.k := by
  rw [h]
  decide

/-- The actual source and routed tag prefix used by the preparation
prover has the public pad grid and source horizon. -/
def protocolPreparationFrontSchedule (family : ℕ → TargetCircuit → PublicSource)
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit) (lam : ℕ) (C : TargetCircuit) :
    HonestRSPSchedule (protocolPreparationPublicSetup lam C).side :=
  rspPublicRoutedSchedule B M (family lam C) (protocolPreparationPublicSetup lam C).side
    (protocolPreparationPublicAttempts lam C) (cvqcPrivate5_sourceWidth (family lam C) (hCircuit lam C))

/-- The concrete honest preparation front, with both public interpreters
and all ordered native copies generated from the common input. -/
def protocolPreparationFrontProver (family : ℕ → TargetCircuit → PublicSource)
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit) (lam : ℕ) (C : TargetCircuit) : Prover :=
  let p := protocolPreparationPublicSetup lam C
  let N := protocolPreparationPublicAttempts lam C
  let copies := protocolPreparationGeometry lam C
  let hWidth := cvqcPrivate5_sourceWidth (family lam C) (hCircuit lam C)
  let d := protocolPreparationFrontSchedule B M family hCircuit lam C
  routedSourceMBQCProver M.toTM2ComputableAux d copies
    (rspPublicRoutedSchedule_data_fit B M (family lam C) p.side N hWidth copies (protocolPreparationPublic_fits lam C))

theorem protocolPreparationFrontProver_qpt (family : ℕ → TargetCircuit → PublicSource)
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    {serialize : Str → Str} (hSerialize : PolyTimeComputable serialize)
    (hFamily : ∀ lam C, serialize (commonInput lam C) = (family lam C).serialInput) :
    IsQPTProver (protocolPreparationFrontProver B M family hCircuit) := by
  obtain ⟨input,hInput,hI⟩ := protocolPreparationRoutedInput_polytime family hSerialize hFamily
  obtain ⟨compile,hCompile,hC⟩ := rspPublicRoutedMBQCProver_polytime B M
  refine ⟨?_,compile ∘ input,hCompile.comp hInput,?_⟩
  · intro lam C
    let n := protocolPreparationPublicAttempts lam C
    let p := protocolPreparationPublicSetup lam C
    let hWidth := cvqcPrivate5_sourceWidth (family lam C) (hCircuit lam C)
    let d := rspPublicRoutedSchedule B M (family lam C) p.side n hWidth
    change (appendPlacedMBQC (d.prover M.toTM2ComputableAux) _ _ _).Valid
    exact appendPlacedMBQC_valid _ _ _ _ (d.prover_valid M.toTM2ComputableAux
      (twoStepProver_valid B.toTM2ComputableAux ((family lam C).bounds B) questionCap hWidth))
  · intro lam C
    change compile (input (commonInput lam C)) = _
    exact (congrArg compile (hI lam C)).trans (hC (family lam C) (protocolPreparationPublicSetup lam C).side
      (protocolPreparationPublicAttempts lam C) (cvqcPrivate5_sourceWidth (family lam C) (hCircuit lam C))
      (protocolPreparationGeometry lam C) (protocolPreparationPublic_fits lam C))

/-- The concrete prover uses the verifier's exact source, graph-edge,
and terminal horizons on every private roster of the public shape. -/
theorem protocolPreparationFrontProver_rounds (family : ℕ → TargetCircuit → PublicSource)
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan) (hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C) :
    let p := protocolPreparationFrontSetup (family lam C) b lam C suffixCap plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    (protocolPreparationFrontProver B M family hCircuit lam C).steps.length =
      2*N+1+mbqcPlanEdgeRounds plans+((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := by
  intro p N
  let pub := protocolPreparationPublicSetup lam C
  let pubN := protocolPreparationPublicAttempts lam C
  let src := family lam C
  let geom := protocolPreparationGeometry lam C
  let hWidth := cvqcPrivate5_sourceWidth src (hCircuit lam C)
  let A := M.toTM2ComputableAux
  let d := rspPublicRoutedSchedule B M src pub.side pubN hWidth
  let hData := rspPublicRoutedSchedule_data_fit B M src pub.side pubN hWidth geom (protocolPreparationPublic_fits lam C)
  let hFit := routedComputationBase_fits A d geom hData
  let width := d.tag.width A+mbqcVertexCount geom*7
  let e : Fin (d.tag.width A) ↪ Fin width := Fin.castLEEmb (Nat.le_add_right _ _)
  let tail := placedMBQCSteps (n := width) (routedComputationBase A d) (d.tag.width A) geom hFit le_rfl
  have hSide := (protocolPreparationPublicSetup_sameSizes src b lam C suffixCap plans hGeo).2
  have hEdges : (geom.map MBQCDimensions.edgeRounds).sum = mbqcPlanEdgeRounds plans := by
    unfold mbqcPlanEdgeRounds
    rw [hGeo]
  obtain ⟨hE,hT⟩ := placedMBQCSteps_length (n := width) (routedComputationBase A d) (d.tag.width A) geom hFit le_rfl
  change (((d.prover A).steps.map (NativeRoundSerializer.remapStep e)) ++ (tail.1 ++ tail.2)).length = _
  change tail.1.length = _ at hE
  change tail.2.length = _ at hT
  have hD : (d.prover A).steps.length = 2*pubN+1 := by
    change (d.sourceSteps A ++ [d.tag.step A]).length = _
    rw [List.length_append,d.sourceSteps_length A,List.length_singleton]
    rfl
  change pubN = N at hSide
  have hEdgeLen : tail.1.length = mbqcPlanEdgeRounds plans := hE.trans hEdges
  have hTermLen : tail.2.length = ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := hT
  calc
    _ = ((d.prover A).steps.map (NativeRoundSerializer.remapStep e)).length + (tail.1 ++ tail.2).length := List.length_append
    _ = (d.prover A).steps.length + (tail.1.length+tail.2.length) := congrArg₂ Nat.add (List.length_map _) List.length_append
    _ = (2*N+1)+(mbqcPlanEdgeRounds plans+((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum) :=
      congrArg₂ Nat.add (hD.trans (congrArg (fun k => 2*k+1) hSide)) (congrArg₂ Nat.add hEdgeLen hTermLen)
    _ = _ := (Nat.add_assoc ..).symm

/-- Choose the actual source-evaluation and routed-tag machines once.
The same finite machines witness the concrete common-input prover and
the correctness properties used in its source preparation proof. -/
theorem protocolPreparationFrontProver_exists {S : QFHEScheme} (hS : S.Efficient)
    (family : ℕ → TargetCircuit → PublicSource) (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    {serialize : Str → Str} (hSerialize : PolyTimeComputable serialize)
    (hFamily : ∀ lam C, serialize (commonInput lam C) = (family lam C).serialInput) :
    ∃ (sourceFn tagFn : Str → Str)
      (source : TM2ComputableInPolyTime (id : Str → Str) id sourceFn)
      (tag : TM2ComputableInPolyTime (id : Str → Str) id tagFn)
      (sourceAlphabet : ∀ k, Fintype (source.tm.Γ k)) (tagAlphabet : ∀ k, Fintype (tag.tm.Γ k)),
      letI : ∀ k, Fintype (source.tm.Γ k) := sourceAlphabet
      letI : ∀ k, Fintype (tag.tm.Γ k) := tagAlphabet
      SourceCompilerCorrect S sourceFn ∧ RoutedTagCompilerCorrect tagFn ∧
        IsQPTProver (protocolPreparationFrontProver source tag family hCircuit) := by
  obtain ⟨src,hs,hSource⟩ := packetCompilerWithDummy_polytime hS
  obtain ⟨rawSource⟩ := hs
  obtain ⟨route,hr,hRoute⟩ := routedTagCompiler_exists
  obtain ⟨rawTag⟩ := hr
  let source := FiniteStackAlphabet.normalize rawSource
  let tag := FiniteStackAlphabet.normalize rawTag
  let sourceAlphabet : ∀ k, Fintype (source.tm.Γ k) := FiniteStackAlphabet.normalizeAlphabet rawSource
  let tagAlphabet : ∀ k, Fintype (tag.tm.Γ k) := FiniteStackAlphabet.normalizeAlphabet rawTag
  have hCorrect : SourceCompilerCorrect S src := by
    intro n gs rs ek ct ha hn hg hRep
    have h := hSource n gs rs sourceCircuit ek ct hn hg hRep
    have hAux : ¬ (S.eval ek sourceCircuit.code ct).N < sourceCircuit.k := Nat.not_lt_of_ge ha
    rw [if_neg hAux] at h
    exact h
  exact ⟨src,route,source,tag,sourceAlphabet,tagAlphabet,hCorrect,hRoute,
    @protocolPreparationFrontProver_qpt src route source sourceAlphabet tag tagAlphabet family hCircuit serialize hSerialize hFamily⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationFrontLayout


set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval

variable {sourceFn tagFn : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

/-- Public addresses of the preparation prover's complete core and the
start of its chronological retained computation bank. -/
theorem protocolPreparationFrontLayout_polytime
    (family : ℕ → TargetCircuit → PublicSource)
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    {serialize : Str → Str} (hSerialize : PolyTimeComputable serialize)
    (hFamily : ∀ lam C, serialize (commonInput lam C) = (family lam C).serialInput) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C, f (commonInput lam C) =
        tup [unary (protocolPreparationFrontProver B M family hCircuit lam C).n,
          unary (routedComputationBase M.toTM2ComputableAux (protocolPreparationFrontSchedule B M family hCircuit lam C))] := by
  obtain ⟨prepare,hPrepare,hp⟩ := protocolPreparationRoutedInput_polytime family hSerialize hFamily
  obtain ⟨route,hRoute,hr⟩ := rspPublicRoutedInput_polytime B M
  obtain ⟨_,encode,hEncode,he⟩ := protocolPreparationFrontProver_qpt B M family hCircuit hSerialize hFamily
  obtain ⟨span,hSpan,hs⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨base,hBase,hb⟩ := tupField_polytime (1 : Fin 3)
  have hSpanAt (a b : Str) : span (tup [a,b]) = a := hs ![a,b]
  have hBaseAt (a b c : Str) : base (tup [a,b,c]) = b := hb ![a,b,c]
  let size := span ∘ encode
  have hSize : PolyTimeComputable size := hSpan.comp hEncode
  let start := base ∘ route ∘ prepare
  have hStart : PolyTimeComputable start := hBase.comp (hRoute.comp hPrepare)
  refine ⟨fun w => tup [size w,start w],hSize.tup2 hStart,?_⟩
  intro lam C
  let x := commonInput lam C
  let front := protocolPreparationFrontProver B M family hCircuit lam C
  let d := protocolPreparationFrontSchedule B M family hCircuit lam C
  let ds := protocolPreparationGeometry lam C
  let src := family lam C
  let p := protocolPreparationPublicSetup lam C
  let t := protocolPreparationPublicAttempts lam C
  let origin := routedComputationBase M.toTM2ComputableAux d
  have hWidth : 11 ≤ src.circuit.k := by
    rw [show src.circuit = sourceCircuit from hCircuit lam C]
    decide
  have hI : prepare x = rspPublicRoutedInput src p.side t ds := hp lam C
  have hR : route (prepare x) = routedSourceMBQCInput M.toTM2ComputableAux d ds := by
    rw [hI]
    exact hr src p.side t hWidth ds
  have hStart' : start x = unary origin := by
    change base (route (prepare x)) = unary origin
    rw [hR]
    change base (tup [d.serializationInput,unary origin,tup (ds.map MBQCDimensions.code)]) = unary origin
    exact hBaseAt _ _ _
  have hSize' : size x = unary front.n := by
    change span (encode x) = _
    rw [show encode x = front.encode from he lam C]
    change span (tup [unary front.n,tup (front.steps.map NativeRoundSerializer.roundCode)]) = unary front.n
    exact hSpanAt _ _
  change tup [size x,start x] = tup [unary front.n,unary origin]
  rw [hSize',hStart']

/-- The actual prepared copy geometry fits at the public retained-bank
address within the unchanged original prover core. -/
theorem protocolPreparationFrontLayout_fits
    (family : ℕ → TargetCircuit → PublicSource) (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    (lam : ℕ) (C : TargetCircuit) (plans : List MBQCCopyPlan)
    (hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C) :
    let d := protocolPreparationFrontSchedule B M family hCircuit lam C
    let base := routedComputationBase M.toTM2ComputableAux d
    base+mbqcPlanVertices plans ≤ (protocolPreparationFrontProver B M family hCircuit lam C).n := by
  intro d base
  let ds := protocolPreparationGeometry lam C
  have hCount : mbqcPlanVertices plans = mbqcVertexCount ds := by
    unfold mbqcPlanVertices
    rw [hGeo]
    rfl
  have hFit := routedComputationBase_fits M.toTM2ComputableAux d ds
    (rspPublicRoutedSchedule_data_fit B M (family lam C) (protocolPreparationPublicSetup lam C).side
      (protocolPreparationPublicAttempts lam C) (by rw [hCircuit]; decide) ds (protocolPreparationPublic_fits lam C))
  have hAmbient : d.tag.width M.toTM2ComputableAux ≤ (protocolPreparationFrontProver B M family hCircuit lam C).n :=
    Nat.le_add_right _ _
  rw [hCount]
  exact hFit.trans hAmbient

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGadgetTerminalExecution


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeProgramEncoding NativeEvalProgram
open Turing PauliBinary
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Widening the honest prover moves the native decoration along exactly
the original first leaf's physical addresses. -/
theorem gadgetTerminalCircuit_embed {n m : ℕ} (v : ℕ)
    (place : Fin (PreparationTreeKind.cnotPair.resourceRows v) ↪ Fin n) (e : Fin n ↪ Fin m) :
    Steane.embedCircuit e (gadgetTerminalCircuit v place) = gadgetTerminalCircuit v (place.trans e) := by
  simp only [gadgetTerminalCircuit_members,Steane.embedCircuit,List.map_append,List.map_ofFn]
  rfl

/-- On the literal terminal command, the only possible raw report is the
public zero padding. The selected root ciphertext is transformed by the
two prescribed CNOTs with every other original core wire as spectator. -/
theorem _root_.QSampVerif.NativeEvalProgram.SharedPipelinePlacement.gadgetTerminal_response {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (R : SharedPipelinePlacement M.toTM2ComputableAux) (v : ℕ)
    (place : Fin (PreparationTreeKind.cnotPair.resourceRows v) ↪ Fin R.bounds.data)
    (hGates : 2*(3*7^v) ≤ R.bounds.gates)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit)
    (hBounds : R.bounds = sharedEvalBounds M R.bounds.data R.bounds.gates R.bounds.reports)
    (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := gadgetTerminalProgram v place R.bounds.gates R.bounds.reports
    let e := place.trans (R.core A)
    ∃ mask : Qubits R.ambient,
      (∀ j, j.val < R.fresh ∨ R.fresh+(R.bounds.width A-R.bounds.data) ≤ j.val → mask j = false) ∧
      ∀ ψ, R.WorkspaceZero A ψ → ∀ x,
        rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (fun j => xor (x j) (mask j)) =
          if reply = (fun _ => false) then
            ψ (Steane.replaceBits e x ((bitsEquiv _) ((gadgetTerminalLayer v).pullback
              ((bitsEquiv _).symm (x ∘ e))))) else 0 := by
  intro A msg e
  let E := gadgetTerminalEval v place
  have hRows : E.circ.flatten.length ≤ R.bounds.gates :=
    (gadgetTerminalCircuit_gateCount v place).trans_le hGates
  obtain ⟨mask,hMask,hRun⟩ := R.rawResponse_literal_eval_xor M E le_rfl hRows hDecoder hBounds reply
  refine ⟨mask,hMask,?_⟩
  intro ψ hClean x
  have h := hRun ψ hClean x
  have hE : (Fin.castLEEmb (le_rfl : E.N ≤ R.bounds.data)).trans (R.core A) = R.core A := by
    apply Function.Embedding.ext
    intro i
    rfl
  have hDesired : desiredReport (reports := R.bounds.reports) E.outW (x ∘ R.core A) = (fun _ => false) := rfl
  unfold SharedPipelinePlacement.evalCircuitBranch at h
  erw [hE,hDesired] at h
  change rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (fun j => xor (x j) (mask j)) =
    (if (fun _ => false) = reply then runLayered (Steane.embedCircuit (R.core A) (gadgetTerminalCircuit v place)) ψ x else 0) at h
  rw [h]
  by_cases hReply : reply = (fun _ => false)
  · rw [if_pos hReply,if_pos hReply.symm,gadgetTerminalCircuit_embed]
    exact gadgetTerminalCircuit_run v e ψ x
  · rw [if_neg hReply,if_neg (fun he => hReply he.symm)]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_VerifierReplayAt


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Replay a slice of the actual clipped transcript at a supplied
chronological address. This is used for the target CCZ subroutine, whose
start depends on the current literal compiled instruction. -/
theorem verifierReplayTranscriptAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) x tape (tr : List (Str × Str)) (start horizon : ℕ) (seed context : Str),
      f (tup [V.view x tape tr,unary start,unary horizon,seed,context]) =
        tup (verifierReplayTranscript start horizon seed context (V.msgBound x) tr) := by
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨raw,hRaw,hr⟩ := verifierClippedReply_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨minimum,hMinimum,hm⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (argument 0) (argument 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let cell (j : Fin 5) := field j ∘ pair 0
  have hAt (j : Fin 5) : PolyTimeComputable (cell j) := (hField j).comp (hPair 0)
  let offset (w : Str) := cell 1 w ++ pair 1 w
  have hOffset : PolyTimeComputable offset := (hAt 1).append (hPair 1)
  let reply (w : Str) := raw (tup [cell 0 w,offset w])
  have hReply : PolyTimeComputable reply := hRaw.comp ((hAt 0).tup2 hOffset)
  let fields := [cell 4,pair 1,reply]
  let emit (w : Str) := selfDelim (tup (fields.map fun f => f w))
  have hEmit : PolyTimeComputable emit := by
    apply StringTransducers.selfDelim_polytime.comp
    apply tuple_polytime fields
    intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hAt 4
    · exact hPair 1
    · exact hReply
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let relative (w : Str) := subtract (tup [count (field 0 w),field 1 w])
  have hRelative : PolyTimeComputable relative := hSubtract.comp ((hCount.comp (hField 0)).tup2 (hField 1))
  let number (w : Str) := minimum (tup [relative w,field 2 w])
  have hNumber : PolyTimeComputable number := hMinimum.comp (hRelative.tup2 (hField 2))
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => selfDelim (field 3 w) ++ loop (tup [w,number w]),
    (StringTransducers.selfDelim_polytime.comp (hField 3)).append (hLoop.comp (hIdentity.tup2 hNumber)),?_⟩
  intro V x tape tr start horizon seed context
  let view := V.view x tape tr
  let a : Fin 5 → Str := ![view,unary start,unary horizon,seed,context]
  let w := tup (List.ofFn a)
  let completed := min (tr.length-start) horizon
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hRelative' : relative w = unary (tr.length-start) := by
    change subtract (tup [count (field 0 w),field 1 w]) = _
    rw [show field 0 w = view from hA 0,show count view = unary tr.length from hc V x tape tr,hA 1]
    exact hs ![tr.length,start]
  have hNumber' : number w = unary completed := by
    change minimum (tup [relative w,field 2 w]) = _
    rw [hRelative',show field 2 w = unary horizon from hA 2]
    have h := hm ![tr.length-start,horizon]
    change minimum (tup [unary (tr.length-start),unary horizon]) = unary (if tr.length-start < horizon then tr.length-start else horizon) at h
    rw [h]
    by_cases h : tr.length-start < horizon
    · simp [h,completed,Nat.min_eq_left h.le]
    · simp [h,completed,Nat.min_eq_right (Nat.le_of_not_gt h)]
  have hEmit' (i : ℕ) (hI : i ∈ List.range completed) : emit (tup [w,unary i]) =
      selfDelim (verifierReplayRecord context i ((((tr[start+i]?).map Prod.snd).getD []).take (V.msgBound x))) := by
    let p := tup [w,unary i]
    have hHead : pair 0 p = w := hP 0 ![w,unary i]
    have hIndex : pair 1 p = unary i := hP 1 ![w,unary i]
    have hAt' (j : Fin 5) : cell j p = a j := (congrArg (field j) hHead).trans (hA j)
    have hAbs : offset p = unary (start+i) := by
      change cell 1 p ++ pair 1 p = _
      rw [hAt' 1,hIndex]
      exact (List.replicate_add start i true).symm
    have hlt : start+i < tr.length := by
      have hi := (List.mem_range.mp hI).trans_le (Nat.min_le_left (tr.length-start) horizon)
      omega
    have hReply' : reply p = tr[start+i].2.take (V.msgBound x) := by
      change raw (tup [cell 0 p,offset p]) = _
      rw [show cell 0 p = view from hAt' 0,hAbs]
      exact hr V x tape tr ⟨start+i,hlt⟩
    change selfDelim (tup [cell 4 p,pair 1 p,reply p]) = _
    rw [hAt' 4,hIndex,hReply',List.getElem?_eq_getElem hlt,Option.map_some,Option.getD_some]
    rfl
  change selfDelim (field 3 w) ++ loop (tup [w,number w]) = _
  rw [show field 3 w = seed from hA 3,hNumber',hl,List.flatMap_congr hEmit']
  simp only [verifierReplayTranscript,tup,List.flatMap_cons,List.flatMap_map]
  rfl

end QSampVerif

end


