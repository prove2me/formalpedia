-- Prove2me | Definitions.hex_6c.hex_f3.Def_CVQC_Protocol_d5478aff05
-- name    : CVQC_Protocol_d5478aff05
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:00:35.544748+00:00
-- url     : https://prove2.me/theorems/6cf32c09-78f0-51ef-a59b-568bdc6d7ac6
-- title:
--   Root pads and packet-key lookup on the native preparation roster
-- statement:
--   - **Root Pads.** The initial private packet-key table for one successfully prepared resource. Each packet keeps the original root or selected leaf's physical coordinate order.
--   - **Gadget Terminal Packet Keys.** Apply the terminal decoration to both original bare-gadget members, preserving the packet order of the accepted first-leaf bank.
--   - **Roster Key Lookup.** Initial native packet keys at the accepted preparation handoff. A gadget has already received the two terminal lower-track CNOTs.
--   - **Current Packet Keys.** An original preparation address identifies a particular terminal packet of a complete small tree or a selected leaf of a large tree.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeRootPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeRootPads.lean), [Lem_QSampVerif_ProtocolGadgetTerminalPacketKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGadgetTerminalPacketKeys.lean), [Lem_QSampVerif_ProtocolNativeRosterKeyLookup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeRosterKeyLookup.lean), [Lem_QSampVerif_ProtocolNativeCurrentPacketKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeCurrentPacketKeys.lean), [Lem_QSampVerif_ProtocolNativePlacedPacketKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePlacedPacketKeys.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeRootPads.lean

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

import Definitions.hex_b5.hex_45.Def_CVQC_Cryptography_ac11a7d919
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_2a.hex_73.Def_CVQC_QuantumCircuits_adf97e4abc
import Definitions.hex_ce.hex_33.Def_CVQC_CCZ_826aa7c2f6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeRootPads


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation TriorthogonalCCZ

/-- The initial private packet-key table for one successfully prepared
resource. Each packet keeps the original root or selected leaf's physical
coordinate order. For a CCZ leaf the replay height is zero. -/
theorem nativePreparationRunPacketKeys_polytime (kind : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ v (bank : List (Str × List Str)) first height,
        first+4^height ≤ bank.length →
        (∀ leaf ∈ bank, kind.resourceRows v ≤ leaf.2.length) →
        (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
        f (tup [unary (3*7^v),unary first,unary (4^height),distillationKeyRecords bank]) =
          nativePacketKeys (distillationReplayPacketKey (kind.distillationOrientation v) bank first height) := by
  obtain ⟨one,hOne,h⟩ := nativeDistillationPacketKeys_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let code (block : Fin kind.logicalWires) := StringTransducers.rewriteBits (unary block.val) [] (fun _ => [])
  let basis (block : Fin kind.logicalWires) := StringTransducers.rewriteBits
    [kind.distillationBlockOrientation block] [] (fun _ => [])
  let fs (block : Fin kind.logicalWires) := [field 0,field 1,field 2,code block,field 3,basis block]
  let packet (block : Fin kind.logicalWires) (w : Str) := one (tup ((fs block).map fun f => f w))
  have hPacket (block : Fin kind.logicalWires) : PolyTimeComputable (packet block) := by
    apply hOne.comp
    apply tuple_polytime (fs block)
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact StringTransducers.rewriteBits_polytime ..
    · exact hField 3
    · exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup ((List.ofFn packet).map fun f => f w),tuple_polytime (List.ofFn packet) ?_,?_⟩
  · intro f hf
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hf
    exact hPacket b
  intro v bank first height hFit hWidths hDigits
  let a : Fin 4 → Str := ![unary (3*7^v),unary first,unary (4^height),distillationKeyRecords bank]
  let w := tup (List.ofFn a)
  have hA (i : Fin 4) : field i w = a i := hF i a
  have hAt (block : Fin kind.logicalWires) : packet block w =
      nativePacketKey (distillationReplayPacketKey (kind.distillationOrientation v) bank first height block) := by
    have hCode : code block w = unary block.val := by simp [code,StringTransducers.rewriteBits]
    have hBasis : basis block w = [kind.distillationBlockOrientation block] := by simp [basis,StringTransducers.rewriteBits]
    change one (tup [field 0 w,field 1 w,field 2 w,code block w,field 3 w,basis block w]) = _
    rw [hA,hA,hA,hA,hCode,hBasis]
    apply h _ _ _ _ _ _ hFit hWidths hDigits
    intro j
    simp only [PreparationTreeKind.distillationOrientation,Equiv.symm_apply_apply]
  change tup ((List.ofFn packet).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]
  rfl

namespace PreparationLeafPlacement

/-- Link the root-key program to the terminal records emitted by the
precise accepted preparation run. The first offset selects an original
leaf or subtree in that run. -/
theorem rootPacketKeysFromRecords_polytime (kind : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
        (L : PreparationLeafPlacement kind v base ambient sourceRounds plans) (keys : List Str) first height,
        first+4^height ≤ L.selected.length →
        (∀ j : Fin L.selected.length,
          mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0+kind.resourceRows v ≤ keys.length) →
        (∀ w ∈ keys, w.length ≤ 2) →
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let bank := preparationSelectedRunBank kind v base L.first copies keys L.selected
        f (tup [unary (3*7^v),unary first,unary (4^height),tup bank]) =
          nativePacketKeys (distillationReplayPacketKey (kind.distillationOrientation v) (L.distillationBank keys) first height) := by
  obtain ⟨f,hf,h⟩ := nativePreparationRunPacketKeys_polytime kind
  refine ⟨f,hf,?_⟩
  intro v base ambient sourceRounds plans L keys first height hFit hWidths hDigits copies bank
  rw [← show distillationKeyRecords (L.distillationBank keys) = tup bank from L.distillationBank_encode keys]
  exact h v (L.distillationBank keys) first height (by simpa using hFit)
    (L.distillationBank_enough keys hWidths) (L.distillationBank_digits keys hDigits)

end PreparationLeafPlacement

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGadgetTerminalPacketKeys


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

namespace QSampVerif

open QAlgorithms.Complexity TrapCode GardenHose CCZInjection TriorthogonalCCZ PauliBinary HonestSourceEval Distillation

private def cvqcPrivate2_terminalGadgetPacketGate (member : Bool) : Fin 2 ↪ Fin 32 :=
  if member then useAddressPair 29 31 (by decide) else useAddressPair 13 15 (by decide)

private def cvqcPrivate2_terminalGadgetPacketWord : List (Fin 2 ↪ Fin 32) :=
  [cvqcPrivate2_terminalGadgetPacketGate false,cvqcPrivate2_terminalGadgetPacketGate true]

/-- Apply the terminal decoration to both original bare-gadget members,
preserving the packet order of the accepted first-leaf bank. -/
noncomputable def gadgetTerminalPacketKeys {v : ℕ} (keys : RegisterKeys v 32) : RegisterKeys v 32 :=
  runAddressedCnotKeys id cvqcPrivate2_terminalGadgetPacketWord keys

private theorem cvqcPrivate2_nativeRegisterCNOTKey_ite {v roles : ℕ} (select : Fin 2 ↪ Fin roles)
    (keys : RegisterKeys v roles) (r : Fin roles) :
    registerCNOTKeys select keys r =
      if r = select 0 then (cnotPadUpdate (keys (select 0)) (keys (select 1))).1
      else if r = select 1 then (cnotPadUpdate (keys (select 0)) (keys (select 1))).2 else keys r := by
  by_cases h0 : r = select 0
  · subst r
    rw [if_pos rfl,nativeRegisterCNOTKey_control]
    rfl
  · by_cases h1 : r = select 1
    · subst r
      rw [if_neg h0,if_pos rfl,nativeRegisterCNOTKey_target]
      rfl
    · rw [if_neg h0,if_neg h1,nativeRegisterCNOTKey_other select keys r h0 h1]

private theorem cvqcPrivate2_gadgetTerminalPacketKeys_at {v : ℕ} (keys : RegisterKeys v 32) (r : Fin 32) :
    gadgetTerminalPacketKeys keys r =
      if r = 13 then (cnotPadUpdate (keys 13) (keys 15)).1
      else if r = 15 then (cnotPadUpdate (keys 13) (keys 15)).2
      else if r = 29 then (cnotPadUpdate (keys 29) (keys 31)).1
      else if r = 31 then (cnotPadUpdate (keys 29) (keys 31)).2
      else keys r := by
  let a := useAddressPair (13 : Fin 32) 15 (by decide)
  let b := useAddressPair (29 : Fin 32) 31 (by decide)
  change registerCNOTKeys b (registerCNOTKeys a keys) r = _
  rw [cvqcPrivate2_nativeRegisterCNOTKey_ite,cvqcPrivate2_nativeRegisterCNOTKey_ite,cvqcPrivate2_nativeRegisterCNOTKey_ite,cvqcPrivate2_nativeRegisterCNOTKey_ite]
  have ha0 : a 0 = 13 := rfl
  have ha1 : a 1 = 15 := rfl
  have hb0 : b 0 = 29 := rfl
  have hb1 : b 1 = 31 := rfl
  rw [ha0,ha1,hb0,hb1]
  fin_cases r <;> rfl

def flattenGadgetPacketKeys {v : ℕ} (keys : RegisterKeys v 32) :
    (Fin (PreparationTreeKind.cnotPair.resourceRows v) → ZMod 2) ×
      (Fin (PreparationTreeKind.cnotPair.resourceRows v) → ZMod 2) :=
  let E : Fin 32 × Fin (3*7^v) ≃ Fin (PreparationTreeKind.cnotPair.resourceRows v) := finProdFinEquiv
  (fun i => flatTrapReport (keys (E.symm i).1).x (E.symm i).2,
   fun i => flatTrapReport (keys (E.symm i).1).z (E.symm i).2)

theorem gadgetTerminalPacketKeys_flat {v : ℕ} (keys : RegisterKeys v 32) :
    flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys) =
      (gadgetTerminalLayer v).padUpdate (flattenGadgetPacketKeys keys) := by
  let p := flattenGadgetPacketKeys keys
  have hFlat (table : RegisterKeys v 32) (e : GadgetEndpoint 2) (j : Fin (3*7^v)) :
      (flattenGadgetPacketKeys table).1 (gadgetTerminalLayout v (e,j)) =
        flatTrapReport (table (PreparationTreeKind.cnotGadgetEndpoints e)).x j ∧
      (flattenGadgetPacketKeys table).2 (gadgetTerminalLayout v (e,j)) =
        flatTrapReport (table (PreparationTreeKind.cnotGadgetEndpoints e)).z j := by
    let E : Fin 32 × Fin (3*7^v) ≃ Fin (PreparationTreeKind.cnotPair.resourceRows v) := finProdFinEquiv
    have h : gadgetTerminalLayout v (e,j) = E (PreparationTreeKind.cnotGadgetEndpoints e,j) := rfl
    rw [h]
    change flatTrapReport (table (E.symm (E (PreparationTreeKind.cnotGadgetEndpoints e,j))).1).x
      (E.symm (E (PreparationTreeKind.cnotGadgetEndpoints e,j))).2 = _ ∧
      flatTrapReport (table (E.symm (E (PreparationTreeKind.cnotGadgetEndpoints e,j))).1).z
        (E.symm (E (PreparationTreeKind.cnotGadgetEndpoints e,j))).2 = _
    rw [Equiv.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  have h13 : PreparationTreeKind.cnotGadgetEndpoints ((false,true,true,0),1) = 13 := by decide
  have h15 : PreparationTreeKind.cnotGadgetEndpoints ((false,true,true,1),1) = 15 := by decide
  have h29 : PreparationTreeKind.cnotGadgetEndpoints ((true,true,true,0),1) = 29 := by decide
  have h31 : PreparationTreeKind.cnotGadgetEndpoints ((true,true,true,1),1) = 31 := by decide
  have hAt (e : GadgetEndpoint 2) (j : Fin (3*7^v)) :
      (flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys)).1 (gadgetTerminalLayout v (e,j)) =
        ((gadgetTerminalLayer v).padUpdate p).1 (gadgetTerminalLayout v (e,j)) ∧
      (flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys)).2 (gadgetTerminalLayout v (e,j)) =
        ((gadgetTerminalLayer v).padUpdate p).2 (gadgetTerminalLayout v (e,j)) := by
    obtain ⟨⟨member,input,lower,port⟩,side⟩ := e
    obtain ⟨hx,hz⟩ := gadgetTerminal_pad_at v p member input lower port side j
    rw [(hFlat _ _ _).1,(hFlat _ _ _).2,hx,hz,
      show p.1 _ = _ from (hFlat keys ((member,input,lower,port),side) j).1,
      show p.1 _ = _ from (hFlat keys ((member,input,lower,0),side) j).1,
      show p.2 _ = _ from (hFlat keys ((member,input,lower,port),side) j).2,
      show p.2 _ = _ from (hFlat keys ((member,input,lower,1),side) j).2,cvqcPrivate2_gadgetTerminalPacketKeys_at]
    cases member <;> cases input <;> cases lower <;> fin_cases port <;> fin_cases side <;>
      simp (config := {decide := true}) [cnotPadUpdate,flatTrapReport,h13,h15,h29,h31]
  apply Prod.ext
  · funext i
    obtain ⟨⟨e,j⟩,rfl⟩ := (gadgetTerminalLayout v).surjective i
    exact (hAt e j).1
  · funext i
    obtain ⟨⟨e,j⟩,rfl⟩ := (gadgetTerminalLayout v).surjective i
    exact (hAt e j).2

/-- Decode the native gadget's private root pads from its accepted
terminal records and include the exact final lower-track gate update. -/
theorem nativeGadgetTerminalPacketKeys_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (bank : List (Str × List Str)) first height,
      first+4^height ≤ bank.length →
      (∀ leaf ∈ bank, PreparationTreeKind.cnotPair.resourceRows v ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      f (tup [unary (3*7^v),unary first,unary (4^height),distillationKeyRecords bank]) =
        nativePacketKeys (gadgetTerminalPacketKeys
          (distillationReplayPacketKey (PreparationTreeKind.cnotPair.distillationOrientation v) bank first height)) := by
  obtain ⟨initial,hInitial,hi⟩ := nativePreparationRunPacketKeys_polytime .cnotPair
  obtain ⟨update,hUpdate,hu⟩ := nativePacketCNOTWordKeys_polytime cvqcPrivate2_terminalGadgetPacketWord
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (0 : Fin 4)
  refine ⟨fun w => update (tup [width w,initial w]),hUpdate.comp (hWidth.tup2 hInitial),?_⟩
  intro v bank first height hFit hWidth' hDigits
  let a : Fin 4 → Str := ![unary (3*7^v),unary first,unary (4^height),distillationKeyRecords bank]
  let w := tup (List.ofFn a)
  change update (tup [width w,initial w]) = _
  rw [show width w = unary (3*7^v) from hw a,show initial w = _ from hi v bank first height hFit hWidth' hDigits]
  exact hu _

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeRosterKeyLookup


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity TrapCode Distillation HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- Initial native packet keys at the accepted preparation handoff. A
gadget has already received the two terminal lower-track CNOTs. -/
noncomputable def nativePreparedPacketKeys (kind : PreparationTreeKind) (v : ℕ)
    (bank : List (Str × List Str)) (first height : ℕ) : RegisterKeys v kind.logicalWires :=
  match kind with
  | .cnotPair => gadgetTerminalPacketKeys
      (distillationReplayPacketKey (PreparationTreeKind.cnotPair.distillationOrientation v) bank first height)
  | .zero => distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v) bank first height
  | .plus => distillationReplayPacketKey (PreparationTreeKind.plus.distillationOrientation v) bank first height
  | .hadamard => distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v) bank first height
  | .ccz => distillationReplayPacketKey (PreparationTreeKind.ccz.distillationOrientation v) bank first height

private theorem cvqcPrivate3_nativePreparedPacketKeys_polytime (kind : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ v (bank : List (Str × List Str)) first height,
        first+4^height ≤ bank.length →
        (∀ leaf ∈ bank, kind.resourceRows v ≤ leaf.2.length) →
        (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
        f (tup [unary (3*7^v),unary first,unary (4^height),distillationKeyRecords bank]) =
          nativePacketKeys (nativePreparedPacketKeys kind v bank first height) := by
  cases kind
  · exact nativePreparationRunPacketKeys_polytime .zero
  · exact nativePreparationRunPacketKeys_polytime .plus
  · exact nativePreparationRunPacketKeys_polytime .hadamard
  · exact nativeGadgetTerminalPacketKeys_polytime
  · exact nativePreparationRunPacketKeys_polytime .ccz

private theorem cvqcPrivate3_nativeRosterPacketKeyForKind_polytime (kind : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ v (roster : List Str) (bank : List (Str × List Str)) first height
        (job : Fin roster.length) (row : Fin kind.logicalWires),
        roster[job] = distillationKeyRecords bank → first+4^height ≤ bank.length →
        (∀ leaf ∈ bank, kind.resourceRows v ≤ leaf.2.length) →
        (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
        f (tup [unary (3*7^v),unary first,unary (4^height),unary job.val,unary row.val,tup roster]) =
          nativePacketKey (nativePreparedPacketKeys kind v bank first height row) := by
  obtain ⟨keys,hKeys,hk⟩ := cvqcPrivate3_nativePreparedPacketKeys_polytime kind
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let bank (w : Str) := lookup (tup [field 3 w,field 5 w])
  have hBank : PolyTimeComputable bank := hLookup.comp ((hField 3).tup2 (hField 5))
  let args (w : Str) := tup [field 0 w,field 1 w,field 2 w,bank w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,field 2,bank]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hBank
  refine ⟨fun w => lookup (tup [field 4 w,keys (args w)]),hLookup.comp ((hField 4).tup2 (hKeys.comp hArgs)),?_⟩
  intro v roster leaves first height job row hJob hFit hWidths hDigits
  let cells : Fin 6 → Str := ![unary (3*7^v),unary first,unary (4^height),unary job.val,unary row.val,tup roster]
  let w := tup (List.ofFn cells)
  have hA (j : Fin 6) : field j w = cells j := hF j cells
  have hBank' : bank w = distillationKeyRecords leaves := by
    change lookup (tup [field 3 w,field 5 w]) = _
    rw [show field 3 w = unary job.val from hA 3,show field 5 w = tup roster from hA 5,hl _ _ job.isLt]
    exact hJob
  have hArgs' : args w = tup [unary (3*7^v),unary first,unary (4^height),distillationKeyRecords leaves] := by
    change tup [field 0 w,field 1 w,field 2 w,bank w] = _
    rw [hA,hA,hA,hBank']
    rfl
  let output := List.ofFn fun r => nativePacketKey (nativePreparedPacketKeys kind v leaves first height r)
  have hKeys' : keys (args w) = tup output := (congrArg keys hArgs').trans (hk v leaves first height hFit hWidths hDigits)
  have hRow : row.val < output.length := by simp [output]
  change lookup (tup [field 4 w,keys (args w)]) = _
  rw [show field 4 w = unary row.val from hA 4,hKeys',hl _ _ hRow]
  exact List.getElem_ofFn _

/-- Recover the exact original key for an addressed roster packet. The
same job and packet ordinal used to place the command select its masks. -/
theorem nativeRosterPacketKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (kind : PreparationTreeKind) v (roster : List Str) (bank : List (Str × List Str)) first height
      (job : Fin roster.length) (row : Fin kind.logicalWires),
      roster[job] = distillationKeyRecords bank → first+4^height ≤ bank.length →
      (∀ leaf ∈ bank, kind.resourceRows v ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      f (tup [kind.code,tup [unary (3*7^v),unary first,unary (4^height),unary job.val,unary row.val,tup roster]]) =
        nativePacketKey (nativePreparedPacketKeys kind v bank first height row) := by
  choose onKind hKind hK using cvqcPrivate3_nativeRosterPacketKeyForKind_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let tags : Fin 5 → PreparationTreeKind := ![.zero,.plus,.hadamard,.cnotPair,.ccz]
  let index (kind : PreparationTreeKind) : Fin 5 :=
    match kind with | .zero => 0 | .plus => 1 | .hadamard => 2 | .cnotPair => 3 | .ccz => 4
  let toIndex (w : Str) := unary (4*(w.getD 0 false).toNat+2*(w.getD 1 false).toNat+(w.getD 2 false).toNat)
  obtain ⟨select,hSelect,hs⟩ := FiniteStateReadout.bounded_polytime 3 toIndex
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let options (w : Str) := tup (List.ofFn fun k => onKind (tags k) (field 1 w))
  have hOptions : PolyTimeComputable options := by
    have h := tuple_polytime (List.ofFn (fun k => onKind (tags k) ∘ field 1)) (fun f hf => by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf
      exact (hKind (tags k)).comp (hField 1))
    simpa only [options,List.map_ofFn,Function.comp_def] using h
  refine ⟨fun w => lookup (tup [select (field 0 w),options w]),hLookup.comp ((hSelect.comp (hField 0)).tup2 hOptions),?_⟩
  intro kind v roster leaves first height job row hJob hFit hWidths hDigits
  let payload := tup [unary (3*7^v),unary first,unary (4^height),unary job.val,unary row.val,tup roster]
  let w := tup [kind.code,payload]
  let choices := List.ofFn fun k => onKind (tags k) payload
  have h0 : field 0 w = kind.code := hF 0 ![kind.code,payload]
  have h1 : field 1 w = payload := hF 1 ![kind.code,payload]
  have hSelect' : select (field 0 w) = unary (index kind).val := by
    rw [h0,hs _ (by cases kind <;> decide)]
    cases kind <;> rfl
  have hChoices : options w = tup choices := by
    change tup (List.ofFn fun k => onKind (tags k) (field 1 w)) = _
    rw [h1]
  have hKindAt : tags (index kind) = kind := by cases kind <;> rfl
  have hIn : (index kind).val < choices.length := by simp [choices]
  change lookup (tup [select (field 0 w),options w]) = _
  rw [hSelect',hChoices,hl _ _ hIn]
  simp only [choices,List.getElem_ofFn,hKindAt]
  exact hK kind v roster leaves first height job row hJob hFit hWidths hDigits

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeCurrentPacketKeys


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms.Complexity TrapCode Distillation HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- An original preparation address identifies a particular terminal packet
of a complete small tree or a selected leaf of a large tree. -/
structure NativeRosterKeyOrigin (v : ℕ) (roster : List Str) where
  kind : PreparationTreeKind
  bank : List (Str × List Str)
  first : ℕ
  height : ℕ
  job : Fin roster.length
  row : Fin kind.logicalWires
  jobRecord : roster[job] = distillationKeyRecords bank
  fits : first + 4^height ≤ bank.length
  rows : ∀ leaf ∈ bank, kind.resourceRows v ≤ leaf.2.length
  digits : ∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2

def NativeRosterKeyOrigin.code {v : ℕ} {roster : List Str} (o : NativeRosterKeyOrigin v roster) : Str :=
  tup [o.kind.code,unary o.first,unary (4^o.height),unary o.job.val,unary o.row.val]

noncomputable def NativeRosterKeyOrigin.initial {v : ℕ} {roster : List Str}
    (o : NativeRosterKeyOrigin v roster) : Str :=
  nativePacketKey (nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row)

private theorem cvqcPrivate4_nativePacketInitialKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} {roster : List Str} (o : NativeRosterKeyOrigin v roster),
      f (tup [unary (3*7^v),tup roster,o.code]) = o.initial := by
  obtain ⟨read,hRead,hReadAt⟩ := nativeRosterPacketKey_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose spec hSpec hS using (fun j : Fin 5 => tupField_polytime j)
  let item (j : Fin 5) := spec j ∘ field 2
  have hItem (j : Fin 5) : PolyTimeComputable (item j) := (hSpec j).comp (hField 2)
  let fields := [field 0,item 1,item 2,item 3,item 4,field 1]
  let args (w : Str) := tup (fields.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime fields
    intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hItem 1
    · exact hItem 2
    · exact hItem 3
    · exact hItem 4
    · exact hField 1
  refine ⟨fun w => read (tup [item 0 w,args w]),hRead.comp ((hItem 0).tup2 hArgs),?_⟩
  intro v roster o
  let a : Fin 3 → Str := ![unary (3*7^v),tup roster,o.code]
  let w := tup (List.ofFn a)
  let b : Fin 5 → Str := ![o.kind.code,unary o.first,unary (4^o.height),unary o.job.val,unary o.row.val]
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hI (j : Fin 5) : item j w = b j :=
    (congrArg (spec j) (hA 2)).trans (hS j b)
  change read (tup [item 0 w,tup [field 0 w,item 1 w,item 2 w,item 3 w,item 4 w,field 1 w]]) = _
  rw [hI,hI,hI,hI,hI,hA,hA]
  exact hReadAt o.kind v roster o.bank o.first o.height o.job o.row o.jobRecord o.fits o.rows o.digits

/-- Recover the actual live keys at the physical row addresses of a native
group, using the accepted preparation record at every as-yet unwritten row. -/
theorem nativeCurrentPacketKeys_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} {roster : List Str} (origins : Fin roles → NativeRosterKeyOrigin v roster)
      (indices : Fin roles → ℕ) (store : List Str), (∀ r, indices r < store.length) →
      f (tup [unary (3*7^v),tup roster,tup (List.ofFn fun r => (origins r).code),
        tup (List.ofFn fun r => unary (indices r)),tup store]) =
        tup (List.ofFn fun r => if (store[indices r]?.getD []).isEmpty
          then (origins r).initial else store[indices r]?.getD []) := by
  obtain ⟨initial,hInitial,hInitialAt⟩ := cvqcPrivate4_nativePacketInitialKey_polytime
  obtain ⟨read,hRead,hReadAt⟩ := nativePadStoreRead_polytime roles
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose row hRow hR using (fun r : Fin roles => tupField_polytime r)
  let fallback (r : Fin roles) (w : Str) := initial (tup [field 0 w,field 1 w,row r (field 2 w)])
  have hFallback (r : Fin roles) : PolyTimeComputable (fallback r) := by
    apply hInitial.comp
    apply tuple_polytime [field 0,field 1,row r ∘ field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact (hRow r).comp (hField 2)
  let all (w : Str) := tup (List.ofFn fun r => fallback r w)
  have hAll : PolyTimeComputable all := by
    have h := tuple_polytime (List.ofFn fallback) (fun f hf => by
      obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
      exact hFallback r)
    simpa only [all,List.map_ofFn,Function.comp_def] using h
  refine ⟨fun w => read (tup [field 3 w,all w,field 4 w]),hRead.comp (tuple_polytime [field 3,all,field 4] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 3
    · exact hAll
    · exact hField 4
  intro v roster origins indices store hFit
  let o := tup (List.ofFn fun r => (origins r).code)
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,o,tup (List.ofFn fun r => unary (indices r)),tup store]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hV (r : Fin roles) : fallback r w = (origins r).initial := by
    have hI : row r (field 2 w) = (origins r).code :=
      (congrArg (row r) (hA 2)).trans (hR r (fun j => (origins j).code))
    change initial (tup [field 0 w,field 1 w,row r (field 2 w)]) = _
    rw [hA,hA,hI]
    exact hInitialAt (origins r)
  have hAll' : all w = tup (List.ofFn fun r => (origins r).initial) := by
    simp only [all,hV]
  change read (tup [field 3 w,all w,field 4 w]) = _
  rw [hA,hAll',hA]
  exact hReadAt indices (fun r => (origins r).initial) store hFit

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePlacedPacketKeys


set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The physical key store uses the first actual wire from each placed
packet row. The same row table is passed to the native evaluator. -/
def packetKeyAddress {roles n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient)
    (width : 0 < n) (r : Fin roles) : ℕ := (place (r,⟨0,width⟩)).val

theorem packetKeyAddress_injective {roles n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) (width : 0 < n) :
    Function.Injective (packetKeyAddress place width) := by
  intro i j h
  exact congrArg Prod.fst (place.injective (Fin.ext h))

theorem packetKeyAddresses_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) (width : 0 < n),
      f (packetRows place) = tup (List.ofFn fun r => unary (packetKeyAddress place width r)) := by
  choose row hRow hr using (fun r : Fin roles => tupField_polytime r)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let addr (r : Fin roles) (w : Str) := lookup (tup [zero w,row r w])
  have hAddr (r : Fin roles) : PolyTimeComputable (addr r) := hLookup.comp (hZero.tup2 (hRow r))
  refine ⟨fun w => tup ((List.ofFn addr).map fun f => f w),tuple_polytime (List.ofFn addr) ?_,?_⟩
  · intro f hf'
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf'
    exact hAddr r
  intro n ambient p width
  let w := packetRows p
  let rowAt (r : Fin roles) := List.ofFn fun j : Fin n => p (r,j)
  have hAt (r : Fin roles) : addr r w = unary (packetKeyAddress p width r) := by
    have hRow' : row r w = wireList (rowAt r) := hr r (fun j => wireList (rowAt j))
    have hZero' : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
    change lookup (tup [zero w,row r w]) = _
    rw [hZero',hRow']
    change lookup (tup [unary 0,tup ((rowAt r).map fun x => unary x.val)]) = _
    rw [hl _ _ (by simpa [rowAt] using width),List.getElem_map,List.getElem_ofFn]
    rfl
  change tup ((List.ofFn addr).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]

/-- Read the masks for a placed packet chart, using its original accepted
records when no prior round has updated a physical packet. -/
theorem nativePlacedCurrentKeys_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (origins : Fin roles → NativeRosterKeyOrigin v roster)
      (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (store : List Str), store.length = ambient →
      let first := packetKeyAddress place (by positivity)
      f (tup [unary (3*7^v),tup roster,tup (List.ofFn fun r => (origins r).code),packetRows place,tup store]) =
        tup (List.ofFn fun r => if (store[first r]?.getD []).isEmpty
          then (origins r).initial else store[first r]?.getD []) := by
  obtain ⟨indices,hIndices,hi⟩ := packetKeyAddresses_polytime roles
  obtain ⟨read,hRead,hr⟩ := nativeCurrentPacketKeys_polytime roles
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let addr := indices ∘ field 3
  have hAddr : PolyTimeComputable addr := hIndices.comp (hField 3)
  refine ⟨fun w => read (tup [field 0 w,field 1 w,field 2 w,addr w,field 4 w]),
    hRead.comp (tuple_polytime [field 0,field 1,field 2,addr,field 4] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hAddr
    · exact hField 4
  intro v ambient roster origins place store hLen first
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,tup (List.ofFn fun r => (origins r).code),packetRows place,tup store]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hAddr' : addr w = tup (List.ofFn fun r => unary (first r)) :=
    (congrArg indices (hA 3)).trans (hi place (by positivity))
  change read (tup [field 0 w,field 1 w,field 2 w,addr w,field 4 w]) = _
  rw [hA,hA,hA,hA,hAddr']
  exact hr origins first store (by
    intro r
    rw [hLen]
    exact (place (r,⟨0,by positivity⟩)).isLt)

end QSampVerif.TriorthogonalCCZ

end


