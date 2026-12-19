-- Prove2me | Definitions.hex_62.hex_fc.Def_CVQC_CCZ_dc498d2dcb
-- name    : CVQC_CCZ_dc498d2dcb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:22:09.590529+00:00
-- url     : https://prove2.me/theorems/62fc0cab-3a7c-5397-bed6-2c241b05bffb
-- title:
--   Placed CCZ inputs, fresh packets, and pad agreement
-- statement:
--   The native placed syndrome and node-output models specify the packet coordinates used during replay. The proofs identify the fresh packets and verify pad agreement on the literal root scope and its effective use.
--
--   [Lem_QSampVerif_CCZNativePlacedUseSyndromeInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedUseSyndromeInput.lean), [Lem_QSampVerif_CCZNativeLocalUseBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLocalUseBank.lean), [Lem_QSampVerif_CCZNativePlacedNodeOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedNodeOutput.lean), [Lem_QSampVerif_CCZNativeLocalWorkingChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLocalWorkingChart.lean), [Lem_QSampVerif_CCZNativePlacedSyndromeLoad](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedSyndromeLoad.lean), [Lem_QSampVerif_CCZNativePlacedSyndromeReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedSyndromeReference.lean), [Lem_QSampVerif_CCZNativePlacedNodeMemory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedNodeMemory.lean), [Lem_QSampVerif_CCZNativePlacedNodeFresh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedNodeFresh.lean), [Lem_QSampVerif_ProtocolCCZUsePadAgreement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZUsePadAgreement.lean), [Lem_QSampVerif_ProtocolCCZLiteralRootScope](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralRootScope.lean), [Lem_QSampVerif_ProtocolCCZEffectivePadAgreement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZEffectivePadAgreement.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedUseSyndromeInput.lean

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

import Definitions.hex_a8.hex_ff.Def_CVQC_CCZ_a272d04878
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_de.hex_a7.Def_CVQC_QuantumCircuits_13665c1257
import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_4d.hex_5e.Def_CVQC_Cryptography_6de5d7a4e9
import Definitions.hex_80.hex_b2.Def_CVQC_CCZTypedReplay


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedUseSyndromeInput


set_option autoImplicit false
set_option maxRecDepth 4600
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity CCZInjection TrapCode
open scoped BigOperators Classical

private abbrev cvqcPrivate11_BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

private def cvqcPrivate11_outputDataAddress : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv

private theorem cvqcPrivate11_phase_product (a : Qubits 42) :
    (∏ i : Fin 14, PauliBinary.sign (packetBit (transversalQuestions a i 0) *
      packetBit (transversalQuestions a i 1) * packetBit (transversalQuestions a i 2))) =
      PauliBinary.sign (parity (transversalBasis a).1 (transversalBasis a).2.1 (transversalBasis a).2.2) := by
  let f (i : Fin 14) := packetBit (transversalQuestions a i 0) *
    packetBit (transversalQuestions a i 1) * packetBit (transversalQuestions a i 2)
  change (∏ i, PauliBinary.sign (f i)) = PauliBinary.sign (∑ i, f i)
  induction (Finset.univ : Finset (Fin 14)) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty,PauliBinary.sign_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,PauliBinary.sign_add,ih]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

/-- The terminal working triple in the original full bank, in physical
order before the syndrome reads. -/
def useBankOutputSlot (i : Fin 14) (r : Fin 3) : UseBankPacket :=
  useBankWorkingRole (member node i) 10 r

theorem useBankOutputBasis (i : Fin 14) (r : Fin 3) (x : Qubits ambient) :
    (ambientPacketBasis (P.useBankPlace node member i) x).1 (useBankPacketIndex (useBankOutputSlot node member i r)) =
      P.decoderWorkingReport node member 0 x (transversalAddress i r) := by
  funext p
  rw [ambientPacketBasis_used,P.useBankPlace_packet]
  unfold decoderWorkingReport decoderPacketReport
  rw [node.decoderWorkingPackets_zero]
  change packetBit (x (P.place (node.useWorkingBank member i 10 r,finProdFinEquiv p))) = _
  rw [node.useWorkingBank_terminal]
  have h : node.decoderInputPacket member (transversalAddress i r) = .inr (node,CCZNodeAuxPacket.useOutput (member node i) i r) := by
    unfold CCZTreeNode.decoderInputPacket transversalAddress
    simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    change Sum.inr (node,match syndromeSites.symm (syndromeDataSite r i) with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
    rw [show syndromeSites.symm (syndromeDataSite r i) = .inl (r,i) from syndromeSites.symm_apply_apply _]
  rw [h]

/-- Authenticated basis column after an honest invocation, including its
local CCZ phase. The gain carries the original measured and lower tracks. -/
noncomputable def useBankEncodedOutput (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (gain : Fin 14 → cvqcPrivate11_BankBasis v → ℂ) (i : Fin 14) (d : Qubits 3) (a : cvqcPrivate11_BankBasis v) : ℂ :=
  ((∏ r : Fin 3, cipherBasis v π (keys (transversalAddress i r)) (d r)
    (a (useBankPacketIndex (useBankOutputSlot node member i r)))) *
    PauliBinary.sign (packetBit (d 0) * packetBit (d 1) * packetBit (d 2))) * gain i a

/-- Reassemble the local terminal columns as one phased, re-encrypted outer
state in the exact syndrome input chart. No reference coordinates are
summed out when combining the fourteen local amplitudes. -/
theorem useBankEncodedOutput_superposition (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (ψ : Qubits 42 → ℂ) (gain : Fin 14 → cvqcPrivate11_BankBasis v → ℂ) (η : QState ambient) :
    (∑ d : Fin 14 → Qubits 3, ψ (transversalQuestions.symm d) •
      P.useBankProduct node member (fun i => useBankEncodedOutput node member π keys gain i (d i)) η) =
      fun x => encodeRegister v 42 π keys (fun a (_ : Unit) =>
        let p := transversalBasis a
        PauliBinary.sign (parity p.1 p.2.1 p.2.2) * ψ a)
          (P.decoderWorkingReport node member 0 x) () * P.useBankProduct node member gain η x := by
  funext x
  unfold encodeRegister useBankProduct useBankEncodedOutput
  rw [Finset.sum_apply,← Equiv.sum_comp transversalQuestions.symm,Finset.sum_mul]
  simp only [Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d _
  let a := transversalQuestions.symm d
  let cipher (j : Fin 42) := cipherBasis v π (keys j) (a j) (P.decoderWorkingReport node member 0 x j)
  let bank (i : Fin 14) := (ambientPacketBasis (P.useBankPlace node member i) x).1
  have hCipher : (∏ j, cipher j) = ∏ i, ∏ r,
      cipherBasis v π (keys (transversalAddress i r)) (d i r) (bank i (useBankPacketIndex (useBankOutputSlot node member i r))) := by
    rw [← Equiv.prod_comp cvqcPrivate11_outputDataAddress cipher,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro r _
    have hBit : a (transversalAddress i r) = d i r :=
      congrFun (congrFun (Equiv.apply_symm_apply transversalQuestions d) i) r
    change cipherBasis v π (keys (transversalAddress i r)) (a (transversalAddress i r))
      (P.decoderWorkingReport node member 0 x (transversalAddress i r)) = _
    rw [hBit,← P.useBankOutputBasis node member i r x]
  change ψ a * ((∏ i, ((∏ r, cipherBasis v π (keys (transversalAddress i r)) (d i r)
    (bank i (useBankPacketIndex (useBankOutputSlot node member i r)))) *
      PauliBinary.sign (packetBit (d i 0) * packetBit (d i 1) * packetBit (d i 2))) * gain i (bank i)) * η x) =
    ((∏ j, cipher j) * (PauliBinary.sign _ * ψ a)) * ((∏ j, gain j (bank j)) * η x)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,hCipher]
  have hp := cvqcPrivate11_phase_product (transversalQuestions.symm d)
  rw [Equiv.apply_symm_apply] at hp
  rw [hp]
  ac_rfl

/-- Once the three-coordinate local ciphertext laws are supplied, the
actual 140-command product implements the phased outer state on the
literal syndrome data packets for arbitrary coherent outer input. -/
theorem projectNodeUseLayer_syndromeInput (π : Equiv.Perm (Positions v)) (before after : RegisterKeys v 42)
    (raw : Fin 14 → UseBankReports v) (ψ : Qubits 42 → ℂ) (resource gain : Fin 14 → cvqcPrivate11_BankBasis v → ℂ)
    (η : QState ambient) (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x)
    (hLocal : ∀ i d, useBankBranch node member split tracks raw i (useBankEncodedInput π before resource i d) =
      useBankEncodedOutput node member π after gain i d) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    P.projectNodeUseLayer node member split tracks raw
      (fun x => encodeRegister v 42 π before (fun a (_ : Unit) => ψ a) (ambientPacketBasis place x).1 () *
        P.useBankProduct node member resource η x) =
      fun x => encodeRegister v 42 π after (fun a (_ : Unit) =>
        let p := transversalBasis a
        PauliBinary.sign (parity p.1 p.2.1 p.2.2) * ψ a)
          (P.decoderWorkingReport node member 0 x) () * P.useBankProduct node member gain η x := by
  intro place
  rw [P.projectNodeUseLayer_encodedInput node member split tracks π before raw ψ resource η hη]
  simp_rw [hLocal]
  exact P.useBankEncodedOutput_superposition node member π after ψ gain η

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLocalUseBank


set_option autoImplicit false
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity CCZInjection TrapCode Distillation

private def cvqcPrivate12_localBankResolve (i : Fin 14) : UseBankPacket → CCZResolvedUsePacket
  | .inl r => .inl r
  | .inr (.inl (g,s)) => .inr (CCZNodeAuxPacket.useH i g s)
  | .inr (.inr (.inl (g,e))) => .inr (CCZNodeAuxPacket.gadget i g e)
  | .inr (.inr (.inr (g,s))) => .inr (CCZNodeAuxPacket.lower i g s)

/-- Interpret any relative bank packet as an original invocation role. -/
abbrev nativeLocalBankResolve (i : Fin 14) : UseBankPacket → CCZResolvedUsePacket := cvqcPrivate12_localBankResolve i

private def cvqcPrivate12_localBankOfResolved : CCZResolvedUsePacket → UseBankPacket
  | .inl r => .inl r
  | .inr (.inr (.inr (.inr (.inl (g,s))))) =>
      match CCZNodeAuxPacket.hadamardRoster.symm g with
      | .inl (_,h) => .inr (.inl (h,s))
      | .inr _ => .inl 0
  | .inr (.inr (.inr (.inr (.inr (.inl (_,g,e)))))) => .inr (.inr (.inl (g,e)))
  | .inr (.inr (.inr (.inr (.inr (.inr (_,g,r)))))) => .inr (.inr (.inr (g,r)))
  | _ => .inl 0

private theorem cvqcPrivate12_localBankOfResolved_hadamard (i : Fin 14) (g : Fin 4) (s : Fin 2) :
    cvqcPrivate12_localBankOfResolved (.inr (CCZNodeAuxPacket.useH i g s)) = .inr (.inl (g,s)) := by
  change (match CCZNodeAuxPacket.hadamardRoster.symm (CCZNodeAuxPacket.hadamardRoster (.inl (i,g))) with
    | .inl (_,h) => (Sum.inr (.inl (h,s)) : UseBankPacket)
    | .inr _ => (Sum.inl 0 : UseBankPacket)) = _
  rw [Equiv.symm_apply_apply]

theorem nativeLocalBankResolve_injective (i : Fin 14) : Function.Injective (nativeLocalBankResolve i) := by
  have hInverse : Function.LeftInverse cvqcPrivate12_localBankOfResolved (nativeLocalBankResolve i) := by
    rintro (r | (⟨g,s⟩ | (⟨g,e⟩ | ⟨g,r⟩)))
    · rfl
    · exact cvqcPrivate12_localBankOfResolved_hadamard i g s
    · rfl
    · rfl
  exact hInverse.injective

private theorem cvqcPrivate12_localBankResolve_readRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    cvqcPrivate12_localBankResolve i (cvqcPrivate12_localBankOfResolved (resolveUsePacket m (cczUseReadRole split tracks i s r))) =
      resolveUsePacket m (cczUseReadRole split tracks i s r) := by
  apply cczUseReadRole_cases split tracks m i (fun q => cvqcPrivate12_localBankResolve i (cvqcPrivate12_localBankOfResolved q) = q)
  · intro r
    rfl
  · intro g e
    rw [cvqcPrivate12_localBankOfResolved_hadamard]
    rfl
  · intro g e
    rfl
  · intro g e
    rfl

/-- A local invocation command depends on its six live inputs and current
public member selection. No tree node or prover geometry is needed for
its relative packet addressing. -/
def nativeLocalUseRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (s : Fin 10) : Fin (cczUseReadRoleCount s) ↪ UseBankPacket where
  toFun r := cvqcPrivate12_localBankOfResolved (resolveUsePacket (fun _ => selected) (cczUseReadRole split tracks i s r))
  inj' := by
    intro a b h
    have ha := cvqcPrivate12_localBankResolve_readRole split tracks (fun _ => selected) i s a
    have hb := cvqcPrivate12_localBankResolve_readRole split tracks (fun _ => selected) i s b
    have hh := ha.symm.trans ((congrArg (cvqcPrivate12_localBankResolve i) h).trans hb)
    exact cczUseReadRole_injective split tracks (fun _ => selected) i s hh

theorem nativeLocalUseRole_resolve (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    nativeLocalBankResolve i (nativeLocalUseRole split tracks selected i s r) =
      resolveUsePacket (fun _ => selected) (cczUseReadRole split tracks i s r) :=
  cvqcPrivate12_localBankResolve_readRole split tracks (fun _ => selected) i s r

noncomputable def nativeLocalUseWires (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (s : Fin 10) :
    Fin (cczUseReadRoleCount s) ↪ Fin (Fintype.card UseBankPacket) :=
  (nativeLocalUseRole split tracks selected i s).trans useBankPacketIndex.toEmbedding

namespace CCZTreeNode

/-- The original Section 10 bank uses exactly the same relative operands
as the tree-independent injection command. -/
theorem useReadBankRole_local {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    node.useReadBankRole member split tracks i s = nativeLocalUseRole split tracks (member node i) i s := by
  apply Function.Embedding.ext
  intro r
  let m := member node
  let p : UseBankPacket := nativeLocalUseRole split tracks (m i) i s r
  have hResolve : node.useBankPacket member i p = node.resolveUseAddress member i (cvqcPrivate12_localBankResolve i p) := by
    rcases p with a | (a | (a | a)) <;> rfl
  have hRole := cvqcPrivate12_localBankResolve_readRole split tracks (fun _ => m i) i s r
  have hAgree := cczUseReadRole_agrees split tracks (fun _ => m i) m i s (fun _ _ => rfl) r
  change cvqcPrivate12_localBankResolve i p = _ at hRole
  rw [hRole,hAgree] at hResolve
  have hEq : node.useBankPacket member i (node.useReadBankRole member split tracks i s r) =
      node.useBankPacket member i p := (node.useReadBankRole_eq member split tracks i s r).trans hResolve.symm
  have hPair : (i,node.useReadBankRole member split tracks i s r) = (i,p) := node.useBankPacket_injective member hEq
  exact congrArg Prod.snd hPair

end CCZTreeNode

/-- Place the same original grouped injection command in any full bank,
including a bank formed from already live Section 11 target data. -/
noncomputable def nativeLocalUseEval {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (s : Fin 10)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) : EvalCircuit :=
  let q := ((nativeLocalUseWires split tracks selected i s).prodMap (Function.Embedding.refl _)).trans place
  packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q

/-- One literal projected command on an arbitrary embedding of the full
physical invocation bank. -/
noncomputable def nativeLocalUseProjected {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v) (s : Fin 10)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) : QState ambient :=
  let e := nativeLocalUseWires split tracks selected i s
  let q := (e.prodMap (Function.Embedding.refl _)).trans place
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q
  fun x => if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = raw s r then
    runLayered E.circ ψ x else 0

/-- Local packet-coordinate update for the same command, preserving the
full reference type and all previously measured basis coordinates. -/
noncomputable def nativeLocalUseBankStep {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v) (s : Fin 10)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ) : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ :=
  let e := nativeLocalUseWires split tracks selected i s
  fun a r => if ∀ j, a (e ((cczUseReadWord s).get j)) = raw s j then
    runPacketCipher (cczUseCipherWordPlaced s e) φ a r else 0

/-- The original projected command on any physical placement equals the
canonical local operator on the embedded bank and arbitrary reference. -/
theorem nativeLocalUseProjected_run {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v) (s : Fin 10)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference place → ℂ) :
    nativeLocalUseProjected split tracks selected i raw s place (ambientPacketState place φ) =
      ambientPacketState place (nativeLocalUseBankStep split tracks selected i raw s φ) := by
  let e := nativeLocalUseWires split tracks selected i s
  let q := (e.prodMap (Function.Embedding.refl _)).trans place
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q
  let F := packetCliffordEval ((cczUseCipherWordPlaced s e).map CipherPacketGate.placed) ((cczUseReadWord s).map e) place
  have hCast : (E.circ : Layered ambient) = (F.circ : Layered ambient) :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr (show E.N = ambient from rfl) (show F.N = ambient from rfl)
      (cczUseEval_relabel s e place))
  have hRun : @runLayered ambient F.circ (ambientPacketState place φ) =
      ambientPacketState place (runPacketCipher (cczUseCipherWordPlaced s e) φ) :=
    packetCliffordEval_run place _ _ φ
  funext x
  have hReport (r : Fin (cczUseReadWord s).length) :
      nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r =
        (ambientPacketBasis place x).1 (e ((cczUseReadWord s).get r)) := by
    rw [show nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r =
      (ambientPacketBasis q x).1 ((cczUseReadWord s).get r) from packetCliffordEval_rawPacket q _ _ x r]
    funext p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    rfl
  change (if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = raw s r then
    @runLayered ambient E.circ (ambientPacketState place φ) x else 0) = _
  rw [hCast,hRun]
  simp only [hReport]
  rfl

/-- The ten original physical groups on any placed invocation bank. -/
noncomputable def nativeLocalUsePrefix {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) (s : Fin 11) : QState ambient :=
  Fin.induction ψ (fun j φ => nativeLocalUseProjected split tracks selected i raw j place φ) s

noncomputable def nativeLocalBankPrefix {Ref : Type*} {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ) (s : Fin 11) : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ :=
  Fin.induction φ (fun j f => nativeLocalUseBankStep split tracks selected i raw j f) s

/-- The whole physical local injection acts fiberwise by one common
tree-independent bank operator, including on entangled data. -/
theorem nativeLocalUsePrefix_run {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference place → ℂ) (s : Fin 11) :
    nativeLocalUsePrefix split tracks selected i raw place (ambientPacketState place φ) s =
      ambientPacketState place (nativeLocalBankPrefix split tracks selected i raw φ s) := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [nativeLocalUsePrefix,nativeLocalBankPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    exact nativeLocalUseProjected_run split tracks selected i raw s place _

namespace CCZGlobalPreparationLayout

/-- Literal node-clock command in the canonical local bank operator. -/
theorem roundEval_use_eq_local {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    P.roundEval split tracks node member (useNodeRound i s) =
      nativeLocalUseEval split tracks (member node i) i s (P.useBankPlace node member i) := by
  have hRound : cczDistillationRoundAt (useNodeRound i s) = .use i s := cczDistillationRoundAt_use i s
  rw [CCZGlobalPreparationLayout.roundEval,hRound]
  change packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s) = _
  rw [P.useReadPlace_eq_bank node member split tracks i s]
  unfold nativeLocalUseEval nativeLocalUseWires useReadBankWires
  rw [node.useReadBankRole_local member split tracks i s]

/-- The concrete Section 10 factorization uses the same per-bank map as a
physical Section 11 invocation with that relative packet layout. -/
theorem useBankProjectedPrefix_eq_local {Ref : Type*} {v depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (raw : UseBankReports v) (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ) (s : Fin 11) :
    useBankProjectedPrefix node member split tracks i raw φ s =
      nativeLocalBankPrefix split tracks (member node i) i raw φ s := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [useBankProjectedPrefix,nativeLocalBankPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    unfold useBankProjectedStep nativeLocalUseBankStep useBankCipherWord useReadBankWires nativeLocalUseWires
    rw [node.useReadBankRole_local member split tracks i s]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedNodeOutput


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

private abbrev cvqcPrivate13_BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- The initial logical plus rows of the three outer code blocks. -/
noncomputable def outerEncodedPlus (a : Qubits 42) : ℂ :=
  encodeThree (fun _ (_ : Unit) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * (1 : ℂ)) (transversalBasis a) ()

private theorem cvqcPrivate13_encodeRegister_initOuter_spectator {Ref : Type*} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 42) (η : Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    encodeRegister v 42 π keys (fun b t => initializeThreeOuterBlocks η (transversalBasis b) t) a r =
      encodeRegister v 42 π keys (fun b (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1)
        (transversalBasis b) ()) a () * η r := by
  unfold encodeRegister
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  unfold initializeThreeOuterBlocks
  split <;> simp_all only [zero_mul,mul_zero,mul_one,mul_assoc]

private theorem cvqcPrivate13_encodeRegister_encodedOuter_spectator {Ref : Type*} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 42) (η : Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    encodeRegister v 42 π keys (fun b t => encodeThree (fun _ u => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η u)
      (transversalBasis b) t) a r =
      encodeRegister v 42 π keys (fun b (_ : Unit) => outerEncodedPlus b) a () * η r := by
  unfold encodeRegister
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  have h : encodeThree (fun _ u => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η u) (transversalBasis b) r =
      outerEncodedPlus b * η r := by
    unfold outerEncodedPlus encodeThree
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    split <;> simp_all only [zero_mul,mul_one,mul_assoc]
  rw [h,mul_assoc]

/-- The native outer encoder on the original core preserves an arbitrary
amplitude on disjoint packet resources, including the supplied child bank. -/
theorem outerEncoder_originalResourceProduct (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (resources : QState ambient)
    (hIndependent : ∀ x, let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
      resources ((ambientPacketBasis q).symm (0,(ambientPacketBasis q x).2)) = resources x) :
    let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let initial : QState ambient := fun x => encodeRegister v 42 π keys
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
        (ambientPacketBasis q x).1 () * resources x
    runLayered (nativeOuterEncoderEval q).circ initial =
      fun x => encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates keys) (fun a (_ : Unit) => outerEncodedPlus a)
        (ambientPacketBasis q x).1 () * resources x := by
  intro q initial
  let η (r : AmbientPacketReference q) := resources ((ambientPacketBasis q).symm (0,r))
  let φ := fun a r => initializeThreeOuterBlocks η (transversalBasis a) r
  let χ := fun a r => encodeThree (fun _ u => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η u) (transversalBasis a) r
  have hIn : initial = ambientPacketState q (encodeRegister v 42 π keys φ) := by
    funext x
    change _ = encodeRegister v 42 π keys φ (ambientPacketBasis q x).1 (ambientPacketBasis q x).2
    rw [cvqcPrivate13_encodeRegister_initOuter_spectator π keys η]
    exact congrArg (_ * ·) (hIndependent x).symm
  have hRun : runLayered (nativeOuterEncoderEval q).circ (ambientPacketState q (encodeRegister v 42 π keys φ)) =
      ambientPacketState q (encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates keys) χ) :=
    (nativeOuterEncoderEval_run q _).trans (congrArg (ambientPacketState q) (prepareThreeOuterCipher π keys η))
  let C : Layered ambient := (nativeOuterEncoderEval q).circ
  change @runLayered ambient C initial = _
  rw [hIn]
  refine hRun.trans ?_
  funext x
  change encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates keys) χ
    (ambientPacketBasis q x).1 (ambientPacketBasis q x).2 = _
  rw [cvqcPrivate13_encodeRegister_encodedOuter_spectator π (runThreeBlockCnotKeys outerEncoderGates keys) η]
  exact congrArg (_ * ·) (hIndependent x)

/-- All original node commands after the three outer code encoders, with
separate original measurement records for injection, syndrome and decoder. -/
noncomputable def projectPlacedNodeFromEncoded (useRaw : Fin 14 → UseBankReports v)
    (syndromeRaw : SyndromeRegisters (Report v)) (decoderRaw : Fin 11 → BellRecord v)
    (input : QState ambient) : QState ambient :=
  let fromUse := P.projectNodeUseLayer node member split tracks useRaw input
  let fromSyndrome := P.syndromeDecoderBranch node member syndromeRaw fromUse
  let fromDecoder := runLayered (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ fromSyndrome
  P.decoderCommandPrefix node member split tracks decoderRaw fromDecoder 11

/-- Honest amplitudes on the three retained packets, reduced to one
three-bit local column identity per injection and the original independent
syndrome/decoder resource factor. The outcome indices are the literal raw
words of all 153 commands after the initial outer encoder. -/
theorem projectPlacedNodeFromEncoded_retained {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42) (syndromeKeys : RegisterKeys v 78)
    (decoderKeys : DecoderPairKeys v) (useRaw : Fin 14 → UseBankReports v)
    (syndromeRaw : SyndromeRegisters (Report v)) (decoderRaw : Fin 11 → BellRecord v)
    (resource gain : Fin 14 → cvqcPrivate13_BankBasis v → ℂ) (η : QState ambient)
    (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x)
    (hLocal : ∀ i d, useBankBranch node member split tracks useRaw i (useBankEncodedInput π keys resource i d) =
      useBankEncodedOutput node member π (syndromeDataKeys syndromeKeys) gain i d)
    (memory : Qubits ambient → Ref) (discarded : Ref → ℂ)
    (hLoaded : ∀ x, encodeRegister v 42 π (syndromeDataKeys syndromeKeys) (fun a (_ : Unit) =>
      let z := transversalBasis a
      PauliBinary.sign (parity z.1 z.2.1 z.2.2) * outerEncodedPlus a)
        (P.decoderWorkingReport node member 0 x) () * P.useBankProduct node member gain η x =
      P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys discarded x)
    (hSyndromeMemory : ∀ x, memory (P.syndromeFiberBase node member
      (ambientPacketBasis (P.syndromePlace node member) x).2) = memory x)
    (hOuterMemory : ∀ x, memory (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = memory x)
    (hBellMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (final : RegisterKeys v 42) (c : ℂ)
    (hAccepted : decoderFramePrefix π decoderKeys decoderRaw
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndromeKeys))) 11 = some (final,c)) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let input : QState ambient := fun x => encodeRegister v 42 π keys (fun a (_ : Unit) => outerEncodedPlus a)
      (ambientPacketBasis place x).1 () * P.useBankProduct node member resource η x
    let state := P.projectPlacedNodeFromEncoded node member split tracks useRaw syndromeRaw decoderRaw input
    let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys syndromeKeys)) (zeroSyndromePads v) syndromeRaw
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ x : Qubits ambient, P.syndromeBasisReport node member x = syndromeRaw →
        (∀ g, P.decoderBasisBellReport node member g x = decoderRaw g) →
        let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
        let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
        state x = c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept *
          (discarded (memory x) * coeff)) * outside rest) := by
  intro place input state coeff
  have hUse : P.projectNodeUseLayer node member split tracks useRaw input =
      P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys discarded := by
    have h := P.projectNodeUseLayer_syndromeInput node member split tracks π keys (syndromeDataKeys syndromeKeys)
      useRaw outerEncodedPlus resource gain η hη hLocal
    dsimp only at h
    change P.projectNodeUseLayer node member split tracks useRaw input = _ at h
    exact h.trans (funext hLoaded)
  unfold state projectPlacedNodeFromEncoded
  rw [hUse]
  exact P.honestSyndromeFinalDecoder_retained node member memory split tracks π syndromeKeys decoderKeys syndromeRaw decoderRaw
    discarded final c hSyndromeMemory hOuterMemory hBellMemory hAccepted

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLocalWorkingChart


set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms CCZInjection TrapCode Distillation GardenHose

private theorem cvqcPrivate14_useBankResolved_eq_local (i : Fin 14) (r : UseBankPacket) :
    useBankResolved i r = nativeLocalBankResolve i r := by
  rcases r with r | (h | (g | l)) <;> rfl

/-- The actual selected eight-pair command in a relative bank reads the
current two working roles and the specified member's genuine auxiliary
endpoints in the native Bell pair order. -/
theorem nativeLocalUseRole_controlled (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (p : Fin 8 × Bool) :
    nativeLocalUseRole split tracks selected i (cczUseControlCut g) (cczUseControlledRoleIndex g p) =
      match controlledEndpointEquiv split tracks (.inl p) with
      | .inl r => useBankWorkingRole selected (cczUseControlCut g).castSucc (nativeUseControlledWorkingSite g r)
      | .inr (.inl e) => .inr (.inr (.inl (g,((selected g,e.1),e.2))))
      | .inr (.inr r) => .inr (.inr (.inr (g,r))) := by
  apply nativeLocalBankResolve_injective i
  rw [nativeLocalUseRole_resolve,cczUseReadRole_controlled]
  rcases controlledEndpointEquiv split tracks (.inl p) with r | (e | r)
  · rw [← cvqcPrivate14_useBankResolved_eq_local]
    exact useWorkingRole_eq_active (fun _ => selected) i (cczUseControlCut g) (nativeUseControlledWorkingSite g r)
  · change Sum.inr (if selected g then CCZNodeAuxPacket.gadget i g ((true,e.1),e.2)
      else CCZNodeAuxPacket.gadget i g ((false,e.1),e.2)) =
        (Sum.inr (CCZNodeAuxPacket.gadget i g ((selected g,e.1),e.2)) : CCZResolvedUsePacket)
    cases selected g <;> rfl
  · change Sum.inr (if selected 0 then CCZNodeAuxPacket.lower i g r else CCZNodeAuxPacket.lower i g r) =
      (Sum.inr (CCZNodeAuxPacket.lower i g r) : CCZResolvedUsePacket)
    rw [ite_self]

/-- Place the current working register within an arbitrary full native
invocation bank. Earlier teleported addresses have been replaced. -/
noncomputable def nativeLocalWorkingPlace {v ambient : ℕ} (selected : Fin 3 → Bool) (s : Fin 11)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) :
    Fin (nativeUseWorkingCount s) × Fin (3*7^v) ↪ Fin ambient :=
  let e : Fin (nativeUseWorkingCount s) ↪ UseBankPacket :=
    ⟨useBankWorkingRole selected s,useBankWorkingRole_injective selected s⟩
  (((e.trans useBankPacketIndex.toEmbedding).prodMap (Function.Embedding.refl _)).trans place)

namespace CCZGlobalPreparationLayout

/-- The original Section 10 working placement is exactly the same local
register seen by the node-independent bank operator. -/
theorem useWorkingPlace_eq_local {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (s : Fin 11) : P.useWorkingPlace node member i s =
      nativeLocalWorkingPlace (member node i) s (P.useBankPlace node member i) := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change P.place (node.useBankPacket member i (useBankWorkingRole (member node i) s r),j) =
    P.useBankPlace node member i (useBankPacketIndex (useBankWorkingRole (member node i) s r),j)
  rw [P.useBankPlace_packet]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedSyndromeLoad


set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode

/-- The honest phased outer-node data column isolated from the independent
syndrome checks and future decoder pairs. -/
noncomputable def phasedOuterCipher {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (a : RegisterBasis v 42) : ℂ :=
  encodeRegister v 42 π keys (placedSyndromePhase (fun _ : Unit => 1)) a ()

private theorem cvqcPrivate15_initializedPhasedOuter_eval {v : ℕ} {R : Type*} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 78) (η : R → ℂ) (a : RegisterBasis v 78) (r : R) :
    let w := syndromeRegisterBasis (Report v) a
    encodeRegister v 78 π keys (initializedSyndromeState (placedSyndromePhase η)) a r =
      phasedOuterCipher π (syndromeDataKeys keys) w.1 * (syndromeFreshColumn π keys w.2.1 w.2.2 * η r) := by
  intro w
  have h₁ := initializedSyndrome_cipher_apply (v := v) (Ref := R) π keys (placedSyndromePhase η) a r
  have h₂ := encodedPlacedSyndromePhase_value (v := v) π (syndromeDataKeys keys) η w.1 r
  let A := phasedOuterCipher π (syndromeDataKeys keys) w.1
  let B := syndromeFreshColumn π keys w.2.1 w.2.2
  calc
    _ = encodeRegister v 42 π (syndromeDataKeys keys) (placedSyndromePhase η) w.1 r * B := h₁
    _ = (A * η r) * B := congrArg (fun z : ℂ => z * B) h₂
    _ = A * (B * η r) := by ac_rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The independent physical syndrome inputs in the original placed basis. -/
noncomputable def placedSyndromeFreshColumn (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
    (x : Qubits ambient) : ℂ :=
  let w := syndromeRegisterBasis (Report v) (ambientPacketBasis (P.syndromePlace node member) x).1
  syndromeFreshColumn π keys w.2.1 w.2.2

private theorem cvqcPrivate15_honestSyndromeDecoderInput_preplaced {R : Type*} (memory : Qubits ambient → R)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v) (η : R → ℂ)
    (x : Qubits ambient) :
    let q := P.syndromePlace node member
    let a := ambientPacketBasis q x
    let y := P.syndromeFiberBase node member a.2
    let w := syndromeRegisterBasis (Report v) a.1
    P.honestSyndromeDecoderInput node member memory π keys decoderKeys η x =
      phasedOuterCipher π (syndromeDataKeys keys) w.1 *
        (P.placedSyndromeFreshColumn node member π keys x * (η (memory y) * P.decoderFutureAmplitude node π decoderKeys 0 y)) := by
  intro q a y w
  let coefficient (z : R × ℂ) := η z.1 * z.2
  let r := (memory y,P.decoderFutureAmplitude node π decoderKeys 0 y)
  have h := P.honestSyndromeDecoderInput_evalCipher node member memory π keys decoderKeys η x
  exact h.trans (cvqcPrivate15_initializedPhasedOuter_eval (v := v) (R := R × ℂ) π keys coefficient a.1 r)

/-- The reference-only ambient word substituted at the syndrome input. -/
noncomputable def syndromeInputFiberBase (x : Qubits ambient) : Qubits ambient :=
  P.syndromeFiberBase node member (ambientPacketBasis (P.syndromePlace node member) x).2

/-- The phased syndrome input reads its live data from the original
working packets that will enter the inverse decoder. -/
theorem honestSyndromeDecoderInput_placedData {R : Type*} (memory : Qubits ambient → R)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v) (η : R → ℂ)
    (x : Qubits ambient) :
    let y := P.syndromeInputFiberBase node member x
    P.honestSyndromeDecoderInput node member memory π keys decoderKeys η x =
      phasedOuterCipher π (syndromeDataKeys keys) (P.decoderWorkingReport node member 0 x) *
        (P.placedSyndromeFreshColumn node member π keys x * (η (memory y) * P.decoderFutureAmplitude node π decoderKeys 0 y)) := by
  intro y
  let S := syndromeRegisterBasis (Report v)
  let a := (ambientPacketBasis (P.syndromePlace node member) x).1
  let d := P.decoderWorkingReport node member 0 x
  let F := fun d : RegisterBasis v 42 => phasedOuterCipher π (syndromeDataKeys keys) d *
    (P.placedSyndromeFreshColumn node member π keys x * (η (memory y) * P.decoderFutureAmplitude node π decoderKeys 0 y))
  have h₁ : P.honestSyndromeDecoderInput node member memory π keys decoderKeys η x = F (S a).1 :=
    P.cvqcPrivate15_honestSyndromeDecoderInput_preplaced node member memory π keys decoderKeys η x
  have h₂ : (S a).1 = d := P.syndromeData_eq_decoderWorking node member x
  exact h₁.trans (congrArg F h₂)


end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedSyndromeReference


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

theorem syndromeInputFiberBase_decoderFuture (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (x : Qubits ambient) :
    P.decoderFutureAmplitude node π keys 0 (P.syndromeInputFiberBase node member x) =
      P.decoderFutureAmplitude node π keys 0 x :=
  P.decoderFutureAmplitude_syndromeFiber node member π keys x

private theorem cvqcPrivate16_complex_four_swap {a b c d e f : ℂ} (h₁ : c = e) (h₂ : d = f) :
    a * (b * (c * d)) = a * (b * f * e) := by
  rw [h₁,h₂]
  ac_rfl

/-- A preserved syndrome reference carries the exact initially loaded
decoder resources and untouched earlier records through the next stage. -/
theorem honestSyndromeDecoderInput_loadedProduct {R : Type*} (memory : Qubits ambient → R)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v) (η : R → ℂ)
    (x : Qubits ambient) (hMemory : memory (P.syndromeInputFiberBase node member x) = memory x) :
    P.honestSyndromeDecoderInput node member memory π keys decoderKeys η x =
      phasedOuterCipher π (syndromeDataKeys keys) (P.decoderWorkingReport node member 0 x) *
        (P.placedSyndromeFreshColumn node member π keys x * P.decoderFutureAmplitude node π decoderKeys 0 x * η (memory x)) :=
  (P.honestSyndromeDecoderInput_placedData node member memory π keys decoderKeys η x).trans
    (cvqcPrivate16_complex_four_swap (congrArg η hMemory) (P.syndromeInputFiberBase_decoderFuture node member π decoderKeys x))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedNodeMemory


set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Coordinates disjoint from every command that follows the transversal
use layer in the original node. -/
abbrev NativeNodeMemory :=
  {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member) ∧
    j ∉ Set.range (P.outerDecoderPlace node member) ∧
    ∀ g, j ∉ Set.range (P.decoderBellPlace node member g)} → Bool

/-- Read the original untouched node reference. -/
def nodeMemoryWord (x : Qubits ambient) : P.NativeNodeMemory node member := fun j => x j.1

private theorem cvqcPrivate17_canonicalFiber_agrees {roles : ℕ} (q : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (j : {j : Fin ambient // j ∉ Set.range q}) :
    (ambientPacketBasis q).symm (0,(ambientPacketBasis q x).2) j.1 = x j.1 := by
  let y := (ambientPacketBasis q).symm (0,(ambientPacketBasis q x).2)
  have h := ambientPacketBasis_unused q y j
  have hq : ambientPacketBasis q y = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  rw [hq] at h
  exact h.symm

theorem nodeMemoryWord_syndrome (x : Qubits ambient) :
    P.nodeMemoryWord node member (P.syndromeInputFiberBase node member x) = P.nodeMemoryWord node member x := by
  funext j
  exact cvqcPrivate17_canonicalFiber_agrees (P.syndromePlace node member) x ⟨j.1,j.2.1⟩

theorem nodeMemoryWord_outer (x : Qubits ambient) :
    P.nodeMemoryWord node member (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = P.nodeMemoryWord node member x := by
  funext j
  exact cvqcPrivate17_canonicalFiber_agrees (P.outerDecoderPlace node member) x ⟨j.1,j.2.2.1⟩

theorem nodeMemoryWord_bell (g : Fin 11) (x : Qubits ambient) :
    P.nodeMemoryWord node member (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) x).2) = P.nodeMemoryWord node member x := by
  funext j
  exact P.decoderFiberBase_agrees node member g x j.1 (j.2.2.2 g)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedNodeFresh


set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode
open scoped BigOperators

/-- Fresh original syndrome and decoder packet addresses, as distinct
from every old injection bank packet. -/
abbrev NodePostUseFresh := (Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 9) ⊕ (Fin 11 × Fin 2))

def nodePostUseFreshPacket : NodePostUseFresh → CCZNodeAuxPacket
  | .inl (r,j) => CCZNodeAuxPacket.checkX r j
  | .inr (.inl (r,j)) => CCZNodeAuxPacket.checkZ r j
  | .inr (.inr (g,s)) => CCZNodeAuxPacket.decoderH g s

private theorem cvqcPrivate18_useInputPacket_ne_postUseFresh {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (r : Fin 6) (f : NodePostUseFresh) :
    node.useInputPacket member i r ≠ .inr (node,nodePostUseFreshPacket f) := by
  intro h
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm r with | .inl j => node.childPacket member i j | .inr j => .inr (node,CCZNodeAuxPacket.outer j i)) = _ at h
  rcases hE : E.symm r with j | j
  · rw [hE] at h
    exact node.childPacket_ne_fresh member i j (nodePostUseFreshPacket f) h
  · rw [hE] at h
    have he := congrArg Prod.snd (Sum.inr.inj h)
    rcases f with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;> cases he

theorem useBankPacket_ne_postUseFresh {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (a : UseBankPacket) (f : NodePostUseFresh) :
    node.useBankPacket member i a ≠ .inr (node,nodePostUseFreshPacket f) := by
  rcases a with r | (⟨g,e⟩ | (⟨g,e⟩ | ⟨g,e⟩))
  · exact cvqcPrivate18_useInputPacket_ne_postUseFresh node member i r f
  · intro h
    have he : CCZNodeAuxPacket.useH i g e = nodePostUseFreshPacket f := congrArg Prod.snd (Sum.inr.inj h)
    rcases f with ⟨r,j⟩ | (⟨r,j⟩ | ⟨k,s⟩)
    · cases he
    · cases he
    · exact CCZNodeAuxPacket.useH_ne_decoderH i g k e s he
  · intro h
    have he : CCZNodeAuxPacket.gadget i g e = nodePostUseFreshPacket f := congrArg Prod.snd (Sum.inr.inj h)
    rcases f with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;> cases he
  · intro h
    have he : CCZNodeAuxPacket.lower i g e = nodePostUseFreshPacket f := congrArg Prod.snd (Sum.inr.inj h)
    rcases f with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;> cases he

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

theorem postUseFresh_offBank (i : Fin 14) (f : NodePostUseFresh) (j : Fin (3*7^v)) :
    P.place (.inr (node,nodePostUseFreshPacket f),j) ∉ Set.range (P.useBankPlace node member i) := by
  rintro ⟨⟨b,k⟩,h⟩
  obtain ⟨a,rfl⟩ := useBankPacketIndex.surjective b
  rw [P.useBankPlace_packet node member i] at h
  exact useBankPacket_ne_postUseFresh node member i a f (congrArg Prod.fst (P.place.injective h))

/-- Changing a local invocation basis leaves every originally loaded
checker and decoder resource packet unchanged. -/
theorem replaceUseBank_postUseFresh (i : Fin 14) (f : NodePostUseFresh) (x : Qubits ambient)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    P.decoderPacketReport (P.replaceUseBank node member i x a) (.inr (node,nodePostUseFreshPacket f)) =
      P.decoderPacketReport x (.inr (node,nodePostUseFreshPacket f)) := by
  let q := P.useBankPlace node member i
  let y := P.replaceUseBank node member i x a
  have hq : ambientPacketBasis q y = (a,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  funext p
  let j := P.place (.inr (node,nodePostUseFreshPacket f),finProdFinEquiv p)
  let r : {k : Fin ambient // k ∉ Set.range q} := ⟨j,P.postUseFresh_offBank node member i f _⟩
  have h : y j = x j := (ambientPacketBasis_unused q y r).symm.trans
    ((congrFun (congrArg Prod.snd hq) r).trans (ambientPacketBasis_unused q x r))
  exact congrArg packetBit h

/-- The original unopened decoder resource amplitude is fixed by its
own exact physical packet coordinates. -/
theorem decoderFutureAmplitude_postUseFresh_congr (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    {x y : Qubits ambient} (h : ∀ f : NodePostUseFresh, P.decoderPacketReport y (.inr (node,nodePostUseFreshPacket f)) =
      P.decoderPacketReport x (.inr (node,nodePostUseFreshPacket f))) :
    P.decoderFutureAmplitude node π keys 0 y = P.decoderFutureAmplitude node π keys 0 x := by
  unfold decoderFutureAmplitude
  apply Finset.prod_congr rfl
  intro g _
  unfold decoderFreshAmplitude
  exact congrArg₂ (encryptedHadamardResource v π (keys g).1 (keys g).2)
    (h (.inr (.inr (g,0)))) (h (.inr (.inr (g,1))))

/-- All original unopened decoder resources are spectators of any of the
fourteen injection banks. -/
theorem decoderFutureAmplitude_replaceUseBank (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (i : Fin 14) (x : Qubits ambient) (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    P.decoderFutureAmplitude node π keys 0 (P.replaceUseBank node member i x a) = P.decoderFutureAmplitude node π keys 0 x :=
  P.decoderFutureAmplitude_postUseFresh_congr node π keys
    (fun f => P.replaceUseBank_postUseFresh node member i f x a)

/-- The syndrome resource amplitude is fixed by the original checks. -/
theorem placedSyndromeFreshColumn_postUseFresh_congr (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
    {x y : Qubits ambient} (h : ∀ f : NodePostUseFresh, P.decoderPacketReport y (.inr (node,nodePostUseFreshPacket f)) =
      P.decoderPacketReport x (.inr (node,nodePostUseFreshPacket f))) :
    P.placedSyndromeFreshColumn node member π keys y = P.placedSyndromeFreshColumn node member π keys x := by
  unfold placedSyndromeFreshColumn
  dsimp only
  let q := P.syndromePlace node member
  apply congrArg₂ (syndromeFreshColumn π keys)
  · funext j k p
    change (ambientPacketBasis q y).1 (syndromeXSite j k) p =
      (ambientPacketBasis q x).1 (syndromeXSite j k) p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    have hq : node.syndromePacket member (syndromeXSite j k) = .inr (node,CCZNodeAuxPacket.checkX j k) := by
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inl (j,k)))) with
        | .inl (r,l) => CCZNodeAuxPacket.useOutput (member node l) l r
        | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
        | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
      rw [Equiv.symm_apply_apply]
    change packetBit (y (P.place (node.syndromePacket member (syndromeXSite j k),finProdFinEquiv p))) = _
    change _ = packetBit (x (P.place (node.syndromePacket member (syndromeXSite j k),finProdFinEquiv p)))
    rw [hq]
    exact congrFun (h (.inl (j,k))) p
  · funext j k p
    change (ambientPacketBasis q y).1 (syndromeZSite j k) p =
      (ambientPacketBasis q x).1 (syndromeZSite j k) p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    have hq : node.syndromePacket member (syndromeZSite j k) = .inr (node,CCZNodeAuxPacket.checkZ j k) := by
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inr (j,k)))) with
        | .inl (r,l) => CCZNodeAuxPacket.useOutput (member node l) l r
        | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
        | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
      rw [Equiv.symm_apply_apply]
    change packetBit (y (P.place (node.syndromePacket member (syndromeZSite j k),finProdFinEquiv p))) = _
    change _ = packetBit (x (P.place (node.syndromePacket member (syndromeZSite j k),finProdFinEquiv p)))
    rw [hq]
    exact congrFun (h (.inr (.inl (j,k)))) p

/-- All original syndrome-check inputs are spectators of each invocation
in the preceding independent fourteen-bank layer. -/
theorem placedSyndromeFreshColumn_replaceUseBank (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
    (i : Fin 14) (x : Qubits ambient) (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    P.placedSyndromeFreshColumn node member π keys (P.replaceUseBank node member i x a) =
      P.placedSyndromeFreshColumn node member π keys x :=
  P.placedSyndromeFreshColumn_postUseFresh_congr node member π keys
    (fun f => P.replaceUseBank_postUseFresh node member i f x a)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZUsePadAgreement


set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity NativeCCZKeyState HonestSourceEval TrapCode
open scoped Classical

noncomputable section

variable {v ambient : ℕ}

/-- Two verifier replays have equal effective pads in the specified
physical slots, allowing either replay to use the original key without
explicitly storing it. -/
def padAgreeOn (slots : Set ℕ) (fallback : ℕ → Pad (Positions v)) (s t : NativeCCZKeyState v) : Prop :=
  ∀ j ∈ slots, (s.pads[j]?.getD none).getD (fallback j) = (t.pads[j]?.getD none).getD (fallback j)

theorem padAgreeOn_writePads {slots : Set ℕ} {fallback : ℕ → Pad (Positions v)}
    (s t : NativeCCZKeyState v) (hAgree : padAgreeOn slots fallback s t)
    (hSize : s.pads.length = t.pads.length) {rows : ℕ} (indices : Fin rows → ℕ) (keys : RegisterKeys v rows) :
    padAgreeOn slots fallback (s.writePads indices keys) (t.writePads indices keys) := by
  let go := fun (p : List (Option (Pad (Positions v)))) (r : Fin rows) => p.set (indices r) (some (keys r))
  let value (p : List (Option (Pad (Positions v)))) (j : ℕ) := (p[j]?.getD none).getD (fallback j)
  have run (rs : List (Fin rows)) (p q : List (Option (Pad (Positions v))))
      (hLen : p.length = q.length) (h : ∀ j ∈ slots, value p j = value q j) :
      ∀ j ∈ slots, value (rs.foldl go p) j = value (rs.foldl go q) j := by
    induction rs generalizing p q with
    | nil => exact h
    | cons r rest ih =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih
      · simpa only [go,List.length_set] using hLen
      · intro j hj
        unfold value
        by_cases he : indices r = j
        · subst j
          unfold go
          by_cases hj' : indices r < p.length
          · have hq : indices r < q.length := hLen ▸ hj'
            rw [List.getElem?_eq_getElem (by simpa only [List.length_set] using hj'),
              List.getElem?_eq_getElem (by simpa only [List.length_set] using hq),
              List.getElem_set_self,List.getElem_set_self]
          · rw [List.set_eq_of_length_le (Nat.le_of_not_gt hj'),
                List.set_eq_of_length_le (hLen ▸ Nat.le_of_not_gt hj')]
            exact h _ hj
        · unfold go
          rw [List.getElem?_set_ne he,List.getElem?_set_ne he]
          exact h j hj
  exact run (List.finRange rows) s.pads t.pads hSize hAgree

def nativeCCZFallbackPad {roster : List Str} (o : NativeRosterKeyOrigin v roster) : Pad (Positions v) :=
  nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row

private theorem cvqcPrivate19_live_agree {slots : Set ℕ} {reads : ℕ} {r₁ r₂ : List Str} {fallback : ℕ → Pad (Positions v)}
    (s t : NativeCCZKeyState v) (hAgree : padAgreeOn slots fallback s t)
    (w : Fin reads × Fin (3*7^v) ↪ Fin ambient)
    (o₁ : Fin reads → NativeRosterKeyOrigin v r₁) (o₂ : Fin reads → NativeRosterKeyOrigin v r₂)
    (hSlots : ∀ i, packetKeyAddress w (by positivity) i ∈ slots)
    (hOrigin₁ : ∀ i, nativeCCZFallbackPad (o₁ i) = fallback (packetKeyAddress w (by positivity) i))
    (hOrigin₂ : ∀ i, nativeCCZFallbackPad (o₂ i) = fallback (packetKeyAddress w (by positivity) i)) :
    s.live w o₁ = t.live w o₂ := by
  funext i
  change (s.pads[packetKeyAddress w (by positivity) i]?.getD none).getD (nativeCCZFallbackPad (o₁ i)) =
    (t.pads[packetKeyAddress w (by positivity) i]?.getD none).getD (nativeCCZFallbackPad (o₂ i))
  rw [hOrigin₁,hOrigin₂,hAgree _ (hSlots i)]

/-- Every strict use cut depends only on the slot-local incoming pads and
the supplied control bit. Equal physical read and write charts and equal
fallback pads transfer an accepted step while preserving slot agreement. -/
theorem nativeCCZUseAdvance_transfer
    {r₁ r₂ : List Str} {slots : Set ℕ} {fallback : ℕ → Pad (Positions v)}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (stage : Fin 10) (left : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient r₁)
    (right : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient r₂)
    (s t after : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (cellLeft cellRight : ℕ)
    (hAgree : padAgreeOn slots fallback s t) (hSize : s.pads.length = t.pads.length)
    (hRead : left.read = right.read) (hWrite : left.write = right.write)
    (hReadSlots : ∀ i, packetKeyAddress left.read (by positivity) i ∈ slots)
    (hWriteSlots : ∀ i, packetKeyAddress left.write (by positivity) i ∈ slots)
    (hReadOrigin₁ : ∀ i, nativeCCZFallbackPad (left.readOrigin i) = fallback (packetKeyAddress left.read (by positivity) i))
    (hReadOrigin₂ : ∀ i, nativeCCZFallbackPad (right.readOrigin i) = fallback (packetKeyAddress right.read (by positivity) i))
    (hWriteOrigin₁ : ∀ i, nativeCCZFallbackPad (left.writeOrigin i) = fallback (packetKeyAddress left.write (by positivity) i))
    (hWriteOrigin₂ : ∀ i, nativeCCZFallbackPad (right.writeOrigin i) = fallback (packetKeyAddress right.write (by positivity) i))
    (hControl : s.controls[cellLeft]? = t.controls[cellRight]?)
    (hLeftCell : cellLeft < s.controls.length) (hRightCell : cellRight < t.controls.length)
    (hStep : nativeCCZUseAdvance split tracks π s raw decoded order cellLeft stage left = some after) :
    ∃ next, nativeCCZUseAdvance split tracks π t raw decoded order cellRight stage right = some next ∧
      padAgreeOn slots fallback after next ∧ after.controls[cellLeft]? = next.controls[cellRight]? := by
  have read_agreed (a b : NativeCCZKeyState v) (h : padAgreeOn slots fallback a b) : left.readKeys a = right.readKeys b := by
    unfold NativeCCZPlacedUse.readKeys
    rw [← hRead]
    exact cvqcPrivate19_live_agree a b h left.read _ _ hReadSlots hReadOrigin₁ (hRead ▸ hReadOrigin₂)
  have write_agreed (a b : NativeCCZKeyState v) (h : padAgreeOn slots fallback a b) : left.writeKeys a = right.writeKeys b := by
    unfold NativeCCZPlacedUse.writeKeys
    rw [← hWrite]
    exact cvqcPrivate19_live_agree a b h left.write _ _ hWriteSlots hWriteOrigin₁ (hWrite ▸ hWriteOrigin₂)
  have prelude_agreed : padAgreeOn slots fallback (left.applyOpening stage s) (right.applyOpening stage t) := by
    unfold NativeCCZPlacedUse.applyOpening
    rw [← hRead,← read_agreed s t hAgree]
    exact padAgreeOn_writePads s t hAgree hSize _ _
  have prelude_size : (left.applyOpening stage s).pads.length = (right.applyOpening stage t).pads.length :=
    (s.writePads_length _ _).trans (hSize.trans (t.writePads_length _ _).symm)
  have patch (a b : NativeCCZKeyState v) (h : padAgreeOn slots fallback a b) (hLen : a.pads.length = b.pads.length)
      (hc : a.controls[cellLeft]? = b.controls[cellRight]?)
      (keys : Option (RegisterKeys v (cczUseWriteRoleCount stage))) (hp : left.applyPatch a keys = some after) :
      ∃ next, right.applyPatch b keys = some next ∧ padAgreeOn slots fallback after next ∧
        after.controls[cellLeft]? = next.controls[cellRight]? := by
    obtain ⟨k,rfl,rfl⟩ := Option.map_eq_some_iff.mp hp
    refine ⟨b.writePads (packetKeyAddress right.write (by positivity)) k,rfl,?_,hc⟩
    rw [← hWrite]
    exact padAgreeOn_writePads a b h hLen _ _
  have controls (a b : NativeCCZKeyState v) (h : padAgreeOn slots fallback a b)
      (ha : cellLeft < a.controls.length) (hb : cellRight < b.controls.length) (bits : Option (Bool × Bool))
      (hp : bits.map (fun c => a.writeControl cellLeft [c.1,c.2]) = some after) :
      ∃ next, bits.map (fun c => b.writeControl cellRight [c.1,c.2]) = some next ∧ padAgreeOn slots fallback after next ∧
        after.controls[cellLeft]? = next.controls[cellRight]? := by
    obtain ⟨c,rfl,rfl⟩ := Option.map_eq_some_iff.mp hp
    refine ⟨b.writeControl cellRight [c.1,c.2],rfl,h,?_⟩
    change (a.controls.set cellLeft [c.1,c.2])[cellLeft]? = (b.controls.set cellRight [c.1,c.2])[cellRight]?
    rw [List.getElem?_eq_getElem (by simpa only [List.length_set] using ha),
      List.getElem?_eq_getElem (by simpa only [List.length_set] using hb),List.getElem_set_self,List.getElem_set_self]
  fin_cases stage
  · change left.applyPatch (left.applyOpening 0 s)
      (nativeCCZAuthenticatedHKeys π (left.readKeys (left.applyOpening 0 s)) (0 : Fin 6) (1 : Fin 6) (left.writeKeys (left.applyOpening 0 s) (0 : Fin 1)) raw) = _ at hStep
    change ∃ next, right.applyPatch (right.applyOpening 0 t)
      (nativeCCZAuthenticatedHKeys π (right.readKeys (right.applyOpening 0 t)) (0 : Fin 6) (1 : Fin 6) (right.writeKeys (right.applyOpening 0 t) (0 : Fin 1)) raw) = some next ∧ _
    erw [← read_agreed _ _ prelude_agreed,← write_agreed _ _ prelude_agreed]
    exact patch _ _ prelude_agreed prelude_size hControl _ hStep
  · change (nativeCCZAuthenticatedControl .x π (left.readKeys (left.applyOpening 1 s) (0 : Fin 2)) raw order).map _ = _ at hStep
    change ∃ next, (nativeCCZAuthenticatedControl .x π (right.readKeys (right.applyOpening 1 t) (0 : Fin 2)) raw order).map _ = some next ∧ _
    erw [← read_agreed _ _ prelude_agreed]
    exact controls _ _ prelude_agreed hLeftCell hRightCell _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedHKeys π (left.readKeys s) (0 : Fin 2) (1 : Fin 2) (left.writeKeys s (0 : Fin 1)) raw) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedHKeys π (right.readKeys t) (0 : Fin 2) (1 : Fin 2) (right.writeKeys t (0 : Fin 1)) raw) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 0 π (left.readKeys s) (left.writeKeys s) raw decoded) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 0 π (right.readKeys t) (right.writeKeys t) raw decoded) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedHKeys π (left.readKeys s) (0 : Fin 2) (1 : Fin 2) (left.writeKeys s (0 : Fin 1)) raw) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedHKeys π (right.readKeys t) (0 : Fin 2) (1 : Fin 2) (right.writeKeys t (0 : Fin 1)) raw) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep
  · change (nativeCCZAuthenticatedControl .z π (left.readKeys s (0 : Fin 1)) raw order).map _ = _ at hStep
    change ∃ next, (nativeCCZAuthenticatedControl .z π (right.readKeys t (0 : Fin 1)) raw order).map _ = some next ∧ _
    rw [← read_agreed s t hAgree]
    exact controls s t hAgree hLeftCell hRightCell _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 1 π (left.readKeys s) (left.writeKeys s) raw decoded) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 1 π (right.readKeys t) (right.writeKeys t) raw decoded) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep
  · change (nativeCCZAuthenticatedControl .z π (left.readKeys s (0 : Fin 1)) raw order).map _ = _ at hStep
    change ∃ next, (nativeCCZAuthenticatedControl .z π (right.readKeys t (0 : Fin 1)) raw order).map _ = some next ∧ _
    rw [← read_agreed s t hAgree]
    exact controls s t hAgree hLeftCell hRightCell _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 2 π (left.readKeys s) (left.writeKeys s) raw decoded) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 2 π (right.readKeys t) (right.writeKeys t) raw decoded) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedHKeys π (left.readKeys s) (0 : Fin 2) (1 : Fin 2) (left.writeKeys s (0 : Fin 1)) raw) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedHKeys π (right.readKeys t) (0 : Fin 2) (1 : Fin 2) (right.writeKeys t (0 : Fin 1)) raw) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep

end

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZLiteralRootScope


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection

private theorem cvqcPrivate20_patch_preserves_slots {v ambient reads writes : ℕ} {roster : List Str}
    (chart : NativeCCZPlacedUse v reads writes ambient roster) (s t : NativeCCZKeyState v)
    (patch : Option (RegisterKeys v writes)) (h : chart.applyPatch s patch = some t) (hSize : s.pads.length = ambient) :
    (∀ w : Fin ambient, (∀ r, packetKeyAddress chart.write (by positivity) r ≠ w.val) → t.pads[w.val]? = s.pads[w.val]?) ∧
    t.controls = s.controls := by
  obtain ⟨keys,_,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_,rfl⟩
  intro w hAway
  let addr := packetKeyAddress chart.write (by positivity)
  let t := s.writePads addr keys
  have hFit : w.val < s.pads.length := hSize ▸ w.isLt
  have hNext : w.val < t.pads.length := by rw [NativeCCZKeyState.writePads_length]; exact hFit
  change t.pads[w.val]? = s.pads[w.val]?
  rw [List.getElem?_eq_getElem hNext,List.getElem?_eq_getElem hFit]
  exact congrArg some (nativePadSlotsWrite_retains addr _ _ w.val hFit hAway)

/-- A native node update changes pad slots only within its original root
block and private controls only within its own original node. -/
theorem roundAdvance_preserves_otherRoots {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str)
    (s t : NativeCCZKeyState v) (hSize : s.pads.length = ambient)
    (hStep : P.roundAdvance split tracks node first π orders hDigits k raw s = some t) :
    (∀ w : Fin ambient, w ∉ Set.range P.place → t.pads[w.val]? = s.pads[w.val]?) ∧
    ∀ j, (∀ i g, NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g ≠ j) →
      t.controls[j]? = s.controls[j]? := by
  have hKeyAway {roles : ℕ} (loc : Fin roles ↪ CCZTreePacket depth) (w : Fin ambient) (hw : w ∉ Set.range P.place)
      (r : Fin roles) : packetKeyAddress (CCZTreeNode.placePackets loc P.place) (by positivity) r ≠ w.val := by
    intro h
    exact hw ⟨(loc r,⟨0,by positivity⟩),Fin.ext h⟩
  have hPatch {reads writes : ℕ} (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth)
      (patch : Option (RegisterKeys v writes)) (h : (P.typedPacketContext read write hDigits).applyPatch s patch = some t) :
      (∀ w : Fin ambient, w ∉ Set.range P.place → t.pads[w.val]? = s.pads[w.val]?) ∧
      ∀ j, (∀ i g, NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g ≠ j) →
        t.controls[j]? = s.controls[j]? := by
    obtain ⟨hPads,hControls⟩ := cvqcPrivate20_patch_preserves_slots _ _ _ _ h hSize
    exact ⟨fun w hw => hPads w (hKeyAway write w hw),fun j _ => congrArg (fun table : List Str => table[j]?) hControls⟩
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  unfold CCZGlobalPreparationLayout.roundAdvance at hStep
  cases hRound : cczDistillationRoundAt k with
  | outerEncoder =>
    rw [hRound] at hStep
    exact hPatch (cczEncoderPacket node) (cczEncoderPacket node) _ hStep
  | use i stage =>
    rw [hRound] at hStep
    let chart := P.typedUseContext split tracks node member i stage hDigits
    let g := cczUseControlGroup stage
    let abs := first+(cczTreeNodeOrdinal node).val
    let cell := NativeCCZVerifierState.controlIndex abs i g
    let bit := s.verifierState.privateControl abs i g
    let order := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    have h := show nativeCCZUseAdvance split tracks π s raw bit order cell stage chart = some t from hStep
    refine ⟨?_,?_⟩
    · intro w hw
      exact nativeCCZUseAdvance_pad_away split tracks π stage chart s t raw bit order cell w.val hSize w.isLt
        (hKeyAway _ w hw) (hKeyAway _ w hw) h
    · intro j hj
      exact nativeCCZUseAdvance_control_at split tracks π stage chart s t raw bit order cell j (fun _ => hj i g) h
  | syndrome =>
    rw [hRound] at hStep
    exact hPatch (node.syndromePacket member) (node.decoderInputPacket member) _ hStep
  | outerDecoder =>
    rw [hRound] at hStep
    exact hPatch (node.decoderInputPacket member) (node.decoderInputPacket member) _ hStep
  | decoderH g =>
    rw [hRound] at hStep
    exact hPatch (cczDecoderHKeyPacket node member g) (cczDecoderHRecipient node g) _ hStep

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZEffectivePadAgreement


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode
open scoped Classical

noncomputable section

/-- Two original controllers agree on every effective live pad in these physical slots.
The original fallback records may differ wherever a retained pad was already installed. -/
structure CCZEffectivePadAgreement {v : ℕ} (slots : Set ℕ) (left right : ℕ → Pad (Positions v))
    (s t : NativeCCZKeyState v) : Prop where
  size : s.pads.length = t.pads.length
  controls : s.controls = t.controls
  live : ∀ i ∈ slots, (s.pads[i]?.getD none).getD (left i) = (t.pads[i]?.getD none).getD (right i)

namespace CCZEffectivePadAgreement

variable {v ambient : ℕ} {slots : Set ℕ} {left right : ℕ → Pad (Positions v)} {s t : NativeCCZKeyState v}

theorem writeControl (h : CCZEffectivePadAgreement slots left right s t) (i : ℕ) (word : Str) :
    CCZEffectivePadAgreement slots left right (s.writeControl i word) (t.writeControl i word) :=
  ⟨h.size,congrArg (fun cs : List Str => cs.set i word) h.controls,h.live⟩

theorem writePads (h : CCZEffectivePadAgreement slots left right s t) {rows : ℕ}
    (addresses : Fin rows → ℕ) (keys : RegisterKeys v rows) :
    CCZEffectivePadAgreement slots left right (s.writePads addresses keys) (t.writePads addresses keys) := by
  let step := fun (ps : List (Option (Pad (Positions v)))) (r : Fin rows) => ps.set (addresses r) (some (keys r))
  let read (fallback : ℕ → Pad (Positions v)) (ps : List (Option (Pad (Positions v)))) (j : ℕ) :=
    (ps[j]?.getD none).getD (fallback j)
  have run (rs : List (Fin rows)) (p q : List (Option (Pad (Positions v))))
      (hLen : p.length = q.length) (hp : ∀ j ∈ slots, read left p j = read right q j) :
      ∀ j ∈ slots, read left (rs.foldl step p) j = read right (rs.foldl step q) j := by
    induction rs generalizing p q with
    | nil => exact hp
    | cons r rest ih =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih
      · simpa only [step,List.length_set] using hLen
      · intro j hj
        unfold read step
        by_cases he : addresses r = j
        · subst j
          by_cases hFit : addresses r < p.length
          · have hFit' : addresses r < q.length := hLen ▸ hFit
            rw [List.getElem?_eq_getElem (by simpa only [List.length_set] using hFit),
              List.getElem?_eq_getElem (by simpa only [List.length_set] using hFit'),
              List.getElem_set_self,List.getElem_set_self]
            rfl
          · rw [List.set_eq_of_length_le (Nat.le_of_not_gt hFit),
                List.set_eq_of_length_le (hLen ▸ Nat.le_of_not_gt hFit)]
            exact hp _ hj
        · rw [List.getElem?_set_ne he,List.getElem?_set_ne he]
          exact hp _ hj
  refine ⟨(s.writePads_length _ _).trans (h.size.trans (t.writePads_length _ _).symm),h.controls,?_⟩
  exact run (List.finRange rows) s.pads t.pads h.size h.live

/-- Read the same ordered physical packet bank under the two original fallback records. -/
theorem readKeys (h : CCZEffectivePadAgreement slots left right s t) {roles : ℕ} {l r : List Str}
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (originL : Fin roles → NativeRosterKeyOrigin v l) (originR : Fin roles → NativeRosterKeyOrigin v r)
    (hSlots : ∀ j, packetKeyAddress place (by positivity) j ∈ slots)
    (hl : ∀ j, nativeCCZFallbackPad (originL j) = left (packetKeyAddress place (by positivity) j))
    (hr : ∀ j, nativeCCZFallbackPad (originR j) = right (packetKeyAddress place (by positivity) j)) :
    s.live place originL = t.live place originR := by
  funext j
  let addr :=  packetKeyAddress place (by positivity) j
  change (s.pads[addr]?.getD none).getD (nativeCCZFallbackPad (originL j)) =
    (t.pads[addr]?.getD none).getD (nativeCCZFallbackPad (originR j))
  rw [hl,hr,h.live _ (hSlots j)]

theorem applyPatch (h : CCZEffectivePadAgreement slots left right s t) {reads writes : ℕ} {l r : List Str}
    (P : NativeCCZPlacedUse v reads writes ambient l) (Q : NativeCCZPlacedUse v reads writes ambient r)
    (hWrite : P.write = Q.write) (keys : Option (RegisterKeys v writes)) :
    Option.Rel (CCZEffectivePadAgreement slots left right) (P.applyPatch s keys) (Q.applyPatch t keys) := by
  unfold NativeCCZPlacedUse.applyPatch
  rw [← hWrite]
  cases keys with
  | none => exact Option.Rel.none
  | some keys => exact Option.Rel.some (h.writePads _ keys)

theorem applyControl (h : CCZEffectivePadAgreement slots left right s t) (i : ℕ) (answer : Option (Bool × Bool)) :
    Option.Rel (CCZEffectivePadAgreement slots left right)
      (answer.map fun bits => s.writeControl i [bits.1,bits.2]) (answer.map fun bits => t.writeControl i [bits.1,bits.2]) := by
  cases answer with
  | none => exact Option.Rel.none
  | some bits => exact Option.Rel.some (h.writeControl i [bits.1,bits.2])

end CCZEffectivePadAgreement

/-- A native use cut preserves effective pad agreement and equal controls while the original
records of already installed pads and unobserved slots can vary independently. -/
theorem nativeCCZUseAdvance_effectiveAgreement {v ambient : ℕ} {l r : List Str} {slots : Set ℕ}
    {fallbackL fallbackR : ℕ → Pad (Positions v)}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (stage : Fin 10) (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient l)
    (Q : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient r)
    (s t : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (cell : ℕ)
    (h : CCZEffectivePadAgreement slots fallbackL fallbackR s t)
    (hRead : P.read = Q.read) (hWrite : P.write = Q.write)
    (hReadSlots : ∀ i, packetKeyAddress P.read (by positivity) i ∈ slots)
    (hWriteSlots : ∀ i, packetKeyAddress P.write (by positivity) i ∈ slots)
    (hReadL : ∀ i, nativeCCZFallbackPad (P.readOrigin i) = fallbackL (packetKeyAddress P.read (by positivity) i))
    (hReadR : ∀ i, nativeCCZFallbackPad (Q.readOrigin i) = fallbackR (packetKeyAddress Q.read (by positivity) i))
    (hWriteL : ∀ i, nativeCCZFallbackPad (P.writeOrigin i) = fallbackL (packetKeyAddress P.write (by positivity) i))
    (hWriteR : ∀ i, nativeCCZFallbackPad (Q.writeOrigin i) = fallbackR (packetKeyAddress Q.write (by positivity) i)) :
    Option.Rel (CCZEffectivePadAgreement slots fallbackL fallbackR)
      (nativeCCZUseAdvance split tracks π s raw decoded order cell stage P)
      (nativeCCZUseAdvance split tracks π t raw decoded order cell stage Q) := by
  have hR (a b : NativeCCZKeyState v) (hh : CCZEffectivePadAgreement slots fallbackL fallbackR a b) :
      P.readKeys a = Q.readKeys b := by
    unfold NativeCCZPlacedUse.readKeys
    rw [← hRead]
    exact hh.readKeys P.read _ _ hReadSlots hReadL (hRead ▸ hReadR)
  have hW (a b : NativeCCZKeyState v) (hh : CCZEffectivePadAgreement slots fallbackL fallbackR a b) :
      P.writeKeys a = Q.writeKeys b := by
    unfold NativeCCZPlacedUse.writeKeys
    rw [← hWrite]
    exact hh.readKeys P.write _ _ hWriteSlots hWriteL (hWrite ▸ hWriteR)
  have hPre : CCZEffectivePadAgreement slots fallbackL fallbackR (P.applyOpening stage s) (Q.applyOpening stage t) := by
    unfold NativeCCZPlacedUse.applyOpening
    rw [← hRead,← hR s t h]
    exact h.writePads _ _
  fin_cases stage
  · change Option.Rel _ (P.applyPatch (P.applyOpening 0 s)
        (nativeCCZAuthenticatedHKeys π (P.readKeys (P.applyOpening 0 s)) (0 : Fin 6) (1 : Fin 6) (P.writeKeys (P.applyOpening 0 s) (0 : Fin 1)) raw))
      (Q.applyPatch (Q.applyOpening 0 t)
        (nativeCCZAuthenticatedHKeys π (Q.readKeys (Q.applyOpening 0 t)) (0 : Fin 6) (1 : Fin 6) (Q.writeKeys (Q.applyOpening 0 t) (0 : Fin 1)) raw))
    erw [← hR _ _ hPre,← hW _ _ hPre]
    exact hPre.applyPatch P Q hWrite _
  · change Option.Rel _ ((nativeCCZAuthenticatedControl .x π (P.readKeys (P.applyOpening 1 s) (0 : Fin 2)) raw order).map
        (fun bits => (P.applyOpening 1 s).writeControl cell [bits.1,bits.2]))
      ((nativeCCZAuthenticatedControl .x π (Q.readKeys (Q.applyOpening 1 t) (0 : Fin 2)) raw order).map
        (fun bits => (Q.applyOpening 1 t).writeControl cell [bits.1,bits.2]))
    erw [← hR _ _ hPre]
    exact hPre.applyControl cell _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) (0 : Fin 2) (1 : Fin 2) (P.writeKeys s (0 : Fin 1)) raw))
      (Q.applyPatch t (nativeCCZAuthenticatedHKeys π (Q.readKeys t) (0 : Fin 2) (1 : Fin 2) (Q.writeKeys t (0 : Fin 1)) raw))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 0 π (P.readKeys s) (P.writeKeys s) raw decoded))
      (Q.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 0 π (Q.readKeys t) (Q.writeKeys t) raw decoded))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) (0 : Fin 2) (1 : Fin 2) (P.writeKeys s (0 : Fin 1)) raw))
      (Q.applyPatch t (nativeCCZAuthenticatedHKeys π (Q.readKeys t) (0 : Fin 2) (1 : Fin 2) (Q.writeKeys t (0 : Fin 1)) raw))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _
  · change Option.Rel _ ((nativeCCZAuthenticatedControl .z π (P.readKeys s (0 : Fin 1)) raw order).map
        (fun bits => s.writeControl cell [bits.1,bits.2]))
      ((nativeCCZAuthenticatedControl .z π (Q.readKeys t (0 : Fin 1)) raw order).map
        (fun bits => t.writeControl cell [bits.1,bits.2]))
    rw [← hR _ _ h]
    exact h.applyControl cell _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 1 π (P.readKeys s) (P.writeKeys s) raw decoded))
      (Q.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 1 π (Q.readKeys t) (Q.writeKeys t) raw decoded))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _
  · change Option.Rel _ ((nativeCCZAuthenticatedControl .z π (P.readKeys s (0 : Fin 1)) raw order).map
        (fun bits => s.writeControl cell [bits.1,bits.2]))
      ((nativeCCZAuthenticatedControl .z π (Q.readKeys t (0 : Fin 1)) raw order).map
        (fun bits => t.writeControl cell [bits.1,bits.2]))
    rw [← hR _ _ h]
    exact h.applyControl cell _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 2 π (P.readKeys s) (P.writeKeys s) raw decoded))
      (Q.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 2 π (Q.readKeys t) (Q.writeKeys t) raw decoded))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) (0 : Fin 2) (1 : Fin 2) (P.writeKeys s (0 : Fin 1)) raw))
      (Q.applyPatch t (nativeCCZAuthenticatedHKeys π (Q.readKeys t) (0 : Fin 2) (1 : Fin 2) (Q.writeKeys t (0 : Fin 1)) raw))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _

end
end QSampVerif.TriorthogonalCCZ

end


