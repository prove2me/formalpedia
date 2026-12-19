-- Prove2me | Definitions.hex_b8.hex_e8.Def_CVQC_CCZ_e9c3939da9
-- name    : CVQC_CCZ_e9c3939da9
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:35:14.186608+00:00
-- url     : https://prove2.me/theorems/b8e8f2d9-c631-501f-8aa1-a9172cf1d0cd
-- title:
--   CCZ Native Original Outside Coordinates
-- statement:
--   - **CCZ Native Original Outside Coordinates.** Outside the current original node bank, the prepared factors are the live magic origins and the original auxiliary jobs of later nodes.
--   - **CCZ Controller From Four.** Recover the original CCZ controller and identify its bank with the literal Four forest before running any CCZ command. The same controller then governs all strict extensions of that original transcript.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOutsideCoordinates](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOutsideCoordinates.lean), [Lem_QSampVerif_ProtocolCCZControllerFromFour](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZControllerFromFour.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOutsideCoordinates.lean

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

import Definitions.hex_6e.hex_60.Def_CVQC_CCZ_4ac5ec77d4
import Definitions.hex_de.hex_b8.Def_CVQC_CCZ_9b7381f58f
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
import Definitions.hex_11.hex_d2.Def_CVQC_TargetCircuit_dfeff27f3d


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalOutsideCoordinates


set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

/-- Outside the current original node bank, the prepared factors are
the live magic origins and the original auxiliary jobs of later nodes. -/
abbrev OriginalCCZOutsideGroup {depth : ℕ} (done future : List (CCZTreeNode depth)) (node : CCZTreeNode depth) :=
  {s : MagicSource depth // s ∈ cczLiveSources done \ node.childSources} ⊕
    ({p : CCZTreeNode depth // p ∈ future} × CCZPreparedAuxJob)

def originalCCZOutsideGroupWidth {depth : ℕ} {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth} :
    OriginalCCZOutsideGroup done future node → ℕ
  | .inl _ => 3
  | .inr a => a.2.kind.logicalWires

def originalCCZOutsideGroupPacket {depth : ℕ} {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (member : CCZPublicMembers depth) :
    (Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) → CCZTreePacket depth
  | ⟨.inl a,r⟩ => a.1.packet member r
  | ⟨.inr (a,j),r⟩ => .inr (a.1,j.nodePacket r)

private theorem cvqcPrivate1_originalCCZOutsideGroupPacket_mem {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (a : Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) :
    originalCCZOutsideGroupPacket member a ∈ originalCCZOutsidePackets member done future node := by
  rcases a with ⟨(a|⟨a,j⟩),r⟩
  · exact Or.inl ⟨a.1,a.2,r,rfl⟩
  · exact Or.inr ⟨a.1,a.2,j.nodePacket r,rfl⟩

theorem magicSource_packet_pair_injective {depth : ℕ} (member : CCZPublicMembers depth) :
    Function.Injective (fun a : MagicSource depth × Fin 3 => a.1.packet member a.2) := by
  rintro ⟨(a|a),r⟩ ⟨(b|b),s⟩ h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
    rfl
  · cases h
  · cases h
  · obtain ⟨rfl,he⟩ := Prod.mk.inj (Sum.inr.inj h)
    have h' := CCZNodeAuxPacket.retained_injective (member a) he
    cases h'
    rfl

private theorem cvqcPrivate1_originalCCZOutsideGroupPacket_injective {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    Function.Injective
      (originalCCZOutsideGroupPacket (done := done) (future := future) (node := node) member) := by
  have hSep (a b : CCZTreeNode depth) (ha : a ∈ done) (hb : b ∈ future) : a ≠ b :=
    (List.pairwise_append.mp (hOrder ▸ cczTreeNodeOrder_pairwise)).2.2 a ha b (List.mem_cons_of_mem _ hb) |>.1
  have hCross (a : {s : MagicSource depth // s ∈ cczLiveSources done \ node.childSources})
      (b : {p : CCZTreeNode depth // p ∈ future}) (r : Fin 3) (u : CCZNodeAuxPacket) :
      a.1.packet member r ≠ .inr (b.1,u) := by
    obtain ⟨(a|a),ha⟩ := a
    · intro h
      cases h
    · intro h
      exact hSep a b (mem_cczLiveSources.mp (Finset.mem_sdiff.mp ha).1).1 b.2
        (congrArg Prod.fst (Sum.inr.inj h))
  rintro ⟨(a|⟨a,i⟩),r⟩ ⟨(b|⟨b,j⟩),s⟩ h
  · have hh : (a.1,r) = (b.1,s) := magicSource_packet_pair_injective member
      (show a.1.packet member r = b.1.packet member s from h)
    have hab : a = b := Subtype.ext (congrArg Prod.fst hh)
    have hrs : r = s := congrArg Prod.snd hh
    cases hab
    cases hrs
    rfl
  · exact False.elim (hCross a b r (j.nodePacket s) h)
  · exact False.elim (hCross b a s (i.nodePacket r) h.symm)
  · obtain ⟨hab,hij⟩ := Prod.mk.inj (Sum.inr.inj h)
    have hPair : (⟨i,r⟩ : Σ j : CCZPreparedAuxJob, Fin j.kind.logicalWires) = ⟨j,s⟩ :=
      originalCCZPreparedAuxPacketEquiv.injective hij
    have hSub : a = b := Subtype.ext hab
    cases hSub
    cases hPair
    rfl

/-- Reindex every still-live packet of the exact outside chart by its
original resource factor and its within-resource endpoint. -/
noncomputable def originalCCZOutsidePacketEquiv {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    (Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) ≃
      originalCCZOutsidePackets member done future node :=
  Equiv.ofBijective (fun a => ⟨originalCCZOutsideGroupPacket member a,cvqcPrivate1_originalCCZOutsideGroupPacket_mem member a⟩)
    ⟨fun _ _ h => cvqcPrivate1_originalCCZOutsideGroupPacket_injective member hOrder (congrArg Subtype.val h), by
      rintro ⟨p,(⟨a,ha,r,hr⟩|⟨n,hn,u,hu⟩)⟩
      · exact ⟨⟨.inl ⟨a,ha⟩,r⟩,Subtype.ext hr⟩
      · let a := originalCCZPreparedAuxPacketEquiv.symm u
        have hAux : a.1.nodePacket a.2 = u := originalCCZPreparedAuxPacketEquiv.apply_symm_apply u
        exact ⟨⟨.inr (⟨n,hn⟩,a.1),a.2⟩,Subtype.ext ((congrArg (fun x => Sum.inr (n,x)) hAux).trans hu)⟩⟩

noncomputable def originalCCZOutsidePacketIndex {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :=
  (originalCCZOutsidePacketEquiv member hOrder).trans (Fintype.equivFin (originalCCZOutsidePackets member done future node))

/-- The product of the clear outside groups in the original outside
packet order. Each group may itself be an arbitrary joint column. -/
noncomputable def originalCCZOutsideBareProduct {v depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ψ : (g : OriginalCCZOutsideGroup done future node) →
      RegisterBasis v (originalCCZOutsideGroupWidth g) → ℂ) :
    RegisterBasis v (Fintype.card (originalCCZOutsidePackets member done future node)) → ℂ :=
  fun x => ∏ g, ψ g (fun r => x (originalCCZOutsidePacketIndex member hOrder ⟨g,r⟩))

theorem originalCCZOutsideBareProduct_weight {v depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ψ : (g : OriginalCCZOutsideGroup done future node) →
      RegisterBasis v (originalCCZOutsideGroupWidth g) → ℂ)
    (hNorm : ∀ g, nativePlainMass (ψ g) = 1) :
    nativePlainMass (originalCCZOutsideBareProduct member hOrder ψ) = 1 := by
  let E := (originalCCZOutsidePacketIndex member hOrder).symm.arrowCongr (Equiv.refl (Report v))
  let f (x : (Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) → Report v) :=
    ∏ g, ψ g (fun r => x ⟨g,r⟩)
  calc
    _ = nativePlainMass f := E.sum_comp (fun x => ‖f x‖ ^ 2)
    _ = ∏ g, nativePlainMass (ψ g) := originalCCZPacketProduct_weight ψ
    _ = 1 := Finset.prod_eq_one (fun g _ => hNorm g)

/-- The uniform original outside pad table acts on exactly the same
variable-width factors as the original physical frontier. -/
theorem originalCCZOutsideBareProduct_pad {v depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v (Fintype.card (originalCCZOutsidePackets member done future node)))
    (ψ : (g : OriginalCCZOutsideGroup done future node) →
      RegisterBasis v (originalCCZOutsideGroupWidth g) → ℂ)
    (x : RegisterBasis v (Fintype.card (originalCCZOutsidePackets member done future node))) :
    let E := originalCCZOutsidePacketIndex member hOrder
    (packetBankPadMatrix π k *ᵥ originalCCZOutsideBareProduct member hOrder ψ) x =
      ∏ g, (packetBankPadMatrix π (fun r => k (E ⟨g,r⟩)) *ᵥ ψ g) (fun r => x (E ⟨g,r⟩)) := by
  intro E
  let f := originalCCZOutsideBareProduct member hOrder ψ
  have hf : (fun z => f (z ∘ E.symm)) = fun z => ∏ g, ψ g (fun r => z ⟨g,r⟩) := by
    funext z
    unfold f originalCCZOutsideBareProduct
    apply Finset.prod_congr rfl
    intro g _
    apply congrArg (ψ g)
    funext r
    exact congrArg z (E.symm_apply_apply ⟨g,r⟩)
  change (packetBankPadMatrix π k *ᵥ f) x = _
  rw [packetBankPadMatrix_at_equiv E π k f x,hf,originalCCZPacketProduct_pad]
  rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

theorem originalCCZOutsidePacketIndex_wire (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (a : Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g))
    (u : Fin (3*7^v)) :
    P.originalCCZPacketPlace (originalCCZOutsidePackets member done future node)
        (originalCCZOutsidePacketIndex member hOrder a,u) =
      P.place (originalCCZOutsideGroupPacket member a,u) := by
  change P.place (((Fintype.equivFin (originalCCZOutsidePackets member done future node)).symm
    (originalCCZOutsidePacketIndex member hOrder a)).1,u) = _
  rw [originalCCZOutsidePacketIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

/-- The outside word of the original ambient workspace reads each
prepared group at its actual physical packet address. -/
theorem originalCCZOutsidePacketIndex_report (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) (x : Qubits ambient)
    (a : Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) :
    (ambientPacketBasis (P.originalCCZPacketPlace (originalCCZOutsidePackets member done future node)) x).1
        (originalCCZOutsidePacketIndex member hOrder a) =
      P.decoderPacketReport x (originalCCZOutsideGroupPacket member a) := by
  funext p
  rw [ambientPacketBasis_used,P.originalCCZOutsidePacketIndex_wire]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZControllerFromFour


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ TrapCode

attribute [local irreducible] protocolScale Fintype.equivFin

/-- Recover the original CCZ controller and identify its bank with the
literal Four forest before running any CCZ command. The same controller
then governs all strict extensions of that original transcript. -/
theorem protocolOriginalCCZController_fromFour {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape referenceTape : Str) (past tr : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let cut := front.rounds x
    let begin := beforeCCZ.rounds x
    let count := protocolCCZDistillationRounds lam C
    let done := prior.rounds x
    let boundary := (offset x).length
    let orig := protocolRosterPlansFromTape lam C boundary tape
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let bits := protocolCoinPrecision μ
    let core := (Pprep lam C).n
    let base := (physicalBase x).length
    done = begin+count →
    (∀ q : Transcript, q.length < done → V.next (V.view x tape q) = prior.next (prior.view x tape q)) →
    past.length = cut+1 → (front.output (front.view x tape (past.take cut))).isSome = true →
    past <+: tr → tr.length = begin → beforeCCZ.output (beforeCCZ.view x tape tr) = some [] → orig = plans →
    ∀ (F : FourRosterReplay v depth bits base core start (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
      (protocolPrivatePermutation lam C boundary tape) (protocolPreparationJobs lam C)
      (protocolPreparationRunTapes lam C boundary tape) (protocolCCZRecordedKeys S V lam C boundary tape past p)),
    ∃ R : NativeCCZRun v depth core,
      R.jobs = protocolPreparationJobs lam C ∧ R.horizon = count ∧
      R.orders = protocolDistillationOrderTable lam C boundary tape ∧
      F.targetAcceptedLayout.perm = flatTrapPermutation R.π ∧ F.targetAcceptedLayout.roster = R.roster ∧
      ∀ q : Transcript, tr <+: q →
        let view := V.view x tape q
        let current := R.stateAt split tracks begin (V.msgBound x) q
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape q) = current.map (fun _ => []) ∧
        ∀ h : q.length-begin < R.horizon, V.next view = (current.map (R.command split tracks (q.length-begin)
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] := by
  intro x μ v depth cut begin count done boundary orig plans p start bits core base
    hDone hNext hPast hPass hPrefix hBegin hPassFour hPlans F
  obtain ⟨R,hJobs,hHorizon,hOrder,hReplay⟩ := protocolOriginalCCZController_afterFour hFront hCCZ hCap lam C tape past tr
    hDone hNext hPast hPass hPrefix hBegin hPassFour
  have hCut : cut ≤ past.length := by rw [hPast]; exact Nat.le_succ _
  have hLen : cut ≤ tr.length := hCut.trans hPrefix.length_le
  have hTake : tr.take cut = past.take cut := by
    obtain ⟨rest,rfl⟩ := hPrefix
    exact List.take_append_of_le_length hCut
  have hAccept : (front.output (front.view x tape (tr.take cut))).isSome = true := by rwa [hTake]
  obtain ⟨B,hPerm,hRoster,_,_,_,hFourData⟩ := targetAcceptedLayout_fromFront_original hFront hAuth hLayout
    (hCap.trans hFrontCap) lam C tape tr R hLen hAccept (hReplay tr ⟨[],List.append_nil _⟩).1
  have hOriginal := TargetAcceptedLayout.matchesFourData_disclosure (V := V) hFront lam C tape referenceTape past tr B
    hPrefix hCut hPlans hFourData
  have hSame := B.eq_of_matchesFourData F hOriginal
  rw [hSame] at hPerm hRoster
  exact ⟨R,hJobs,hHorizon,hOrder,hPerm,hRoster,hReplay⟩

end QSampVerif.HNTest.NativeMeasurement

end


