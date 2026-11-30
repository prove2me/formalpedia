-- Prove2me | Definitions.hex_be.hex_00.Def_LinearSetReconciliation327_Main_B65_13Part1Chunk6116db1bChunkce478f8e
-- name    : LinearSetReconciliation327_Main_B65_13Part1Chunk6116db1bChunkce478f8e
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T06:37:36.682905+00:00
-- url     : https://prove2.me/theorems/be00f8d0-fdca-427a-a850-572b2ed0902c
-- title:
--   Theorem 6.5 supporting machine proof B65_13Part1Chunk6116db1bChunkce478f8e
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_d1.hex_a3.Def_LinearSetReconciliation327_Main_B65_13Part1Chunk5fa81355
set_option autoImplicit false

section S_HintPlacedBinaryLeaves20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintPlacedStore_total (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (E : RAMEnv)
    (W Bc header node seed first N : ℕ)
    (hWidth : E.W = W) (hW : 0 < W) (hWord : 2 < 2 ^ W) :
    let D := hintDecoderTables S H hR W Bc header
    let offsets := fun i => D.placement.inputWord i * E.W
    HintPlacedSubtree (crFamily S) H D (.store N) node seed →
    (node = 0 → N ≤ synLen (crFamily S) R) →
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W →
    hintDecoderDetEnd S H D header < 2 ^ W →
    HintEventSlice D first (hintTreeEvents (crFamily S) offsets (.store N) node seed (offsets node)) →
    ∀ keep : (ℕ → ℕ) → Prop,
      (∀ m m', HintSubtreeFrame D node 1 m m' → keep m → keep m') →
      (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
      HintDecoderPhase S H D E header first 1 keep
        (fun m => HintBinaryMemory m (D.placement.arena node).result N ∧ keep m) := by
  subst W
  let D := hintDecoderTables S H hR E.W Bc header
  let L := D.placement
  let A := L.arena node
  let word := L.inputWord node
  let maxAddr := hintArenaStart D.heap D.stride D.infos.length
  dsimp only
  intro hp hRoot hMem hDet hSlice keep hKeep hCursor
  change maxAddr * E.W < 2 ^ E.W at hMem
  change hintDecoderDetEnd S H D header < 2 ^ E.W at hDet
  have g := hintDecoderTables_placedMemory S H hR (.store N) E.W Bc header node seed hp hRoot
  have hSpan : node + 1 ≤ D.infos.length := hp.span
  have hAFinal : A.limit ≤ maxAddr := g.own.trans (hintArenaStart_mono D.heap D.stride hSpan)
  have hAWord : A.limit < 2 ^ E.W := by
    have hh : maxAddr ≤ maxAddr * E.W := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left maxAddr (show 1 ≤ E.W from hW)
    exact (hAFinal.trans hh).trans_lt hMem
  have hRes : A.result + N < A.limit := g.limit
  have hHeap : D.heap ≤ A.payload := g.payload ▸ Nat.le_add_right _ _
  have hTran : A.transcript ≤ A.result :=
    g.hints.trans ((Nat.le_add_right _ _).trans g.result.le)
  have hCtrl : D.control + 2 < A.result :=
    g.scratch.trans_le (g.list.trans (g.heap.trans (hHeap.trans (g.transcript.trans hTran))))
  have hAddrFit : word * E.W + N < 2 ^ E.W :=
    hintWordSpan_lt E.W _ _ maxAddr hW (g.packed.trans (hTran.trans
      ((Nat.le_add_right _ _).trans (hRes.le.trans hAFinal)))) hMem
  have hEvent : D.events[first]? = some (.store node (word * E.W) N) := by
    have hh := hSlice.read 0 (by change 0 < 1; decide)
    rw [Nat.add_zero] at hh
    exact hh
  have hDesc (pos : Fin D.events.length) :
      hintEventDescriptor header D.events (hintEventRecord S H L) pos.val + 3 < 2 ^ E.W := by
    apply lt_of_le_of_lt (Nat.add_le_add_left ?_ _) ((hintDecoderEvent_end S H D header pos).trans_lt hDet)
    rw [hintEventRecord_length]
    cases D.events[pos.val] <;> simp [HintTreeEvent.recordLength]
  exact hintStoreAt_total S H D E header node first word N keep rfl hWord hEvent
    hCtrl (by omega : A.result < 2 ^ E.W) (by omega : word * E.W < 2 ^ E.W)
    ⟨hW, by omega, by omega, (show A.result + N ≤ 2 ^ E.W by omega), hAddrFit.le, (g.readable hW).trans_le hTran⟩
    (fun pos _ => hDesc pos) g.outsideCursor.symm
    (fun m m' hf hk => hKeep m m' (g.result_frame hRes.le hf) hk) hCursor

noncomputable def hintPlacedCR_total (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (E : RAMEnv) (up previous : ℕ → ℕ)
    (W Bc header node seed first N t : ℕ)
    (hHeader : 3 < header) (hWidth : E.W = W) (hW : 0 < W) (hWord : 11 < 2 ^ W)
    (hSmall : (S.data N t).W + 1 < W)
    (hN : 1 ≤ N) (ht : t ≤ N) :
    let D := hintDecoderTables S H hR W Bc header
    let offsets := fun i => D.placement.inputWord i * E.W
    E.det = D.det S H up previous header R.N →
    HintPlacedSubtree (crFamily S) H D (.cr N t) node seed →
    (node = 0 → (S.data N t).R ≤ synLen (crFamily S) R) →
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W →
    hintDecoderDetEnd S H D header < 2 ^ W →
    HintEventSlice D first (hintTreeEvents (crFamily S) offsets (.cr N t) node seed (offsets node)) →
    ∀ keep : (ℕ → ℕ) → Prop,
      (∀ m m', HintSubtreeFrame D node 1 m m' → keep m → keep m') →
      (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
      HintDecoderPhase S H D E header first 1
        (fun m => HintNodeFreshTail D node 1 m ∧ keep m)
        (fun m => HintBinaryMemory m (D.placement.arena node).result N ∧ keep m) := by
  subst W
  let D := hintDecoderTables S H hR E.W Bc header
  let L := D.placement
  let A := L.arena node
  let word := L.inputWord node
  let arena := hintArenaStart D.heap D.stride
  let maxAddr := arena D.infos.length
  let data := S.data N t
  let spill := A.crRegisters + 16
  let spillSize := 2 ^ (data.W + 1) + 1
  dsimp only
  intro hDet hp hRoot hMem hDetEnd hSlice keep hKeep hCursor
  change maxAddr * E.W < 2 ^ E.W at hMem
  change hintDecoderDetEnd S H D header < 2 ^ E.W at hDetEnd
  have g := hintDecoderTables_placedMemory S H hR (.cr N t) E.W Bc header node seed hp hRoot
  have hSpan : node + 1 ≤ D.infos.length := hp.span
  have hAFinal : A.limit ≤ maxAddr := g.own.trans (hintArenaStart_mono D.heap D.stride hSpan)
  have hAWord : A.limit < 2 ^ E.W := by
    have hh : maxAddr ≤ maxAddr * E.W := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left maxAddr (show 1 ≤ E.W from hW)
    exact (hAFinal.trans hh).trans_lt hMem
  have hRes : A.result + N < A.limit := g.limit
  have hHeap : D.heap ≤ A.payload := g.payload ▸ Nat.le_add_right _ _
  have hTran : A.transcript ≤ A.result :=
    g.hints.trans ((Nat.le_add_right _ _).trans g.result.le)
  have hCtrl : D.control + 2 < A.result :=
    g.scratch.trans_le (g.list.trans (g.heap.trans (hHeap.trans (g.transcript.trans hTran))))
  have hInfo : L.info node = hintNodeInfo (crFamily S) (.cr (P := H) N t) node seed :=
    HintPlacedSubtree.info S H hR (.cr N t) E.W Bc header node seed hp
  have hArea : A = hintNodeArena (arena node) E.W data.R 0 0 0 N data.R data.W (crSourceSteps S N t) := by
    change hintArenaFor S H E.W (L.info node) (arena node) = _
    rw [hInfo]
    rfl
  have hEnd : A.limit = spill + spillSize + crSourceSteps S N t + 1 := by
    unfold spill
    rw [hArea]
    rfl
  have hReg : A.result + N < A.crRegisters := by
    rw [hArea]
    dsimp only [hintNodeArena]
    omega
  have hSpill : A.result ≤ spill := by unfold spill; omega
  have hSpillFit : spill + spillSize + crSourceSteps S N t + 1 < 2 ^ E.W := hEnd ▸ hAWord
  have hAddrFit : word * E.W + data.R < 2 ^ E.W :=
    hintWordSpan_lt E.W _ _ maxAddr hW (g.packed.trans (hTran.trans
      ((Nat.le_add_right _ _).trans (hRes.le.trans hAFinal)))) hMem
  have hEvent : D.events[first]? = some (.decodeLeaf node (word * E.W) N t) := by
    have hh := hSlice.read 0 (by change 0 < 1; decide)
    rw [Nat.add_zero] at hh
    exact hh
  have hDesc (pos : Fin D.events.length) (hh : pos.val = first) :
      hintEventDescriptor header D.events (hintEventRecord S H L) pos.val + 11 < 2 ^ E.W := by
    have he : D.events[pos.val]? = some (.decodeLeaf node (word * E.W) N t) := by rw [hh]; exact hEvent
    have heq := Option.some.inj ((List.getElem?_eq_getElem (l := D.events) pos.isLt).symm.trans he)
    apply lt_of_le_of_lt (Nat.add_le_add_left ?_ _) ((hintDecoderEvent_end S H D header pos).trans_lt hDetEnd)
    rw [hintEventRecord_length, heq]
    simp [HintTreeEvent.recordLength]
  let cr := hintCRTableBlock data.W data.det
  have hAux : D.nodeAux S H Bc node =
      [hintSubtreeBlock (crFamily S) E.W D.control Bc (.cr N t) seed A.saveOffset, hintEmptyDetBlock, cr] := by
    change hintNodeAuxBlocks S H E.W D.control Bc (L.info node) A = _
    rw [hInfo]
    rfl
  let i : Fin D.infos.length := ⟨node, by omega⟩
  let j : Fin (D.nodeAux S H Bc i.val).length := ⟨2, by change 2 < (D.nodeAux S H Bc node).length; rw [hAux]; exact Nat.lt_succ_self 2⟩
  have hAt := hintDecoderTables_aux_At S H hR E up previous E.W Bc header hHeader hDet i j
  have hLen := hintDecoderTables_aux_end S H hR E.W Bc header i j
  have hc : (D.nodeAux S H Bc i.val)[j.val] = cr := by
    have ho : (D.nodeAux S H Bc i.val)[j.val]? = some cr :=
      congrArg (fun a : List HintDetBlock => a[2]?) hAux
    exact Option.some.inj ((List.getElem?_eq_getElem (l := D.nodeAux S H Bc i.val) j.isLt).symm.trans ho)
  have hAddr : L.crTable node = D.auxAddress S H Bc header i.val j.val :=
    (hintDecoderTables_aux_addresses S H hR E.W Bc header node 0).2.2.1
  rw [hc, ← hAddr] at hAt hLen
  have hCrFit : L.crTable node + 2 ^ data.W < 2 ^ E.W := by
    have hh := hLen.trans_lt hDetEnd
    change L.crTable node + (2 ^ data.W + 1) < 2 ^ E.W at hh
    omega
  let p := hintCRAt_total S H D E header node first word N t keep rfl rfl hW hN ht hWord hEvent
    hCtrl hReg hSpillFit hSmall hCrFit hAddrFit
    ((g.readable hW).trans_le (hTran.trans hSpill)) hAt hDesc g.outsideCursor.symm
    (fun m m' hf hk => hKeep m m' (g.result_frame (show spill + spillSize + crSourceSteps S N t + 1 ≤ A.limit by rw [hEnd]) hf) hk)
    hCursor
  change HintDecoderPhase S H D E header first 1
    (fun m => HintNodeFreshTail D node 1 m ∧ keep m)
    (fun m => HintBinaryMemory m A.result N ∧ keep m)
  refine p.adapt Nat.zero_lt_one ?_ (fun _ h => h) ?_ ?_
  · rintro m ⟨hf, hk⟩
    have hSpillBound : spill + spillSize ≤ arena (node + 1) := by
      apply le_trans ?_ g.own
      rw [hEnd]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    exact ⟨hf.words hSpill hSpillBound, hk⟩
  · rintro m v ⟨h, hk⟩
    exact ⟨h.update_below v hCtrl, hCursor m v hk⟩
  · rintro m v ⟨h, hk⟩
    exact ⟨(fun q hq => by
      rw [Function.update_of_ne (by omega : A.result + q ≠ D.control + 2)]
      exact h q hq), hCursor m v hk⟩

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedStore_total
#print axioms LinearSetReconciliation327.Main.hintPlacedCR_total
end S_HintPlacedBinaryLeaves20261120


