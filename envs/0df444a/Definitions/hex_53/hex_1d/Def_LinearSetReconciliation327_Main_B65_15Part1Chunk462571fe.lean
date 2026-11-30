-- Prove2me | Definitions.hex_53.hex_1d.Def_LinearSetReconciliation327_Main_B65_15Part1Chunk462571fe
-- name    : LinearSetReconciliation327_Main_B65_15Part1Chunk462571fe
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T11:18:15.962763+00:00
-- url     : https://prove2.me/theorems/531d5772-5563-50a2-8950-37a9f072ed93
-- title:
--   Theorem 6.5 supporting machine proof B65_15Part1Chunk462571fe
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_b9.hex_c8.Def_LinearSetReconciliation327_Main_B65_15Support
import Definitions.hex_1a.hex_7a.Def_LinearSetReconciliation327_Main_HintUpdatePrepared20261120
import Definitions.hex_94.hex_1a.Def_LinearSetReconciliation327_Main_B65_09
import Definitions.hex_c2.hex_4b.Def_LinearSetReconciliation327_Main_B65_10
import Definitions.hex_37.hex_e8.Def_LinearSetReconciliation327_Main_B65_11
import Definitions.hex_46.hex_b8.Def_LinearSetReconciliation327_Main_B65_12
import Definitions.hex_f7.hex_f6.Def_LinearSetReconciliation327_Main_B65_13
import Definitions.hex_09.hex_59.Def_LinearSetReconciliation327_Main_B65_14
set_option autoImplicit false

section S_HintDirectBudget20261120
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace LinearSetReconciliation327.Main

theorem hintPlacedDirect_total_budget_follows (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (seedData : (hintSpec R).Seed)
    (up previous : ℕ → ℕ) (W Bc header node seed first N X Y t : ℕ)
    (J : Finset ℕ)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hSeed : seed < 2 ^ W)
    (hK : H.Nmax N X Y < 2 ^ W) (hEll : H.ell N X Y < 2 ^ W)
    (hBX : H.BX N X Y < 2 ^ W) (hBY : H.BY N X Y + 1 < 2 ^ W)
    (hmPos : 0 < H.rows X Y) (hm : H.rows X Y ≤ N) (hSteps : 0 < H.ell N X Y)
    (ht : t ≤ N)
    (hSmall : (S.data N t).W + 1 < W) (hCR : UpCRColumns (crFamily S) Bc N t)
    (U radius : ℕ) (base extra : ℕ) :
    let sch := H.scheme N X Y
    let T := Node.direct sch t
    let D := hintDecoderTables S H hR W Bc header
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let offsets := fun i => D.placement.inputWord i * W
    ∀
      (hBlock : BlockOf R seed (schemeNodes T))
      (hPlaced : HintPlacedSubtree (crFamily S) H D (.direct N X Y t) node seed)
      (hRoot : (node = 0 → synLen (crFamily S) T ≤ synLen (crFamily S) R))
      (hMem : hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W)
      (hDet : hintDecoderDetEnd S H D header < 2 ^ W)
      (hSlice : HintEventSlice D first (hintTreeEvents (crFamily S) offsets T node seed (offsets node)))
      (keep : (ℕ → ℕ) → Prop)
      (hKeep : (∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m'))
      (hCursor : (∀ m v, keep m → keep (Function.update m (D.control + 2) v)))
      (_hReadCost : 24 ≤ base)
      (_hRowCost : HintRowTimeBounds S H N X Y t Bc U radius base extra),
      HintBudgetFollows D.events first (hintTreeEvents (crFamily S) offsets T node seed (offsets node)).length (hintPlacedDirect_total (R := R) S H hR seedData up previous W Bc header node seed first N X Y t J hHeader hW hWord hBc hFit hSeed hK hEll hBX hBY hmPos hm hSteps ht hSmall hCR hBlock hPlaced hRoot hMem hDet hSlice keep hKeep hCursor).budget
        (fun e => base + (if e.linearWork then extra else 0)) := by
  dsimp only
  intro hBlock hPlaced hRoot hMem hDet hSlice keep hKeep hCursor hReadCost hRowCost
  with_unfolding_all simp only [hintPlacedDirect_total, id, hintAndRec_value]
  apply HintDecoderPhase.cast_budget_follows
  · simp only [hintTreeEvents_direct, hintDirectReads_length, List.length_append, List.length_map,
      List.length_range, hintResidualEvents_length]
    omega
  apply HintDecoderPhase.append_plain_budget_follows
  · apply HintDecoderPhase.relabel_budget_follows
    intro i hi e he
    change 24 ≤ base + (if e.linearWork then extra else 0)
    exact hReadCost.trans (Nat.le_add_right _ _)
  · apply hintPlacedRowTail_total_budget_follows
    exact hRowCost

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedDirect_total_budget_follows
end S_HintDirectBudget20261120
section S_HintPlacedRowTail20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintPlacedRowTail_phase (S : CRSourceBundle) (H : HintParams)
    {R T : Node} (hR : IsSchemeTree H R) (hT : IsSchemeTree H T)
    (seedData : (hintSpec R).Seed) (up previous : ℕ → ℕ)
    (W Bc header node seed first offset N X Y t : ℕ)
    (lr : (H.scheme N X Y).LocalSeed) (r : T.Seed) (x J : Finset ℕ) (keep : (ℕ → ℕ) → Prop)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hSeed : seed < 2 ^ W)
    (hK : H.Nmax N X Y < 2 ^ W) (hEll : H.ell N X Y < 2 ^ W)
    (hBX : H.BX N X Y < 2 ^ W) (hBY : H.BY N X Y + 1 < 2 ^ W)
    (hmPos : 0 < H.rows X Y) (hm : H.rows X Y ≤ N) (hSteps : 0 < H.ell N X Y)
    (ht : t ≤ N) (hx : x ⊆ Finset.range N) (hZ : (H.scheme N X Y).Z lr x J ≤ t)
    (hSmall : (S.data N t).W + 1 < W) (hCR : UpCRColumns (crFamily S) Bc N t) :
    let D := hintDecoderTables S H hR W Bc header
    let A := D.placement.arena node
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let sch := H.scheme N X Y
    let word := D.placement.inputWord node
    let arena := hintArenaStart D.heap D.stride
    let pack := HintMemoryWords W word (hintSketchVector (crFamily S) T r x)
    let ownFresh := fun (mem : ℕ → ℕ) => ∀ a, A.result ≤ a → a < arena (node + 1) → mem a = 0
    HintPlacedSubtree (crFamily S) H D hT node seed →
    (D.placement.info node).universeSize = N → (D.placement.info node).rowParams = some (X, Y) →
    (D.placement.info node).residualCapacity = t →
    (node = 0 → synLen (crFamily S) T ≤ synLen (crFamily S) R) →
    arena D.infos.length * W < 2 ^ W → hintDecoderDetEnd S H D header < 2 ^ W →
    offset + (S.data N t).R = word * W + synLen (crFamily S) T →
    (∀ (j : Fin (H.rows X Y)) (q : Fin (H.Nmax N X Y)) (s : Fin (H.ell N X Y)),
      E.coeff seed (j.val * H.ell N X Y * H.Nmax N X Y + q.val + s.val * H.Nmax N X Y) =
        (lr.2 j s q).val) →
    (∀ i : Fin N, E.permInv seed i.val = (lr.1.symm i).val) →
    H.rows X Y * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ W →
    (∀ q < sch.m, D.events[first + q]? = some (.finishRow node seed q)) →
    HintEventSlice D (first + sch.m) (hintResidualEvents (crFamily S) node offset sch.N t) →
    (∀ m, pack m → ∀ q : Fin (S.data N t).R, bitAt m W 0 (offset + q.val) =
      hintTruth (q.val ∈ (crFamily S).sketch N t x)) →
    (∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintDecoderPhase S H D E header first (sch.m + (1 + sch.N + 1 + 1))
      (fun m => HintBitmap m A.hints N J ∧ HintTranscriptCorrect sch lr x A.transcript (fun _ _ => True) m ∧
        pack m ∧ ownFresh m ∧ keep m)
      (fun m => HintBitmap m A.result N x ∧ keep m) := by
  let D := hintDecoderTables S H hR W Bc header
  let L := D.placement
  let A := L.arena node
  let det := D.det S H up previous header R.N
  let E := (hintSpec R).env W det seedData
  let sch := H.scheme N X Y
  let word := L.inputWord node
  let arena := hintArenaStart D.heap D.stride
  let maxAddr := arena D.infos.length
  let last := arena (node + T.nodeCount)
  let pack := HintMemoryWords W word (hintSketchVector (crFamily S) T r x)
  let ownFresh := fun (mem : ℕ → ℕ) => ∀ a, A.result ≤ a → a < arena (node + 1) → mem a = 0
  let data := S.data N t
  let words := wordsOf W data.R
  let spill := A.crRegisters + 16
  let spillSize := 2 ^ (data.W + 1) + 1
  let tailKeep := fun m => pack m ∧ keep m
  let rowKeep := fun m => HintFreshWords A.residual words m ∧ HintFreshWords spill spillSize m ∧ tailKeep m
  let bitmap := fun m => HintBitmap m A.hints N J
  let transcript := HintTranscriptCorrect sch lr x A.transcript (fun _ _ => True)
  dsimp only
  intro hp hInfoN hInfoXY hInfoT hRoot hMem hDet hOffset hCoeff hPerm hCoeffSpace hRows hSlice hBits hKeep hCursor
  change maxAddr * W < 2 ^ W at hMem
  change hintDecoderDetEnd S H D header < 2 ^ W at hDet
  change offset + data.R = word * W + synLen (crFamily S) T at hOffset
  have hInfo : (L.info node).universeSize = N := hInfoN
  have hMemA := hintDecoderTables_placedMemory S H hR hT W Bc header node seed hp hRoot
  have hSpan : node + T.nodeCount ≤ D.infos.length := hp.span
  have hn : node < D.infos.length := by have := hintNodeCount_pos T; omega
  let i : Fin D.infos.length := ⟨node, hn⟩
  have hLast : last ≤ maxAddr := hintArenaStart_mono D.heap D.stride hSpan
  have hAEnd : A.limit ≤ last := hMemA.own.trans hMemA.finish
  have hAFit : A.limit < 2 ^ W := by
    have hLe : maxAddr ≤ maxAddr * W := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left maxAddr (show 1 ≤ W from hW)
    exact (hAEnd.trans (hLast.trans hLe)).trans_lt hMem
  have hShape := hintArenaFor_rowOrder S H W (L.info node) (arena node) N X Y t hInfoN hInfoT hInfoXY
  change A.transcript + sch.m * sch.ℓ ≤ A.hints ∧ A.hints + N < A.result ∧ A.result + N < A.residual ∧
    A.residual + words + 2 ≤ A.residualBitmap + 1 ∧ A.residualBitmap + N < A.crRegisters ∧
    A.limit = spill + spillSize + crSourceSteps S N t + 1 at hShape
  obtain ⟨hTran, hHint, hRes, hBitmap, hCRReg, hEnd⟩ := hShape
  have hTran' : A.transcript + sch.ℓ * sch.m ≤ A.hints := by rw [Nat.mul_comm]; exact hTran
  have hSpill : A.crRegisters + 16 = spill := rfl
  have hSpillEnd : spill + spillSize ≤ A.limit := by rw [hEnd]; omega
  have hSpillFit : spill + spillSize + crSourceSteps S N t + 1 < 2 ^ W := hEnd ▸ hAFit
  have hSrcSpace : A.transcript ≤ A.result := by omega
  have hN : 1 ≤ N := by omega
  have hRegsSpill : A.crRegisters ≤ spill := hSpill ▸ Nat.le_add_right _ _
  have hResEnd : A.residual + words ≤ A.limit := by
    have h : A.residual + words ≤ A.residualBitmap + 1 :=
      (Nat.le_add_right _ 2).trans hBitmap
    exact h.trans ((Nat.add_le_add_left hN _).trans
      (hCRReg.le.trans (hRegsSpill.trans ((Nat.le_add_right _ _).trans hSpillEnd))))
  have hHeapTran : D.listBase ≤ A.transcript := hMemA.heap.trans
    ((hMemA.payload ▸ Nat.le_add_right _ _ : D.heap ≤ A.payload).trans hMemA.transcript)
  have hCtrl : D.control + 2 < A.transcript := hMemA.scratch.trans_le (hMemA.list.trans hHeapTran)
  have hInfoAt : L.info node = D.infos[i.val] := by
    change D.infos[node]?.getD _ = _
    rw [List.getElem?_eq_getElem hn, Option.getD_some]
  have hWork : hintFinalScratchEnd H L.rowScratch N X Y ≤ D.listBase :=
    hintDecoderTables_rowScratch S H hR W Bc header N X Y sch.ℓ 0 0 (H.Nmax N X Y)
      le_rfl i (hInfoAt ▸ hInfoN) (hInfoAt ▸ hInfoXY)
  have hWorkTran := hWork.trans hHeapTran
  have hWorkFit := (hWorkTran.trans hSrcSpace).trans_lt (by omega : A.result < 2 ^ W)
  obtain ⟨upTable, crTable, thresholds⟩ := hintDecoderTables_rowAux S H hR E up previous W Bc header N X Y t
    hHeader rfl i hInfoN hInfoT hInfoXY
  have hTableEnd : L.residualTable node + hintSubtreeColBase Bc (.cr N t) + upTabLen Bc (.cr N t) < 2 ^ W := by
    have hh := upTable.2.trans_lt hDet
    change L.residualTable node + (hintSubtreeColBase Bc (.cr N t) + upTabLen Bc (.cr N t)) < 2 ^ W at hh
    omega
  have hTable3 : L.residualTable node + 3 < 2 ^ W := by unfold hintSubtreeColBase at hTableEnd; omega
  have hCrSpace : L.crTable node + 2 ^ data.W < 2 ^ W := by
    have hh := crTable.2.trans_lt hDet
    change L.crTable node + (2 ^ data.W + 1) < 2 ^ W at hh
    omega
  have hPackBound : word + wordsOf W (synLen (crFamily S) T) ≤ A.transcript := hMemA.packed
  have hSourceFit : offset + data.R < 2 ^ W := by
    rw [hOffset]
    exact hintWordSpan_lt W _ _ maxAddr hW (hPackBound.trans (hSrcSpace.trans (by omega))) hMem
  have hResidualFit : A.residual * W + data.R < 2 ^ W :=
    hintWordSpan_lt W _ _ maxAddr hW (hResEnd.trans (hAEnd.trans hLast)) hMem
  have hSeparate : (A.residual * W + data.R) / W < spill := by
    rw [Nat.mul_comm A.residual W, Nat.mul_add_div hW]
    have h := Nat.div_le_div_right (c := W) (up_words_cover_budget W data.R hW)
    rw [Nat.mul_comm (wordsOf W data.R), Nat.mul_div_cancel_left _ hW] at h
    change data.R / W ≤ words at h
    omega
  have hStage : HintStagePre E W data.R offset A.residual := by
    refine ⟨by change 1 < 2 ^ W; omega, hW, le_rfl, hSourceFit, by change A.residual + words ≤ 2 ^ W; omega, ?_⟩
    change (offset + data.R) / W < A.residual
    rw [hOffset]
    exact (hMemA.readable hW).trans_le (hSrcSpace.trans ((Nat.le_add_right _ N).trans hRes.le))
  obtain ⟨hLayout, hCount, hReturn, hLocal⟩ := hintResidualTable_placed S H R seedData W det N t Bc
    D.control (L.residualTable node) hW (by omega) hFit (by omega) hCR hBc
    (show words + 1 < 2 ^ W by omega) (show data.R < 2 ^ W by omega) hTableEnd upTable.1
  have hDesc (j : Fin D.events.length) :
      hintEventDescriptor header D.events (hintEventRecord S H L) j.val +
        D.events[j.val].recordLength < 2 ^ W := by
    rw [← hintEventRecord_length S H L]
    exact (hintDecoderEvent_end S H D header j).trans_lt hDet
  have hRowDesc (j : Fin D.events.length) (h0 : first ≤ j.val) (h1 : j.val < first + sch.m) :
      hintEventDescriptor header D.events (hintEventRecord S H L) j.val + 31 ≤ 2 ^ W := by
    have eq : D.events[j.val]? = some (.finishRow node seed (j.val - first)) := by
      nth_rw 1 [show j.val = first + (j.val - first) by omega]
      exact hRows _ (by change j.val - first < sch.m; omega)
    have hj := Option.some.inj ((List.getElem?_eq_getElem (l := D.events) j.isLt).symm.trans eq)
    have hd := hDesc j
    rw [hj] at hd
    exact hd.le
  have hCursorPack (m : ℕ → ℕ) (v : ℕ) (hp : pack m) :
      pack (Function.update m (D.control + 2) v) := by
    intro a ha
    change a < wordsOf W (synLen (crFamily S) T) at ha
    have hc : word + wordsOf W (synLen (crFamily S) T) ≤ D.control + 2 ∨
        D.control + 2 < word := hMemA.outsideCursor
    rw [Function.update_of_ne (by rcases hc with hc | hc <;> omega)]
    exact hp a ha
  have hPackBefore (a : ℕ) (ha : a < wordsOf W (synLen (crFamily S) T)) : word + a < A.result := by omega
  have hOwnFrame (m m' : ℕ → ℕ)
      (hf : ∀ a, (a < L.rowScratch ∨ D.listBase ≤ a) →
        (a < A.result ∨ A.limit ≤ a) → m' a = m a) (hk : keep m) : keep m' := by
    apply hKeep m m' ?_ hk
    intro a hs ho
    have hBase : A.payload = arena node := hMemA.payload
    have hLo : arena node ≤ A.result := by rw [← hBase]; exact hMemA.transcript.trans hSrcSpace
    exact hf a hs (ho.imp (fun h => h.trans_le hLo) (fun h => hAEnd.trans h))
  let rows := hintFinalRows_phase S H D E header N X Y node seed first lr x J rowKeep
    hInfoN hInfoXY rfl hRows hmPos hm hSteps hWord hSeed hK hEll hBX hBY hCoeffSpace hCoeff hPerm
    hMemA.scratch hCtrl hWorkFit hWorkTran hTran' hHint.le
    (show A.result + N ≤ 2 ^ W by omega)
    (fun k => ((thresholds k).2.trans_lt hDet).le) hRowDesc
    (by
      intro m m' hf hk
      have frame : ∀ a, (a < L.rowScratch ∨ hintFinalScratchEnd H L.rowScratch N X Y ≤ a) →
          (a < A.result ∨ A.result + N ≤ a) → m' a = m a := hf
      have hPackedScratch : word + wordsOf W (synLen (crFamily S) T) ≤ L.rowScratch ∨ D.listBase ≤ word :=
        hMemA.outsideScratch
      refine ⟨hk.1.frame (fun q _ => frame _ (Or.inr (by omega)) (Or.inr (by omega))),
        hk.2.1.frame (fun q _ => frame _ (Or.inr (by omega)) (Or.inr (by omega))), ?_, ?_⟩
      · exact hk.2.2.1.frame (fun q hq => frame _
          (hPackedScratch.imp (by omega) (by omega)) (Or.inl (hPackBefore q hq)))
      · exact hOwnFrame m m' (fun a hs ho => frame a (hs.imp id (hWork.trans ·))
          (ho.imp id (by omega))) hk.2.2.2)
    (fun m v h => ⟨h.1.update_below _ _ (by omega), h.2.1.update_below _ _ (by omega),
      hCursorPack m v h.2.2.1, hCursor m v h.2.2.2⟩)
  let residual := hintNodeResidual_phase S H D E header node (first + sch.m) offset Bc t sch lr x J tailKeep
    rfl hW rfl hInfo hx hZ (show 1 ≤ N by omega) ht (by omega : 16 < 2 ^ W) hSlice
    (show D.control + 2 < A.result by omega) hRes.le hBitmap hCRReg hSpillFit hStage
    hTable3 hReturn hLayout hCount hLocal hSmall hCrSpace hResidualFit hSeparate crTable.1 hDesc
    (fun m hk => hBits m hk.1)
    (by
      intro m m' hf hk
      have frame : CRMemFrame A.result A.limit m m' := hEnd ▸ hf
      exact ⟨hk.1.frame (fun q hq => frame _ (Or.inl (hPackBefore q hq))),
        hOwnFrame m m' (fun a _ ha => frame a ha) hk.2⟩)
    (fun m v h => ⟨hCursorPack m v h.1, hCursor m v h.2⟩)
  let complete := rows.append residual
  have hHintsCtrl : D.control + 2 < A.hints := by omega
  have hResultCtrl : D.control + 2 < A.result := by omega
  have hResidualFresh (m : ℕ → ℕ) (hf : ownFresh m) : HintFreshWords A.residual words m := by
    intro q hq
    exact hf (A.residual + q) (by omega) (by
      have he : A.limit ≤ arena (node + 1) := hMemA.own
      omega)
  have hSpillFresh (m : ℕ → ℕ) (hf : ownFresh m) : HintFreshWords spill spillSize m := by
    intro q hq
    exact hf (spill + q) (by omega) (by
      have he : A.limit ≤ arena (node + 1) := hMemA.own
      omega)
  change HintDecoderPhase S H D E header first (sch.m + (1 + sch.N + 1 + 1))
    (fun m => bitmap m ∧ transcript m ∧ pack m ∧ ownFresh m ∧ keep m)
    (fun m => HintBitmap m A.result N x ∧ keep m)
  refine complete.adapt (by omega) ?_ (fun _ h => ⟨h.1, h.2.2⟩) ?_ ?_
  · rintro m ⟨hh, ht, hp, hf, hk⟩
    exact ⟨hh, ht, hResidualFresh m hf, hSpillFresh m hf, hp, hk⟩
  · rintro m v ⟨hh, ht, hp, hf, hk⟩
    refine ⟨hh.update_below _ _ hHintsCtrl, ?_, hCursorPack m v hp, ?_, hCursor m v hk⟩
    · apply ht.frame
      intro j s _
      rw [Function.update_of_ne (by unfold hintTranscriptCell; omega)]
    · intro a ha hb
      change A.result ≤ a at ha
      rw [Function.update_of_ne (Nat.ne_of_gt (hResultCtrl.trans_le ha))]
      exact hf a ha hb
  · rintro m v ⟨hx, hk⟩
    exact ⟨hx.update_below _ _ hResultCtrl, hCursor m v hk⟩

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedRowTail_phase
end S_HintPlacedRowTail20261120
section S_HintPlacedRecursive20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintPlacedRecursive_phase (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (seedData : (hintSpec R).Seed)
    (up previous : ℕ → ℕ) (W Bc header node seed first N X Y t : ℕ)
    (Xs Ys : Fin (H.scheme N X Y).ℓ → ℕ) (children : Fin (H.scheme N X Y).ℓ → Node)
    (hc : ∀ col, IsSchemeTree H (children col))
    (x J : Finset ℕ)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hSeed : seed < 2 ^ W)
    (hK : H.Nmax N X Y < 2 ^ W) (hEll : H.ell N X Y < 2 ^ W)
    (hBX : H.BX N X Y < 2 ^ W) (hBY : H.BY N X Y + 1 < 2 ^ W)
    (hmPos : 0 < H.rows X Y) (hm : H.rows X Y ≤ N) (hSteps : 0 < H.ell N X Y)
    (ht : t ≤ N) (hx : x ⊆ Finset.range N)
    (hSize : ∀ col, (children col).N = (H.scheme N X Y).m)
    (hDims : ∀ col, UpDimsBound (2 ^ W - 1) (children col))
    (hStatic : ∀ col, UpTreeStatic (crFamily S) Bc (children col).N (children col))
    (hChildSeed : ∀ col, hintChildSchemeIndex children seed col + (schemeNodes (children col)).length < 2 ^ W)
    (hSmall : (S.data N t).W + 1 < W) (hCR : UpCRColumns (crFamily S) Bc N t) :
    let sch := H.scheme N X Y
    let T := Node.recursive sch t Xs Ys children
    let hT : IsSchemeTree H T := .recursive N X Y t Xs Ys children hc
    let D := hintDecoderTables S H hR W Bc header
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let offsets := fun i => D.placement.inputWord i * W
    let r := hintKappaAux H R seedData T hT seed
    sch.Z r.1 x J ≤ t →
    BlockOf R seed (schemeNodes T) →
    HintPlacedSubtree (crFamily S) H D hT node seed →
    (node = 0 → synLen (crFamily S) T ≤ synLen (crFamily S) R) →
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W →
    hintDecoderDetEnd S H D header < 2 ^ W →
    HintEventSlice D first (hintTreeEvents (crFamily S) offsets T node seed (offsets node)) →
    (∀ (col : Fin sch.ℓ) (start : ℕ),
      let C := children col
      let cn := hintChildPhysicalIndex children node col
      let cs := hintChildSchemeIndex children seed col
      HintEventSlice D start (hintTreeEvents (crFamily S) offsets C cn cs (offsets cn)) →
      HintSubtreePhase S H D E header cn cs start C (r.2 col)
        (sch.exactChildInput r.1 x J col) (sch.exactHint r.1 x J col)) →
    HintSubtreePhase S H D E header node seed first T r x J := by
  let sch := H.scheme N X Y
  let CR := crFamily S
  let T := Node.recursive sch t Xs Ys children
  let hT : IsSchemeTree H T := .recursive N X Y t Xs Ys children hc
  let D := hintDecoderTables S H hR W Bc header
  let L := D.placement
  let det := D.det S H up previous header R.N
  let E := (hintSpec R).env W det seedData
  let arena := hintArenaStart D.heap D.stride
  let A := L.arena node
  let word := L.inputWord node
  let offsets := fun i => L.inputWord i * W
  let r := hintKappaAux H R seedData T hT seed
  let blocks := List.ofFn (hintRecursiveColumnEvents CR offsets sch children node seed (offsets node))
  let offset := offsets node + ∑ c, synLen CR (children c)
  dsimp only
  intro hZ hBlock hPlaced hRoot hMem hDet hSlice ih keep hKeep hCursor
  have hAM := hintDecoderTables_placedMemory S H hR hT W Bc header node seed hPlaced hRoot
  have hPay : A.payload = arena node := hAM.payload
  have hALo : arena node ≤ A.transcript := by rw [← hPay]; exact hAM.transcript
  have hALo' : D.listBase ≤ A.transcript := hAM.heap.trans ((Nat.le_add_right _ _).trans hALo)
  have hHead : (schemeNodes R)[seed]? = some T := BlockOf_head hBlock
  have hInfo : L.info node = hintNodeInfo CR hT node seed :=
    HintPlacedSubtree.info S H hR hT W Bc header node seed hPlaced
  have hInfoN : (L.info node).universeSize = N := by rw [hInfo]; rfl
  have hInfoXY : (L.info node).rowParams = some (X, Y) := by rw [hInfo]; rfl
  have hInfoT : (L.info node).residualCapacity = t := by rw [hInfo]; rfl
  have hShape := hintArenaFor_rowOrder S H W (L.info node) (arena node) N X Y t hInfoN hInfoT hInfoXY
  have hTran : A.transcript + sch.ℓ * sch.m ≤ A.hints := by rw [Nat.mul_comm]; exact hShape.1
  have hOwn : A.result ≤ arena (node + 1) :=
    (Nat.le_add_right _ N).trans (hAM.limit.le.trans hAM.own)
  obtain ⟨hCols, hRows, hTail⟩ := hintRecursiveNodeEventSlices CR D offsets sch t Xs Ys children node seed
    (offsets node) first hSlice
  let columns := hintRecursiveFold_phase S H D E header node seed first t sch Xs Ys children r x J keep
    hAM.scratch hAM.list hAM.heap hALo' hALo hTran hAM.result.le hOwn hAM.packed hAM.outsideScratch hAM.outsideCursor
    (by
      intro col
      let C := children col
      let cn := hintChildPhysicalIndex children node col
      let cs := hintChildSchemeIndex children seed col
      have hp := hPlaced.child col
      have hn : node < cn := by unfold cn hintChildPhysicalIndex; omega
      have hm := hintDecoderTables_placedMemory S H hR (hc col) W Bc header cn cs hp (by intro h; omega)
      let B := L.arena cn
      have hw : L.inputWord cn = B.payload := by
        have h : cn ≠ 0 := by omega
        simp [L, B, HintDecoderPlacement.inputWord, h]
      have hwp : L.inputWord cn + wordsOf W (synLen CR C) ≤ B.transcript := hm.packed
      rw [hw] at hwp
      have h0 : B.hints + C.N < B.result := hm.result
      have h1 : B.result + C.N < B.limit := hm.limit
      have hOut : B.result ≤ B.limit := (Nat.le_add_right _ _).trans h1.le
      exact ⟨hm.payload, hm.transcript.trans (hm.hints.trans ((Nat.le_add_right _ _).trans h0.le)),
        hwp.trans (hm.hints.trans ((Nat.le_add_right _ _).trans (h0.le.trans
          (hOut.trans (hm.own.trans hm.finish)))))⟩)
    hKeep hCursor
    (fun col => hintPlacedColumn_phase S H hR seedData up previous W Bc header node seed
      (first + ((blocks.take col.val).flatten).length) N X Y t Xs Ys children hc x J col
      hHeader hW hWord hBc hFit hSeed hK hEll hBX hBY hm (hSize col) hSteps (hDims col)
      (hStatic col) (hChildSeed col) hBlock hPlaced hRoot hMem hDet (hCols col))
    (by
      intro col
      let start := first + ((blocks.take col.val).flatten).length
      obtain ⟨_, _, _, hChild, _⟩ := hintRecursiveColumn_slice CR D offsets sch children node seed
        (offsets node) start col (hCols col)
      exact ih col (start + sch.m + 1 + sch.m) hChild)
  obtain ⟨hPerm, hCoeff, _⟩ := hintRowPublic_of_head H R T seedData W det seed N X Y hHead rfl
  have hCoeffSpace : H.rows X Y * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ W :=
    (hintSpec_sizes_of_head R T seed W hHead hFit).2
  have hOffset : offset + (S.data N t).R = word * W + synLen CR T := by
    change word * W + (∑ c, synLen CR (children c)) + (S.data N t).R =
      word * W + ((∑ c, synLen CR (children c)) + (S.data N t).R)
    rw [Nat.add_assoc]
  have hBits (m : ℕ → ℕ) (hp : HintMemoryWords W word (hintSketchVector CR T r x) m)
      (q : Fin (S.data N t).R) : bitAt m W 0 (offset + q.val) =
      hintTruth (q.val ∈ CR.sketch N t x) := by
    exact hintRecursivePackedResidual (CR := CR) E m word sch t Xs Ys children r x hW hp q
  let tail := hintPlacedRowTail_phase S H hR hT seedData up previous W Bc header node seed
    (first + blocks.flatten.length) offset N X Y t r.1 r x J keep
    hHeader hW hWord hBc hFit hSeed hK hEll hBX hBY hmPos hm hSteps ht hx hZ hSmall hCR
    hPlaced hInfoN hInfoXY hInfoT hRoot hMem hDet hOffset (fun j q s => hCoeff j s q) hPerm hCoeffSpace
    hRows hTail hBits hKeep hCursor
  have hCount : (hintTreeEvents CR offsets T node seed (offsets node)).length =
      blocks.flatten.length + (sch.m + (1 + sch.N + 1 + 1)) := by
    rw [show T = .recursive sch t Xs Ys children from rfl, hintTreeEvents_recursive]
    simp only [blocks, List.length_append, List.length_map, List.length_range, hintResidualEvents_length]
    omega
  change HintDecoderPhase S H D E header first (hintTreeEvents CR offsets T node seed (offsets node)).length _ _
  rw [hCount]
  exact columns.append tail

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedRecursive_phase
end S_HintPlacedRecursive20261120


