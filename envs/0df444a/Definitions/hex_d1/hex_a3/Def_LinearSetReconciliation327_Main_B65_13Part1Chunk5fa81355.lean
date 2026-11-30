-- Prove2me | Definitions.hex_d1.hex_a3.Def_LinearSetReconciliation327_Main_B65_13Part1Chunk5fa81355
-- name    : LinearSetReconciliation327_Main_B65_13Part1Chunk5fa81355
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T04:36:58.035631+00:00
-- url     : https://prove2.me/theorems/d1a3d68d-79ad-5ddd-949d-006282f81cb9
-- title:
--   Theorem 6.5 supporting machine proof B65_13Part1Chunk5fa81355
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_94.hex_1a.Def_LinearSetReconciliation327_Main_B65_09
import Definitions.hex_c2.hex_4b.Def_LinearSetReconciliation327_Main_B65_10
import Definitions.hex_37.hex_e8.Def_LinearSetReconciliation327_Main_B65_11
import Definitions.hex_46.hex_b8.Def_LinearSetReconciliation327_Main_B65_12
set_option autoImplicit false

section S_HintPlacedColumn20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem hintWordSpan_lt (W word bits limit : ℕ) (hW : 0 < W)
    (hSpan : word + wordsOf W bits ≤ limit) (hFit : limit * W < 2 ^ W) :
    word * W + bits < 2 ^ W := by
  have h := Nat.mul_le_mul_right W hSpan
  rw [Nat.add_mul] at h
  have hCover := up_words_cover_budget W bits hW
  exact (Nat.add_le_add_left hCover _).trans_lt (h.trans_lt hFit)

noncomputable def hintPlacedColumn_phase (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (seedData : (hintSpec R).Seed) (up previous : ℕ → ℕ)
    (W Bc header node seed first N X Y t : ℕ)
    (Xs Ys : Fin (H.scheme N X Y).ℓ → ℕ) (children : Fin (H.scheme N X Y).ℓ → Node)
    (hchildren : ∀ col, IsSchemeTree H (children col))
    (x J : Finset ℕ) (col : Fin (H.scheme N X Y).ℓ)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W)
    (hSeedFit : seed < 2 ^ W) (hKFit : H.Nmax N X Y < 2 ^ W)
    (hStepsFit : H.ell N X Y < 2 ^ W) (hBXFit : H.BX N X Y < 2 ^ W)
    (hBYFit : H.BY N X Y + 1 < 2 ^ W)
    (hm : H.rows X Y ≤ N) (hSize : (children col).N = (H.scheme N X Y).m)
    (hSteps : 0 < H.ell N X Y)
    (hDims : UpDimsBound (2 ^ W - 1) (children col))
    (hStatic : UpTreeStatic (crFamily S) Bc (children col).N (children col))
    (hChildSeed : hintChildSchemeIndex children seed col + (schemeNodes (children col)).length < 2 ^ W) :
    let sch := H.scheme N X Y
    let T := Node.recursive sch t Xs Ys children
    let hT : IsSchemeTree H T := .recursive N X Y t Xs Ys children hchildren
    let D := hintDecoderTables S H hR W Bc header
    let L := D.placement
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let offsets := fun i => L.inputWord i * W
    let r := hintKappaAux H R seedData T hT seed
    BlockOf R seed (schemeNodes T) →
    HintPlacedSubtree (crFamily S) H D hT node seed →
    (node = 0 → synLen (crFamily S) T ≤ synLen (crFamily S) R) →
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W →
    hintDecoderDetEnd S H D header < 2 ^ W →
    HintEventSlice D first (hintRecursiveColumnEvents (crFamily S) offsets sch children node seed (offsets node) col) →
    HintColumnPhase S H D E header node seed first t sch Xs Ys children r x J col := by
  let sch := H.scheme N X Y
  let CR := crFamily S
  let T := Node.recursive sch t Xs Ys children
  let hT : IsSchemeTree H T := .recursive N X Y t Xs Ys children hchildren
  let D := hintDecoderTables S H hR W Bc header
  let L := D.placement
  let det := D.det S H up previous header R.N
  let E := (hintSpec R).env W det seedData
  let r := hintKappaAux H R seedData T hT seed
  let cn := hintChildPhysicalIndex children node col
  let cs := hintChildSchemeIndex children seed col
  let C := children col
  let A := L.arena node
  let B := L.arena cn
  let arena := hintArenaStart D.heap D.stride
  let maxAddr := arena D.infos.length
  let last := arena (cn + C.nodeCount)
  dsimp only
  intro hBlock hPlaced hRoot hMem hDet hSlice
  change maxAddr * W < 2 ^ W at hMem
  change hintDecoderDetEnd S H D header < 2 ^ W at hDet
  have hPlacedC := HintPlacedSubtree.child hPlaced col
  have hParentSpan : node + T.nodeCount ≤ D.infos.length := hPlaced.span
  have hChildSpan : cn + C.nodeCount ≤ D.infos.length := hPlacedC.span
  have hn : node < D.infos.length := by have := hintNodeCount_pos T; omega
  have hc : cn < D.infos.length := by have := hintNodeCount_pos C; omega
  let i : Fin D.infos.length := ⟨node, hn⟩
  let j : Fin D.infos.length := ⟨cn, hc⟩
  have hNodeChild : node < cn := by unfold cn hintChildPhysicalIndex; omega
  have hSep : A.limit ≤ B.payload := hintDecoderTables_arena_separate S H hR W Bc header i j hNodeChild
  have hAM := hintDecoderTables_placedMemory S H hR hT W Bc header node seed hPlaced hRoot
  have hBM := hintDecoderTables_placedMemory S H hR (hchildren col) W Bc header cn cs hPlacedC
    (by intro he; omega)
  have hHeap : D.listBase ≤ D.heap := hAM.heap
  have hAa : A.payload = arena node := hAM.payload
  have hBa : B.payload = arena cn := hBM.payload
  have hAaLo : D.heap ≤ A.payload := hAa ▸ Nat.le_add_right _ _
  have hALo : D.listBase ≤ A.transcript := hHeap.trans (hAaLo.trans hAM.transcript)
  have hLast : last ≤ maxAddr := hintArenaStart_mono D.heap D.stride hChildSpan
  have hBLast : B.limit ≤ last := hBM.own.trans hBM.finish
  have hARes : A.result ≤ A.limit := (Nat.le_add_right _ N).trans hAM.limit.le
  have hBRes : B.result ≤ B.limit := (Nat.le_add_right _ C.N).trans hBM.limit.le
  have hATran : A.transcript ≤ A.limit :=
    hAM.hints.trans ((Nat.le_add_right _ N).trans (hAM.result.le.trans hARes))
  have hBTran : B.transcript ≤ B.limit :=
    hBM.hints.trans ((Nat.le_add_right _ C.N).trans (hBM.result.le.trans hBRes))
  have hWOne : 1 ≤ W := hW
  have hMemWord : maxAddr < 2 ^ W := by
    have h := Nat.mul_le_mul_left maxAddr hWOne
    rw [Nat.mul_one] at h
    exact h.trans_lt hMem
  have hBLastFit : last < 2 ^ W := hLast.trans_lt hMemWord
  have hBOut : B.result + sch.m ≤ last := by
    have h := hBM.limit
    change B.result + C.N < B.limit at h
    rw [hSize] at h
    exact h.le.trans hBLast
  have hInputWord : L.inputWord cn = B.payload := by
    have hnz : cn ≠ 0 := by omega
    simp [L, B, HintDecoderPlacement.inputWord, hnz]
  have hInfo : L.info node = hintNodeInfo CR hT node seed :=
    HintPlacedSubtree.info S H hR hT W Bc header node seed hPlaced
  have hInfoN : (L.info node).universeSize = N := by rw [hInfo]; rfl
  have hInfoXY : (L.info node).rowParams = some (X, Y) := by rw [hInfo]; rfl
  have hInfoT : (L.info node).residualCapacity = t := by rw [hInfo]; rfl
  have hChild : (L.info node).children[col.val]? = some cn := by
    rw [hInfo]
    change (List.ofFn (hintChildPhysicalIndex children node))[col.val]? = some cn
    exact getElem?_ofFn' _ col
  have hInfoAt : L.info node = D.infos[i.val] := by
    change D.infos[node]?.getD _ = _
    rw [List.getElem?_eq_getElem hn, Option.getD_some]
  have hScratch : hintPredictScratchEnd H L.rowScratch N X Y col.val ≤ D.listBase :=
    hintDecoderTables_rowScratch S H hR W Bc header N X Y col.val 0 0 (H.Nmax N X Y)
      col.isLt.le i (hInfoAt ▸ hInfoN) (hInfoAt ▸ hInfoXY)
  have hShape := hintArenaFor_rowOrder S H W (L.info node) (arena node) N X Y t hInfoN hInfoT hInfoXY
  have hTran : A.transcript + sch.ℓ * sch.m ≤ A.hints := by
    rw [Nat.mul_comm]
    exact hShape.1
  have hPar : A.hints + N ≤ B.payload := (hAM.result.le.trans hARes).trans hSep
  obtain ⟨hRoom1, hRoom2, hBWork, _, _⟩ := hintDecoderTables_localInput S H hR (hchildren col)
    W Bc header cn cs hPlacedC
  have hBHint : B.hints + sch.m ≤ B.result := by
    have h := hBM.result
    change B.hints + C.N < B.result at h
    rw [hSize] at h
    exact h.le
  have hInputFit : L.inputWord node * W + synLen CR T < 2 ^ W :=
    hintWordSpan_lt W _ _ maxAddr hW
      (hAM.packed.trans (hATran.trans (hSep.trans (hBM.transcript.trans (hBTran.trans (hBLast.trans hLast)))))) hMem
  have hInputSep : (L.inputWord node * W + synLen CR T) / W < B.payload :=
    (hAM.readable hW).trans_le (hATran.trans hSep)
  have hBlockC : BlockOf R cs (schemeNodes C) := BlockOf_child hBlock col
  have hHead : (schemeNodes R)[seed]? = some T := BlockOf_head hBlock
  obtain ⟨hPerm, hCoeff, _⟩ := hintRowPublic_of_head H R T seedData W det seed N X Y hHead rfl
  have hCoeffSpace : H.rows X Y * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ W :=
    (hintSpec_sizes_of_head R T seed W hHead hFit).2
  obtain ⟨_, _, hThreshold⟩ := hintDecoderTables_rowAux S H hR E up previous W Bc header N X Y t
    hHeader rfl i hInfoN hInfoT hInfoXY
  obtain ⟨hTableAt, hTableEnd⟩ := hintDecoderTables_updateAux S H hR (hchildren col) E up previous
    W Bc header cn cs hHeader rfl hPlacedC
  let table := L.updateTable cn
  let colBase := hintSubtreeColBase Bc C
  have hTableFit : table + colBase + upTabLen Bc C < 2 ^ W := by
    have h := hTableEnd.trans_lt hDet
    change table + (colBase + upTabLen Bc C) < 2 ^ W at h
    omega
  have hTable3 : table + 3 < 2 ^ W := by unfold colBase hintSubtreeColBase at hTableFit; omega
  have hCInput : synLen CR C < 2 ^ W := by
    have hh := hintWordSpan_lt W (L.inputWord cn) (synLen CR C) maxAddr hW
      (hBM.packed.trans (hBTran.trans (hBLast.trans hLast))) hMem
    omega
  have hSavFit : B.saveOffset + 1 < 2 ^ W := by
    have hB : B.payload + B.saveOffset + 2 = B.transcript := hBWork
    have hF : B.transcript < 2 ^ W :=
      hBTran.trans_lt (hBLast.trans_lt hBLastFit)
    omega
  obtain ⟨hLayout, hCount, hReturn, hLocal⟩ := hintChildTable_ready S H R C (hchildren col)
    seedData W det Bc D.control table cs B.saveOffset hW (by omega) hFit hDims hStatic hBlockC
    hChildSeed hBc hSavFit hCInput hTableFit hTableAt
  intro keep
  exact hintRecursiveColumn_phase S H D E header node seed first N X Y t Bc Xs Ys children r x J col
    keep rfl hW hWord rfl hInfoN hInfoXY hChild hm hSize hSteps hSeedFit hKFit hStepsFit hBXFit hBYFit
    hCoeffSpace (fun a b c => hCoeff a c b) hPerm hSlice hAM.scratch hAM.list hALo hScratch hTran hPar
    hBa hInputWord (hBWork.le.trans hBM.hints) hBHint hBOut hBLastFit hRoom1 hRoom2 hInputFit hInputSep
    hTable3 hReturn hLayout hCount hLocal
    (fun k => ⟨(hThreshold k).1, ((hThreshold k).2.trans_lt hDet).le⟩)
    (fun k => by rw [← hintEventRecord_length S H L]; exact (hintDecoderEvent_end S H D header k).trans_lt hDet)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedColumn_phase
end S_HintPlacedColumn20261120
section S_HintStoreAtPhase20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintStoreAt_phase (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header node first word N : ℕ) (x : Finset ℕ) (keep : (ℕ → ℕ) → Prop)
    (hWidth : E.W = D.placement.width) (hWord : 2 < 2 ^ E.W)
    (hEvent : D.events[first]? = some (.store node (word * E.W) N)) :
    let A := D.placement.arena node
    let y := hintSketchVector (crFamily S) (.store N) () x
    D.control + 2 < A.result →
    A.result < 2 ^ E.W →
    word * E.W < 2 ^ E.W →
    HintUnpackPre E A.result (word * E.W) N →
    (∀ pos : Fin D.events.length, pos.val = first →
      hintEventDescriptor header D.events (hintEventRecord S H D.placement) pos.val + 3 < 2 ^ E.W) →
    (D.control + 2 < word ∨ word + wordsOf E.W N ≤ D.control + 2) →
    (∀ m m', CRMemFrame A.result (A.result + N) m m' → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintDecoderPhase S H D E header first 1
      (fun m => HintMemoryWords E.W word y m ∧ keep m)
      (fun m => HintBitmap m A.result N x ∧ keep m) := by
  let A := D.placement.arena node
  let y := hintSketchVector (crFamily S) (.store N) () x
  dsimp only
  intro hCtrl hDest hOffset hPre hDescriptor hInputFrame hKeep hCursor
  change D.control + 2 < A.result at hCtrl
  apply HintDecoderPhase.single (time := 12 * N + 12)
  · rintro m v ⟨hp, hk⟩
    refine ⟨?_, hCursor _ _ hk⟩
    intro a ha
    change a < wordsOf E.W N at ha
    rw [Function.update_of_ne (by rcases hInputFrame with h | h <;> omega : word + a ≠ D.control + 2)]
    exact hp a ha
  · rintro m v ⟨hb, hk⟩
    exact ⟨hb.update_below _ _ hCtrl, hCursor _ _ hk⟩
  · intro pos hPos act base state
    dsimp only
    intro hSelect _ hAt hPc hArg hCtx _ hInv hRecord
    have he : D.events[pos.val]? = some (.store node (word * E.W) N) := by
      rw [hPos]
      exact hEvent
    have hEq := Option.some.inj ((List.getElem?_eq_getElem (l := D.events) pos.isLt).symm.trans he)
    have hTag : D.events[pos.val].tag = 0 := by rw [hEq]; rfl
    rw [hTag] at hSelect
    have hAct : act = hintUnpackAction := (Option.some.inj hSelect).symm
    subst act
    rw [hEq] at hRecord
    obtain ⟨hPacked, hK⟩ := hInv
    let desc := hintEventDescriptor header D.events (hintEventRecord S H D.placement) pos.val
    have hBlock : (hintUnpackDetBlock A.result (word * E.W) E.W N).At E desc := by
      change (hintUnpackDetBlock A.result (word * E.W) D.placement.width N).At E desc at hRecord
      rw [← hWidth] at hRecord
      exact hRecord
    have hTable := HintUnpackTable.of_block E desc A.result (word * E.W) N hBlock hWord
      (hDescriptor pos hPos) hDest hOffset hPre.count_fit
    have hRun := hintUnpackAction_sem (hintNativeProgram S) E state desc A.result (word * E.W) N base
      hTable hArg hPre hAt hPc
    change Sem (hintNativeProgram S) E base (base + 22) state _
    apply Sem.mono hRun
    rintro k out ⟨hk, hc, hb, hf⟩
    refine ⟨hk, ⟨?_, hKeep _ _ hf hK⟩, hc.trans hCtx, fun a _ ha => hf a (Or.inl (ha.trans_lt hCtrl))⟩
    intro i hi
    rw [hb i hi]
    have hBit := hintBitAt_aligned state.mem E.W word y ⟨i, hi⟩ hPre.positive hPacked
    have hY : y ⟨i, hi⟩ = if i ∈ x then 1 else 0 := rfl
    rw [hBit, hY]
    by_cases hm : i ∈ x
    · simp [hm, hintTruth]
    · simp [hm, hintTruth]

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintStoreAt_phase
end S_HintStoreAtPhase20261120
section S_HintCRAtPhase20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintCRAt_phase (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header node first word N t : ℕ) (x : Finset ℕ) (keep : (ℕ → ℕ) → Prop)
    (hControl : D.placement.control = D.control)
    (hWidth : E.W = D.placement.width) (hW : 0 < E.W)
    (hx : x ⊆ Finset.range N) (hCount : x.card ≤ t) (hN : 1 ≤ N) (ht : t ≤ N)
    (hWord : 11 < 2 ^ E.W) (hEvent : D.events[first]? = some (.decodeLeaf node (word * E.W) N t)) :
    let L := D.placement
    let A := L.arena node
    let data := S.data N t
    let spill := A.crRegisters + 16
    let spillSize := 2 ^ (data.W + 1) + 1
    let spillEnd := spill + spillSize + crSourceSteps S N t + 1
    let y := hintSketchVector (crFamily S) (.cr N t) () x
    D.control + 2 < A.result →
    A.result + N < A.crRegisters →
    spillEnd < 2 ^ E.W →
    data.W + 1 < E.W →
    L.crTable node + 2 ^ data.W < 2 ^ E.W →
    word * E.W + data.R < 2 ^ E.W →
    (word * E.W + data.R) / E.W < spill →
    (hintCRTableBlock data.W data.det).At E (L.crTable node) →
    (∀ pos : Fin D.events.length, pos.val = first →
      hintEventDescriptor header D.events (hintEventRecord S H L) pos.val + 11 < 2 ^ E.W) →
    (D.control + 2 < word ∨ word + wordsOf E.W data.R ≤ D.control + 2) →
    (∀ m m', CRMemFrame A.result spillEnd m m' → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintDecoderPhase S H D E header first 1
      (fun m => HintMemoryWords E.W word y m ∧ HintFreshWords spill spillSize m ∧ keep m)
      (fun m => HintBitmap m A.result N x ∧ keep m) := by
  let L := D.placement
  let A := L.arena node
  let data := S.data N t
  let spill := A.crRegisters + 16
  let spillSize := 2 ^ (data.W + 1) + 1
  let spillEnd := spill + spillSize + crSourceSteps S N t + 1
  let y := hintSketchVector (crFamily S) (.cr N t) () x
  dsimp only
  intro hCtrl hOut hSpill hSmall hTable hInput hSep hCRTable hDescriptor hInputFrame hKeep hCursor
  change D.control + 2 < A.result at hCtrl
  change A.result + N < A.crRegisters at hOut
  change spillEnd < 2 ^ E.W at hSpill
  change (D.control + 2 < word ∨ word + wordsOf E.W data.R ≤ D.control + 2) at hInputFrame
  have hCtrlSpill : D.control + 2 < spill := by dsimp only [spill]; omega
  have hRegEnd : A.crRegisters < spillEnd := by
    dsimp only [spillEnd, spill]
    exact (Nat.lt_add_of_pos_right (by decide : 0 < 16)).trans_le
      ((Nat.le_add_right _ spillSize).trans ((Nat.le_add_right _ (crSourceSteps S N t)).trans (Nat.le_add_right _ 1)))
  have hCtrlWord : L.control < 2 ^ E.W := by change D.placement.control < _; rw [hControl]; omega
  apply HintDecoderPhase.single (time := hintCRNodeBudget S N t)
  · rintro m v ⟨hp, hf, hk⟩
    refine ⟨?_, hf.update_below _ _ hCtrlSpill, hCursor _ _ hk⟩
    intro a ha
    change a < wordsOf E.W data.R at ha
    rw [Function.update_of_ne (by rcases hInputFrame with h | h <;> omega : word + a ≠ D.control + 2)]
    exact hp a ha
  · rintro m v ⟨hb, hk⟩
    exact ⟨hb.update_below _ _ hCtrl, hCursor _ _ hk⟩
  · intro pos hPos act base state
    dsimp only
    intro hSelect hEntry hAt hPc hArg _ _ hInv hRecord
    have he : D.events[pos.val]? = some (.decodeLeaf node (word * E.W) N t) := by
      rw [hPos]
      exact hEvent
    have hEq := Option.some.inj ((List.getElem?_eq_getElem (l := D.events) pos.isLt).symm.trans he)
    have hTag : D.events[pos.val].tag = hintNativeOtherActions.length := by rw [hEq]; rfl
    rw [hTag] at hSelect hEntry
    rw [hEq] at hRecord
    obtain ⟨hPacked, hFresh, hK⟩ := hInv
    let desc := hintEventDescriptor header D.events (hintEventRecord S H L) pos.val
    let area := hintCRArea data.W (word * E.W) A.crRegisters (L.crTable node) desc A.result L.control
    have hBlock : (hintCREventBlock S L node (word * E.W) A.result N t).At E desc := hRecord
    have hReq : (hintCRCallBlock area E.W data.W data.R (crSourceSteps S N t) N).At E desc := by
      rw [hintCREventBlock_descriptor S L node _ _ _ _ desc] at hBlock
      simpa only [area, A, hWidth] using hBlock
    have hEnd : spill + 2 ^ (data.W + 1) + 1 + crSourceSteps S N t + 1 < 2 ^ E.W := by
      simpa only [spillEnd, spillSize, Nat.add_assoc] using hSpill
    have hPre := hintCRArea_pre S E N t (word * E.W) A.crRegisters (L.crTable node)
      desc A.result L.control hN ht hSmall hWord (hDescriptor pos hPos) hCtrlWord hEnd hTable
      hOut hInput hSep hCRTable hReq
    have hSupport : (Finset.univ.filter fun i : Fin N => crInput N x i = 1).card ≤ t := by
      rw [crInput_card N x hx]
      exact hCount
    have hBits (i : Fin data.R) :
        bitAt state.mem E.W 0 (area.offset + i.val) =
          if data.H (crInput N x) i = 1 then 1 else 0 := by
      apply hintBitAt_aligned state.mem E.W word _ i hW
      intro q hq
      rw [← hintCRSketchVector_native S N t () x hx]
      exact hPacked q hq
    have hRun := hintCRNode_correct S (hintNativeProgram S) E state area N t base 75 hintNativeOtherActions act
      (crInput N x) hPre hSupport hPc hArg hBits
      (fun a ha => hFresh a (Nat.lt_succ_of_le ha)) hSelect hEntry hAt
    apply Sem.mono hRun
    rintro k out ⟨hk, hc, hf, hb⟩
    have hFrame (a : ℕ) (ha : a < A.result ∨ spillEnd ≤ a) : out.mem a = state.mem a := by
      change (∀ q, (q < A.result ∨ A.result + N < q) →
        (q < A.crRegisters ∨ spillEnd ≤ q) → out.mem q = state.mem q) at hf
      rcases ha with h | h
      · exact hf a (Or.inl h) (Or.inl (by omega))
      · exact hf a (Or.inr (by omega)) (Or.inr h)
    refine ⟨hk, ⟨?_, hKeep _ _ hFrame hK⟩, hc.trans hControl, fun a _ ha => hFrame a (Or.inl (ha.trans_lt hCtrl))⟩
    intro i hi
    change out.mem (area.destination + (⟨i, hi⟩ : Fin N).val) = hintTruth (i ∈ x)
    rw [hb ⟨i, hi⟩]
    change (if i ∈ x then (1 : ZMod 2) else 0).val = hintTruth (i ∈ x)
    by_cases h : i ∈ x
    · rw [if_pos h, hintTruth, if_pos h]
      decide
    · rw [if_neg h, hintTruth, if_neg h]
      decide

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintCRAt_phase
end S_HintCRAtPhase20261120
section S_HintPlacedLeaves20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem HintSubtreeReady.cursor {S : CRSourceBundle} {D : HintDecoderTables}
    {W node : ℕ} {T : Node} {r : T.Seed} {x J : Finset ℕ} {mem : ℕ → ℕ}
    (h : HintSubtreeReady S D W node T r x J mem)
    (g : HintPlacedMemory D W node T.nodeCount T.N (synLen (crFamily S) T)) (v : ℕ) :
    HintSubtreeReady S D W node T r x J (Function.update mem (D.control + 2) v) := by
  let A := D.placement.arena node
  have hHeap : D.heap ≤ A.payload := g.payload ▸ Nat.le_add_right _ _
  have hCtrl : D.control + 2 < A.hints :=
    g.scratch.trans_le (g.list.trans (g.heap.trans (hHeap.trans (g.transcript.trans g.hints))))
  have hOut : D.control + 2 < A.result := hCtrl.trans (lt_of_le_of_lt (Nat.le_add_right _ _) g.result)
  obtain ⟨hp, hj, hf⟩ := h
  refine ⟨?_, hj.update_below _ _ hCtrl, hf.update_below v hOut⟩
  intro q hq
  have hc : D.placement.inputWord node + wordsOf W (synLen (crFamily S) T) ≤ D.control + 2 ∨
      D.control + 2 < D.placement.inputWord node := g.outsideCursor
  change q < wordsOf W (synLen (crFamily S) T) at hq
  rw [Function.update_of_ne (by rcases hc with hc | hc <;> omega)]
  exact hp q hq

theorem HintPlacedMemory.result_frame {D : HintDecoderTables} {W node count N M : ℕ}
    (g : HintPlacedMemory D W node count N M) {m m' : ℕ → ℕ} {last : ℕ}
    (hLast : last ≤ (D.placement.arena node).limit)
    (hf : CRMemFrame (D.placement.arena node).result last m m') :
    HintSubtreeFrame D node count m m' := by
  let A := D.placement.arena node
  have hStart : hintArenaStart D.heap D.stride node ≤ A.result := by
    rw [← g.payload]
    exact (g.transcript.trans g.hints).trans ((Nat.le_add_right _ _).trans g.result.le)
  have hEnd : last ≤ hintArenaStart D.heap D.stride (node + count) :=
    hLast.trans (g.own.trans g.finish)
  intro a _ ha
  exact hf a (ha.imp (fun h => h.trans_le hStart) (fun h => hEnd.trans h))

noncomputable def hintPlacedStore_phase (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (E : RAMEnv)
    (W Bc header node seed first N : ℕ) (x J : Finset ℕ)
    (hWidth : E.W = W) (hW : 0 < W) (hWord : 2 < 2 ^ W) :
    let D := hintDecoderTables S H hR W Bc header
    let offsets := fun i => D.placement.inputWord i * E.W
    HintPlacedSubtree (crFamily S) H D (.store N) node seed →
    (node = 0 → N ≤ synLen (crFamily S) R) →
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W →
    hintDecoderDetEnd S H D header < 2 ^ W →
    HintEventSlice D first (hintTreeEvents (crFamily S) offsets (.store N) node seed (offsets node)) →
    HintSubtreePhase S H D E header node seed first (.store N) () x J := by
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
  let p := hintStoreAt_phase S H D E header node first word N x keep rfl hWord hEvent
    hCtrl (by omega : A.result < 2 ^ E.W) (by omega : word * E.W < 2 ^ E.W)
    ⟨hW, by omega, by omega, (show A.result + N ≤ 2 ^ E.W by omega), hAddrFit.le, (g.readable hW).trans_le hTran⟩
    (fun pos _ => hDesc pos) g.outsideCursor.symm
    (fun m m' hf hk => hKeep m m' (g.result_frame hRes.le hf) hk) hCursor
  change HintDecoderPhase S H D E header first 1
    (fun m => HintSubtreeReady S D E.W node (.store N) () x J m ∧ keep m)
    (fun m => HintBitmap m A.result N x ∧ keep m)
  refine p.adapt Nat.zero_lt_one (fun _ h => ⟨h.1.1, h.2⟩) (fun _ h => h) ?_ ?_
  · rintro m v ⟨h, hk⟩
    exact ⟨h.cursor g v, hCursor m v hk⟩
  · rintro m v ⟨h, hk⟩
    exact ⟨h.update_below _ _ hCtrl, hCursor m v hk⟩

noncomputable def hintPlacedCR_phase (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (E : RAMEnv) (up previous : ℕ → ℕ)
    (W Bc header node seed first N t : ℕ) (x J : Finset ℕ)
    (hHeader : 3 < header) (hWidth : E.W = W) (hW : 0 < W) (hWord : 11 < 2 ^ W)
    (hSmall : (S.data N t).W + 1 < W)
    (hN : 1 ≤ N) (ht : t ≤ N) (hx : x ⊆ Finset.range N) (hCount : x.card ≤ t) :
    let D := hintDecoderTables S H hR W Bc header
    let offsets := fun i => D.placement.inputWord i * E.W
    E.det = D.det S H up previous header R.N →
    HintPlacedSubtree (crFamily S) H D (.cr N t) node seed →
    (node = 0 → (S.data N t).R ≤ synLen (crFamily S) R) →
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W →
    hintDecoderDetEnd S H D header < 2 ^ W →
    HintEventSlice D first (hintTreeEvents (crFamily S) offsets (.cr N t) node seed (offsets node)) →
    HintSubtreePhase S H D E header node seed first (.cr N t) () x J := by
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
  let p := hintCRAt_phase S H D E header node first word N t x keep rfl rfl hW hx hCount hN ht hWord hEvent
    hCtrl hReg hSpillFit hSmall hCrFit hAddrFit
    ((g.readable hW).trans_le (hTran.trans hSpill)) hAt hDesc g.outsideCursor.symm
    (fun m m' hf hk => hKeep m m' (g.result_frame (show spill + spillSize + crSourceSteps S N t + 1 ≤ A.limit by rw [hEnd]) hf) hk)
    hCursor
  change HintDecoderPhase S H D E header first 1
    (fun m => HintSubtreeReady S D E.W node (.cr N t) () x J m ∧ keep m)
    (fun m => HintBitmap m A.result N x ∧ keep m)
  refine p.adapt Nat.zero_lt_one ?_ (fun _ h => h) ?_ ?_
  · rintro m ⟨⟨hp, _, hf⟩, hk⟩
    have hSpillBound : spill + spillSize ≤ arena (node + 1) := by
      apply le_trans ?_ g.own
      rw [hEnd]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    exact ⟨hp, hf.words hSpill hSpillBound, hk⟩
  · rintro m v ⟨h, hk⟩
    exact ⟨h.cursor g v, hCursor m v hk⟩
  · rintro m v ⟨h, hk⟩
    exact ⟨h.update_below _ _ hCtrl, hCursor m v hk⟩

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedStore_phase
#print axioms LinearSetReconciliation327.Main.hintPlacedCR_phase
end S_HintPlacedLeaves20261120


