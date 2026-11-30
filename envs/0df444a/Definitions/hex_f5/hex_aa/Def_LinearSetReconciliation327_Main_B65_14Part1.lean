-- Prove2me | Definitions.hex_f5.hex_aa.Def_LinearSetReconciliation327_Main_B65_14Part1
-- name    : LinearSetReconciliation327_Main_B65_14Part1
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T08:52:06.902547+00:00
-- url     : https://prove2.me/theorems/f5aa2510-1d53-4c74-97ab-dcfbfd6ead8c
-- title:
--   Theorem 6.5 supporting machine proof B65_14Part1
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_94.hex_1a.Def_LinearSetReconciliation327_Main_B65_09
import Definitions.hex_37.hex_e8.Def_LinearSetReconciliation327_Main_B65_11
import Definitions.hex_46.hex_b8.Def_LinearSetReconciliation327_Main_B65_12
import Definitions.hex_f7.hex_f6.Def_LinearSetReconciliation327_Main_B65_13
set_option autoImplicit false

section S_HintRowPhaseBudget20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem hintPredictBinaryRows_budget_le (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header N X Y node child seed first : ℕ) (lr : (H.scheme N X Y).LocalSeed)
    (J : Finset ℕ) (col : Fin (H.scheme N X Y).ℓ) (keep : (ℕ → ℕ) → Prop)
    (hInfoN : (D.placement.info node).universeSize = N)
    (hInfoXY : (D.placement.info node).rowParams = some (X, Y))
    (hChild : (D.placement.info node).children[col.val]? = some child)
    (hControl : D.placement.control = D.control)
    (hMap : ∀ q < H.rows X Y, D.events[first + q]? = some (.predict node seed col.val q))
    (hm : H.rows X Y ≤ N)
    (hSteps : 0 < H.ell N X Y) (hWord : 30 < 2 ^ E.W)
    (hSeedFit : seed < 2 ^ E.W) (hKFit : H.Nmax N X Y < 2 ^ E.W)
    (hStepsFit : H.ell N X Y < 2 ^ E.W) (hBXFit : H.BX N X Y < 2 ^ E.W)
    (hBYFit : H.BY N X Y + 1 < 2 ^ E.W)
    (hCoeffSpace : H.rows X Y * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ E.W)
    (hCoeff : ∀ (j : Fin (H.rows X Y)) (q : Fin (H.Nmax N X Y)) (s : Fin (H.ell N X Y)),
      E.coeff seed (j.val * H.ell N X Y * H.Nmax N X Y + q.val + s.val * H.Nmax N X Y) =
        (lr.2 j s q).val)
    (hPerm : ∀ i : Fin N, E.permInv seed i.val = (lr.1.symm i).val) (U R : ℕ) (hK : H.Nmax N X Y ≤ U) (hL : H.ell N X Y ≤ U)
    (hR : H.BY N X Y ≤ R) (hRU : R ≤ U) :
    let sch := H.scheme N X Y
    let A := D.placement.arena node
    let start := D.placement.rowScratch
    let scratchEnd := hintPredictScratchEnd H start N X Y col.val
    let dest := A.transcript + col.val * sch.m
    let abstention := (D.placement.arena child).hints
    ∀
      (hCtrlStart : D.control + 2 < start)
      (hCtrlTran : D.control + 2 < A.transcript)
      (hSpace : scratchEnd < 2 ^ E.W)
      (hScratch : scratchEnd ≤ A.transcript)
      (hTran : A.transcript + sch.ℓ * sch.m ≤ A.hints)
      (hHint : A.hints + N ≤ abstention)
      (hAbstain : abstention + sch.m ≤ 2 ^ E.W)
      (hThreshold : (∀ j : Fin (H.rows X Y),
              let threshold := D.placement.threshold node j.val
              let block := hintWaitDetBlock (H.Nmax N X Y) (rowLen N (H.rows X Y) j.val)
                (H.BY N X Y) (H.ell N X Y) (H.c N X Y)
              block.At E threshold ∧ threshold + block.length ≤ 2 ^ E.W))
      (hDescriptors : (∀ p : Fin D.events.length, first ≤ p.val → p.val < first + sch.m →
              hintEventDescriptor header D.events (hintEventRecord S H D.placement) p.val + 31 ≤ 2 ^ E.W))
      (hKeep : (∀ m m', (∀ a, (a < start ∨ scratchEnd ≤ a) →
              (a < dest ∨ dest + sch.m ≤ a) → (a < abstention ∨ abstention + sch.m ≤ a) →
                m' a = m a) → keep m → keep m'))
      (hCursor : (∀ m v, keep m → keep (Function.update m (D.control + 2) v)))
      (j : Fin sch.m),
      (hintPredictBinaryRows_phase S H D E header N X Y node child seed first lr J col keep
        hInfoN hInfoXY hChild hControl hMap hm hSteps hWord hSeedFit hKFit
        hStepsFit hBXFit hBYFit hCoeffSpace hCoeff hPerm hCtrlStart hCtrlTran hSpace hScratch hTran hHint hAbstain hThreshold hDescriptors hKeep hCursor).budget j.val ≤ hintRowCallCap U R := by
  dsimp only
  intro hCtrlStart hCtrlTran hSpace hScratch hTran hHint hAbstain hThreshold hDescriptors hKeep hCursor j
  let sch := H.scheme N X Y
  let Nj := rowLen N sch.m j.val
  let h := (hintRowMembers N sch.m j.val lr.1 J).length
  let a := col.val
  let w := hintRowWorkspace D.placement.rowScratch a (H.Nmax N X Y) (H.BY N X Y) seed j.val sch.ℓ h
  have hNj : Nj ≤ H.Nmax N X Y := hintRowLen_le_Nmax H N X Y j
  have hHints : h ≤ Nj := hintGatherList_length_le _ _
  have hA : w.gauss.rows ≤ U := col.isLt.le.trans hL
  have hR' : min (H.BY N X Y) (Nj - h) ≤ R := (min_le_left _ _).trans hR
  change hintPredictCallCost w.gauss Nj (min (H.BY N X Y) (Nj - h)) ≤ _
  exact (hintRowCallCost_le w.gauss Nj _ U R hA (hHints.trans (hNj.trans hK)) (hNj.trans hK) hR' hRU).1

theorem hintFinalBinaryRows_budget_le (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header N X Y node seed first : ℕ) (lr : (H.scheme N X Y).LocalSeed)
    (J : Finset ℕ) (keep : (ℕ → ℕ) → Prop)
    (hInfoN : (D.placement.info node).universeSize = N)
    (hInfoXY : (D.placement.info node).rowParams = some (X, Y))
    (hControl : D.placement.control = D.control)
    (hMap : ∀ q < H.rows X Y, D.events[first + q]? = some (.finishRow node seed q))
    (hmPos : 0 < H.rows X Y) (hm : H.rows X Y ≤ N)
    (hSteps : 0 < H.ell N X Y) (hWord : 30 < 2 ^ E.W)
    (hSeedFit : seed < 2 ^ E.W) (hKFit : H.Nmax N X Y < 2 ^ E.W)
    (hStepsFit : H.ell N X Y < 2 ^ E.W) (hBXFit : H.BX N X Y < 2 ^ E.W)
    (hBYFit : H.BY N X Y + 1 < 2 ^ E.W)
    (hCoeffSpace : H.rows X Y * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ E.W)
    (hCoeff : ∀ (j : Fin (H.rows X Y)) (q : Fin (H.Nmax N X Y)) (s : Fin (H.ell N X Y)),
      E.coeff seed (j.val * H.ell N X Y * H.Nmax N X Y + q.val + s.val * H.Nmax N X Y) =
        (lr.2 j s q).val)
    (hPerm : ∀ i : Fin N, E.permInv seed i.val = (lr.1.symm i).val) (U R : ℕ) (hK : H.Nmax N X Y ≤ U) (hL : H.ell N X Y ≤ U)
    (hR : H.BY N X Y ≤ R) (hRU : R ≤ U) :
    let sch := H.scheme N X Y
    let A := D.placement.arena node
    let start := D.placement.rowScratch
    let scratchEnd := hintFinalScratchEnd H start N X Y
    ∀
      (hCtrlStart : D.control + 2 < start)
      (hCtrlTran : D.control + 2 < A.transcript)
      (hSpace : scratchEnd < 2 ^ E.W)
      (hScratch : scratchEnd ≤ A.transcript)
      (hTran : A.transcript + sch.ℓ * sch.m ≤ A.hints)
      (hHint : A.hints + N ≤ A.result)
      (hOut : A.result + N ≤ 2 ^ E.W)
      (hThreshold : (∀ j : Fin (H.rows X Y),
              D.placement.threshold node j.val + (H.Nmax N X Y + 1) * (H.BY N X Y + 1) ≤ 2 ^ E.W))
      (hDescriptors : (∀ j : Fin D.events.length, first ≤ j.val → j.val < first + sch.m →
              hintEventDescriptor header D.events (hintEventRecord S H D.placement) j.val + 31 ≤ 2 ^ E.W))
      (hKeep : (∀ m m', (∀ a, (a < start ∨ scratchEnd ≤ a) → (a < A.result ∨ A.result + N ≤ a) → m' a = m a) →
              keep m → keep m'))
      (hCursor : (∀ m v, keep m → keep (Function.update m (D.control + 2) v)))
      (j : Fin sch.m),
      (hintFinalBinaryRows_phase S H D E header N X Y node seed first lr J keep
        hInfoN hInfoXY hControl hMap hmPos hm hSteps hWord hSeedFit hKFit
        hStepsFit hBXFit hBYFit hCoeffSpace hCoeff hPerm hCtrlStart hCtrlTran hSpace hScratch hTran hHint hOut hThreshold hDescriptors hKeep hCursor).budget j.val ≤ hintRowCallCap U R := by
  dsimp only
  intro hCtrlStart hCtrlTran hSpace hScratch hTran hHint hOut hThreshold hDescriptors hKeep hCursor j
  let sch := H.scheme N X Y
  let Nj := rowLen N sch.m j.val
  let h := (hintRowMembers N sch.m j.val lr.1 J).length
  let a := sch.ℓ
  let w := hintRowWorkspace D.placement.rowScratch a (H.Nmax N X Y) (H.BY N X Y) seed j.val sch.ℓ h
  have hNj : Nj ≤ H.Nmax N X Y := hintRowLen_le_Nmax H N X Y j
  have hHints : h ≤ Nj := hintGatherList_length_le _ _
  have hA : w.gauss.rows ≤ U := hL
  have hR' : min (H.BY N X Y) (Nj - h) ≤ R := (min_le_left _ _).trans hR
  change hintFinalCallCost w.gauss Nj (min (H.BY N X Y) (Nj - h)) ≤ _
  exact (hintRowCallCost_le w.gauss Nj _ U R hA (hHints.trans (hNj.trans hK)) (hNj.trans hK) hR' hRU).2

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPredictBinaryRows_budget_le
#print axioms LinearSetReconciliation327.Main.hintFinalBinaryRows_budget_le
end S_HintRowPhaseBudget20261120
section S_HintResidualTablePlaced20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem hintResidualTable_placed (S : CRSourceBundle) (H : HintParams) (R : Node)
    (seedData : (hintSpec R).Seed) (W : ℕ) (det : ℕ → ℕ)
    (N t Bc control detBase : ℕ) (hW : 0 < W) (hWord : 16 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hN : N < 2 ^ W)
    (hCols : UpCRColumns (crFamily S) Bc N t) (hBc : Bc + 1 < 2 ^ W) :
    let E := (hintSpec R).env W det seedData
    let CR := crFamily S
    let leaf := Node.cr N t
    let words := wordsOf W (synLen CR leaf)
    let colBase := hintSubtreeColBase Bc leaf
    let items := hintChildUpdateSchedule CR Bc colBase leaf 0 words
    words + 1 < 2 ^ W →
    synLen CR leaf < 2 ^ W →
    detBase + colBase + upTabLen Bc leaf < 2 ^ W →
    (hintSubtreeBlock CR W control Bc leaf 0 words).At E detBase →
    UpSavedLayout E detBase items ∧
      E.det (detBase % 2 ^ W) % 2 ^ W = items.length ∧ E.det (detBase + 3) = control ∧
      ∀ i < N, UpLocalTree CR (upShiftDetEnv E detBase) i Bc colBase leaf () 0 0 0 := by
  let E := (hintSpec R).env W det seedData
  let CR := crFamily S
  let leaf := Node.cr N t
  let words := wordsOf W (synLen CR leaf)
  let colBase := hintSubtreeColBase Bc leaf
  let items := hintChildUpdateSchedule CR Bc colBase leaf 0 words
  dsimp only
  intro hSav hBits hSpace hAt
  change words + 1 < 2 ^ W at hSav
  change synLen CR leaf < 2 ^ W at hBits
  change detBase + colBase + upTabLen Bc leaf < 2 ^ W at hSpace
  have hEnd : colBase + upTabLen Bc leaf < 2 ^ W := by omega
  have hTotal : detBase + (colBase + upTabLen Bc leaf) ≤ 2 ^ W := by omega
  have hSched : items = upSched CR Bc colBase leaf 0 0 0 words [] := by
    simp only [items, hintChildUpdateSchedule, upSched_decomp, upHead_zero, List.nil_append,
      List.singleton_append]
  have hFields : ∀ it ∈ items, ∀ f < 16, it.fld f < 2 ^ E.W := by
    intro it hi f hf
    rw [hSched] at hi
    let cap := 2 ^ W - 1
    have hDim : UpDimsBound cap leaf := by change N ≤ cap; dsimp [cap]; omega
    have hNum : 0 + (schemeNodes leaf).length ≤ cap := by change 0 ≤ cap; omega
    have hF := upSched_fields_le CR Bc colBase cap (by dsimp [cap]; omega) (by dsimp [cap]; omega)
      leaf 0 0 0 words [] hDim hNum
      (by change 0 + synLen CR leaf ≤ cap; dsimp only [cap]; omega)
      (by change colBase + 0 + upTabLen Bc leaf ≤ cap; dsimp only [cap]; omega)
      (by dsimp only [cap]; omega)
      (by simp) it hi f hf
    change it.fld f < 2 ^ W
    dsimp only [cap] at hF
    omega
  have hValid : ∀ it ∈ items, UpItemKind it ∧ it.sav + 1 < 2 ^ E.W := by
    rw [hSched]
    exact upSched_valid_records CR Bc colBase leaf 0 0 0 words W hSav hBc
  have hSpecs := hintSubtreeBlock_specs CR E control Bc leaf 0 words detBase hAt hEnd hTotal
    hFields (fun it hi => (hValid it hi).1) (fun it hi _ => (hValid it hi).2)
  refine ⟨hSpecs.1, hSpecs.2.1, hSpecs.2.2, ?_⟩
  intro i hi
  have hBlock : BlockOf R 0 (schemeNodes leaf) := by
    intro j hj
    have h : j < 0 := hj
    omega
  have hStatic : UpTreeStatic CR Bc N leaf := ⟨le_rfl, hCols⟩
  have hAt' : ∀ q < colBase + upTabLen Bc leaf,
      det (detBase + q) = hintSubtreeDet W control colBase items (upTabFun CR Bc leaf 0) q := hAt
  exact hintSubtreeLocal_of_placed CR H R leaf (.cr N t) seedData W det detBase control Bc colBase N i 0
    items (upTabFun CR Bc leaf 0) (by omega) hW hFit (by unfold colBase hintSubtreeColBase; omega)
    hN.le hBlock hStatic (upTabFullTree_self CR Bc leaf 0) hEnd hBits hTotal hAt'

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintResidualTable_placed
end S_HintResidualTablePlaced20261120
section S_HintPlacedBinaryTail20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintPlacedRowTail_total (S : CRSourceBundle) (H : HintParams)
    {R T : Node} (hR : IsSchemeTree H R) (hT : IsSchemeTree H T)
    (seedData : (hintSpec R).Seed) (up previous : ℕ → ℕ)
    (W Bc header node seed first offset N X Y t : ℕ)
    (lr : (H.scheme N X Y).LocalSeed) (J : Finset ℕ) (keep : (ℕ → ℕ) → Prop)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hSeed : seed < 2 ^ W)
    (hK : H.Nmax N X Y < 2 ^ W) (hEll : H.ell N X Y < 2 ^ W)
    (hBX : H.BX N X Y < 2 ^ W) (hBY : H.BY N X Y + 1 < 2 ^ W)
    (hmPos : 0 < H.rows X Y) (hm : H.rows X Y ≤ N) (hSteps : 0 < H.ell N X Y)
    (ht : t ≤ N)
    (hSmall : (S.data N t).W + 1 < W) (hCR : UpCRColumns (crFamily S) Bc N t) :
    let D := hintDecoderTables S H hR W Bc header
    let A := D.placement.arena node
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let sch := H.scheme N X Y
    let word := D.placement.inputWord node
    let arena := hintArenaStart D.heap D.stride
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
    (∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintDecoderPhase S H D E header first (sch.m + (1 + sch.N + 1 + 1))
      (fun m => HintBitmap m A.hints N J ∧ HintTranscriptBinary sch A.transcript sch.ℓ m ∧
        ownFresh m ∧ keep m)
      (fun m => HintBinaryMemory m A.result N ∧ keep m) := by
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
  let ownFresh := fun (mem : ℕ → ℕ) => ∀ a, A.result ≤ a → a < arena (node + 1) → mem a = 0
  let data := S.data N t
  let words := wordsOf W data.R
  let spill := A.crRegisters + 16
  let spillSize := 2 ^ (data.W + 1) + 1
  let rowKeep := fun m => HintFreshWords A.residual words m ∧ HintFreshWords spill spillSize m ∧ keep m
  let bitmap := fun m => HintBitmap m A.hints N J
  let transcript := HintTranscriptBinary sch A.transcript sch.ℓ
  dsimp only
  intro hp hInfoN hInfoXY hInfoT hRoot hMem hDet hOffset hCoeff hPerm hCoeffSpace hRows hSlice hKeep hCursor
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
  have hOwnFrame (m m' : ℕ → ℕ)
      (hf : ∀ a, (a < L.rowScratch ∨ D.listBase ≤ a) →
        (a < A.result ∨ A.limit ≤ a) → m' a = m a) (hk : keep m) : keep m' := by
    apply hKeep m m' ?_ hk
    intro a hs ho
    have hBase : A.payload = arena node := hMemA.payload
    have hLo : arena node ≤ A.result := by rw [← hBase]; exact hMemA.transcript.trans hSrcSpace
    exact hf a hs (ho.imp (fun h => h.trans_le hLo) (fun h => hAEnd.trans h))
  let rows := hintFinalBinaryRows_phase S H D E header N X Y node seed first lr J rowKeep
    hInfoN hInfoXY rfl hRows hmPos hm hSteps hWord hSeed hK hEll hBX hBY hCoeffSpace hCoeff hPerm
    hMemA.scratch hCtrl hWorkFit hWorkTran hTran' hHint.le
    (show A.result + N ≤ 2 ^ W by omega)
    (fun k => ((thresholds k).2.trans_lt hDet).le) hRowDesc
    (by
      intro m m' hf hk
      have frame : ∀ a, (a < L.rowScratch ∨ hintFinalScratchEnd H L.rowScratch N X Y ≤ a) →
          (a < A.result ∨ A.result + N ≤ a) → m' a = m a := hf
      refine ⟨hk.1.frame (fun q _ => frame _ (Or.inr (by omega)) (Or.inr (by omega))),
        hk.2.1.frame (fun q _ => frame _ (Or.inr (by omega)) (Or.inr (by omega))), ?_⟩
      exact hOwnFrame m m' (fun a hs ho => frame a (hs.imp id (hWork.trans ·))
        (ho.imp id (by omega))) hk.2.2)
    (fun m v h => ⟨h.1.update_below _ _ (by omega), h.2.1.update_below _ _ (by omega),
      hCursor m v h.2.2⟩)
  let residual := hintNodeResidual_total S H D E header node (first + sch.m) offset Bc t N keep
    rfl hW rfl hInfo (show 1 ≤ N by omega) ht (by omega : 16 < 2 ^ W) hSlice
    (show D.control + 2 < A.result by omega) hRes.le hBitmap hCRReg hSpillFit hStage
    hTable3 hReturn hLayout hCount hLocal hSmall hCrSpace hResidualFit hSeparate crTable.1 hDesc
    (by
      intro m m' hf hk
      have frame : CRMemFrame A.result A.limit m m' := hEnd ▸ hf
      exact hOwnFrame m m' (fun a _ ha => frame a ha) hk)
    hCursor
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
    (fun m => bitmap m ∧ transcript m ∧ ownFresh m ∧ keep m)
    (fun m => HintBinaryMemory m A.result N ∧ keep m)
  refine complete.adapt (by omega) ?_ (fun _ h => h) ?_ ?_
  · rintro m ⟨hh, ht, hf, hk⟩
    exact ⟨hh, ht, hResidualFresh m hf, hSpillFresh m hf, hk⟩
  · rintro m v ⟨hh, ht, hf, hk⟩
    refine ⟨hh.update_below _ _ hHintsCtrl, ?_, ?_, hCursor m v hk⟩
    · intro j s hs
      rw [Function.update_of_ne (by unfold hintTranscriptCell; omega)]
      exact ht j s hs
    · intro a ha hb
      change A.result ≤ a at ha
      rw [Function.update_of_ne (Nat.ne_of_gt (hResultCtrl.trans_le ha))]
      exact hf a ha hb
  · rintro m v ⟨hx, hk⟩
    exact ⟨hx.update_below _ hResultCtrl, hCursor m v hk⟩

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedRowTail_total
end S_HintPlacedBinaryTail20261120
section S_HintPlacedBinaryDirect20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintPlacedDirect_total (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (seedData : (hintSpec R).Seed)
    (up previous : ℕ → ℕ) (W Bc header node seed first N X Y t : ℕ)
    (J : Finset ℕ)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hSeed : seed < 2 ^ W)
    (hK : H.Nmax N X Y < 2 ^ W) (hEll : H.ell N X Y < 2 ^ W)
    (hBX : H.BX N X Y < 2 ^ W) (hBY : H.BY N X Y + 1 < 2 ^ W)
    (hmPos : 0 < H.rows X Y) (hm : H.rows X Y ≤ N) (hSteps : 0 < H.ell N X Y)
    (ht : t ≤ N)
    (hSmall : (S.data N t).W + 1 < W) (hCR : UpCRColumns (crFamily S) Bc N t) :
    let sch := H.scheme N X Y
    let T := Node.direct sch t
    let D := hintDecoderTables S H hR W Bc header
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let offsets := fun i => D.placement.inputWord i * W
    BlockOf R seed (schemeNodes T) →
    HintPlacedSubtree (crFamily S) H D (.direct N X Y t) node seed →
    (node = 0 → synLen (crFamily S) T ≤ synLen (crFamily S) R) →
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W →
    hintDecoderDetEnd S H D header < 2 ^ W →
    HintEventSlice D first (hintTreeEvents (crFamily S) offsets T node seed (offsets node)) →
    ∀ keep : (ℕ → ℕ) → Prop,
      (∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m') →
      (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
      HintDecoderPhase S H D E header first (hintTreeEvents (crFamily S) offsets T node seed (offsets node)).length
        (fun m => (HintBitmap m (D.placement.arena node).hints N J ∧ HintNodeFreshTail D node T.nodeCount m) ∧ keep m)
        (fun m => HintBinaryMemory m (D.placement.arena node).result N ∧ keep m) := by
  let sch := H.scheme N X Y
  let CR := crFamily S
  let T := Node.direct sch t
  let hT : IsSchemeTree H T := .direct N X Y t
  let D := hintDecoderTables S H hR W Bc header
  let L := D.placement
  let det := D.det S H up previous header R.N
  let E := (hintSpec R).env W det seedData
  let arena := hintArenaStart D.heap D.stride
  let maxAddr := arena D.infos.length
  let A := L.arena node
  let word := L.inputWord node
  let offsets := fun i => L.inputWord i * W
  let r := hintKappaAux H R seedData T hT seed
  let readCount := sch.m * sch.ℓ
  let prelude_ := hintDirectReads sch node (word * W)
  let offset := word * W + readCount
  let parentHints := fun m => HintBitmap m A.hints N J
  let transcript := HintTranscriptBinary sch A.transcript sch.ℓ
  let ownFresh := fun (m : ℕ → ℕ) => ∀ a, A.result ≤ a → a < arena (node + 1) → m a = 0
  dsimp only
  intro hBlock hPlaced hRoot hMem hDet hSlice keep hKeep hCursor
  change maxAddr * W < 2 ^ W at hMem
  change hintDecoderDetEnd S H D header < 2 ^ W at hDet
  have hAM := hintDecoderTables_placedMemory S H hR hT W Bc header node seed hPlaced hRoot
  have hSpan : node + 1 ≤ D.infos.length := hPlaced.span
  have hAEnd : A.limit ≤ maxAddr := hAM.own.trans (hintArenaStart_mono D.heap D.stride hSpan)
  have hAFit : A.limit < 2 ^ W := by
    have hLe : maxAddr ≤ maxAddr * W := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left maxAddr (show 1 ≤ W from hW)
    exact (hAEnd.trans hLe).trans_lt hMem
  have hInfo : L.info node = hintNodeInfo CR hT node seed :=
    HintPlacedSubtree.info S H hR hT W Bc header node seed hPlaced
  have hInfoN : (L.info node).universeSize = N := by rw [hInfo]; rfl
  have hInfoXY : (L.info node).rowParams = some (X, Y) := by rw [hInfo]; rfl
  have hInfoT : (L.info node).residualCapacity = t := by rw [hInfo]; rfl
  have hPay : A.payload = arena node := hAM.payload
  have hTranLo : arena node ≤ A.transcript := by rw [← hPay]; exact hAM.transcript
  have hCtrl : D.control + 2 < A.transcript :=
    hAM.scratch.trans_le (hAM.list.trans (hAM.heap.trans ((Nat.le_add_right _ _).trans hTranLo)))
  have hShape := hintArenaFor_rowOrder S H W (L.info node) (arena node) N X Y t hInfoN hInfoT hInfoXY
  have hTran : A.transcript + readCount ≤ A.hints := hShape.1
  have hRes : A.hints + N < A.result := hAM.result
  have hLimit : A.result + N < A.limit := hAM.limit
  have hWordInput : word * W + synLen CR T < 2 ^ W := by
    have hAMEnd : word + wordsOf W (synLen CR T) ≤ A.transcript := hAM.packed
    exact hintWordSpan_lt W _ _ maxAddr hW (hAMEnd.trans (by omega)) hMem
  have hPreLen : prelude_.length = readCount := hintDirectReads_length sch node (word * W)
  have hs : HintEventSlice D first (prelude_ ++ (List.range sch.m).map (HintTreeEvent.finishRow node seed) ++
      hintResidualEvents CR node offset N t) := by
    change HintEventSlice D first (hintTreeEvents CR offsets (.direct sch t) node seed (word * W)) at hSlice
    rw [hintTreeEvents_direct] at hSlice
    exact hSlice
  obtain ⟨hRead, hRows, hTail⟩ := hintNodeEventSlice_rowTail CR sch node seed t first offset prelude_ hs
  rw [hPreLen] at hRows hTail
  have hDesc (pos : Fin D.events.length) :
      hintEventDescriptor header D.events (hintEventRecord S H L) pos.val + 3 < 2 ^ W := by
    apply lt_of_le_of_lt (Nat.add_le_add_left ?_ _) ((hintDecoderEvent_end S H D header pos).trans_lt hDet)
    rw [hintEventRecord_length]
    cases D.events[pos.val] <;> simp [HintTreeEvent.recordLength]
  let reads := hintDirectReadAt_total S H D E header node first word N X Y t
    (fun m => parentHints m ∧ ownFresh m ∧ keep m) hInfoXY rfl (show 2 < 2 ^ W by omega) hW hRead
    (show A.transcript + sch.m * sch.ℓ ≤ 2 ^ W by omega) hCtrl hAM.packed (hAM.readable hW)
    hAM.outsideCursor.symm (fun pos _ _ => hDesc pos)
    (by
      intro m m' hf hk
      have frame : CRMemFrame A.transcript (A.transcript + readCount) m m' := hf
      refine ⟨hk.1.frame (fun q _ => frame _ (Or.inr (by omega))), ?_, ?_⟩
      · intro a ha hb
        exact (frame a (Or.inr (by omega))).trans (hk.2.1 a ha hb)
      · apply hKeep m m' ?_ hk.2.2
        intro a _ ha
        change a < arena node ∨ arena (node + 1) ≤ a at ha
        have hi : A.transcript + readCount ≤ arena (node + 1) := by
          have he : A.limit ≤ arena (node + 1) := hAM.own
          omega
        exact frame a (ha.imp (fun h => h.trans_le hTranLo) (fun h => hi.trans h)))
    (fun m v hk => by
      refine ⟨hk.1.update_below _ _ (by omega), ?_, hCursor m v hk.2.2⟩
      intro a ha hb
      rw [Function.update_of_ne (by omega)]
      exact hk.2.1 a ha hb)
    hWordInput.le
  have hHead : (schemeNodes R)[seed]? = some T := BlockOf_head hBlock
  obtain ⟨hPerm, hCoeff, _⟩ := hintRowPublic_of_head H R T seedData W det seed N X Y hHead rfl
  have hCoeffSpace : H.rows X Y * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ W :=
    (hintSpec_sizes_of_head R T seed W hHead hFit).2
  have hOffset : offset + (S.data N t).R = word * W + synLen CR T := by
    change word * W + readCount + (S.data N t).R = word * W + (readCount + (S.data N t).R)
    rw [Nat.add_assoc]
  let tail := hintPlacedRowTail_total S H hR hT seedData up previous W Bc header node seed
    (first + readCount) offset N X Y t r J keep
    hHeader hW hWord hBc hFit hSeed hK hEll hBX hBY hmPos hm hSteps ht hSmall hCR
    hPlaced hInfoN hInfoXY hInfoT hRoot hMem hDet hOffset (fun j q s => hCoeff j s q) hPerm hCoeffSpace
    hRows hTail hKeep hCursor
  have hCount : (hintTreeEvents CR offsets T node seed (offsets node)).length =
      readCount + (sch.m + (1 + sch.N + 1 + 1)) := by
    change (hintTreeEvents CR offsets (.direct sch t) node seed (word * W)).length = _
    rw [hintTreeEvents_direct]
    change (prelude_ ++ (List.range sch.m).map (HintTreeEvent.finishRow node seed) ++
      hintResidualEvents CR node offset sch.N t).length = _
    simp only [List.length_append, List.length_map, List.length_range, hPreLen, hintResidualEvents_length]
    omega
  change HintDecoderPhase S H D E header first (hintTreeEvents CR offsets T node seed (offsets node)).length _ _
  rw [hCount]
  exact (reads.relabel
    (fun m => show (parentHints m ∧ ownFresh m ∧ keep m) ↔
      ((HintBitmap m A.hints N J ∧ HintNodeFreshTail D node 1 m) ∧ keep m) by
      change (parentHints m ∧ ownFresh m ∧ keep m) ↔ ((parentHints m ∧ ownFresh m) ∧ keep m)
      tauto)
    (fun m => show (transcript m ∧ parentHints m ∧ ownFresh m ∧ keep m) ↔
      (parentHints m ∧ transcript m ∧ ownFresh m ∧ keep m) by tauto)).append tail

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedDirect_total
end S_HintPlacedBinaryDirect20261120
section S_HintRowTailBudget20261120
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace LinearSetReconciliation327.Main

theorem HintDecoderPhase.adapt_budget_eq {S : CRSourceBundle} {H : HintParams} {D : HintDecoderTables}
    {E : RAMEnv} {header first count : ℕ} {A B A' B' : (ℕ → ℕ) → Prop}
    (p : HintDecoderPhase S H D E header first count A B) (hCount : 0 < count)
    (before : ∀ m, A' m → A m) (after : ∀ m, B m → B' m)
    (hA : ∀ m v, A' m → A' (Function.update m (D.control + 2) v))
    (hB : ∀ m v, B' m → B' (Function.update m (D.control + 2) v)) :
    (p.adapt hCount before after hA hB).budget = p.budget := rfl

theorem HintDecoderPhase.relabel_budget_eq {S : CRSourceBundle} {H : HintParams} {D : HintDecoderTables}
    {E : RAMEnv} {header first count : ℕ} {A B A' B' : (ℕ → ℕ) → Prop}
    (p : HintDecoderPhase S H D E header first count A B) (before : ∀ m, A m ↔ A' m)
    (after : ∀ m, B m ↔ B' m) :
    (p.relabel before after).budget = p.budget := rfl

structure HintRowTimeBounds (S : CRSourceBundle) (H : HintParams)
    (N X Y t Bc keys radius base extra : ℕ) : Prop where
  keys_fit : H.Nmax N X Y ≤ keys
  columns_fit : H.ell N X Y ≤ keys
  radius_bound : H.BY N X Y ≤ radius
  radius_fit : radius ≤ keys
  row : hintRowCallCap keys radius ≤ base
  residual_copy : 17 * (S.data N t).R + 13 ≤ extra
  residual_toggle : 147 * (1 + Bc) + 24 ≤ base
  residual_decode : hintCRNodeBudget S N t ≤ extra
  residual_correct : 11 * N + 11 ≤ extra

theorem hintPlacedRowTail_total_budget_follows (S : CRSourceBundle) (H : HintParams)
    {R T : Node} (hR : IsSchemeTree H R) (hT : IsSchemeTree H T)
    (seedData : (hintSpec R).Seed) (up previous : ℕ → ℕ)
    (W Bc header node seed first offset N X Y t : ℕ)
    (lr : (H.scheme N X Y).LocalSeed) (J : Finset ℕ) (keep : (ℕ → ℕ) → Prop)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hSeed : seed < 2 ^ W)
    (hK : H.Nmax N X Y < 2 ^ W) (hEll : H.ell N X Y < 2 ^ W)
    (hBX : H.BX N X Y < 2 ^ W) (hBY : H.BY N X Y + 1 < 2 ^ W)
    (hmPos : 0 < H.rows X Y) (hm : H.rows X Y ≤ N) (hSteps : 0 < H.ell N X Y)
    (ht : t ≤ N)
    (hSmall : (S.data N t).W + 1 < W) (hCR : UpCRColumns (crFamily S) Bc N t)
    (U radius : ℕ) (base extra : ℕ) :
    let D := hintDecoderTables S H hR W Bc header
    let A := D.placement.arena node
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let sch := H.scheme N X Y
    let word := D.placement.inputWord node
    let arena := hintArenaStart D.heap D.stride
    let ownFresh := fun (mem : ℕ → ℕ) => ∀ a, A.result ≤ a → a < arena (node + 1) → mem a = 0
    ∀
      (hp : HintPlacedSubtree (crFamily S) H D hT node seed)
      (hInfoN : (D.placement.info node).universeSize = N)
      (hInfoXY : (D.placement.info node).rowParams = some (X, Y))
      (hInfoT : (D.placement.info node).residualCapacity = t)
      (hRoot : (node = 0 → synLen (crFamily S) T ≤ synLen (crFamily S) R))
      (hMem : arena D.infos.length * W < 2 ^ W)
      (hDet : hintDecoderDetEnd S H D header < 2 ^ W)
      (hOffset : offset + (S.data N t).R = word * W + synLen (crFamily S) T)
      (hCoeff : (∀ (j : Fin (H.rows X Y)) (q : Fin (H.Nmax N X Y)) (s : Fin (H.ell N X Y)),
      E.coeff seed (j.val * H.ell N X Y * H.Nmax N X Y + q.val + s.val * H.Nmax N X Y) =
        (lr.2 j s q).val))
      (hPerm : (∀ i : Fin N, E.permInv seed i.val = (lr.1.symm i).val))
      (hCoeffSpace : H.rows X Y * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ W)
      (hRows : (∀ q < sch.m, D.events[first + q]? = some (.finishRow node seed q)))
      (hSlice : HintEventSlice D (first + sch.m) (hintResidualEvents (crFamily S) node offset sch.N t))
      (hKeep : (∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m'))
      (hCursor : (∀ m v, keep m → keep (Function.update m (D.control + 2) v)))
      (_hCost : HintRowTimeBounds S H N X Y t Bc U radius base extra),
      HintBudgetFollows D.events first (sch.m + (1 + sch.N + 1 + 1)) (hintPlacedRowTail_total (R := R) (T := T) S H hR hT seedData up previous W Bc header node seed first offset N X Y t lr J keep hHeader hW hWord hBc hFit hSeed hK hEll hBX hBY hmPos hm hSteps ht hSmall hCR hp hInfoN hInfoXY hInfoT hRoot hMem hDet hOffset hCoeff hPerm hCoeffSpace hRows hSlice hKeep hCursor).budget
        (fun e => base + (if e.linearWork then extra else 0)) := by
  dsimp only
  intro hp hInfoN hInfoXY hInfoT hRoot hMem hDet hOffset hCoeff hPerm hCoeffSpace hRows hSlice hKeep hCursor hCost
  simp only [hintPlacedRowTail_total, id, hintAndRec_value]
  with_unfolding_all simp only [HintDecoderPhase.adapt_budget_eq]
  apply HintDecoderPhase.append_plain_budget_follows
  · intro i hi e he
    have hEq := Option.some.inj (he.symm.trans (hRows i hi))
    subst e
    apply le_trans ?_ (Nat.le_add_right base 0)
    refine le_trans ?_ hCost.row
    exact hintFinalBinaryRows_budget_le S H _ _ header N X Y node seed first _ J _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U radius hCost.keys_fit hCost.columns_fit hCost.radius_bound
      hCost.radius_fit _ _ _ _ _ _ _ _ _ _ _ ⟨i, hi⟩
  · apply hintNodeResidual_total_budget_follows
    · exact hCost.residual_copy
    · rw [hintChildUpdateSchedule_length]
      exact hCost.residual_toggle
    · exact hCost.residual_decode
    · exact hCost.residual_correct

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedRowTail_total_budget_follows
end S_HintRowTailBudget20261120
section S_HintBinaryColumn20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem HintBinaryMemory.frame {m m' : ℕ → ℕ} {base count : ℕ}
    (h : HintBinaryMemory m base count) (hf : ∀ q < count, m' (base + q) = m (base + q)) :
    HintBinaryMemory m' base count := by
  intro q hq
  rw [hf q hq]
  exact h q hq

theorem HintTranscriptBinary.frame {m m' : ℕ → ℕ} {sch : RowScheme} {base count : ℕ}
    (h : HintTranscriptBinary sch base count m)
    (hf : ∀ (j : Fin sch.m) (s : Fin sch.ℓ), s.val < count →
      m' (hintTranscriptCell base sch.m j.val s.val) = m (hintTranscriptCell base sch.m j.val s.val)) :
    HintTranscriptBinary sch base count m' := by
  intro j s hs
  rw [hf j s hs]
  exact h j s hs

noncomputable def hintRecursiveColumn_total (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header node seed first N X Y t Bc : ℕ)
    (Xs Ys : Fin (H.scheme N X Y).ℓ → ℕ) (children : Fin (H.scheme N X Y).ℓ → Node)
    (r : (Node.recursive (H.scheme N X Y) t Xs Ys children).Seed)
    (J : Finset ℕ) (col : Fin (H.scheme N X Y).ℓ)
    (keep : (ℕ → ℕ) → Prop)
    (hWidth : E.W = D.placement.width) (hW : 0 < E.W) (hWord : 30 < 2 ^ E.W)
    (hControl : D.placement.control = D.control)
    (hInfoN : (D.placement.info node).universeSize = N)
    (hInfoXY : (D.placement.info node).rowParams = some (X, Y))
    (hChild : (D.placement.info node).children[col.val]? =
      some (hintChildPhysicalIndex children node col))
    (hm : H.rows X Y ≤ N)
    (hSize : (children col).N = (H.scheme N X Y).m)
    (hSteps : 0 < H.ell N X Y)
    (hSeedFit : seed < 2 ^ E.W) (hKFit : H.Nmax N X Y < 2 ^ E.W)
    (hStepsFit : H.ell N X Y < 2 ^ E.W) (hBXFit : H.BX N X Y < 2 ^ E.W)
    (hBYFit : H.BY N X Y + 1 < 2 ^ E.W)
    (hCoeffSpace : H.rows X Y * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ E.W)
    (hCoeff : ∀ (j : Fin (H.rows X Y)) (q : Fin (H.Nmax N X Y)) (s : Fin (H.ell N X Y)),
      E.coeff seed (j.val * H.ell N X Y * H.Nmax N X Y + q.val + s.val * H.Nmax N X Y) =
        (r.1.2 j s q).val)
    (hPerm : ∀ i : Fin N, E.permInv seed i.val = (r.1.1.symm i).val) :
    let sch := H.scheme N X Y
    let CR := crFamily S
    let L := D.placement
    let A := L.arena node
    let child := children col
    let cn := hintChildPhysicalIndex children node col
    let cs := hintChildSchemeIndex children seed col
    let B := L.arena cn
    let lo := hintArenaStart D.heap D.stride cn
    let hi := hintArenaStart D.heap D.stride (cn + child.nodeCount)
    let word := L.inputWord node
    let offsets := fun i => L.inputWord i * E.W
    let gate := A.transcript + col.val * sch.m
    let words := wordsOf E.W (synLen CR child)
    let scratchEnd := hintPredictScratchEnd H L.rowScratch N X Y col.val
    let table := L.updateTable cn
    let colBase := hintSubtreeColBase Bc child
    let items := hintChildUpdateSchedule CR Bc colBase child cs B.saveOffset
    let events := hintRecursiveColumnEvents CR offsets sch children node seed (word * E.W) col
    let run := hintTreeEvents CR offsets child cn cs (offsets cn)
    let parentHints := fun m => HintBitmap m A.hints sch.N J
    let transcript := HintTranscriptBinary sch A.transcript col.val
    let next := HintTranscriptBinary sch A.transcript (col.val + 1)
    let ready := fun m => parentHints m ∧ transcript m ∧ keep m
    let childFresh := HintFreshWords B.payload words
    let tail := HintNodeFreshTail D cn child.nodeCount
    HintEventSlice D first events →
    D.control + 2 < L.rowScratch →
    L.rowScratch ≤ D.listBase →
    D.listBase ≤ A.transcript →
    scratchEnd ≤ D.listBase →
    A.transcript + sch.ℓ * sch.m ≤ A.hints →
    A.hints + N ≤ B.payload →
    B.payload = lo → L.inputWord cn = B.payload →
    B.payload + B.saveOffset + 2 ≤ B.hints →
    B.hints + sch.m ≤ B.result →
    B.result + sch.m ≤ hi → hi < 2 ^ E.W →
    words ≤ B.workStart → UpSaveRoom B.workStart B.saveOffset child →
    word * E.W + synLen CR (.recursive sch t Xs Ys children) < 2 ^ E.W →
    (word * E.W + synLen CR (.recursive sch t Xs Ys children)) / E.W < B.payload →
    table + 3 < 2 ^ E.W → E.det (table + 3) = D.control →
    UpSavedLayout E table items → E.det (table % 2 ^ E.W) % 2 ^ E.W = items.length →
    (∀ i < child.N, UpLocalTree CR (upShiftDetEnv E table) i Bc colBase child (r.2 col) cs 0 0) →
    (∀ j : Fin (H.rows X Y),
      let threshold := L.threshold node j.val
      let block := hintWaitDetBlock (H.Nmax N X Y) (rowLen N (H.rows X Y) j.val)
        (H.BY N X Y) (H.ell N X Y) (H.c N X Y)
      block.At E threshold ∧ threshold + block.length ≤ 2 ^ E.W) →
    (∀ p : Fin D.events.length, hintEventDescriptor header D.events (hintEventRecord S H L) p.val +
      (D.events[p.val]).recordLength < 2 ^ E.W) →
    (∀ m m', (∀ a, (a < L.rowScratch ∨ D.listBase ≤ a) →
      (a < gate ∨ gate + sch.m ≤ a) → (a < lo ∨ hi ≤ a) → m' a = m a) → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintBinarySubtreePhase S H D E header cn cs (first + sch.m + 1 + sch.m) child →
    HintDecoderPhase S H D E header first events.length
      (fun m => ready m ∧ childFresh m ∧ tail m)
      (fun m => parentHints m ∧ next m ∧ keep m) := by
  let sch := H.scheme N X Y
  let CR := crFamily S
  let L := D.placement
  let A := L.arena node
  let child := children col
  let cn := hintChildPhysicalIndex children node col
  let cs := hintChildSchemeIndex children seed col
  let B := L.arena cn
  let lo := hintArenaStart D.heap D.stride cn
  let hi := hintArenaStart D.heap D.stride (cn + child.nodeCount)
  let word := L.inputWord node
  let offsets := fun i => L.inputWord i * E.W
  let gate := A.transcript + col.val * sch.m
  let words := wordsOf E.W (synLen CR child)
  let scratchEnd := hintPredictScratchEnd H L.rowScratch N X Y col.val
  let events := hintRecursiveColumnEvents CR offsets sch children node seed (word * E.W) col
  let run := hintTreeEvents CR offsets child cn cs (offsets cn)
  let parentHints := fun m => HintBitmap m A.hints sch.N J
  let transcript := HintTranscriptBinary sch A.transcript col.val
  let next := HintTranscriptBinary sch A.transcript (col.val + 1)
  let ready := fun m => parentHints m ∧ transcript m ∧ keep m
  let childFresh := HintFreshWords B.payload words
  let tail := HintNodeFreshTail D cn child.nodeCount
  let pred := fun m => HintBinaryMemory m gate sch.m
  let abstain := fun m => HintBinaryMemory m B.hints sch.m
  let childWords := HintPackedMemory E.W B.payload (synLen CR child)
  let result := fun m => HintBinaryMemory m B.result sch.m
  dsimp only
  intro hSlice hCtrl hScratch hTran hWork hTranEnd hParent hPayload hChildInput hChildWork hHints hResult hEnd
  intro hRoom1 hRoom2 hInputFit hInputSep hTable hReturn hLayout hCount hLocal hThreshold hDesc hKeep hCursor call
  change D.control + 2 < L.rowScratch at hCtrl
  change L.rowScratch ≤ D.listBase at hScratch
  change D.listBase ≤ A.transcript at hTran
  change scratchEnd ≤ D.listBase at hWork
  change A.transcript + sch.ℓ * sch.m ≤ A.hints at hTranEnd
  change A.hints + sch.N ≤ B.payload at hParent
  change B.payload = lo at hPayload
  change L.inputWord cn = B.payload at hChildInput
  change B.payload + B.saveOffset + 2 ≤ B.hints at hChildWork
  change B.hints + sch.m ≤ B.result at hHints
  change B.result + sch.m ≤ hi at hResult
  change hi < 2 ^ E.W at hEnd
  change words ≤ B.workStart at hRoom1
  change UpSaveRoom B.workStart B.saveOffset child at hRoom2
  change child.N = sch.m at hSize
  change ∀ m m', (∀ a, (a < L.rowScratch ∨ D.listBase ≤ a) →
    (a < gate ∨ gate + sch.m ≤ a) → (a < lo ∨ hi ≤ a) → m' a = m a) → keep m → keep m' at hKeep
  have hControlTran : D.control + 2 < A.transcript := by omega
  have hColumn : col.val * sch.m + sch.m ≤ sch.ℓ * sch.m := by
    have h := Nat.mul_le_mul_right sch.m col.isLt
    rwa [Nat.succ_mul] at h
  have hGate : A.transcript ≤ gate := by dsimp only [gate]; omega
  have hGateEnd : gate + sch.m ≤ A.hints := by dsimp only [gate]; omega
  have hRoom : B.workStart ≤ B.saveOffset := (Nat.le_add_right _ _).trans hRoom2
  have hChildFreshEnd : B.payload + words ≤ B.hints := by omega
  have hGCtrl : D.control + 2 < gate := hControlTran.trans_le hGate
  have hPCtrl : D.control + 2 < A.hints := by omega
  have hBCtrl : D.control + 2 < B.payload := by omega
  have hHCtrl : D.control + 2 < B.hints := by omega
  have hRCtrl : D.control + 2 < B.result := by omega
  have hScratchFit : scratchEnd < 2 ^ E.W := by omega
  have hScratchTran : scratchEnd ≤ A.transcript := by omega
  have hParentBeforeHints : A.hints + N ≤ B.hints := by change A.hints + sch.N ≤ B.hints; omega
  have hChildHintFit : B.hints + sch.m ≤ 2 ^ E.W := by omega
  obtain ⟨hPredict, _, _, _, hRecover⟩ := hintRecursiveColumn_slice CR D offsets sch children node seed
    (word * E.W) first col hSlice
  have hDescriptor {pos : Fin D.events.length} {e : HintTreeEvent}
      (he : D.events[pos.val]? = some e) (len : ℕ) (hlen : len ≤ e.recordLength) :
      hintEventDescriptor header D.events (hintEventRecord S H L) pos.val + len < 2 ^ E.W := by
    have hEq := Option.some.inj ((List.getElem?_eq_getElem (l := D.events) pos.isLt).symm.trans he)
    have hb : len ≤ D.events[pos.val].recordLength := by rw [hEq]; exact hlen
    exact (Nat.add_le_add_left hb _).trans_lt (hDesc pos)
  have hPredictDesc (pos : Fin D.events.length) (hLo : first ≤ pos.val) (hHi : pos.val < first + sch.m) :
      hintEventDescriptor header D.events (hintEventRecord S H L) pos.val + 31 ≤ 2 ^ E.W := by
    have he : D.events[pos.val]? = some (.predict node seed col.val (pos.val - first)) := by
      nth_rw 1 [show pos.val = first + (pos.val - first) by omega]
      exact hPredict _ (by omega)
    exact (hDescriptor he 31 (by simp [HintTreeEvent.recordLength])).le
  have hPrepareDesc (pos : Fin D.events.length) :
      hintEventDescriptor header D.events (hintEventRecord S H L) pos.val + 3 < 2 ^ E.W := by
    apply lt_of_le_of_lt (Nat.add_le_add_left ?_ _) (hDesc pos)
    cases D.events[pos.val] <;> simp [HintTreeEvent.recordLength]
  have hCursorTranscript (m : ℕ → ℕ) (v : ℕ) (h : transcript m) :
      transcript (Function.update m (D.control + 2) v) := by
    apply h.frame
    intro j s _
    have ha : A.transcript ≤ hintTranscriptCell A.transcript sch.m j.val s.val := by
      unfold hintTranscriptCell
      omega
    rw [Function.update_of_ne (Nat.ne_of_gt (hControlTran.trans_le ha))]
  let predict := hintPredictBinaryRows_phase S H D E header N X Y node cn seed first r.1 J col
    (fun m => keep m ∧ childFresh m ∧ tail m) hInfoN hInfoXY hChild hControl hPredict hm hSteps
    hWord hSeedFit hKFit hStepsFit hBXFit hBYFit hCoeffSpace hCoeff hPerm hCtrl hControlTran
    hScratchFit hScratchTran hTranEnd hParentBeforeHints hChildHintFit hThreshold hPredictDesc
    (by
      intro m m' hf hk
      have hf' : ∀ a, (a < L.rowScratch ∨ scratchEnd ≤ a) →
          (a < gate ∨ gate + sch.m ≤ a) → (a < B.hints ∨ B.hints + sch.m ≤ a) → m' a = m a := hf
      refine ⟨hKeep m m' (fun a ha hg hc => hf' a
        (ha.imp id (hWork.trans ·)) hg (hc.imp (by omega) (by omega))) hk.1, ?_, ?_⟩
      · exact hk.2.1.frame (fun q hq => hf' _
          (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)))
      · apply hk.2.2.frame
        intro a ha _
        change B.result ≤ a at ha
        exact hf' a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
    (fun m v hk => ⟨hCursor m v hk.1, hk.2.1.update_below _ _ hBCtrl, hk.2.2.update_below v hRCtrl⟩)
  let prepare := hintPrepareChild_total S H D E header node seed first word N X Y t Bc Xs Ys children
    r col offsets (fun m => ready m ∧ abstain m ∧ tail m) hWidth hW (by omega : 16 < 2 ^ E.W)
    hInfoXY hSize hSlice hGCtrl (by omega : gate + sch.m ≤ B.payload)
    (by omega : B.payload + (B.saveOffset + 2) ≤ 2 ^ E.W) hRoom1 hRoom2 hInputFit hInputSep
    hTable hReturn hLayout hCount hLocal (fun p _ _ => hPrepareDesc p)
    (by
      intro m m' hf hk
      have frame : CRMemFrame B.payload (B.payload + B.saveOffset + 2) m m' := hf
      obtain ⟨⟨hh, ht, hk⟩, hb, hfresh⟩ := hk
      refine ⟨⟨hh.frame (fun q hq => frame _ (Or.inl (by omega))), ht.frame ?_,
        hKeep m m' (fun a _ _ hc => frame a (hc.imp (by omega) (by omega))) hk⟩,
        hb.frame (fun q _ => frame _ (Or.inr (by omega))), hfresh.frame ?_⟩
      · intro j s hs
        have hb := hintTranscriptCell_beforeColumn sch A.transcript j s col.val hs
        change hintTranscriptCell A.transcript sch.m j.val s.val < gate at hb
        exact frame _ (Or.inl (by omega))
      · intro a ha _
        change B.result ≤ a at ha
        exact frame a (Or.inr (by omega)))
    (fun m v hk => ⟨⟨hk.1.1.update_below _ _ hPCtrl, hCursorTranscript m v hk.1.2.1,
      hCursor m v hk.1.2.2⟩, hk.2.1.update_below _ hHCtrl, hk.2.2.update_below v hRCtrl⟩)
  let called := call (fun m => ready m ∧ pred m)
    (by
      intro m m' hf hk
      have low (a : ℕ) (ha : A.transcript ≤ a) (hb : a < lo) : m' a = m a :=
        hf a (Or.inr (hTran.trans ha)) (Or.inl hb)
      refine ⟨⟨hk.1.1.frame (fun q hq => low _ (by omega) (by omega)), hk.1.2.1.frame ?_,
        hKeep m m' (fun a hs _ hb => hf a hs hb) hk.1.2.2⟩, hk.2.frame (fun q hq => low _ (by omega) (by omega))⟩
      intro j s hs
      have hb := hintTranscriptCell_beforeColumn sch A.transcript j s col.val hs
      change hintTranscriptCell A.transcript sch.m j.val s.val < gate at hb
      exact low _ (by unfold hintTranscriptCell; omega) (by omega))
    (fun m v hk => ⟨⟨hk.1.1.update_below _ _ hPCtrl, hCursorTranscript m v hk.1.2.1,
      hCursor m v hk.1.2.2⟩, hk.2.update_below _ hGCtrl⟩)
  let recovered := hintRecoverColumn_total S H D E header node cn (first + sch.m + 1 + sch.m + run.length)
    N X Y col (fun m => parentHints m ∧ keep m) hInfoXY hRecover
    (by omega : 1 < 2 ^ E.W) hControlTran hRCtrl
    (by omega : gate < 2 ^ E.W) (by omega : B.result < 2 ^ E.W) (by omega : sch.m < 2 ^ E.W)
    (by omega : gate + sch.m ≤ 2 ^ E.W) (by omega : B.result + sch.m ≤ 2 ^ E.W)
    (Or.inl (by omega : gate + sch.m ≤ B.result))
    (fun pos hp => hDescriptor (show D.events[pos.val]? = some (.recoverColumn node col.val cn) by
      rw [hp]; exact hRecover) 2 (by simp [HintTreeEvent.recordLength]))
    (by
      intro m m' hf hk
      have frame : CRMemFrame gate (gate + sch.m) m m' := hf
      exact ⟨hk.1.frame (fun q _ => frame _ (Or.inr (by omega))),
        hKeep m m' (fun a _ hg _ => frame a hg) hk.2⟩)
    (fun m v hk => ⟨hk.1.update_below _ _ hPCtrl, hCursor m v hk.2⟩)
  have hLen : events.length = sch.m + (1 + sch.m) + run.length + 1 := by
    simp only [events, hintRecursiveColumnEvents, List.length_append, List.length_map, List.length_range,
      List.length_cons, List.length_nil, Nat.zero_add]
    change sch.m + 1 + sch.m + run.length + 1 = _
    omega
  let prepared := (predict.relabel
      (fun m => show (parentHints m ∧ transcript m ∧ keep m ∧ childFresh m ∧ tail m) ↔
        (ready m ∧ childFresh m ∧ tail m) by unfold ready; tauto)
      (fun _ => Iff.rfl)).append
    (prepare.relabel
      (fun m => show (pred m ∧ childFresh m ∧ ready m ∧ abstain m ∧ tail m) ↔
        ((parentHints m ∧ transcript m ∧ keep m ∧ childFresh m ∧ tail m) ∧ pred m ∧ abstain m) by
        unfold ready; tauto)
      (fun _ => Iff.rfl))
  let called' : HintDecoderPhase S H D E header (first + sch.m + 1 + sch.m) run.length
      (fun m => pred m ∧ childWords m ∧ ready m ∧ abstain m ∧ tail m)
      (fun m => transcript m ∧ pred m ∧ result m ∧ parentHints m ∧ keep m) :=
    called.adapt (hintTreeEvents_pos CR offsets child cn cs (offsets cn))
      (by
        rintro m ⟨hp, _, hr, ha, hf⟩
        exact ⟨⟨hSize.symm ▸ ha, hf⟩, hr, hp⟩)
      (by
        rintro m ⟨ho, ⟨hh, ht, hk⟩, hp⟩
        have hOut : result m := by
          change HintBinaryMemory m B.result sch.m
          rw [← hSize]
          exact ho
        exact ⟨ht, hp, hOut, hh, hk⟩)
      (by
        rintro m v ⟨hp, hw, ⟨hh, ht, hk⟩, ha, hf⟩
        exact ⟨hp.update_below v hGCtrl, hw.update_below v hBCtrl,
          ⟨hh.update_below _ _ hPCtrl, hCursorTranscript m v ht, hCursor m v hk⟩,
          ha.update_below v hHCtrl, hf.update_below v hRCtrl⟩)
      (by
        rintro m v ⟨ht, hp, ho, hh, hk⟩
        exact ⟨hCursorTranscript m v ht, hp.update_below v hGCtrl, ho.update_below v hRCtrl,
          hh.update_below _ _ hPCtrl, hCursor m v hk⟩)
  let decoded := prepared.append_at called'
    (by omega : first + sch.m + 1 + sch.m = first + (sch.m + (1 + sch.m)))
  change HintDecoderPhase S H D E header first events.length
    (fun m => ready m ∧ childFresh m ∧ tail m) (fun m => parentHints m ∧ next m ∧ keep m)
  rw [hLen]
  exact decoded.append_at (recovered.relabel (fun _ => Iff.rfl) (fun _ => by tauto))
    (by change first + sch.m + 1 + sch.m + run.length = first + (sch.m + (1 + sch.m) + run.length); omega)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintRecursiveColumn_total
end S_HintBinaryColumn20261120


