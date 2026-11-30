-- Prove2me | Definitions.hex_09.hex_59.Def_LinearSetReconciliation327_Main_B65_14
-- name    : LinearSetReconciliation327_Main_B65_14
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T09:19:00.525054+00:00
-- url     : https://prove2.me/theorems/09597744-4d9d-59ef-ae16-9a5d687c711c
-- title:
--   Theorem 6.5 supporting machine proof B65_14
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_f5.hex_aa.Def_LinearSetReconciliation327_Main_B65_14Part1
set_option autoImplicit false

section S_HintColumnBudget20261120
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace LinearSetReconciliation327.Main

def HintBinarySubtreePhase.BudgetFollows {S : CRSourceBundle} {H : HintParams}
    {D : HintDecoderTables} {E : RAMEnv} {header node seed first : ℕ} {T : Node}
    (p : HintBinarySubtreePhase S H D E header node seed first T) (cap : HintTreeEvent → ℕ) : Prop :=
  ∀ keep hKeep hCursor, HintBudgetFollows D.events first
    (hintTreeEvents (crFamily S) (fun a => D.placement.inputWord a * E.W)
      T node seed (D.placement.inputWord node * E.W)).length (p keep hKeep hCursor).budget cap

theorem hintRecursiveColumn_total_budget_follows (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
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
    (hPerm : ∀ i : Fin N, E.permInv seed i.val = (r.1.1.symm i).val)
    (U radius : ℕ) (base extra : ℕ) :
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
    ∀
      (hSlice : HintEventSlice D first events)
      (hCtrl : D.control + 2 < L.rowScratch)
      (hScratch : L.rowScratch ≤ D.listBase)
      (hTran : D.listBase ≤ A.transcript)
      (hWork : scratchEnd ≤ D.listBase)
      (hTranEnd : A.transcript + sch.ℓ * sch.m ≤ A.hints)
      (hParent : A.hints + N ≤ B.payload)
      (hPayload : B.payload = lo)
      (hChildInput : L.inputWord cn = B.payload)
      (hChildWork : B.payload + B.saveOffset + 2 ≤ B.hints)
      (hHints : B.hints + sch.m ≤ B.result)
      (hResult : B.result + sch.m ≤ hi)
      (hEnd : hi < 2 ^ E.W)
      (hRoom1 : words ≤ B.workStart)
      (hRoom2 : UpSaveRoom B.workStart B.saveOffset child)
      (hInputFit : word * E.W + synLen CR (.recursive sch t Xs Ys children) < 2 ^ E.W)
      (hInputSep : (word * E.W + synLen CR (.recursive sch t Xs Ys children)) / E.W < B.payload)
      (hTable : table + 3 < 2 ^ E.W)
      (hReturn : E.det (table + 3) = D.control)
      (hLayout : UpSavedLayout E table items)
      (hCount : E.det (table % 2 ^ E.W) % 2 ^ E.W = items.length)
      (hLocal : (∀ i < child.N, UpLocalTree CR (upShiftDetEnv E table) i Bc colBase child (r.2 col) cs 0 0))
      (hThreshold : (∀ j : Fin (H.rows X Y),
      let threshold := L.threshold node j.val
      let block := hintWaitDetBlock (H.Nmax N X Y) (rowLen N (H.rows X Y) j.val)
        (H.BY N X Y) (H.ell N X Y) (H.c N X Y)
      block.At E threshold ∧ threshold + block.length ≤ 2 ^ E.W))
      (hDesc : (∀ p : Fin D.events.length, hintEventDescriptor header D.events (hintEventRecord S H L) p.val +
      (D.events[p.val]).recordLength < 2 ^ E.W))
      (hKeep : (∀ m m', (∀ a, (a < L.rowScratch ∨ D.listBase ≤ a) →
      (a < gate ∨ gate + sch.m ≤ a) → (a < lo ∨ hi ≤ a) → m' a = m a) → keep m → keep m'))
      (hCursor : (∀ m v, keep m → keep (Function.update m (D.control + 2) v)))
      (call : HintBinarySubtreePhase S H D E header cn cs (first + sch.m + 1 + sch.m) child)
      (_hRowCost : HintRowTimeBounds S H N X Y t Bc U radius base extra)
      (_hCopyCost : 17 * synLen CR child + 13 ≤ extra)
      (_hToggleCost : 147 * items.length + 24 ≤ base)
      (_hXorCost : 11 * sch.m + 11 ≤ extra)
      (_hChild : call.BudgetFollows (fun e => base + (if e.linearWork then extra else 0))),
      HintBudgetFollows D.events first events.length (hintRecursiveColumn_total S H D E header node seed first N X Y t Bc Xs Ys children r J col keep hWidth hW hWord hControl hInfoN hInfoXY hChild hm hSize hSteps hSeedFit hKFit hStepsFit hBXFit hBYFit hCoeffSpace hCoeff hPerm hSlice hCtrl hScratch hTran hWork hTranEnd hParent hPayload hChildInput hChildWork hHints hResult hEnd hRoom1 hRoom2 hInputFit hInputSep hTable hReturn hLayout hCount hLocal hThreshold hDesc hKeep hCursor call).budget
        (fun e => base + (if e.linearWork then extra else 0)) := by
  dsimp only
  intro hSlice hCtrl hScratch hTran hWork hTranEnd hParent hPayload hChildInput hChildWork hHints hResult hEnd
    hRoom1 hRoom2 hInputFit hInputSep hTable hReturn hLayout hCount hLocal hThreshold hDesc hKeep hCursor call
    hRowCost hCopyCost hToggleCost hXorCost hChild
  let sch := H.scheme N X Y
  have hAt := (hintRecursiveColumn_slice (crFamily S) D (fun i => D.placement.inputWord i * E.W)
    sch children node seed (D.placement.inputWord node * E.W) first col hSlice).2.2.2.2
  with_unfolding_all simp only [hintRecursiveColumn_total, id, hintAndRec_value]
  apply HintDecoderPhase.cast_budget_follows
  · simp only [hintTreeEvents_direct, hintRecursiveColumnEvents, List.length_append, List.length_map,
      List.length_range, List.length_cons, List.length_nil, hintResidualEvents_length]
    omega
  apply HintDecoderPhase.append_budget_follows
  · apply HintDecoderPhase.append_budget_follows
    · apply HintDecoderPhase.append_plain_budget_follows
      · apply HintDecoderPhase.relabel_budget_follows
        intro i hi e he
        apply le_trans ?_ (Nat.le_add_right base _)
        refine le_trans ?_ hRowCost.row
        exact hintPredictBinaryRows_budget_le S H D E header N X Y node _ seed first r.1 J col _
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U radius hRowCost.keys_fit hRowCost.columns_fit hRowCost.radius_bound
          hRowCost.radius_fit _ _ _ _ _ _ _ _ _ _ _ ⟨i, hi⟩
      · apply HintDecoderPhase.relabel_budget_follows
        exact hintPrepareChild_total_budget_follows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 
          base extra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCopyCost hToggleCost
    · with_unfolding_all simp only [HintDecoderPhase.adapt_budget_eq]
      exact hChild _ _ _
  · apply HintDecoderPhase.relabel_budget_follows
    intro i hi e he
    have hz : i = 0 := by omega
    subst i
    rw [Nat.add_zero] at he
    have hEq := Option.some.inj (he.symm.trans hAt)
    subst e
    change 11 * sch.m + 11 ≤ base + extra
    exact hXorCost.trans (Nat.le_add_left _ _)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintRecursiveColumn_total_budget_follows
end S_HintColumnBudget20261120
section S_HintLeafBudget20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem HintDecoderPhase.concat_budget_follows {S : CRSourceBundle} {H : HintParams}
    {D : HintDecoderTables} {E : RAMEnv} {header first m : ℕ}
    (size : ℕ → ℕ) (inv : ℕ → (ℕ → ℕ) → Prop)
    (start : ∀ mem v, inv 0 mem → inv 0 (Function.update mem (D.control + 2) v))
    (phase : ∀ i < m, HintDecoderPhase S H D E header (first + hintPhasePrefixCount size i)
      (size i) (inv i) (inv (i + 1))) (cap : HintTreeEvent → ℕ)
    (hp : ∀ i (hi : i < m),
      HintBudgetFollows D.events (first + hintPhasePrefixCount size i) (size i) (phase i hi).budget cap) :
    HintBudgetFollows D.events first (hintPhasePrefixCount size m)
      (HintDecoderPhase.concat size inv start phase).budget cap := by
  induction m with
  | zero =>
    exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ m ih =>
    let p : ∀ i < m, HintDecoderPhase S H D E header (first + hintPhasePrefixCount size i)
        (size i) (inv i) (inv (i + 1)) := fun i hi => phase i (Nat.lt_succ_of_lt hi)
    have hPrefix := ih p (fun i hi => hp i (Nat.lt_succ_of_lt hi))
    exact hPrefix.append (hp m (Nat.lt_succ_self m))

theorem hintPlacedStore_total_budget (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (E : RAMEnv)
    (Bc header node seed first N : ℕ)
    (hW : 0 < E.W) (hWord : 2 < 2 ^ E.W) :
    let D := hintDecoderTables S H hR E.W Bc header
    let offsets := fun i => D.placement.inputWord i * E.W
    ∀ (hp : HintPlacedSubtree (crFamily S) H D (.store N) node seed)
      (hRoot : node = 0 → N ≤ synLen (crFamily S) R)
      (hMem : hintArenaStart D.heap D.stride D.infos.length * E.W < 2 ^ E.W)
      (hDet : hintDecoderDetEnd S H D header < 2 ^ E.W)
      (hSlice : HintEventSlice D first (hintTreeEvents (crFamily S) offsets (.store N) node seed (offsets node)))
      (keep : (ℕ → ℕ) → Prop)
      (hKeep : ∀ m m', HintSubtreeFrame D node 1 m m' → keep m → keep m')
      (hCursor : ∀ m v, keep m → keep (Function.update m (D.control + 2) v))
      (i : ℕ),
      (hintPlacedStore_total S H hR E E.W Bc header node seed first N rfl hW hWord
        hp hRoot hMem hDet hSlice keep hKeep hCursor).budget i = 12 * N + 12 := by
  intros
  rfl

theorem hintPlacedCR_total_budget (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (E : RAMEnv) (up previous : ℕ → ℕ)
    (Bc header node seed first N t : ℕ)
    (hHeader : 3 < header) (hW : 0 < E.W) (hWord : 11 < 2 ^ E.W)
    (hSmall : (S.data N t).W + 1 < E.W) (hN : 1 ≤ N) (ht : t ≤ N) :
    let D := hintDecoderTables S H hR E.W Bc header
    let offsets := fun i => D.placement.inputWord i * E.W
    ∀ (hDet : E.det = D.det S H up previous header R.N)
      (hp : HintPlacedSubtree (crFamily S) H D (.cr N t) node seed)
      (hRoot : node = 0 → (S.data N t).R ≤ synLen (crFamily S) R)
      (hMem : hintArenaStart D.heap D.stride D.infos.length * E.W < 2 ^ E.W)
      (hEnd : hintDecoderDetEnd S H D header < 2 ^ E.W)
      (hSlice : HintEventSlice D first (hintTreeEvents (crFamily S) offsets (.cr N t) node seed (offsets node)))
      (keep : (ℕ → ℕ) → Prop)
      (hKeep : ∀ m m', HintSubtreeFrame D node 1 m m' → keep m → keep m')
      (hCursor : ∀ m v, keep m → keep (Function.update m (D.control + 2) v))
      (i : ℕ),
      (hintPlacedCR_total S H hR E up previous E.W Bc header node seed first N t hHeader
        rfl hW hWord hSmall hN ht hDet hp hRoot hMem hEnd hSlice keep hKeep hCursor).budget i =
      hintCRNodeBudget S N t := by
  intros
  rfl

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedStore_total_budget
#print axioms LinearSetReconciliation327.Main.hintPlacedCR_total_budget
end S_HintLeafBudget20261120
section S_HintBinaryFold20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintRecursiveRows_total (S : CRSourceBundle) (H : HintParams)
    (D : HintDecoderTables) (E : RAMEnv) (header node seed offset first : ℕ)
    (sch : RowScheme) (children : Fin sch.ℓ → Node)
    (J : Finset ℕ) (payloadOffset : ℕ → ℕ) (pending : ℕ → (ℕ → ℕ) → Prop) :
    let A := D.placement.arena node
    let columns := hintRecursiveColumnEvents (crFamily S) payloadOffset sch children node seed offset
    let blocks := List.ofFn columns
    let hints := fun m => HintBitmap m A.hints sch.N J
    let inv := fun i m => hints m ∧
      HintTranscriptBinary sch A.transcript i m ∧ pending i m
    D.control + 2 < A.hints →
    (∀ m v, pending 0 m → pending 0 (Function.update m (D.control + 2) v)) →
    (∀ col : Fin sch.ℓ, HintDecoderPhase S H D E header
      (first + ((blocks.take col.val).flatten).length) (columns col).length
      (inv col.val) (inv (col.val + 1))) →
    HintDecoderPhase S H D E header first blocks.flatten.length
      (fun m => hints m ∧ pending 0 m)
      (fun m => hints m ∧ HintTranscriptBinary sch A.transcript sch.ℓ m ∧ pending sch.ℓ m) := by
  let A := D.placement.arena node
  let columns := hintRecursiveColumnEvents (crFamily S) payloadOffset sch children node seed offset
  let blocks := List.ofFn columns
  let hints := fun m => HintBitmap m A.hints sch.N J
  let inv := fun i m => hints m ∧
    HintTranscriptBinary sch A.transcript i m ∧ pending i m
  dsimp only
  intro hControl hCursor hPhase
  let size := fun i => if hi : i < sch.ℓ then (columns ⟨i, hi⟩).length else 0
  have hSize (i : Fin sch.ℓ) : size i.val = (columns i).length := by
    dsimp only [size]
    rw [dif_pos i.isLt]
  have hPrefix (i : ℕ) (hi : i ≤ sch.ℓ) :
      hintPhasePrefixCount size i = ((blocks.take i).flatten).length :=
    hintPhasePrefixCount_ofFn columns size hSize i hi
  have hAll : hintPhasePrefixCount size sch.ℓ = blocks.flatten.length := by
    rw [hPrefix _ le_rfl, List.take_of_length_le]
    simp only [blocks, List.length_ofFn, le_refl]
  have hRun := HintDecoderPhase.concat (S := S) (H := H) (D := D) (E := E) (header := header)
    (first := first) (m := sch.ℓ) size inv
    (by
      intro m v hm
      obtain ⟨hHint, _, hp⟩ := hm
      exact ⟨hHint.update_below _ _ hControl, fun _ _ h => (Nat.not_lt_zero _ h).elim, hCursor m v hp⟩)
    (by
      intro i hi
      let col : Fin sch.ℓ := ⟨i, hi⟩
      have hStep := hPhase col
      change HintDecoderPhase S H D E header (first + ((blocks.take i).flatten).length)
        (columns col).length (inv i) (inv (i + 1)) at hStep
      rw [hPrefix i hi.le, show size i = (columns col).length from hSize col]
      exact hStep)
  rw [hAll] at hRun
  exact hRun.relabel
    (fun m => show inv 0 m ↔ hints m ∧ pending 0 m from
      ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ _ hs => (Nat.not_lt_zero _ hs).elim, h.2⟩⟩)
    (fun _ => Iff.rfl)

abbrev HintBinaryColumnPhase (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header node seed first t : ℕ) (sch : RowScheme)
    (Xs Ys : Fin sch.ℓ → ℕ) (children : Fin sch.ℓ → Node)
    (J : Finset ℕ) (col : Fin sch.ℓ) :=
  let CR := crFamily S
  let L := D.placement
  let A := L.arena node
  let T := Node.recursive sch t Xs Ys children
  let child := children col
  let cn := hintChildPhysicalIndex children node col
  let cs := hintChildSchemeIndex children seed col
  let B := L.arena cn
  let lo := hintArenaStart D.heap D.stride cn
  let hi := hintArenaStart D.heap D.stride (cn + child.nodeCount)
  let word := L.inputWord node
  let offsets := fun i => L.inputWord i * E.W
  let gate := A.transcript + col.val * sch.m
  let events := hintRecursiveColumnEvents CR offsets sch children node seed (word * E.W) col
  ∀ keep : (ℕ → ℕ) → Prop,
    (∀ m m', (∀ a, (a < L.rowScratch ∨ D.listBase ≤ a) →
      (a < gate ∨ gate + sch.m ≤ a) → (a < lo ∨ hi ≤ a) → m' a = m a) → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintBinarySubtreePhase S H D E header cn cs (first + sch.m + 1 + sch.m) child →
    HintDecoderPhase S H D E header first events.length
      (fun m => (HintBitmap m A.hints sch.N J ∧
        HintTranscriptBinary sch A.transcript col.val m ∧ keep m) ∧
        HintFreshWords B.payload (wordsOf E.W (synLen CR child)) m ∧
        HintNodeFreshTail D cn child.nodeCount m)
      (fun m => HintBitmap m A.hints sch.N J ∧
        HintTranscriptBinary sch A.transcript (col.val + 1) m ∧ keep m)

noncomputable def hintRecursiveFold_total (S : CRSourceBundle) (H : HintParams)
    (D : HintDecoderTables) (E : RAMEnv) (header node seed first t : ℕ)
    (sch : RowScheme) (Xs Ys : Fin sch.ℓ → ℕ) (children : Fin sch.ℓ → Node)
    (J : Finset ℕ)
    (keep : (ℕ → ℕ) → Prop) :
    let CR := crFamily S
    let A := D.placement.arena node
    let T := Node.recursive sch t Xs Ys children
    let arena := hintArenaStart D.heap D.stride
    let word := D.placement.inputWord node
    let offsets := fun i => D.placement.inputWord i * E.W
    let blocks := List.ofFn (hintRecursiveColumnEvents CR offsets sch children node seed (word * E.W))
    let start := fun col : Fin sch.ℓ => first + ((blocks.take col.val).flatten).length
    let ownFresh := fun (mem : ℕ → ℕ) => ∀ a, A.result ≤ a → a < arena (node + 1) → mem a = 0
    D.control + 2 < D.placement.rowScratch →
    D.placement.rowScratch ≤ D.listBase →
    D.listBase ≤ D.heap →
    D.listBase ≤ A.transcript →
    arena node ≤ A.transcript →
    A.transcript + sch.ℓ * sch.m ≤ A.hints →
    A.hints + sch.N ≤ A.result →
    A.result ≤ arena (node + 1) →
    (∀ col : Fin sch.ℓ,
      let cn := hintChildPhysicalIndex children node col
      let B := D.placement.arena cn
      B.payload = arena cn ∧ B.payload ≤ B.result ∧
      B.payload + wordsOf E.W (synLen CR (children col)) ≤ arena (cn + (children col).nodeCount)) →
    (∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    (∀ col : Fin sch.ℓ, HintBinaryColumnPhase S H D E header node seed (start col) t sch Xs Ys children J col) →
    (∀ col : Fin sch.ℓ, HintBinarySubtreePhase S H D E header
      (hintChildPhysicalIndex children node col) (hintChildSchemeIndex children seed col)
      (start col + sch.m + 1 + sch.m) (children col)) →
    HintDecoderPhase S H D E header first blocks.flatten.length
      (fun m => (HintBitmap m A.hints sch.N J ∧ HintNodeFreshTail D node T.nodeCount m) ∧ keep m)
      (fun m => HintBitmap m A.hints sch.N J ∧
        HintTranscriptBinary sch A.transcript sch.ℓ m ∧
        ownFresh m ∧ keep m) := by
  let CR := crFamily S
  let A := D.placement.arena node
  let T := Node.recursive sch t Xs Ys children
  let arena := hintArenaStart D.heap D.stride
  let word := D.placement.inputWord node
  let offsets := fun i => D.placement.inputWord i * E.W
  let blocks := List.ofFn (hintRecursiveColumnEvents CR offsets sch children node seed (word * E.W))
  let start := fun col : Fin sch.ℓ => first + ((blocks.take col.val).flatten).length
  let ownFresh := fun (mem : ℕ → ℕ) => ∀ a, A.result ≤ a → a < arena (node + 1) → mem a = 0
  let childIndex := fun i : ℕ => node + 1 + ((List.ofFn fun s => (children s).nodeCount).take i).sum
  let endAddr := arena (node + T.nodeCount)
  let future := fun (i : ℕ) (mem : ℕ → ℕ) => ∀ a, arena (childIndex i) ≤ a → a < endAddr → mem a = 0
  let pending := fun i m => ownFresh m ∧ future i m ∧ keep m
  let hints := fun m => HintBitmap m A.hints sch.N J
  dsimp only
  intro hControl hScratch hHeap hTran hTranLo hTranEnd hOwnLo hHead
  intro hChildren hKeep hCursor columns calls
  change D.listBase ≤ A.transcript at hTran
  change arena node ≤ A.transcript at hTranLo
  change A.transcript + sch.ℓ * sch.m ≤ A.hints at hTranEnd
  change A.hints + sch.N ≤ A.result at hOwnLo
  change A.result ≤ arena (node + 1) at hHead
  change ∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m' at hKeep
  have hCursorTran : D.control + 2 < A.transcript := by omega
  have hCursorHints : D.control + 2 < A.hints := by omega
  have hCursorOwn : D.control + 2 < A.result := by omega
  have hCursorFuture (i : ℕ) : D.control + 2 < arena (childIndex i) := by
    exact hControl.trans_le (hScratch.trans (hHeap.trans (Nat.le_add_right _ _)))
  have hPendingCursor (i : ℕ) (m : ℕ → ℕ) (v : ℕ) (hm : pending i m) :
      pending i (Function.update m (D.control + 2) v) := by
    obtain ⟨ho, hf, hk⟩ := hm
    refine ⟨?_, ?_, hCursor m v hk⟩
    · intro a ha hb
      rw [Function.update_of_ne (Nat.ne_of_gt (hCursorOwn.trans_le ha))]
      exact ho a ha hb
    · intro a ha hb
      rw [Function.update_of_ne (Nat.ne_of_gt ((hCursorFuture i).trans_le ha))]
      exact hf a ha hb
  have hFirst : childIndex 0 = node + 1 := by simp [childIndex]
  have hLast : arena (childIndex sch.ℓ) = endAddr := by
    change arena (node + 1 + ((List.ofFn fun s => (children s).nodeCount).take sch.ℓ).sum) =
      arena (node + T.nodeCount)
    rw [List.take_of_length_le (by simp), List.sum_ofFn]
    change arena (node + 1 + ∑ s, (children s).nodeCount) = arena (node + (1 + ∑ s, (children s).nodeCount))
    rw [Nat.add_assoc]
  have hRun := hintRecursiveRows_total S H D E header node seed (word * E.W) first sch children J
    offsets pending hCursorHints (hPendingCursor 0) (by
      intro col
      let cn := hintChildPhysicalIndex children node col
      let B := D.placement.arena cn
      let last := cn + (children col).nodeCount
      let gate := A.transcript + col.val * sch.m
      let prev := HintTranscriptBinary sch A.transcript col.val
      let next := HintTranscriptBinary sch A.transcript (col.val + 1)
      have hNext : childIndex (col.val + 1) = last := hintChildIndexAt_succ children node col
      have hAt : childIndex col.val = cn := rfl
      have hPart : last ≤ node + T.nodeCount := by
        have h := hintChildPhysicalIndex_end children node col
        change last ≤ node + (1 + ∑ s, (children s).nodeCount)
        simpa only [Nat.add_assoc] using h
      have hHeadChild : node + 1 ≤ cn := by unfold cn hintChildPhysicalIndex; omega
      have hHeadLo : arena (node + 1) ≤ arena cn := hintArenaStart_mono D.heap D.stride hHeadChild
      have hChildLo : arena node ≤ arena cn := hintArenaStart_mono D.heap D.stride (by omega)
      have hChildHi : arena last ≤ endAddr := hintArenaStart_mono D.heap D.stride hPart
      have hGate : A.transcript ≤ gate := by dsimp only [gate]; omega
      have hGateEnd : gate + sch.m ≤ A.hints := by
        have h := Nat.mul_le_mul_right sch.m col.isLt
        rw [Nat.succ_mul] at h
        dsimp only [gate]
        omega
      have hLoHi : arena cn ≤ arena last := hintArenaStart_mono D.heap D.stride (Nat.le_add_right _ _)
      have hlayout : B.payload = arena cn ∧ B.payload ≤ B.result ∧
          B.payload + wordsOf E.W (synLen CR (children col)) ≤ arena last := hChildren col
      let p := columns col (pending (col.val + 1))
        (by
          intro m m' hf hm
          obtain ⟨ho, hu, hk⟩ := hm
          have frame : ∀ a, (a < D.placement.rowScratch ∨ D.listBase ≤ a) →
              (a < gate ∨ gate + sch.m ≤ a) → (a < arena cn ∨ arena last ≤ a) → m' a = m a := hf
          refine ⟨?_, ?_, hKeep m m' ?_ hk⟩
          · intro a ha hb
            rw [frame a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (hb.trans_le hHeadLo))]
            exact ho a ha hb
          · intro a ha hb
            rw [hNext] at ha
            have hBase : D.heap ≤ a := (Nat.le_add_right _ _).trans ha
            rw [frame a (Or.inr (hHeap.trans hBase)) (Or.inr (by omega)) (Or.inr ha)]
            exact hu a (by rwa [hNext]) hb
          · intro a hs hOutside
            have hOut : a < arena node ∨ endAddr ≤ a := hOutside
            exact frame a hs (hOut.imp (fun h => h.trans_le (hTranLo.trans hGate)) (by omega))
              (hOut.imp (fun h => h.trans_le hChildLo) (fun h => hChildHi.trans h)))
        (hPendingCursor (col.val + 1)) (calls col)
      have hPos : 0 < (hintRecursiveColumnEvents CR offsets sch children node seed (word * E.W) col).length := by
        simp only [hintRecursiveColumnEvents, List.length_append, List.length_cons, List.length_nil]
        omega
      change HintDecoderPhase S H D E header (start col)
        (hintRecursiveColumnEvents CR offsets sch children node seed (word * E.W) col).length
        (fun m => hints m ∧ prev m ∧ pending col.val m)
        (fun m => hints m ∧ next m ∧ pending (col.val + 1) m)
      refine p.adapt hPos ?_ (fun _ h => h) ?_ ?_
      · rintro m ⟨hh, ht, ho, hf, hk⟩
        refine ⟨⟨hh, ht, ho, ?_, hk⟩, ?_, ?_⟩
        · intro a ha hb
          rw [hNext] at ha
          exact hf a (by rw [hAt]; exact hLoHi.trans ha) hb
        · intro q hq
          change q < wordsOf E.W (synLen CR (children col)) at hq
          exact hf (B.payload + q) (by rw [hAt, ← hlayout.1]; omega)
            (lt_of_lt_of_le (by omega : B.payload + q < arena last) hChildHi)
        · intro a ha hb
          change B.result ≤ a at ha
          exact hf a (by rw [hAt, ← hlayout.1]; exact hlayout.2.1.trans ha) (hb.trans_le hChildHi)
      · rintro m v ⟨hh, ht, hp⟩
        refine ⟨hh.update_below _ _ hCursorHints, ?_, hPendingCursor col.val m v hp⟩
        apply ht.frame
        intro j s _
        have hAddr := hCursorTran.trans_le (show A.transcript ≤ hintTranscriptCell A.transcript sch.m j.val s.val by
          unfold hintTranscriptCell
          omega)
        rw [Function.update_of_ne (Nat.ne_of_gt hAddr)]
      · rintro m v ⟨hh, ht, hp⟩
        refine ⟨hh.update_below _ _ hCursorHints, ?_, hPendingCursor (col.val + 1) m v hp⟩
        apply ht.frame
        intro j s _
        have hAddr := hCursorTran.trans_le (show A.transcript ≤ hintTranscriptCell A.transcript sch.m j.val s.val by
          unfold hintTranscriptCell
          omega)
        rw [Function.update_of_ne (Nat.ne_of_gt hAddr)])
  refine hRun.relabel ?_ ?_
  · intro m
    change (hints m ∧ pending 0 m) ↔ ((HintBitmap m A.hints sch.N J ∧ HintNodeFreshTail D node T.nodeCount m) ∧ keep m)
    constructor
    · rintro ⟨hh, ho, hf, hk⟩
      refine ⟨⟨hh, ?_⟩, hk⟩
      intro a ha hb
      by_cases h : a < arena (node + 1)
      · exact ho a ha h
      · exact hf a (by rw [hFirst]; omega) hb
    · rintro ⟨⟨hh, hf⟩, hk⟩
      have hN := hintNodeCount_pos T
      have hHeadEnd : arena (node + 1) ≤ endAddr := hintArenaStart_mono D.heap D.stride (by omega)
      refine ⟨hh, (fun a ha hb => hf a ha (hb.trans_le hHeadEnd)), ?_, hk⟩
      intro a ha hb
      rw [hFirst] at ha
      exact hf a (hHead.trans ha) hb
  · intro m
    change (hints m ∧ HintTranscriptBinary sch A.transcript sch.ℓ m ∧ pending sch.ℓ m) ↔ _
    constructor
    · rintro ⟨hh, ht, ho, _, hk⟩
      exact ⟨hh, ht, ho, hk⟩
    · rintro ⟨hh, ht, ho, hk⟩
      refine ⟨hh, ht, ho, ?_, hk⟩
      intro a ha hb
      rw [hLast] at ha
      exact (Nat.not_lt_of_ge ha hb).elim

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintRecursiveFold_total
end S_HintBinaryFold20261120
section S_HintPlacedBinaryColumn20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintPlacedColumn_total (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (seedData : (hintSpec R).Seed) (up previous : ℕ → ℕ)
    (W Bc header node seed first N X Y t : ℕ)
    (Xs Ys : Fin (H.scheme N X Y).ℓ → ℕ) (children : Fin (H.scheme N X Y).ℓ → Node)
    (hchildren : ∀ col, IsSchemeTree H (children col))
    (J : Finset ℕ) (col : Fin (H.scheme N X Y).ℓ)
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
    BlockOf R seed (schemeNodes T) →
    HintPlacedSubtree (crFamily S) H D hT node seed →
    (node = 0 → synLen (crFamily S) T ≤ synLen (crFamily S) R) →
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W →
    hintDecoderDetEnd S H D header < 2 ^ W →
    HintEventSlice D first (hintRecursiveColumnEvents (crFamily S) offsets sch children node seed (offsets node) col) →
    HintBinaryColumnPhase S H D E header node seed first t sch Xs Ys children J col := by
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
  exact hintRecursiveColumn_total S H D E header node seed first N X Y t Bc Xs Ys children r J col
    keep rfl hW hWord rfl hInfoN hInfoXY hChild hm hSize hSteps hSeedFit hKFit hStepsFit hBXFit hBYFit
    hCoeffSpace (fun a b c => hCoeff a c b) hPerm hSlice hAM.scratch hAM.list hALo hScratch hTran hPar
    hBa hInputWord (hBWork.le.trans hBM.hints) hBHint hBOut hBLastFit hRoom1 hRoom2 hInputFit hInputSep
    hTable3 hReturn hLayout hCount hLocal
    (fun k => ⟨(hThreshold k).1, ((hThreshold k).2.trans_lt hDet).le⟩)
    (fun k => by rw [← hintEventRecord_length S H L]; exact (hintDecoderEvent_end S H D header k).trans_lt hDet)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedColumn_total
end S_HintPlacedBinaryColumn20261120
section S_HintPlacedColumnBudget20261120
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace LinearSetReconciliation327.Main

theorem HintDecoderPhase.cast_count_budget_eq
    {S : CRSourceBundle} {H : HintParams} {D : HintDecoderTables} {E : RAMEnv}
    {header first n m : ℕ} {A B : (ℕ → ℕ) → Prop}
    (h : n = m) (p : HintDecoderPhase S H D E header first n A B) :
    ((cast (congrArg (fun i => HintDecoderPhase S H D E header first i A B) h) p)).budget = p.budget := by
  subst m
  rfl

theorem HintDecoderPhase.cast_first_budget_eq
    {S : CRSourceBundle} {H : HintParams} {D : HintDecoderTables} {E : RAMEnv}
    {header first next n : ℕ} {A B : (ℕ → ℕ) → Prop}
    (h : first = next) (p : HintDecoderPhase S H D E header first n A B) :
    ((cast (congrArg (fun i => HintDecoderPhase S H D E header i n A B) h) p)).budget = p.budget := by
  subst next
  rfl

def HintBinaryColumnPhase.BudgetFollows {S : CRSourceBundle} {H : HintParams}
    {D : HintDecoderTables} {E : RAMEnv} {header node seed first t : ℕ} {sch : RowScheme}
    {Xs Ys : Fin sch.ℓ → ℕ} {children : Fin sch.ℓ → Node} {J : Finset ℕ} {col : Fin sch.ℓ}
    (p : HintBinaryColumnPhase S H D E header node seed first t sch Xs Ys children J col)
    (cap : HintTreeEvent → ℕ) : Prop :=
  let offsets := fun i => D.placement.inputWord i * E.W
  ∀ keep hKeep hCursor call, call.BudgetFollows cap →
    HintBudgetFollows D.events first
      (hintRecursiveColumnEvents (crFamily S) offsets sch children node seed (offsets node) col).length
      (p keep hKeep hCursor call).budget cap

theorem hintPlacedColumn_total_budget_follows (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (seedData : (hintSpec R).Seed) (up previous : ℕ → ℕ)
    (W Bc header node seed first N X Y t : ℕ)
    (Xs Ys : Fin (H.scheme N X Y).ℓ → ℕ) (children : Fin (H.scheme N X Y).ℓ → Node)
    (hchildren : ∀ col, IsSchemeTree H (children col))
    (J : Finset ℕ) (col : Fin (H.scheme N X Y).ℓ)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W)
    (hSeedFit : seed < 2 ^ W) (hKFit : H.Nmax N X Y < 2 ^ W)
    (hStepsFit : H.ell N X Y < 2 ^ W) (hBXFit : H.BX N X Y < 2 ^ W)
    (hBYFit : H.BY N X Y + 1 < 2 ^ W)
    (hm : H.rows X Y ≤ N) (hSize : (children col).N = (H.scheme N X Y).m)
    (hSteps : 0 < H.ell N X Y)
    (hDims : UpDimsBound (2 ^ W - 1) (children col))
    (hStatic : UpTreeStatic (crFamily S) Bc (children col).N (children col))
    (hChildSeed : hintChildSchemeIndex children seed col + (schemeNodes (children col)).length < 2 ^ W) (U radius base extra : ℕ) :
    let sch := H.scheme N X Y
    let T := Node.recursive sch t Xs Ys children
    let hT : IsSchemeTree H T := .recursive N X Y t Xs Ys children hchildren
    let D := hintDecoderTables S H hR W Bc header
    let L := D.placement
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let offsets := fun i => L.inputWord i * W
    ∀
      (hBlock : BlockOf R seed (schemeNodes T))
      (hPlaced : HintPlacedSubtree (crFamily S) H D hT node seed)
      (hRoot : (node = 0 → synLen (crFamily S) T ≤ synLen (crFamily S) R))
      (hMem : hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W)
      (hDet : hintDecoderDetEnd S H D header < 2 ^ W)
      (hSlice : HintEventSlice D first (hintRecursiveColumnEvents (crFamily S) offsets sch children node seed (offsets node) col))
      (_hRowCost : HintRowTimeBounds S H N X Y t Bc U radius base extra)
      (_hCopyCost : 17 * synLen (crFamily S) (children col) + 13 ≤ extra)
      (_hToggleCost : 147 * (1 + upRest Bc (children col)) + 24 ≤ base)
      (_hXorCost : 11 * sch.m + 11 ≤ extra),
      HintBinaryColumnPhase.BudgetFollows (hintPlacedColumn_total (R := R) S H hR seedData up previous W Bc header node seed first N X Y t Xs Ys children hchildren J col hHeader hW hWord hBc hFit hSeedFit hKFit hStepsFit hBXFit hBYFit hm hSize hSteps hDims hStatic hChildSeed hBlock hPlaced hRoot hMem hDet hSlice)
        (fun e => base + (if e.linearWork then extra else 0)) := by
  dsimp only
  intro hBlock hPlaced hRoot hMem hDet hSlice hRowCost hCopyCost hToggleCost hXorCost
    keep hKeep hCursor call hCall
  with_unfolding_all simp only [hintPlacedColumn_total, id, hintAndRec_value]
  apply hintRecursiveColumn_total_budget_follows
  · exact hRowCost
  · exact hCopyCost
  · rwa [hintChildUpdateSchedule_length]
  · exact hXorCost
  · exact hCall

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedColumn_total_budget_follows
end S_HintPlacedColumnBudget20261120
section S_HintRecursiveRowsBudget20261120
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace LinearSetReconciliation327.Main

theorem HintDecoderPhase.cast_first_budget_follows
    {S : CRSourceBundle} {H : HintParams} {D : HintDecoderTables} {E : RAMEnv}
    {header first next n : ℕ} {A B : (ℕ → ℕ) → Prop}
    (h : first = next) (p : HintDecoderPhase S H D E header next n A B) (cap : HintTreeEvent → ℕ)
    (hp : HintBudgetFollows D.events next n p.budget cap) :
    HintBudgetFollows D.events first n
      ((cast (congrArg (fun i => HintDecoderPhase S H D E header i n A B) h.symm) p)).budget cap := by
  subst first
  exact hp

theorem hintRecursiveRows_total_budget_follows (S : CRSourceBundle) (H : HintParams)
    (D : HintDecoderTables) (E : RAMEnv) (header node seed offset first : ℕ)
    (sch : RowScheme) (children : Fin sch.ℓ → Node)
    (J : Finset ℕ) (payloadOffset : ℕ → ℕ) (pending : ℕ → (ℕ → ℕ) → Prop) (base extra : ℕ) :
    let A := D.placement.arena node
    let columns := hintRecursiveColumnEvents (crFamily S) payloadOffset sch children node seed offset
    let blocks := List.ofFn columns
    let hints := fun m => HintBitmap m A.hints sch.N J
    let inv := fun i m => hints m ∧
      HintTranscriptBinary sch A.transcript i m ∧ pending i m
    ∀
      (hControl : D.control + 2 < A.hints)
      (hCursor : (∀ m v, pending 0 m → pending 0 (Function.update m (D.control + 2) v)))
      (hPhase : (∀ col : Fin sch.ℓ, HintDecoderPhase S H D E header
      (first + ((blocks.take col.val).flatten).length) (columns col).length
      (inv col.val) (inv (col.val + 1))))
      (_hCost : ∀ col : Fin sch.ℓ, HintBudgetFollows D.events
        (first + ((blocks.take col.val).flatten).length) (columns col).length (hPhase col).budget
        (fun e => base + (if e.linearWork then extra else 0))),
      HintBudgetFollows D.events first blocks.flatten.length (hintRecursiveRows_total S H D E header node seed offset first sch children J payloadOffset pending hControl hCursor hPhase).budget
        (fun e => base + (if e.linearWork then extra else 0)) := by
  dsimp only
  intro hControl hCursor hPhase hCost
  let columns := hintRecursiveColumnEvents (crFamily S) payloadOffset sch children node seed offset
  let blocks := List.ofFn columns
  let size := fun i => if hi : i < sch.ℓ then (columns ⟨i, hi⟩).length else 0
  have hSize (i : Fin sch.ℓ) : size i.val = (columns i).length := by simp [size, i.isLt]
  have hPrefix (i : ℕ) (hi : i ≤ sch.ℓ) :
      hintPhasePrefixCount size i = ((blocks.take i).flatten).length :=
    hintPhasePrefixCount_ofFn columns size hSize i hi
  have hAll : hintPhasePrefixCount size sch.ℓ = blocks.flatten.length := by
    rw [hPrefix _ le_rfl, List.take_of_length_le]
    simp [blocks]
  with_unfolding_all simp only [hintRecursiveRows_total, id, HintDecoderPhase.relabel_budget_eq]
  apply HintDecoderPhase.cast_budget_follows (h := hAll.symm)
  apply HintDecoderPhase.concat_budget_follows
  intro i hi
  let col : Fin sch.ℓ := ⟨i, hi⟩
  have hFirst := congrArg (fun p => first + p) (hPrefix i hi.le)
  have hLen : size i = (columns col).length := hSize col
  apply HintDecoderPhase.cast_first_budget_follows (h := hFirst)
  apply HintDecoderPhase.cast_budget_follows (h := hLen)
  exact hCost col

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintRecursiveRows_total_budget_follows
end S_HintRecursiveRowsBudget20261120
section S_HintRecursiveFoldBudget20261120
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace LinearSetReconciliation327.Main

theorem hintRecursiveFold_total_budget_follows (S : CRSourceBundle) (H : HintParams)
    (D : HintDecoderTables) (E : RAMEnv) (header node seed first t : ℕ)
    (sch : RowScheme) (Xs Ys : Fin sch.ℓ → ℕ) (children : Fin sch.ℓ → Node)
    (J : Finset ℕ)
    (keep : (ℕ → ℕ) → Prop) (base extra : ℕ) :
    let CR := crFamily S
    let A := D.placement.arena node
    let T := Node.recursive sch t Xs Ys children
    let arena := hintArenaStart D.heap D.stride
    let word := D.placement.inputWord node
    let offsets := fun i => D.placement.inputWord i * E.W
    let blocks := List.ofFn (hintRecursiveColumnEvents CR offsets sch children node seed (word * E.W))
    let start := fun col : Fin sch.ℓ => first + ((blocks.take col.val).flatten).length
    let ownFresh := fun (mem : ℕ → ℕ) => ∀ a, A.result ≤ a → a < arena (node + 1) → mem a = 0
    ∀
      (hControl : D.control + 2 < D.placement.rowScratch)
      (hScratch : D.placement.rowScratch ≤ D.listBase)
      (hHeap : D.listBase ≤ D.heap)
      (hTran : D.listBase ≤ A.transcript)
      (hTranLo : arena node ≤ A.transcript)
      (hTranEnd : A.transcript + sch.ℓ * sch.m ≤ A.hints)
      (hOwnLo : A.hints + sch.N ≤ A.result)
      (hHead : A.result ≤ arena (node + 1))
      (hChildren : (∀ col : Fin sch.ℓ,
      let cn := hintChildPhysicalIndex children node col
      let B := D.placement.arena cn
      B.payload = arena cn ∧ B.payload ≤ B.result ∧
      B.payload + wordsOf E.W (synLen CR (children col)) ≤ arena (cn + (children col).nodeCount)))
      (hKeep : (∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m'))
      (hCursor : (∀ m v, keep m → keep (Function.update m (D.control + 2) v)))
      (columns : (∀ col : Fin sch.ℓ, HintBinaryColumnPhase S H D E header node seed (start col) t sch Xs Ys children J col))
      (calls : (∀ col : Fin sch.ℓ, HintBinarySubtreePhase S H D E header
      (hintChildPhysicalIndex children node col) (hintChildSchemeIndex children seed col)
      (start col + sch.m + 1 + sch.m) (children col)))
      (_hColumns : ∀ col, (columns col).BudgetFollows (fun e => base + (if e.linearWork then extra else 0)))
      (_hCalls : ∀ col, (calls col).BudgetFollows (fun e => base + (if e.linearWork then extra else 0))),
      HintBudgetFollows D.events first blocks.flatten.length (hintRecursiveFold_total S H D E header node seed first t sch Xs Ys children J keep hControl hScratch hHeap hTran hTranLo hTranEnd hOwnLo hHead hChildren hKeep hCursor columns calls).budget
        (fun e => base + (if e.linearWork then extra else 0)) := by
  dsimp only
  intro hControl hScratch hHeap hTran hTranLo hTranEnd hOwnLo hHead hChildren hKeep hCursor columns calls hColumns hCalls
  with_unfolding_all simp only [hintRecursiveFold_total, id, HintDecoderPhase.relabel_budget_eq]
  apply hintRecursiveRows_total_budget_follows
  intro col
  with_unfolding_all simp only [HintDecoderPhase.adapt_budget_eq, id]
  exact hColumns col _ _ _ _ (hCalls col)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintRecursiveFold_total_budget_follows
end S_HintRecursiveFoldBudget20261120
section S_HintPlacedBinaryRecursive20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintPlacedRecursive_total (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (seedData : (hintSpec R).Seed)
    (up previous : ℕ → ℕ) (W Bc header node seed first N X Y t : ℕ)
    (Xs Ys : Fin (H.scheme N X Y).ℓ → ℕ) (children : Fin (H.scheme N X Y).ℓ → Node)
    (hc : ∀ col, IsSchemeTree H (children col))
    (J : Finset ℕ)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hSeed : seed < 2 ^ W)
    (hK : H.Nmax N X Y < 2 ^ W) (hEll : H.ell N X Y < 2 ^ W)
    (hBX : H.BX N X Y < 2 ^ W) (hBY : H.BY N X Y + 1 < 2 ^ W)
    (hmPos : 0 < H.rows X Y) (hm : H.rows X Y ≤ N) (hSteps : 0 < H.ell N X Y)
    (ht : t ≤ N)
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
      HintBinarySubtreePhase S H D E header cn cs start C) →
    ∀ keep : (ℕ → ℕ) → Prop,
      (∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m') →
      (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
      HintDecoderPhase S H D E header first (hintTreeEvents (crFamily S) offsets T node seed (offsets node)).length
        (fun m => (HintBitmap m (D.placement.arena node).hints N J ∧ HintNodeFreshTail D node T.nodeCount m) ∧ keep m)
        (fun m => HintBinaryMemory m (D.placement.arena node).result N ∧ keep m) := by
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
  intro hBlock hPlaced hRoot hMem hDet hSlice ih keep hKeep hCursor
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
  let columns := hintRecursiveFold_total S H D E header node seed first t sch Xs Ys children J keep
    hAM.scratch hAM.list hAM.heap hALo' hALo hTran hAM.result.le hOwn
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
    (fun col => hintPlacedColumn_total S H hR seedData up previous W Bc header node seed
      (first + ((blocks.take col.val).flatten).length) N X Y t Xs Ys children hc J col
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
  let tail := hintPlacedRowTail_total S H hR hT seedData up previous W Bc header node seed
    (first + blocks.flatten.length) offset N X Y t r.1 J keep
    hHeader hW hWord hBc hFit hSeed hK hEll hBX hBY hmPos hm hSteps ht hSmall hCR
    hPlaced hInfoN hInfoXY hInfoT hRoot hMem hDet hOffset (fun j q s => hCoeff j s q) hPerm hCoeffSpace
    hRows hTail hKeep hCursor
  have hCount : (hintTreeEvents CR offsets T node seed (offsets node)).length =
      blocks.flatten.length + (sch.m + (1 + sch.N + 1 + 1)) := by
    rw [show T = .recursive sch t Xs Ys children from rfl, hintTreeEvents_recursive]
    simp only [blocks, List.length_append, List.length_map, List.length_range, hintResidualEvents_length]
    omega
  change HintDecoderPhase S H D E header first (hintTreeEvents CR offsets T node seed (offsets node)).length _ _
  rw [hCount]
  exact columns.append tail

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedRecursive_total
end S_HintPlacedBinaryRecursive20261120
section S_HintPlacedRecursiveBudget20261120
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace LinearSetReconciliation327.Main

theorem hintPlacedRecursive_total_budget_follows (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (seedData : (hintSpec R).Seed)
    (up previous : ℕ → ℕ) (W Bc header node seed first N X Y t : ℕ)
    (Xs Ys : Fin (H.scheme N X Y).ℓ → ℕ) (children : Fin (H.scheme N X Y).ℓ → Node)
    (hc : ∀ col, IsSchemeTree H (children col))
    (J : Finset ℕ)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hSeed : seed < 2 ^ W)
    (hK : H.Nmax N X Y < 2 ^ W) (hEll : H.ell N X Y < 2 ^ W)
    (hBX : H.BX N X Y < 2 ^ W) (hBY : H.BY N X Y + 1 < 2 ^ W)
    (hmPos : 0 < H.rows X Y) (hm : H.rows X Y ≤ N) (hSteps : 0 < H.ell N X Y)
    (ht : t ≤ N)
    (hSize : ∀ col, (children col).N = (H.scheme N X Y).m)
    (hDims : ∀ col, UpDimsBound (2 ^ W - 1) (children col))
    (hStatic : ∀ col, UpTreeStatic (crFamily S) Bc (children col).N (children col))
    (hChildSeed : ∀ col, hintChildSchemeIndex children seed col + (schemeNodes (children col)).length < 2 ^ W)
    (hSmall : (S.data N t).W + 1 < W) (hCR : UpCRColumns (crFamily S) Bc N t)
    (U radius : ℕ) (base extra : ℕ) :
    let sch := H.scheme N X Y
    let T := Node.recursive sch t Xs Ys children
    let hT : IsSchemeTree H T := .recursive N X Y t Xs Ys children hc
    let D := hintDecoderTables S H hR W Bc header
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let offsets := fun i => D.placement.inputWord i * W
    ∀
      (hBlock : BlockOf R seed (schemeNodes T))
      (hPlaced : HintPlacedSubtree (crFamily S) H D hT node seed)
      (hRoot : (node = 0 → synLen (crFamily S) T ≤ synLen (crFamily S) R))
      (hMem : hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W)
      (hDet : hintDecoderDetEnd S H D header < 2 ^ W)
      (hSlice : HintEventSlice D first (hintTreeEvents (crFamily S) offsets T node seed (offsets node)))
      (ih : (∀ (col : Fin sch.ℓ) (start : ℕ),
      let C := children col
      let cn := hintChildPhysicalIndex children node col
      let cs := hintChildSchemeIndex children seed col
      HintEventSlice D start (hintTreeEvents (crFamily S) offsets C cn cs (offsets cn)) →
      HintBinarySubtreePhase S H D E header cn cs start C))
      (keep : (ℕ → ℕ) → Prop)
      (hKeep : (∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m'))
      (hCursor : (∀ m v, keep m → keep (Function.update m (D.control + 2) v)))
      (_hCost : HintRowTimeBounds S H N X Y t Bc U radius base extra)
      (_hCopy : ∀ col, 17 * synLen (crFamily S) (children col) + 13 ≤ extra)
      (_hToggle : ∀ col, 147 * (1 + upRest Bc (children col)) + 24 ≤ base)
      (_hXor : 11 * sch.m + 11 ≤ extra)
      (_hKids : ∀ col start hSlice, (ih col start hSlice).BudgetFollows
        (fun e => base + (if e.linearWork then extra else 0))),
      HintBudgetFollows D.events first (hintTreeEvents (crFamily S) offsets T node seed (offsets node)).length (hintPlacedRecursive_total (R := R) S H hR seedData up previous W Bc header node seed first N X Y t Xs Ys children hc J hHeader hW hWord hBc hFit hSeed hK hEll hBX hBY hmPos hm hSteps ht hSize hDims hStatic hChildSeed hSmall hCR hBlock hPlaced hRoot hMem hDet hSlice ih keep hKeep hCursor).budget
        (fun e => base + (if e.linearWork then extra else 0)) := by
  dsimp only
  intro hBlock hPlaced hRoot hMem hDet hSlice ih keep hKeep hCursor hCost hCopy hToggle hXor hKids
  with_unfolding_all simp only [hintPlacedRecursive_total, id, hintAndRec_value]
  apply HintDecoderPhase.cast_budget_follows
  · simp only [hintTreeEvents_recursive, List.length_append, List.length_map, List.length_range, hintResidualEvents_length, TableSpec.env]
    omega
  apply HintDecoderPhase.append_plain_budget_follows
  · apply hintRecursiveFold_total_budget_follows
    · intro col
      apply hintPlacedColumn_total_budget_follows
      · exact hCost
      · exact hCopy col
      · exact hToggle col
      · exact hXor
    · intro col
      with_unfolding_all simp only [id, hintAndRec_value]
      exact hKids col _ _
  · apply hintPlacedRowTail_total_budget_follows
    exact hCost

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedRecursive_total_budget_follows
end S_HintPlacedRecursiveBudget20261120


