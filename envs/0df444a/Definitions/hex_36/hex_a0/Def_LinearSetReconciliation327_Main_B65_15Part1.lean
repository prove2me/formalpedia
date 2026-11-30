-- Prove2me | Definitions.hex_36.hex_a0.Def_LinearSetReconciliation327_Main_B65_15Part1
-- name    : LinearSetReconciliation327_Main_B65_15Part1
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T11:24:52.598336+00:00
-- url     : https://prove2.me/theorems/36a048f0-26ec-5640-b760-a165ea57d067
-- title:
--   Theorem 6.5 supporting machine proof B65_15Part1
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_53.hex_1d.Def_LinearSetReconciliation327_Main_B65_15Part1Chunk462571fe
set_option autoImplicit false

section S_HintPlacedDirect20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintPlacedDirect_phase (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (seedData : (hintSpec R).Seed)
    (up previous : ℕ → ℕ) (W Bc header node seed first N X Y t : ℕ)
    (x J : Finset ℕ)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hSeed : seed < 2 ^ W)
    (hK : H.Nmax N X Y < 2 ^ W) (hEll : H.ell N X Y < 2 ^ W)
    (hBX : H.BX N X Y < 2 ^ W) (hBY : H.BY N X Y + 1 < 2 ^ W)
    (hmPos : 0 < H.rows X Y) (hm : H.rows X Y ≤ N) (hSteps : 0 < H.ell N X Y)
    (ht : t ≤ N) (hx : x ⊆ Finset.range N)
    (hSmall : (S.data N t).W + 1 < W) (hCR : UpCRColumns (crFamily S) Bc N t) :
    let sch := H.scheme N X Y
    let T := Node.direct sch t
    let D := hintDecoderTables S H hR W Bc header
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let offsets := fun i => D.placement.inputWord i * W
    let r := hintKappaAux H R seedData T (.direct N X Y t) seed
    sch.Z r x J ≤ t →
    BlockOf R seed (schemeNodes T) →
    HintPlacedSubtree (crFamily S) H D (.direct N X Y t) node seed →
    (node = 0 → synLen (crFamily S) T ≤ synLen (crFamily S) R) →
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W →
    hintDecoderDetEnd S H D header < 2 ^ W →
    HintEventSlice D first (hintTreeEvents (crFamily S) offsets T node seed (offsets node)) →
    HintSubtreePhase S H D E header node seed first T r x J := by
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
  let pack := HintMemoryWords W word (hintSketchVector CR T r x)
  let parentHints := fun m => HintBitmap m A.hints N J
  let transcript := HintTranscriptCorrect sch r x A.transcript (fun _ _ => True)
  let ownFresh := fun (m : ℕ → ℕ) => ∀ a, A.result ≤ a → a < arena (node + 1) → m a = 0
  dsimp only
  intro hZ hBlock hPlaced hRoot hMem hDet hSlice keep hKeep hCursor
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
  let reads := hintDirectReadAt_phase S H D E header node first word N X Y t r x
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
  have hBits (m : ℕ → ℕ) (hp : pack m) (q : Fin (S.data N t).R) :
      bitAt m W 0 (offset + q.val) = hintTruth (q.val ∈ CR.sketch N t x) :=
    hintDirectPackedResidual (CR := CR) E m word sch t r x hW hp q
  let tail := hintPlacedRowTail_phase S H hR hT seedData up previous W Bc header node seed
    (first + readCount) offset N X Y t r r x J keep
    hHeader hW hWord hBc hFit hSeed hK hEll hBX hBY hmPos hm hSteps ht hx hZ hSmall hCR
    hPlaced hInfoN hInfoXY hInfoT hRoot hMem hDet hOffset (fun j q s => hCoeff j s q) hPerm hCoeffSpace
    hRows hTail hBits hKeep hCursor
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
    (fun m => show (pack m ∧ parentHints m ∧ ownFresh m ∧ keep m) ↔
      (HintSubtreeReady S D W node T r x J m ∧ keep m) by
      change (pack m ∧ parentHints m ∧ ownFresh m ∧ keep m) ↔
        ((pack m ∧ parentHints m ∧ ownFresh m) ∧ keep m)
      tauto)
    (fun m => show (pack m ∧ transcript m ∧ parentHints m ∧ ownFresh m ∧ keep m) ↔
      (parentHints m ∧ transcript m ∧ pack m ∧ ownFresh m ∧ keep m) by tauto)).append tail

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedDirect_phase
end S_HintPlacedDirect20261120
section S_HintPlacedTree20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main
open HintCanonicalDecode

structure HintRowLimits (S : CRSourceBundle) (H : HintParams) (W Bc N X Y t : ℕ) : Prop where
  keys : H.Nmax N X Y < 2 ^ W
  cols : H.ell N X Y < 2 ^ W
  hx : H.BX N X Y < 2 ^ W
  hy : H.BY N X Y + 1 < 2 ^ W
  rows_pos : 0 < H.rows X Y
  rows_size : H.rows X Y ≤ N
  cols_pos : 0 < H.ell N X Y
  cr : (S.data N t).W + 1 < W
  cr_columns : UpCRColumns (crFamily S) Bc N t

def HintTreeLimits (S : CRSourceBundle) (H : HintParams) (W Bc : ℕ) :
    {T : Node} → IsSchemeTree H T → Prop
  | _, .store _ => True
  | _, .cr N t => (S.data N t).W + 1 < W
  | _, .direct N X Y t => HintRowLimits S H W Bc N X Y t
  | _, .recursive N X Y t _ _ children hc =>
      HintRowLimits S H W Bc N X Y t ∧ ∀ col,
        UpDimsBound (2 ^ W - 1) (children col) ∧
        UpTreeStatic (crFamily S) Bc (children col).N (children col) ∧ HintTreeLimits S H W Bc (hc col)

theorem hintChildSchemeIndex_end {sch : RowScheme} (children : Fin sch.ℓ → Node)
    (Xs Ys : Fin sch.ℓ → ℕ) (t seed : ℕ) (col : Fin sch.ℓ) :
    hintChildSchemeIndex children seed col + (schemeNodes (children col)).length ≤
      seed + (schemeNodes (.recursive sch t Xs Ys children)).length := by
  let counts := List.ofFn fun i => (schemeNodes (children i)).length
  have h := take_sum_add_getElem_le counts col.val (schemeNodes (children col)).length
    (getElem?_ofFn' _ col)
  rw [schemeNodes_recursive, List.length_append, List.length_singleton, flatten_length_eq_sum]
  change seed + 1 + (counts.take col.val).sum + (schemeNodes (children col)).length ≤ seed + (1 + counts.sum)
  omega

theorem hintValid_size {N X Y : ℕ} {x J : Finset ℕ} (h : Node.Valid N X Y x J) :
    x.card ≤ min N (X + Y) := by
  obtain ⟨hx, _, hj, hd⟩ := h
  have hcover : x ⊆ J ∪ (x \ J) := by
    intro i hi
    by_cases hI : i ∈ J
    · exact Finset.mem_union_left _ hI
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hI⟩)
  apply le_min
  · simpa using Finset.card_le_card hx
  · exact (Finset.card_le_card hcover).trans
      ((Finset.card_union_le J (x \ J)).trans (Nat.add_le_add hj hd))

theorem hintValid_exactChild (sch : RowScheme) (lr : sch.LocalSeed) (x J : Finset ℕ)
    (s : Fin sch.ℓ) (X Y : ℕ) (hX : sch.U lr x J s ≤ X) (hY : sch.V lr x J s ≤ Y) :
    Node.Valid sch.m X Y (sch.exactChildInput lr x J s) (sch.exactHint lr x J s) := by
  exact ⟨symmDiff_subset_range (column_subset_range sch lr x s) (rowsWhere_subset_range sch _),
    rowsWhere_subset_range sch _, (exactHint_card sch lr x J s).trans_le hX,
    (exactChild_diff_hint_card sch lr x J s).trans_le hY⟩

noncomputable def hintDecodePlacedTree_phase (S : CRSourceBundle) (H : HintParams)
    {R : Node} (hR : IsSchemeTree H R) (seedData : (hintSpec R).Seed)
    (up previous : ℕ → ℕ) (W Bc header : ℕ)
    (hHeader : 3 < header) (hW : 0 < W) (hWord : 30 < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hFit : (hintSpec R).Fits W) (hSeeds : (schemeNodes R).length < 2 ^ W)
    (T : Node) (hT : IsSchemeTree H T) :
    let CR := crFamily S
    let D := hintDecoderTables S H hR W Bc header
    let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
    let offsets := fun i => D.placement.inputWord i * W
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W →
    hintDecoderDetEnd S H D header < 2 ^ W →
    HintTreeLimits S H W Bc hT →
    ∀ (node seed first X Y : ℕ) (x J : Finset ℕ),
      let r := hintKappaAux H R seedData T hT seed
      0 < T.N → Node.WF T X Y → Node.Valid T.N X Y x J → Node.AllBounds T r x J →
      BlockOf R seed (schemeNodes T) → seed + (schemeNodes T).length ≤ (schemeNodes R).length →
      HintPlacedSubtree CR H D hT node seed →
      (node = 0 → synLen CR T ≤ synLen CR R) →
      HintEventSlice D first (hintTreeEvents CR offsets T node seed (offsets node)) →
      HintSubtreePhase S H D E header node seed first T r x J := by
  let CR := crFamily S
  let D := hintDecoderTables S H hR W Bc header
  let E := (hintSpec R).env W (D.det S H up previous header R.N) seedData
  let offsets := fun i => D.placement.inputWord i * W
  dsimp only
  intro hMem hDet
  induction hT with
  | store N =>
    intro _ node seed first X Y x J hN hWF hValid hBounds hBlock hSeed hp hRoot hs
    exact hintPlacedStore_phase S H hR E W Bc header node seed first N x J rfl hW
      (by omega) hp hRoot hMem hDet hs
  | cr N t =>
    intro hSmall node seed first X Y x J hN hWF hValid hBounds hBlock hSeed hp hRoot hs
    have hw : t ≤ N ∧ min N (X + Y) ≤ t := hWF
    exact hintPlacedCR_phase S H hR E up previous W Bc header node seed first N t x J hHeader rfl hW
      (by omega) hSmall hN hw.1 hValid.1 ((hintValid_size hValid).trans hw.2) rfl hp hRoot hMem hDet hs
  | direct N X Y t =>
    intro h row seed first Xcap Ycap x J hN hWF hValid hBounds hBlock hSeed hp hRoot hs
    have h : HintRowLimits S H W Bc N X Y t := h
    have hSeed' : seed < 2 ^ W := by omega
    exact hintPlacedDirect_phase S H hR seedData up previous W Bc header row seed first N X Y t x J
      hHeader hW hWord hBc hFit hSeed' h.keys h.cols h.hx h.hy h.rows_pos h.rows_size h.cols_pos
      hWF hValid.1 h.cr h.cr_columns hBounds hBlock hp hRoot hMem hDet hs
  | recursive N X Y t Xs Ys children hc ih =>
    intro h node seed first Xcap Ycap x J hN hWF hValid hBounds hBlock hSeed hp hRoot hs
    let sch := H.scheme N X Y
    let T := Node.recursive sch t Xs Ys children
    let hT : IsSchemeTree H T := .recursive N X Y t Xs Ys children hc
    let r := hintKappaAux H R seedData T hT seed
    change HintRowLimits S H W Bc N X Y t ∧ ∀ c,
      UpDimsBound (2 ^ W - 1) (children c) ∧
      UpTreeStatic CR Bc (children c).N (children c) ∧ HintTreeLimits S H W Bc (hc c) at h
    change t ≤ N ∧ ∀ c, (children c).N = sch.m ∧ Node.WF (children c) (Xs c) (Ys c) at hWF
    change sch.Z r.1 x J ≤ t ∧ ∀ c, sch.U r.1 x J c ≤ Xs c ∧ sch.V r.1 x J c ≤ Ys c ∧
      Node.AllBounds (children c) (r.2 c) (sch.exactChildInput r.1 x J c) (sch.exactHint r.1 x J c) at hBounds
    have hSeed' : seed < 2 ^ W := by omega
    have hKidSeed (col : Fin sch.ℓ) :
        hintChildSchemeIndex children seed col + (schemeNodes (children col)).length ≤ (schemeNodes R).length :=
      (hintChildSchemeIndex_end children Xs Ys t seed col).trans hSeed
    refine hintPlacedRecursive_phase S H hR seedData up previous W Bc header node seed first N X Y t Xs Ys children hc
      x J hHeader hW hWord hBc hFit hSeed' h.1.keys h.1.cols h.1.hx h.1.hy
      h.1.rows_pos h.1.rows_size h.1.cols_pos hWF.1 hValid.1 (fun c => (hWF.2 c).1)
      (fun c => (h.2 c).1) (fun c => (h.2 c).2.1) (fun c => (hKidSeed c).trans_lt hSeeds)
      h.1.cr h.1.cr_columns hBounds.1 hBlock hp hRoot hMem hDet hs ?_
    intro col start
    dsimp only
    intro hChildSlice
    let cn := hintChildPhysicalIndex children node col
    let cs := hintChildSchemeIndex children seed col
    have hCN : 0 < (children col).N := (hWF.2 col).1.symm ▸ h.1.rows_pos
    have hCValid : Node.Valid (children col).N (Xs col) (Ys col)
        (sch.exactChildInput r.1 x J col) (sch.exactHint r.1 x J col) := by
      rw [(hWF.2 col).1]
      exact hintValid_exactChild sch r.1 x J col _ _ (hBounds.2 col).1 (hBounds.2 col).2.1
    have hCBlock : BlockOf R cs (schemeNodes (children col)) := BlockOf_child hBlock col
    have hCPlaced := HintPlacedSubtree.child hp col
    have hNZ : cn ≠ 0 := by unfold cn hintChildPhysicalIndex; omega
    exact ih col (h.2 col).2.2 cn cs start (Xs col) (Ys col) _ _ hCN (hWF.2 col).2 hCValid
      (hBounds.2 col).2.2 hCBlock (hKidSeed col) hCPlaced (fun hz => (hNZ hz).elim) hChildSlice

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintDecodePlacedTree_phase
end S_HintPlacedTree20261120
section S_HintPlacedTreeRoot20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

structure HintDecoderLimits (S : CRSourceBundle) (H : HintParams) {T : Node}
    (hT : IsSchemeTree H T) (W Bc header : ℕ) : Prop where
  anchor : 3 < header
  width : 0 < W
  word : 30 < 2 ^ W
  bc : Bc + 1 < 2 ^ W
  fits : (hintSpec T).Fits W
  seeds : (schemeNodes T).length < 2 ^ W
  memory : let D := hintDecoderTables S H hT W Bc header
    hintArenaStart D.heap D.stride D.infos.length * W < 2 ^ W
  table : hintDecoderDetEnd S H (hintDecoderTables S H hT W Bc header) header < 2 ^ W
  nodes : HintTreeLimits S H W Bc hT

theorem hintDecoderTables_events (S : CRSourceBundle) (H : HintParams) {T : Node}
    (hT : IsSchemeTree H T) (W Bc header : ℕ) :
    let D := hintDecoderTables S H hT W Bc header
    D.events = hintTreeEvents (crFamily S) (fun i => D.placement.inputWord i * W) T 0 0 0 := by
  dsimp only
  let D := hintDecoderTables S H hT W Bc header
  have hOffsets : (fun i => D.placement.inputWord i * W) =
      (fun i => if i = 0 then 0 else (D.placement.arena i).payload * W) := by
    funext i
    by_cases hi : i = 0 <;> simp [HintDecoderPlacement.inputWord, hi]
  rw [hOffsets]
  rfl

noncomputable def hintPlacedTreeRoot_phase (S : CRSourceBundle) (H : HintParams) {T : Node}
    (hT : IsSchemeTree H T) (seedData : (hintSpec T).Seed) (up previous : ℕ → ℕ)
    (W Bc header X Y : ℕ) (x J : Finset ℕ) (hLimits : HintDecoderLimits S H hT W Bc header)
    (hN : 0 < T.N) (hWF : Node.WF T X Y) (hValid : Node.Valid T.N X Y x J)
    (hBounds : Node.AllBounds T (hintKappaAux H T seedData T hT 0) x J) :
    let D := hintDecoderTables S H hT W Bc header
    let E := (hintSpec T).env W (D.det S H up previous header T.N) seedData
    let r := hintKappaAux H T seedData T hT 0
    HintDecoderPhase S H D E header 0 D.events.length
      (HintSubtreeReady S D W 0 T r x J)
      (fun m => HintBitmap m (D.placement.arena 0).result T.N x) := by
  let D := hintDecoderTables S H hT W Bc header
  let E := (hintSpec T).env W (D.det S H up previous header T.N) seedData
  let r := hintKappaAux H T seedData T hT 0
  have hs : HintEventSlice D 0 (hintTreeEvents (crFamily S) (fun i => D.placement.inputWord i * W) T 0 0
      (D.placement.inputWord 0 * W)) := by
    rw [show D.placement.inputWord 0 = 0 from rfl, Nat.zero_mul]
    exact HintEventSlice.root S H hT W Bc header
  let p := hintDecodePlacedTree_phase S H hT seedData up previous W Bc header hLimits.anchor hLimits.width
    hLimits.word hLimits.bc hLimits.fits hLimits.seeds T hT hLimits.memory hLimits.table hLimits.nodes
    0 0 0 X Y x J hN hWF hValid hBounds (blockOf_self T) (by simp)
    (HintPlacedSubtree.root S H hT W Bc header) (fun _ => le_rfl) hs
    (fun _ => True) (by simp) (by simp)
  change HintDecoderPhase S H D E header 0 D.events.length _ _
  have he : D.events = hintTreeEvents (crFamily S) (fun i => D.placement.inputWord i * W) T 0 0
      (D.placement.inputWord 0 * W) := by
    rw [show D.placement.inputWord 0 = 0 from rfl, Nat.zero_mul]
    exact hintDecoderTables_events S H hT W Bc header
  rw [he]
  exact p.relabel (fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩) (fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩)

theorem hintPlacedTree_start_correct (S : CRSourceBundle) (H : HintParams) {T : Node}
    (hT : IsSchemeTree H T) (seedData : (hintSpec T).Seed) (up previous : ℕ → ℕ)
    (W Bc header X Y : ℕ) (x : Finset ℕ) (J : List ℕ) (hLimits : HintDecoderLimits S H hT W Bc header)
    (hN : 0 < T.N) (hWF : Node.WF T X Y) (hValid : Node.Valid T.N X Y x J.toFinset)
    (hBounds : Node.AllBounds T (hintKappaAux H T seedData T hT 0) x J.toFinset)
    (hDistinct : J.Nodup) (hHints : ∀ j ∈ J, j < T.N) :
    let D := hintDecoderTables S H hT W Bc header
    let E := (hintSpec T).env W (D.det S H up previous header T.N) seedData
    let r := hintKappaAux H T seedData T hT 0
    let y := hintSketchVector (crFamily S) T r x
    let phase := hintPlacedTreeRoot_phase S H hT seedData up previous W Bc header X Y x J.toFinset hLimits
      hN hWF hValid hBounds
    ∃ out, HaltsWithin (hintNativeProgram S) E (hintPhaseRunBudget S D.events.length T.N phase.budget)
      (decoderStart W y J) out ∧ OutputsSupport out (crInput T.N x) := by
  let D := hintDecoderTables S H hT W Bc header
  let A := D.placement.arena 0
  let arena := hintArenaStart D.heap D.stride
  let E := (hintSpec T).env W (D.det S H up previous header T.N) seedData
  let r := hintKappaAux H T seedData T hT 0
  let M := synLen (crFamily S) T
  let y := hintSketchVector (crFamily S) T r x
  let phase := hintPlacedTreeRoot_phase S H hT seedData up previous W Bc header X Y x J.toFinset hLimits
    hN hWF hValid hBounds
  have hP := HintPlacedSubtree.root S H hT W Bc header
  have g := hintDecoderTables_placedMemory S H hT hT W Bc header 0 0 hP (fun _ => le_rfl)
  have hCtrl : D.control = wordsOf W M + T.N := rfl
  have hOut : A.hints + T.N < A.result := g.result
  have hAEnd : A.result + T.N < A.limit := g.limit
  have hAWord : A.limit < 2 ^ W := by
    have hMem : arena D.infos.length * W < 2 ^ W := hLimits.memory
    have hSpan : 0 + T.nodeCount ≤ D.infos.length := hP.span
    have hh := Nat.mul_le_mul_left (arena D.infos.length) (show 1 ≤ W from hLimits.width)
    rw [Nat.mul_one] at hh
    exact (g.own.trans (g.finish.trans ((hintArenaStart_mono D.heap D.stride hSpan).trans hh))).trans_lt hMem
  have hHeap : D.listBase + T.N = D.heap := rfl
  have hStart : D.heap ≤ A.payload := g.payload ▸ Nat.le_add_right _ _
  have hBase : D.listBase + T.N ≤ A.result :=
    hHeap ▸ hStart.trans (g.transcript.trans (g.hints.trans ((Nat.le_add_right _ _).trans hOut.le)))
  have hSep : D.control + 2 < A.hints :=
    g.scratch.trans_le (g.list.trans (g.heap.trans (hStart.trans (g.transcript.trans g.hints))))
  have hNFit : T.N < 2 ^ W := by omega
  have hWords : wordsOf W M < 2 ^ W := by omega
  have hJ := hintLength_le_of_valid J T.N hDistinct hHints
  exact hintRunPlacedPhase S H D E header T.N up previous y (crInput T.N x) J _ _ phase
    hLimits.anchor rfl (show 15 < 2 ^ W by have := hLimits.word; omega) hLimits.width hLimits.table
    hDistinct hHints hNFit hWords (show wordsOf W M + T.N ≤ A.hints by omega) hSep
    (show A.hints + T.N < 2 ^ W by omega) hBase (show A.result < 2 ^ W by omega)
    (show A.result + T.N ≤ 2 ^ W by omega)
    (by
      intro m hHintsMap hFrame
      have frame (a : ℕ) (ha : a < A.hints ∨ A.hints + T.N < a)
          (h0 : a ≠ D.control) (h1 : a ≠ D.control + 1) : m a = (decoderStart W y J).mem a :=
        hFrame a ha h0 h1
      change HintMemoryWords W 0 y m ∧ HintBitmap m A.hints T.N J.toFinset ∧ HintNodeFreshTail D 0 T.nodeCount m
      refine ⟨?_, hHintsMap, ?_⟩
      · intro q hq
        change q < wordsOf W M at hq
        rw [Nat.zero_add, frame q (Or.inl (by omega)) (by omega) (by omega)]
        exact hintDecoderStart_packed W y J q hq
      · intro a ha _
        change A.result ≤ a at ha
        rw [frame a (Or.inr (by omega)) (by omega) (by omega)]
        exact hintDecoderStart_fresh W y J _ (by change wordsOf W M + J.length ≤ a; omega))
    (fun m hm => by rw [crInput_support T.N x hValid.1]; exact hm)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPlacedTree_start_correct
end S_HintPlacedTreeRoot20261120


