-- Prove2me | Definitions.hex_b9.hex_c8.Def_LinearSetReconciliation327_Main_B65_15Support
-- name    : LinearSetReconciliation327_Main_B65_15Support
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T09:49:47.500277+00:00
-- url     : https://prove2.me/theorems/b9c8b9b8-5b22-5af2-a409-5f9f487f548d
-- title:
--   Theorem 6.5 supporting machine proof B65_15Support
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_37.hex_e8.Def_LinearSetReconciliation327_Main_B65_11
set_option autoImplicit false

section S_HintNodeResidualPhase20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintNodeResidual_phase (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header node first offset Bc t : ℕ)
    (sch : RowScheme) (lr : sch.LocalSeed) (x J : Finset ℕ) (keep : (ℕ → ℕ) → Prop)
    (hWidth : E.W = D.placement.width) (hW : 0 < E.W)
    (hControl : D.placement.control = D.control)
    (hInfo : (D.placement.info node).universeSize = sch.N)
    (hx : x ⊆ Finset.range sch.N) (hZ : sch.Z lr x J ≤ t)
    (hN : 1 ≤ sch.N) (ht : t ≤ sch.N) (hWord : 16 < 2 ^ E.W)
    (hSlice : HintEventSlice D first (hintResidualEvents (crFamily S) node offset sch.N t)) :
    let L := D.placement
    let A := L.arena node
    let CR := crFamily S
    let leaf := Node.cr sch.N t
    let data := S.data sch.N t
    let words := wordsOf E.W data.R
    let colBase := hintSubtreeColBase Bc leaf
    let items := hintChildUpdateSchedule CR Bc colBase leaf 0 words
    let table := L.residualTable node
    let spill := A.crRegisters + 16
    let spillSize := 2 ^ (data.W + 1) + 1
    let spillEnd := spill + spillSize + crSourceSteps S sch.N t + 1
    let est := sch.exactEstimate lr x J
    D.control + 2 < A.result →
    A.result + sch.N ≤ A.residual →
    A.residual + words + 2 ≤ A.residualBitmap + 1 →
    A.residualBitmap + sch.N < A.crRegisters →
    spillEnd < 2 ^ E.W →
    HintStagePre E E.W data.R offset A.residual →
    table + 3 < 2 ^ E.W →
    E.det (table + 3) = D.control →
    UpSavedLayout E table items →
    E.det (table % 2 ^ E.W) % 2 ^ E.W = items.length →
    (∀ i < sch.N, UpLocalTree CR (upShiftDetEnv E table) i Bc colBase leaf () 0 0 0) →
    data.W + 1 < E.W →
    L.crTable node + 2 ^ data.W < 2 ^ E.W →
    A.residual * E.W + data.R < 2 ^ E.W →
    (A.residual * E.W + data.R) / E.W < spill →
    (hintCRTableBlock data.W data.det).At E (L.crTable node) →
    (∀ p : Fin D.events.length, hintEventDescriptor header D.events (hintEventRecord S H L) p.val +
      (D.events[p.val]).recordLength < 2 ^ E.W) →
    (∀ m, keep m → ∀ q : Fin data.R, bitAt m E.W 0 (offset + q.val) =
      hintTruth (q.val ∈ CR.sketch sch.N t x)) →
    (∀ m m', CRMemFrame A.result spillEnd m m' → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintDecoderPhase S H D E header first (1 + sch.N + 1 + 1)
      (fun m => HintBitmap m A.result sch.N est ∧ HintFreshWords A.residual words m ∧
        HintFreshWords spill spillSize m ∧ keep m)
      (fun m => HintBitmap m A.result sch.N x ∧ keep m) := by
  let L := D.placement
  let A := L.arena node
  let CR := crFamily S
  let leaf := Node.cr sch.N t
  let data := S.data sch.N t
  let words := wordsOf E.W data.R
  let spill := A.crRegisters + 16
  let spillSize := 2 ^ (data.W + 1) + 1
  let spillEnd := spill + spillSize + crSourceSteps S sch.N t + 1
  let est := sch.exactEstimate lr x J
  let fresh := HintFreshWords spill spillSize
  let withSpill := fun m => fresh m ∧ keep m
  dsimp only
  intro hCtrl hRes hBitmap hRegs hSpill hPre hTable hReturn hLayout hCount hLocal hSmall
    hCRSpan hInput hSep hCRTable hDescriptors hBits hFrame hCursor
  change D.control + 2 < A.result at hCtrl
  change A.result + sch.N ≤ A.residual at hRes
  change A.residual + words + 2 ≤ A.residualBitmap + 1 at hBitmap
  change A.residualBitmap + sch.N < A.crRegisters at hRegs
  change spillEnd < 2 ^ E.W at hSpill
  change (∀ m m', CRMemFrame A.result spillEnd m m' → keep m → keep m') at hFrame
  have hSpillEq : spill = A.crRegisters + 16 := rfl
  have hEndEq : spillEnd = spill + spillSize + crSourceSteps S sch.N t + 1 := rfl
  have hSpillLe : spill ≤ spillEnd := by
    rw [hEndEq]
    exact (Nat.le_add_right _ spillSize).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 1))
  have hSpillFit : spill < 2 ^ E.W := hSpillLe.trans_lt hSpill
  have hCtrlSpill : D.control + 2 < spill := by omega
  have hSmallEnd : A.residual + words + 2 ≤ spill := by omega
  have hPayEnd : A.residual + (words + 2) ≤ 2 ^ E.W := by
    rw [← Nat.add_assoc]
    exact hSmallEnd.trans hSpillFit.le
  have hDest : A.residual < 2 ^ E.W := by omega
  have hResToBit : A.result + sch.N ≤ A.residualBitmap := by omega
  have hResFit : A.result < 2 ^ E.W := by omega
  have hBitEnd : A.residualBitmap + sch.N ≤ 2 ^ E.W := by
    exact (hRegs.trans (hSpillEq ▸ Nat.lt_add_of_pos_right (by decide : 0 < 16))).le.trans hSpillFit.le
  have hBitFit : A.residualBitmap < 2 ^ E.W := by omega
  have hCountFit : sch.N < 2 ^ E.W := by omega
  have hWord1 : 1 < 2 ^ E.W := by omega
  have hWord2 : 2 < 2 ^ E.W := by omega
  have hWord11 : 11 < 2 ^ E.W := by omega
  have hSpillFrame (m m' : ℕ → ℕ) (hf : CRMemFrame A.residual (A.residual + words + 2) m m')
      (hk : withSpill m) : withSpill m' :=
    ⟨fun i hi => (hf _ (Or.inr (by omega))).trans (hk.1 i hi),
      hFrame _ _ (fun a ha => hf a (by
        rcases ha with h | h
        · exact Or.inl (h.trans_le (Nat.le_trans (Nat.le_add_right _ _) hRes))
        · exact Or.inr (hSmallEnd.trans (hSpillLe.trans h)))) hk.2⟩
  have hSpillCursor (m : ℕ → ℕ) (v : ℕ) (hk : withSpill m) :
      withSpill (Function.update m (D.control + 2) v) :=
    ⟨hk.1.update_below _ _ hCtrlSpill, hCursor m v hk.2⟩
  have hTagRecord {i : Fin D.events.length} {e : HintTreeEvent}
      (he : D.events[i.val]? = some e) (j : ℕ) (hj : j ≤ e.recordLength) :
      hintEventDescriptor header D.events (hintEventRecord S H L) i.val + j < 2 ^ E.W := by
    have hEq := Option.some.inj ((List.getElem?_eq_getElem (l := D.events) i.isLt).symm.trans he)
    exact (Nat.add_le_add_left (show j ≤ (D.events[i.val]).recordLength by rw [hEq]; exact hj) _).trans_lt
      (hDescriptors i)
  have hTailLength : (hintResidualEvents CR node offset sch.N t).length = sch.N + 3 :=
    hintResidualEvents_length CR node offset sch.N t
  have hRead (i : ℕ) (hi : i < sch.N + 3) :
      D.events[first + i]? = (hintResidualEvents CR node offset sch.N t)[i]? :=
    hSlice.read i (by rwa [hTailLength])
  have hCopy : D.events[first]? = some (.residualCopy node offset data.R) := by
    have h := (hRead 0 (by omega)).trans (hintResidualEvents_copy CR node offset sch.N t)
    rw [Nat.add_zero] at h
    exact h
  have hToggles (i : ℕ) (hi : i < sch.N) : D.events[first + 1 + i]? = some (.residualToggle node i) := by
    rw [Nat.add_assoc, hRead _ (by omega)]
    exact hintResidualEvents_toggle CR node offset sch.N t i hi
  have hDecode : D.events[first + 1 + sch.N]? = some (.decodeResidual node sch.N t) := by
    rw [Nat.add_assoc, hRead _ (by omega)]
    exact hintResidualEvents_decode CR node offset sch.N t
  have hCorrect : D.events[first + 1 + sch.N + 1]? = some (.correctEstimate node) := by
    simp only [Nat.add_assoc]
    rw [hRead _ (by omega)]
    exact hintResidualEvents_correct CR node offset sch.N t
  let copy := hintResidualCopy_phase S H D header node first t offset sch lr x J E withSpill hWidth hWord2 hx
    hCopy hCtrl hRes hDest hPre
    (fun p hp => hTagRecord (by rw [hp]; exact hCopy) 3 (by simp [HintTreeEvent.recordLength]))
    (fun m hm => hBits m hm.2)
    (by
      intro m m' hf
      have hf' : CRMemFrame A.residual (A.residual + words) m m' := hf
      exact hSpillFrame m m' (fun a ha => hf' a (by rcases ha with h | h <;> omega)))
    hSpillCursor
  let toggle := hintResidualToggle_phase S H D header node (first + 1) t Bc sch lr x J E withSpill
    hControl hToggles hWord hCountFit.le hCtrl hRes hPayEnd hTable hReturn hLayout hCount hLocal
    (by
      intro p hp hb
      have hPos : p.val = first + 1 + (p.val - (first + 1)) := by omega
      exact hTagRecord (hPos ▸ hToggles _ (by omega)) 3 (by simp [HintTreeEvent.recordLength]))
    hSpillFrame hSpillCursor
  let decode := hintResidualDecode_phase S H D header node (first + 1 + sch.N) t sch lr x J E keep
    hControl hWidth hW hx hZ hN ht hWord11 hDecode hCtrl hRes hResToBit hRegs hSpill hSmall hCRSpan hInput hSep hCRTable
    (fun p hp => hTagRecord (by rw [hp]; exact hDecode) 11 (by simp [HintTreeEvent.recordLength]))
    (by
      intro m m' hf
      have hf' : CRMemFrame A.residualBitmap spillEnd m m' := hf
      exact hFrame m m' (fun a ha => hf' a (by rcases ha with h | h <;> omega)))
    hCursor
  let correct := hintCorrectEstimate_phase S H D header node (first + 1 + sch.N + 1) sch lr x J E keep
    hInfo hCorrect hWord1 hCtrl hResFit hBitFit hCountFit hResToBit hBitEnd
    (fun p hp => hTagRecord (by rw [hp]; exact hCorrect) 2 (by simp [HintTreeEvent.recordLength]))
    (by
      intro m m' hf
      have hf' : CRMemFrame A.result (A.result + sch.N) m m' := hf
      exact hFrame m m' (fun a ha => hf' a (by
        rcases ha with h | h
        · exact Or.inl h
        · exact Or.inr (hResToBit.trans (((Nat.le_add_right _ sch.N).trans (hRegs.le.trans ((Nat.le_add_right _ 16).trans (hSpillLe.trans h))))))))) 
    hCursor
  let updated := copy.append toggle
  let recovered := updated.append_at decode (Nat.add_assoc _ _ _)
  exact recovered.append_at correct (by change first + 1 + sch.N + 1 = first + (1 + sch.N + 1); omega)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintNodeResidual_phase
end S_HintNodeResidualPhase20261120


