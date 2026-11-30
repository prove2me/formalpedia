-- Prove2me | Definitions.hex_f7.hex_f6.Def_LinearSetReconciliation327_Main_B65_13
-- name    : LinearSetReconciliation327_Main_B65_13
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T08:26:14.674572+00:00
-- url     : https://prove2.me/theorems/f7f6dbc5-4a4c-5069-a4de-5fc5fbd56b5a
-- title:
--   Theorem 6.5 supporting machine proof B65_13
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_f8.hex_09.Def_LinearSetReconciliation327_Main_B65_13Part1
set_option autoImplicit false

section S_HintBudgetFollows20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

def HintBudgetFollows (events : List HintTreeEvent) (first count : ℕ)
    (budget : ℕ → ℕ) (cap : HintTreeEvent → ℕ) : Prop :=
  ∀ (i : ℕ), i < count → ∀ e, events[first + i]? = some e → budget i ≤ cap e

theorem HintBudgetFollows.append {events : List HintTreeEvent} {first n m : ℕ}
    {p q : ℕ → ℕ} {cap : HintTreeEvent → ℕ}
    (hp : HintBudgetFollows events first n p cap)
    (hq : HintBudgetFollows events (first + n) m q cap) :
    HintBudgetFollows events first (n + m) (fun i => if i < n then p i else q (i - n)) cap := by
  intro i hi e he
  by_cases h : i < n
  · simpa only [if_pos h] using hp i h e he
  · have hJ : i - n < m := by omega
    have hAt : (first + n) + (i - n) = first + i := by omega
    have he' : events[(first + n) + (i - n)]? = some e := by rw [hAt]; exact he
    simpa only [if_neg h] using hq (i - n) hJ e he'

theorem HintDecoderPhase.append_budget_follows {S : CRSourceBundle} {H : HintParams} {D : HintDecoderTables}
    {E : RAMEnv} {header first second n m : ℕ} {A B C : (ℕ → ℕ) → Prop}
    {p : HintDecoderPhase S H D E header first n A B}
    {q : HintDecoderPhase S H D E header second m B C}
    (h : second = first + n) (cap : HintTreeEvent → ℕ)
    (hp : HintBudgetFollows D.events first n p.budget cap)
    (hq : HintBudgetFollows D.events second m q.budget cap) :
    HintBudgetFollows D.events first (n + m) (p.append_at q h).budget cap := by
  subst second
  exact hp.append hq

theorem HintDecoderPhase.adapt_budget_follows {S : CRSourceBundle} {H : HintParams} {D : HintDecoderTables}
    {E : RAMEnv} {header first count : ℕ} {A B A' B' : (ℕ → ℕ) → Prop}
    {p : HintDecoderPhase S H D E header first count A B} (hCount : 0 < count)
    (before : ∀ m, A' m → A m) (after : ∀ m, B m → B' m)
    (hA : ∀ m v, A' m → A' (Function.update m (D.control + 2) v))
    (hB : ∀ m v, B' m → B' (Function.update m (D.control + 2) v))
    (cap : HintTreeEvent → ℕ) (hp : HintBudgetFollows D.events first count p.budget cap) :
    HintBudgetFollows D.events first count (p.adapt hCount before after hA hB).budget cap := hp

theorem HintDecoderPhase.existsParam_budget_follows {S : CRSourceBundle} {H : HintParams}
    {D : HintDecoderTables} {E : RAMEnv} {header first count : ℕ}
    {α : Type} [Fintype α] [DecidableEq α]
    {A B : α → (ℕ → ℕ) → Prop}
    (p : ∀ a, HintDecoderPhase S H D E header first count (A a) (B a))
    (cap : HintTreeEvent → ℕ) (hp : ∀ a, HintBudgetFollows D.events first count (p a).budget cap) :
    HintBudgetFollows D.events first count (HintDecoderPhase.existsParam p).budget cap := by
  intro i hi e he
  exact HintDecoderPhase.existsParam_budget_le p i (cap e) fun a => hp a i hi e he

theorem HintDecoderPhase.binaryHintParam_budget_follows {S : CRSourceBundle} {H : HintParams}
    {D : HintDecoderTables} {E : RAMEnv} {header first count base N : ℕ}
    {A B : (ℕ → ℕ) → Prop}
    (p : ∀ J : Finset ℕ, HintDecoderPhase S H D E header first count
      (fun m => HintBitmap m base N J ∧ A m) B)
    (hCount : 0 < count) (hBase : D.control + 2 < base)
    (hA : ∀ m v, A m → A (Function.update m (D.control + 2) v))
    (hB : ∀ m v, B m → B (Function.update m (D.control + 2) v))
    (cap : HintTreeEvent → ℕ) (hp : ∀ J, HintBudgetFollows D.events first count (p J).budget cap) :
    HintBudgetFollows D.events first count
      (HintDecoderPhase.binaryHintParam p hCount hBase hA hB).budget cap := by
  classical
  exact HintDecoderPhase.existsParam_budget_follows (fun J : Finset (Fin N) => p (J.map Fin.valEmbedding))
    cap (fun _ => hp _)

theorem hintPhaseRunBudget_of_follows (S : CRSourceBundle) (events : List HintTreeEvent) (N : ℕ)
    (budget : ℕ → ℕ) (base extra : ℕ)
    (hCost : HintBudgetFollows events 0 events.length budget
      (fun e => base + (if e.linearWork then extra else 0))) :
    hintPhaseRunBudget S events.length N budget ≤ (base + 44) * events.length +
      extra * (events.filter HintTreeEvent.linearWork).length + 29 * N + 67 := by
  apply hintPhaseRunBudget_split
  intro i
  exact hCost i.val i.isLt _ (by rw [Nat.zero_add]; exact List.getElem?_eq_getElem i.isLt)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPhaseRunBudget_of_follows
end S_HintBudgetFollows20261120
section S_HintBinaryNodeResidual20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintNodeResidual_total (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header node first offset Bc t : ℕ)
    (N : ℕ) (keep : (ℕ → ℕ) → Prop)
    (hWidth : E.W = D.placement.width) (hW : 0 < E.W)
    (hControl : D.placement.control = D.control)
    (hInfo : (D.placement.info node).universeSize = N)
    (hN : 1 ≤ N) (ht : t ≤ N) (hWord : 16 < 2 ^ E.W)
    (hSlice : HintEventSlice D first (hintResidualEvents (crFamily S) node offset N t)) :
    let L := D.placement
    let A := L.arena node
    let CR := crFamily S
    let leaf := Node.cr N t
    let data := S.data N t
    let words := wordsOf E.W data.R
    let colBase := hintSubtreeColBase Bc leaf
    let items := hintChildUpdateSchedule CR Bc colBase leaf 0 words
    let table := L.residualTable node
    let spill := A.crRegisters + 16
    let spillSize := 2 ^ (data.W + 1) + 1
    let spillEnd := spill + spillSize + crSourceSteps S N t + 1
    D.control + 2 < A.result →
    A.result + N ≤ A.residual →
    A.residual + words + 2 ≤ A.residualBitmap + 1 →
    A.residualBitmap + N < A.crRegisters →
    spillEnd < 2 ^ E.W →
    HintStagePre E E.W data.R offset A.residual →
    table + 3 < 2 ^ E.W →
    E.det (table + 3) = D.control →
    UpSavedLayout E table items →
    E.det (table % 2 ^ E.W) % 2 ^ E.W = items.length →
    (∀ i < N, UpLocalTree CR (upShiftDetEnv E table) i Bc colBase leaf () 0 0 0) →
    data.W + 1 < E.W →
    L.crTable node + 2 ^ data.W < 2 ^ E.W →
    A.residual * E.W + data.R < 2 ^ E.W →
    (A.residual * E.W + data.R) / E.W < spill →
    (hintCRTableBlock data.W data.det).At E (L.crTable node) →
    (∀ p : Fin D.events.length, hintEventDescriptor header D.events (hintEventRecord S H L) p.val +
      (D.events[p.val]).recordLength < 2 ^ E.W) →
    (∀ m m', CRMemFrame A.result spillEnd m m' → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintDecoderPhase S H D E header first (1 + N + 1 + 1)
      (fun m => HintBinaryMemory m A.result N ∧ HintFreshWords A.residual words m ∧
        HintFreshWords spill spillSize m ∧ keep m)
      (fun m => HintBinaryMemory m A.result N ∧ keep m) := by
  let L := D.placement
  let A := L.arena node
  let CR := crFamily S
  let leaf := Node.cr N t
  let data := S.data N t
  let words := wordsOf E.W data.R
  let spill := A.crRegisters + 16
  let spillSize := 2 ^ (data.W + 1) + 1
  let spillEnd := spill + spillSize + crSourceSteps S N t + 1
  let fresh := HintFreshWords spill spillSize
  let withSpill := fun m => fresh m ∧ keep m
  dsimp only
  intro hCtrl hRes hBitmap hRegs hSpill hPre hTable hReturn hLayout hCount hLocal hSmall
    hCRSpan hInput hSep hCRTable hDescriptors hFrame hCursor
  change D.control + 2 < A.result at hCtrl
  change A.result + N ≤ A.residual at hRes
  change A.residual + words + 2 ≤ A.residualBitmap + 1 at hBitmap
  change A.residualBitmap + N < A.crRegisters at hRegs
  change spillEnd < 2 ^ E.W at hSpill
  change (∀ m m', CRMemFrame A.result spillEnd m m' → keep m → keep m') at hFrame
  have hSpillEq : spill = A.crRegisters + 16 := rfl
  have hEndEq : spillEnd = spill + spillSize + crSourceSteps S N t + 1 := rfl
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
  have hResToBit : A.result + N ≤ A.residualBitmap := by omega
  have hResFit : A.result < 2 ^ E.W := by omega
  have hBitEnd : A.residualBitmap + N ≤ 2 ^ E.W := by
    exact (hRegs.trans (hSpillEq ▸ Nat.lt_add_of_pos_right (by decide : 0 < 16))).le.trans hSpillFit.le
  have hBitFit : A.residualBitmap < 2 ^ E.W := by omega
  have hCountFit : N < 2 ^ E.W := by omega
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
  have hTailLength : (hintResidualEvents CR node offset N t).length = N + 3 :=
    hintResidualEvents_length CR node offset N t
  have hRead (i : ℕ) (hi : i < N + 3) :
      D.events[first + i]? = (hintResidualEvents CR node offset N t)[i]? :=
    hSlice.read i (by rwa [hTailLength])
  have hCopy : D.events[first]? = some (.residualCopy node offset data.R) := by
    have h := (hRead 0 (by omega)).trans (hintResidualEvents_copy CR node offset N t)
    rw [Nat.add_zero] at h
    exact h
  have hToggles (i : ℕ) (hi : i < N) : D.events[first + 1 + i]? = some (.residualToggle node i) := by
    rw [Nat.add_assoc, hRead _ (by omega)]
    exact hintResidualEvents_toggle CR node offset N t i hi
  have hDecode : D.events[first + 1 + N]? = some (.decodeResidual node N t) := by
    rw [Nat.add_assoc, hRead _ (by omega)]
    exact hintResidualEvents_decode CR node offset N t
  have hCorrect : D.events[first + 1 + N + 1]? = some (.correctEstimate node) := by
    simp only [Nat.add_assoc]
    rw [hRead _ (by omega)]
    exact hintResidualEvents_correct CR node offset N t
  let copy := hintResidualCopy_total S H D header node first t offset N E withSpill hWidth hWord2
    hCopy hCtrl hRes hDest hPre
    (fun p hp => hTagRecord (by rw [hp]; exact hCopy) 3 (by simp [HintTreeEvent.recordLength]))
    (by
      intro m m' hf
      have hf' : CRMemFrame A.residual (A.residual + words) m m' := hf
      exact hSpillFrame m m' (fun a ha => hf' a (by rcases ha with h | h <;> omega)))
    hSpillCursor
  let toggle := hintResidualToggle_total S H D header node (first + 1) t Bc N E withSpill
    hControl hToggles hWord hCountFit.le hCtrl hRes hPayEnd hTable hReturn hLayout hCount hLocal
    (by
      intro p hp hb
      have hPos : p.val = first + 1 + (p.val - (first + 1)) := by omega
      exact hTagRecord (hPos ▸ hToggles _ (by omega)) 3 (by simp [HintTreeEvent.recordLength]))
    hSpillFrame hSpillCursor
  let decode := hintResidualDecode_total S H D header node (first + 1 + N) t N E keep
    hControl hWidth hW hN ht hWord11 hDecode hCtrl hRes hResToBit hRegs hSpill hSmall hCRSpan hInput hSep hCRTable
    (fun p hp => hTagRecord (by rw [hp]; exact hDecode) 11 (by simp [HintTreeEvent.recordLength]))
    (by
      intro m m' hf
      have hf' : CRMemFrame A.residualBitmap spillEnd m m' := hf
      exact hFrame m m' (fun a ha => hf' a (by rcases ha with h | h <;> omega)))
    hCursor
  let correct := hintCorrectEstimate_total S H D header node (first + 1 + N + 1) N E keep
    hInfo hCorrect hWord1 hCtrl hResFit hBitFit hCountFit hResToBit hBitEnd
    (fun p hp => hTagRecord (by rw [hp]; exact hCorrect) 2 (by simp [HintTreeEvent.recordLength]))
    (by
      intro m m' hf
      have hf' : CRMemFrame A.result (A.result + N) m m' := hf
      exact hFrame m m' (fun a ha => hf' a (by
        rcases ha with h | h
        · exact Or.inl h
        · exact Or.inr (hResToBit.trans (((Nat.le_add_right _ N).trans (hRegs.le.trans ((Nat.le_add_right _ 16).trans (hSpillLe.trans h))))))))) 
    hCursor
  let updated := copy.append toggle
  have hPos : 0 < 1 := Nat.zero_lt_one
  let readBack : HintDecoderPhase S H D E header (first + 1 + N) 1
      (fun m => HintBinaryMemory m A.result N ∧ HintPackedMemory E.W A.residual data.R m ∧ withSpill m)
      (fun m => HintBinaryMemory m A.result N ∧ HintBinaryMemory m A.residualBitmap N ∧ keep m) :=
    decode.adapt hPos (fun _ h => ⟨h.1, h.2.2⟩) (fun _ h => h)
    (fun m v h => ⟨h.1.update_below v hCtrl, h.2.1.update_below v (by omega),
      hSpillCursor m v h.2.2⟩)
    (fun m v h => ⟨h.1.update_below v hCtrl, h.2.1.update_below v (by omega), hCursor m v h.2.2⟩)
  let recovered := updated.append_at readBack (Nat.add_assoc _ _ _)
  exact recovered.append_at correct (by change first + 1 + N + 1 = first + (1 + N + 1); omega)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintNodeResidual_total
end S_HintBinaryNodeResidual20261120
section S_HintResidualBudget20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem HintDecoderPhase.append_plain_budget_follows {S : CRSourceBundle} {H : HintParams}
    {D : HintDecoderTables} {E : RAMEnv} {header first n m : ℕ} {A B C : (ℕ → ℕ) → Prop}
    {p : HintDecoderPhase S H D E header first n A B}
    {q : HintDecoderPhase S H D E header (first + n) m B C} (cap : HintTreeEvent → ℕ)
    (hp : HintBudgetFollows D.events first n p.budget cap)
    (hq : HintBudgetFollows D.events (first + n) m q.budget cap) :
    HintBudgetFollows D.events first (n + m) (p.append q).budget cap := hp.append hq

theorem hintNodeResidual_total_budget_follows (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header node first offset Bc t : ℕ)
    (N : ℕ) (keep : (ℕ → ℕ) → Prop)
    (hWidth : E.W = D.placement.width) (hW : 0 < E.W)
    (hControl : D.placement.control = D.control)
    (hInfo : (D.placement.info node).universeSize = N)
    (hN : 1 ≤ N) (ht : t ≤ N) (hWord : 16 < 2 ^ E.W)
    (hSlice : HintEventSlice D first (hintResidualEvents (crFamily S) node offset N t)) (base extra : ℕ) :
    let L := D.placement
    let A := L.arena node
    let CR := crFamily S
    let leaf := Node.cr N t
    let data := S.data N t
    let words := wordsOf E.W data.R
    let colBase := hintSubtreeColBase Bc leaf
    let items := hintChildUpdateSchedule CR Bc colBase leaf 0 words
    let table := L.residualTable node
    let spill := A.crRegisters + 16
    let spillSize := 2 ^ (data.W + 1) + 1
    let spillEnd := spill + spillSize + crSourceSteps S N t + 1
    ∀
      (hCtrl : D.control + 2 < A.result)
      (hRes : A.result + N ≤ A.residual)
      (hBitmap : A.residual + words + 2 ≤ A.residualBitmap + 1)
      (hRegs : A.residualBitmap + N < A.crRegisters)
      (hSpill : spillEnd < 2 ^ E.W)
      (hPre : HintStagePre E E.W data.R offset A.residual)
      (hTable : table + 3 < 2 ^ E.W)
      (hReturn : E.det (table + 3) = D.control)
      (hLayout : UpSavedLayout E table items)
      (hCount : E.det (table % 2 ^ E.W) % 2 ^ E.W = items.length)
      (hLocal : (∀ i < N, UpLocalTree CR (upShiftDetEnv E table) i Bc colBase leaf () 0 0 0))
      (hSmall : data.W + 1 < E.W)
      (hCRSpan : L.crTable node + 2 ^ data.W < 2 ^ E.W)
      (hResFit : A.residual * E.W + data.R < 2 ^ E.W)
      (hSeparation : (A.residual * E.W + data.R) / E.W < spill)
      (hCRTable : (hintCRTableBlock data.W data.det).At E (L.crTable node))
      (hDescriptor : (∀ p : Fin D.events.length, hintEventDescriptor header D.events (hintEventRecord S H L) p.val +
      (D.events[p.val]).recordLength < 2 ^ E.W))
      (hFrame : (∀ m m', CRMemFrame A.result spillEnd m m' → keep m → keep m'))
      (hCursor : (∀ m v, keep m → keep (Function.update m (D.control + 2) v)))
      (hCopyCost : 17 * data.R + 13 ≤ extra)
      (hToggleCost : 147 * items.length + 24 ≤ base)
      (hDecodeCost : hintCRNodeBudget S N t ≤ extra)
      (hCorrectCost : 11 * N + 11 ≤ extra),
      HintBudgetFollows D.events first (1 + N + 1 + 1) (hintNodeResidual_total S H D E header node first offset Bc t N keep hWidth hW hControl hInfo hN ht hWord hSlice hCtrl hRes hBitmap hRegs hSpill hPre hTable hReturn hLayout hCount hLocal hSmall hCRSpan hResFit hSeparation hCRTable hDescriptor hFrame hCursor).budget
        (fun e => base + (if e.linearWork then extra else 0)) := by
  dsimp only
  intro hCtrl hRes hBitmap hRegs hSpill hPre hTable hReturn hLayout hCount hLocal hSmall
    hCRSpan hResFit hSeparation hCRTable hDescriptor hFrame hCursor hCopyCost hToggleCost hDecodeCost hCorrectCost
  have hRead (i : ℕ) (hi : i < N + 3) :
      D.events[first + i]? = (hintResidualEvents (crFamily S) node offset N t)[i]? :=
    hSlice.read i (by rwa [hintResidualEvents_length])
  unfold hintNodeResidual_total
  apply HintDecoderPhase.append_budget_follows
  · apply HintDecoderPhase.append_budget_follows
    · apply HintDecoderPhase.append_plain_budget_follows
      · intro i hi e he
        have hz : i = 0 := by omega
        subst i
        have hEvent := (hRead 0 (by omega)).trans (hintResidualEvents_copy (crFamily S) node offset N t)
        have hEq := Option.some.inj (he.symm.trans hEvent)
        subst e
        change 17 * (S.data N t).R + 13 ≤ base + extra
        exact hCopyCost.trans (Nat.le_add_left _ _)
      · intro i hi e he
        have hEvent : D.events[(first + 1) + i]? = some (.residualToggle node i) := by
          rw [Nat.add_assoc, hRead _ (by omega)]
          exact hintResidualEvents_toggle (crFamily S) node offset N t i hi
        have hEq := Option.some.inj (he.symm.trans hEvent)
        subst e
        change 147 * (hintChildUpdateSchedule (crFamily S) Bc (hintSubtreeColBase Bc (.cr N t))
          (.cr N t) 0 (wordsOf E.W (S.data N t).R)).length + 24 ≤ base + 0
        simpa only [Nat.add_zero] using hToggleCost
    · apply HintDecoderPhase.adapt_budget_follows
      intro i hi e he
      have hz : i = 0 := by omega
      subst i
      have hEvent : D.events[(first + 1 + N) + 0]? = some (.decodeResidual node N t) := by
        rw [Nat.add_zero, Nat.add_assoc, hRead _ (by omega)]
        exact hintResidualEvents_decode (crFamily S) node offset N t
      have hEq := Option.some.inj (he.symm.trans hEvent)
      subst e
      change hintCRNodeBudget S N t ≤ base + extra
      exact hDecodeCost.trans (Nat.le_add_left _ _)
  · intro i hi e he
    have hz : i = 0 := by omega
    subst i
    have hEvent : D.events[(first + 1 + N + 1) + 0]? = some (.correctEstimate node) := by
      simp only [Nat.add_zero, Nat.add_assoc]
      rw [hRead _ (by omega)]
      exact hintResidualEvents_correct (crFamily S) node offset N t
    have hEq := Option.some.inj (he.symm.trans hEvent)
    subst e
    change 11 * N + 11 ≤ base + extra
    exact hCorrectCost.trans (Nat.le_add_left _ _)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintNodeResidual_total_budget_follows
end S_HintResidualBudget20261120
section S_HintBinaryPrepare20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintPrepareChild_total (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header node seed first word N X Y t Bc : ℕ)
    (Xs Ys : Fin (H.scheme N X Y).ℓ → ℕ) (children : Fin (H.scheme N X Y).ℓ → Node)
    (r : (Node.recursive (H.scheme N X Y) t Xs Ys children).Seed)
    (col : Fin (H.scheme N X Y).ℓ)
    (payloadOffset : ℕ → ℕ) (keep : (ℕ → ℕ) → Prop)
    (hWidth : E.W = D.placement.width) (hW : 0 < E.W) (hWord : 16 < 2 ^ E.W)
    (hInfoXY : (D.placement.info node).rowParams = some (X, Y))
    (hChildSize : (children col).N = (H.scheme N X Y).m)
    (hSlice : HintEventSlice D first (hintRecursiveColumnEvents (crFamily S) payloadOffset
      (H.scheme N X Y) children node seed (word * E.W) col)) :
    let sch := H.scheme N X Y
    let CR := crFamily S
    let L := D.placement
    let child := children col
    let childNode := hintChildPhysicalIndex children node col
    let childSeed := hintChildSchemeIndex children seed col
    let B := L.arena childNode
    let dest := B.payload
    let gate := (L.arena node).transcript + col.val * sch.m
    let words := wordsOf E.W (synLen CR child)
    let table := L.updateTable childNode
    let colBase := hintSubtreeColBase Bc child
    let items := hintChildUpdateSchedule CR Bc colBase child childSeed B.saveOffset
    let predicts := fun m => HintBinaryMemory m gate sch.m
    let fresh := HintFreshWords dest words
    let input := HintPackedMemory E.W dest (synLen CR child)
    D.control + 2 < gate →
    gate + sch.m ≤ dest →
    dest + (B.saveOffset + 2) ≤ 2 ^ E.W →
    words ≤ B.workStart →
    UpSaveRoom B.workStart B.saveOffset child →
    word * E.W + synLen CR (.recursive sch t Xs Ys children) < 2 ^ E.W →
    (word * E.W + synLen CR (.recursive sch t Xs Ys children)) / E.W < dest →
    table + 3 < 2 ^ E.W →
    E.det (table + 3) = D.control →
    UpSavedLayout E table items →
    E.det (table % 2 ^ E.W) % 2 ^ E.W = items.length →
    (∀ i < child.N, UpLocalTree CR (upShiftDetEnv E table) i Bc colBase child (r.2 col) childSeed 0 0) →
    (∀ pos : Fin D.events.length, first + sch.m ≤ pos.val → pos.val < first + sch.m + 1 + sch.m →
      hintEventDescriptor header D.events (hintEventRecord S H L) pos.val + 3 < 2 ^ E.W) →
    (∀ m m', CRMemFrame dest (dest + B.saveOffset + 2) m m' → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintDecoderPhase S H D E header (first + sch.m) (1 + sch.m)
      (fun m => predicts m ∧ fresh m ∧ keep m) (fun m => predicts m ∧ input m ∧ keep m) := by
  let sch := H.scheme N X Y
  let CR := crFamily S
  let L := D.placement
  let child := children col
  let childNode := hintChildPhysicalIndex children node col
  let childSeed := hintChildSchemeIndex children seed col
  let B := L.arena childNode
  let dest := B.payload
  let gate := (L.arena node).transcript + col.val * sch.m
  let words := wordsOf E.W (synLen CR child)
  let table := L.updateTable childNode
  let colBase := hintSubtreeColBase Bc child
  let items := hintChildUpdateSchedule CR Bc colBase child childSeed B.saveOffset
  let predicts := fun m => HintBinaryMemory m gate sch.m
  let fresh := HintFreshWords dest words
  let raw := HintPackedMemory E.W dest (synLen CR child)
  let input := HintPackedMemory E.W dest (synLen CR child)
  dsimp only
  intro hCtrl hGateEnd hDestEnd hGap hRoom hInputFit hInputSep hTable hReturn hLayout hCount hLocal hDesc hKeep hCursor
  change D.control + 2 < gate at hCtrl
  change gate + sch.m ≤ dest at hGateEnd
  change dest + (B.saveOffset + 2) ≤ 2 ^ E.W at hDestEnd
  change words ≤ B.workStart at hGap
  change (∀ p : Fin D.events.length, first + sch.m ≤ p.val →
    p.val < first + sch.m + 1 + sch.m →
    hintEventDescriptor header D.events (hintEventRecord S H L) p.val + 3 < 2 ^ E.W) at hDesc
  change (∀ m m', CRMemFrame dest (dest + B.saveOffset + 2) m m' → keep m → keep m') at hKeep
  change child.N = sch.m at hChildSize
  have hWord2 : 2 < 2 ^ E.W := by omega
  have hDest : dest < 2 ^ E.W := by omega
  have hDestCtrl : D.control + 2 < dest := by omega
  have hSizeFit : child.N ≤ 2 ^ E.W := by omega
  have hWork : B.workStart ≤ B.saveOffset := (Nat.le_add_right _ _).trans hRoom
  have hWordsEnd : dest + words ≤ 2 ^ E.W := by omega
  obtain ⟨_, hCopy, hToggle, _, _⟩ := hintRecursiveColumn_slice CR D payloadOffset sch children node seed
    (word * E.W) first col hSlice
  have hCopyPos : D.events[first + sch.m]? = some (.childCopy node col.val childNode
      (word * E.W + ((List.ofFn fun i => synLen CR (children i)).take col.val).sum) (synLen CR child)) := hCopy
  have hTogglePos (q : ℕ) (hq : q < child.N) :
      D.events[first + sch.m + 1 + q]? = some (.childToggle node col.val childNode childSeed q) :=
    hToggle q (hChildSize ▸ hq)
  let copy := hintChildCopy_total S H D E header node childNode (first + sch.m) word sch t Xs Ys children col
    (fun m => predicts m ∧ keep m) hWidth hWord2 hW hCopyPos hDestCtrl hDest hInputFit hWordsEnd hInputSep
    (by
      intro pos hp
      change pos.val = first + sch.m at hp
      exact hDesc pos hp.ge (by omega)) 
    (by
      intro m m' hf hk
      have frame : CRMemFrame dest (dest + words) m m' := hf
      refine ⟨(fun q hq => by
        rw [frame (gate + q) (Or.inl (by omega))]
        exact hk.1 q hq), hKeep m m' ?_ hk.2⟩
      intro a ha
      rcases ha with h | h
      · exact frame a (Or.inl h)
      · exact frame a (Or.inr (by omega)))
    (fun m v hk => ⟨hk.1.update_below _ hCtrl, hCursor m v hk.2⟩)
  have updated := hintChildToggle_total S H D E header node childNode childSeed col.val (first + sch.m + 1)
    X Y Bc B.workStart B.saveOffset child (r.2 col) keep
    hInfoXY hTogglePos hWord hSizeFit
    hCtrl (by change gate + child.N ≤ dest; rwa [hChildSize]) hDestEnd hGap hRoom
    hTable hReturn hLayout hCount hLocal
    (by
      intro pos hp hb
      change first + sch.m + 1 ≤ pos.val at hp
      change pos.val < first + sch.m + 1 + child.N at hb
      exact hDesc pos (by omega) (by omega))
    hKeep hCursor
  have hCountEq : 1 + sch.m = 1 + child.N := congrArg (fun a => 1 + a) hChildSize.symm
  change HintDecoderPhase S H D E header (first + sch.m) (1 + sch.m)
    (fun m => predicts m ∧ fresh m ∧ keep m) (fun m => predicts m ∧ input m ∧ keep m)
  rw [hCountEq]
  exact (copy.relabel
    (fun m => show (fresh m ∧ predicts m ∧ keep m) ↔ (predicts m ∧ fresh m ∧ keep m) by tauto)
    (fun m => show (raw m ∧ predicts m ∧ keep m) ↔
      (HintBinaryMemory m gate child.N ∧ raw m ∧ keep m) by rw [hChildSize]; unfold predicts; tauto)).append
    (updated.relabel (fun _ => Iff.rfl)
      (fun m => show (HintBinaryMemory m gate child.N ∧ input m ∧ keep m) ↔
        (predicts m ∧ input m ∧ keep m) by rw [hChildSize]))

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPrepareChild_total
end S_HintBinaryPrepare20261120
section S_HintPrepareBudget20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem hintAndRec_value {A B : Prop} {C : Sort*} (f : A → B → C) (h : A ∧ B) :
    And.rec f h = f h.1 h.2 := by
  cases h
  rfl

theorem HintDecoderPhase.cast_budget_follows {S : CRSourceBundle} {H : HintParams}
    {D : HintDecoderTables} {E : RAMEnv} {header first n m : ℕ} {A B : (ℕ → ℕ) → Prop}
    (h : n = m) (p : HintDecoderPhase S H D E header first m A B) (cap : HintTreeEvent → ℕ)
    (hp : HintBudgetFollows D.events first m p.budget cap) :
    HintBudgetFollows D.events first n
      ((cast (congrArg (fun k => HintDecoderPhase S H D E header first k A B) h.symm) p)).budget cap := by
  subst n
  exact hp

theorem HintDecoderPhase.relabel_budget_follows {S : CRSourceBundle} {H : HintParams}
    {D : HintDecoderTables} {E : RAMEnv} {header first n : ℕ} {A B A' B' : (ℕ → ℕ) → Prop}
    (p : HintDecoderPhase S H D E header first n A B) (before : ∀ mem, A mem ↔ A' mem)
    (after : ∀ mem, B mem ↔ B' mem) (cap : HintTreeEvent → ℕ)
    (hp : HintBudgetFollows D.events first n p.budget cap) :
    HintBudgetFollows D.events first n (p.relabel before after).budget cap := hp

theorem hintPrepareChild_total_budget_follows (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header node seed first word N X Y t Bc : ℕ)
    (Xs Ys : Fin (H.scheme N X Y).ℓ → ℕ) (children : Fin (H.scheme N X Y).ℓ → Node)
    (r : (Node.recursive (H.scheme N X Y) t Xs Ys children).Seed)
    (col : Fin (H.scheme N X Y).ℓ)
    (payloadOffset : ℕ → ℕ) (keep : (ℕ → ℕ) → Prop)
    (hWidth : E.W = D.placement.width) (hW : 0 < E.W) (hWord : 16 < 2 ^ E.W)
    (hInfoXY : (D.placement.info node).rowParams = some (X, Y))
    (hChildSize : (children col).N = (H.scheme N X Y).m)
    (hSlice : HintEventSlice D first (hintRecursiveColumnEvents (crFamily S) payloadOffset
      (H.scheme N X Y) children node seed (word * E.W) col)) (base extra : ℕ) :
    let sch := H.scheme N X Y
    let CR := crFamily S
    let L := D.placement
    let child := children col
    let childNode := hintChildPhysicalIndex children node col
    let childSeed := hintChildSchemeIndex children seed col
    let B := L.arena childNode
    let dest := B.payload
    let gate := (L.arena node).transcript + col.val * sch.m
    let words := wordsOf E.W (synLen CR child)
    let table := L.updateTable childNode
    let colBase := hintSubtreeColBase Bc child
    let items := hintChildUpdateSchedule CR Bc colBase child childSeed B.saveOffset
    let predicts := fun m => HintBinaryMemory m gate sch.m
    let fresh := HintFreshWords dest words
    let input := HintPackedMemory E.W dest (synLen CR child)
    ∀
      (hCtrl : D.control + 2 < gate)
      (hGateEnd : gate + sch.m ≤ dest)
      (hDestEnd : dest + (B.saveOffset + 2) ≤ 2 ^ E.W)
      (hGap : words ≤ B.workStart)
      (hRoom : UpSaveRoom B.workStart B.saveOffset child)
      (hInputFit : word * E.W + synLen CR (.recursive sch t Xs Ys children) < 2 ^ E.W)
      (hInputSep : (word * E.W + synLen CR (.recursive sch t Xs Ys children)) / E.W < dest)
      (hTable : table + 3 < 2 ^ E.W)
      (hReturn : E.det (table + 3) = D.control)
      (hLayout : UpSavedLayout E table items)
      (hCount : E.det (table % 2 ^ E.W) % 2 ^ E.W = items.length)
      (hLocal : (∀ i < child.N, UpLocalTree CR (upShiftDetEnv E table) i Bc colBase child (r.2 col) childSeed 0 0))
      (hDesc : (∀ pos : Fin D.events.length, first + sch.m ≤ pos.val → pos.val < first + sch.m + 1 + sch.m →
      hintEventDescriptor header D.events (hintEventRecord S H L) pos.val + 3 < 2 ^ E.W))
      (hKeep : (∀ m m', CRMemFrame dest (dest + B.saveOffset + 2) m m' → keep m → keep m'))
      (hCursor : (∀ m v, keep m → keep (Function.update m (D.control + 2) v)))
      (hCopyCost : 17 * synLen CR child + 13 ≤ extra)
      (hToggleCost : 147 * items.length + 24 ≤ base),
      HintBudgetFollows D.events (first + sch.m) (1 + sch.m) (hintPrepareChild_total S H D E header node seed first word N X Y t Bc Xs Ys children r col payloadOffset keep hWidth hW hWord hInfoXY hChildSize hSlice hCtrl hGateEnd hDestEnd hGap hRoom hInputFit hInputSep hTable hReturn hLayout hCount hLocal hDesc hKeep hCursor).budget
        (fun e => base + (if e.linearWork then extra else 0)) := by
  dsimp only
  intro hCtrl hGateEnd hDestEnd hGap hRoom hInputFit hInputSep hTable hReturn hLayout hCount hLocal hDesc hKeep hCursor
    hCopyCost hToggleCost
  have hParts := hintRecursiveColumn_slice (crFamily S) D payloadOffset (H.scheme N X Y) children node seed
    (word * E.W) first col hSlice
  have hCopy := hParts.2.1
  have hToggle := hParts.2.2.1
  simp only [hintPrepareChild_total, id, hintAndRec_value]
  apply HintDecoderPhase.cast_budget_follows (h := congrArg (fun k => 1 + k) hChildSize.symm)
  apply HintDecoderPhase.append_plain_budget_follows
  · apply HintDecoderPhase.relabel_budget_follows
    intro i hi e he
    have hz : i = 0 := by omega
    subst i
    rw [Nat.add_zero] at he
    have hEq := Option.some.inj (he.symm.trans hCopy)
    subst e
    change 17 * synLen (crFamily S) (children col) + 13 ≤ base + extra
    exact hCopyCost.trans (Nat.le_add_left _ _)
  · apply HintDecoderPhase.relabel_budget_follows
    intro i hi e he
    have hi' : i < (H.scheme N X Y).m := hChildSize ▸ hi
    have hEq := Option.some.inj (he.symm.trans (hToggle i hi'))
    subst e
    exact le_trans hToggleCost (Nat.le_add_right _ _)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPrepareChild_total_budget_follows
end S_HintPrepareBudget20261120
section S_HintFinalBinary20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

set_option maxHeartbeats 800000 in
theorem hintFinalPlaced_binary_step (H : HintParams) (L : HintDecoderPlacement)
    (N X Y node seed descriptor base : ℕ) (j : Fin (H.rows X Y))
    (lr : (H.scheme N X Y).LocalSeed) (J : Finset ℕ)
    (P : Program) (E : RAMEnv) (state : RAMState)
    (hInfoN : (L.info node).universeSize = N) (hInfoXY : (L.info node).rowParams = some (X, Y))
    (hAt : At P base (hintRunFinal.compile base)) (hPc : state.pc = base)
    (hDesc : state.regs 6 = descriptor) (hCtx : state.regs 14 = L.control)
    (hm : H.rows X Y ≤ N) (hSteps : 0 < H.ell N X Y) (hWord : 30 < 2 ^ E.W)
    (hDescFit : descriptor + 31 ≤ 2 ^ E.W)
    (hControlFit : L.control < 2 ^ E.W) (hSeedFit : seed < 2 ^ E.W)
    (hKFit : H.Nmax N X Y < 2 ^ E.W) (hStepsFit : H.ell N X Y < 2 ^ E.W)
    (hBXFit : H.BX N X Y < 2 ^ E.W) (hBYFit : H.BY N X Y + 1 < 2 ^ E.W)
    (hCoeffSpace : (j.val + 1) * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ E.W)
    (hCoeff : ∀ q : Fin (H.Nmax N X Y), ∀ s : Fin (H.ell N X Y),
      E.coeff seed (j.val * H.ell N X Y * H.Nmax N X Y + q.val + s.val * H.Nmax N X Y) =
        (lr.2 j s q).val)
    (hPerm : ∀ i : Fin N, E.permInv seed i.val = (lr.1.symm i).val)
    (hK : rowLen N (H.rows X Y) j.val ≤ H.Nmax N X Y) :
    let sch := H.scheme N X Y
    let A := L.arena node
    let K := H.Nmax N X Y
    let BY := H.BY N X Y
    let threshold := L.threshold node j.val
    let Nj := rowLen N sch.m j.val
    let h := (hintRowMembers N sch.m j.val lr.1 J).length
    let G := hintRowWorkspace L.rowScratch sch.ℓ K BY seed j.val sch.ℓ h
    let scratchEnd := G.gauss.pivotRow + sch.ℓ
    let maxR := min BY (Nj - h)
    (hintRowEventBlock H L node seed j.val sch.ℓ A.result 0).At E descriptor →
    (∀ i : Fin N, state.mem (A.hints + i.val) = hintTruth (i.val ∈ J)) →
    (∀ a < sch.ℓ, state.mem (A.transcript + j.val + a * sch.m) < 2) →
    (∀ i : Fin N, (lr.1 i).val % sch.m < j.val → state.mem (A.result + i.val) < 2) →
    scratchEnd < 2 ^ E.W →
    scratchEnd ≤ A.transcript →
    A.transcript + j.val + sch.ℓ * sch.m ≤ 2 ^ E.W →
    A.transcript + sch.ℓ * sch.m ≤ A.hints →
    A.hints + N ≤ A.result →
    A.result + N ≤ 2 ^ E.W →
    threshold + (K + 1) * (BY + 1) ≤ 2 ^ E.W →
    Sem P E base (base + hintRunFinal.len) state (fun k out =>
      k ≤ hintFinalCallCost G.gauss Nj maxR ∧ out.regs 14 = L.control ∧
      (∀ i : Fin N, (lr.1 i).val % sch.m < j.val + 1 → out.mem (A.result + i.val) < 2) ∧
      (∀ a, (a < L.rowScratch ∨ scratchEnd ≤ a) →
        (a < A.result ∨ A.result + N ≤ a) → out.mem a = state.mem a)) := by
  let sch := H.scheme N X Y
  let A := L.arena node
  let K := H.Nmax N X Y
  let BY := H.BY N X Y
  let threshold := L.threshold node j.val
  let Nj := rowLen N sch.m j.val
  let h := (hintRowMembers N sch.m j.val lr.1 J).length
  let G := hintRowWorkspace L.rowScratch sch.ℓ K BY seed j.val sch.ℓ h
  let Gmax := hintRowWorkspace L.rowScratch sch.ℓ K BY seed j.val sch.ℓ K
  let F := Gmax.fields Nj sch.m A.hints (A.transcript + j.val) (H.BX N X Y) BY threshold A.result 0
  let scratchEnd := G.gauss.pivotRow + sch.ℓ
  dsimp only
  intro hRecord hJ hTranscript hPrev hSpace hScratch hReadSpan hTran hHint hOut hTable
  change scratchEnd < 2 ^ E.W at hSpace
  change scratchEnd ≤ A.transcript at hScratch
  change A.transcript + j.val + sch.ℓ * sch.m ≤ 2 ^ E.W at hReadSpan
  change A.transcript + sch.ℓ * sch.m ≤ A.hints at hTran
  change A.hints + N ≤ A.result at hHint
  change A.result + N ≤ 2 ^ E.W at hOut
  change threshold + (K + 1) * (BY + 1) ≤ 2 ^ E.W at hTable
  change Nj ≤ K at hK
  have hSpaceMax : Gmax.gauss.pivotRow + sch.ℓ < 2 ^ E.W := hSpace
  have hPn : Gmax.parent + 30 ≤ scratchEnd :=
    (hintRowWorkspace_addresses L.rowScratch sch.ℓ K BY seed j.val sch.ℓ K Nj 0
      le_rfl le_rfl hK (Nat.zero_le _)).2.2.2.2.2.2.2
  have hPos : 0 < N := Nat.zero_lt_of_lt (j.isLt.trans_le hm)
  have hResult : A.result < 2 ^ E.W := by omega
  have hNfit : N < 2 ^ E.W := by omega
  have hThresh : threshold + (BY + 1) * h < 2 ^ E.W := by
    have hLen : h ≤ Nj := by
      simpa only [h, Nj, hintRowMembers] using
        hintGatherList_length_le (fun q => decide (q ∈ rowImage N sch.m lr.1 j.val J)) Nj
    have hProduct := Nat.mul_lt_mul_of_pos_left (show h < K + 1 by omega) (show 0 < BY + 1 by omega)
    rw [Nat.mul_comm (BY + 1) (K + 1)] at hProduct
    omega
  have hAtBlock : (hintRowDetBlock Gmax.parent (F.value Gmax.gauss)).At E descriptor := by
    unfold hintRowEventBlock at hRecord
    simp only [hInfoN, hInfoXY, Option.getD_some] at hRecord
    exact hRecord
  have hHintAfter : Gmax.parent + 30 ≤ A.hints := by omega
  have hTranscriptAfter : Gmax.parent + 30 ≤ A.transcript + j.val := by omega
  have hParentFit : Gmax.parent + 30 ≤ 2 ^ E.W := by omega
  have hOutAfter : scratchEnd ≤ A.result := by omega
  obtain ⟨coords, hPre⟩ := hintRowWorkspace_callPre E L.rowScratch sch.ℓ K BY seed j.val sch.ℓ
    N sch.m A.hints (A.transcript + j.val) (H.BX N X Y) threshold A.result 0 lr.1 J (lr.2 j)
    le_rfl hSteps j.isLt hm hK hKFit hSeedFit hStepsFit hSpaceMax
    hHintAfter (by omega) hTranscriptAfter hReadSpan hCoeffSpace hCoeff hPerm
  have hFits : ∀ i < 30, F.value Gmax.gauss i < 2 ^ E.W := by
    intro i hi
    have hHead := hintRowWorkspace_headerFits E L.rowScratch sch.ℓ K BY seed j.val sch.ℓ K le_rfl
      le_rfl hKFit hSeedFit (j.isLt.trans (hm.trans_lt hNfit)) hStepsFit hSpaceMax
    by_cases hi' : 16 ≤ i
    · by_cases h17 : i = 17
      · simpa only [HintRowFields.value, if_pos hi', if_pos h17] using Nat.two_pow_pos E.W
      · simpa only [HintRowFields.value, if_pos hi', if_neg h17] using hHead.values (i - 16) (by omega)
    have hi16 : i < 16 := by omega
    have hOutside : Gmax.outside < 2 ^ E.W := by
      dsimp only [Gmax, hintRowWorkspace, hintGaussDenseArea] at hSpaceMax ⊢
      omega
    have hBitmap : Gmax.bitmap < 2 ^ E.W := by
      dsimp only [Gmax, hintRowWorkspace, hintGaussDenseArea] at hSpaceMax ⊢
      omega
    have hMfit : sch.m < 2 ^ E.W := by
      change H.rows X Y < 2 ^ E.W
      omega
    have hNjFit : Nj < 2 ^ E.W := hK.trans_lt hKFit
    have hTfit : A.transcript + j.val < 2 ^ E.W := by
      have hProduct : 0 < sch.ℓ * sch.m := Nat.mul_pos hSteps (Nat.zero_lt_of_lt j.isLt)
      omega
    have hHintFit : A.hints < 2 ^ E.W := by omega
    have hThreshFit : threshold < 2 ^ E.W := by omega
    have hBYsmall : BY < 2 ^ E.W := by
      dsimp only [BY]
      omega
    have hZero := Nat.two_pow_pos E.W
    simp only [HintRowFields.value, if_neg hi']
    interval_cases i <;>
      first
      | exact hOutside
      | exact hBitmap
      | exact hNjFit
      | exact hTfit
      | exact hMfit
      | exact hHintFit
      | exact hThreshFit
      | exact hResult
      | exact hBYsmall
      | exact hBXFit
      | exact hZero
  have hRec := hintRowWorkspace_record E descriptor L.rowScratch sch.ℓ K BY seed j.val sch.ℓ h F
    hAtBlock hWord hDescFit hParentFit hFits
  let v : HintVec sch.ℓ := fun a =>
    if state.mem (A.transcript + j.val + a.val * sch.m) = 0 then 0 else 1
  have hObs (a : Fin sch.ℓ) :
      state.mem (A.transcript + j.val + a.val * sch.m) = (v a).val := by
    have hBit := hTranscript a.val a.isLt
    change state.mem (A.transcript + j.val + a.val * sch.m) < 2 at hBit
    by_cases h0 : state.mem (A.transcript + j.val + a.val * sch.m) = 0
    · rw [h0]; simp [v, h0]
    · have h1 : state.mem (A.transcript + j.val + a.val * sch.m) = 1 := by omega
      rw [h1]
      simp only [v, h0, if_false]
      rfl
  have hRun := hintRunFinal_sem G.gauss F coords v (lr.2 j) (le_refl _) N G.parent descriptor
    L.control base lr.1 J P E state j rfl hPre hRec hDesc hCtx hControlFit hJ hObs hBYFit hThresh
    hResult hOut hOutAfter hAt hPc
  apply Sem.mono hRun
  rintro k out ⟨hk, hc, hw, hf⟩
  have frame (a : ℕ) (ha : a < L.rowScratch ∨ scratchEnd ≤ a)
      (hn : ∀ i : Fin N, (lr.1 i).val % sch.m = j.val → a ≠ A.result + i.val) :
      out.mem a = state.mem a := by
    apply hf a _ hn
    change a < L.rowScratch + 1 - 1 ∨ scratchEnd ≤ a
    simpa only [Nat.add_sub_cancel] using ha
  refine ⟨hk, hc, ?_, ?_⟩
  · intro i hi
    change (lr.1 i).val % sch.m < j.val + 1 at hi
    by_cases he : (lr.1 i).val % sch.m = j.val
    · have hw' := hw i he
      change out.mem (A.result + i.val) = hintTruth _ at hw'
      rw [hw']
      unfold hintTruth
      split <;> decide
    · change out.mem (A.result + i.val) < 2
      rw [frame (A.result + i.val) (Or.inr (hOutAfter.trans (Nat.le_add_right _ _))) (by
        intro i' hi' heq
        have eq : i = i' := Fin.ext (Nat.add_left_cancel heq)
        exact he (eq.symm ▸ hi'))]
      exact hPrev i (show (lr.1 i).val % sch.m < j.val by omega)
  · intro a ha hb
    change a < A.result ∨ A.result + N ≤ a at hb
    apply frame a ha
    intro i _ he
    have hi := i.isLt
    omega

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintFinalPlaced_binary_step
end S_HintFinalBinary20261120
section S_HintFinalBinaryRows20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

noncomputable def hintFinalBinaryRows_phase (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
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
    (hPerm : ∀ i : Fin N, E.permInv seed i.val = (lr.1.symm i).val) :
    let sch := H.scheme N X Y
    let A := D.placement.arena node
    let start := D.placement.rowScratch
    let scratchEnd := hintFinalScratchEnd H start N X Y
    D.control + 2 < start →
    D.control + 2 < A.transcript →
    scratchEnd < 2 ^ E.W →
    scratchEnd ≤ A.transcript →
    A.transcript + sch.ℓ * sch.m ≤ A.hints →
    A.hints + N ≤ A.result →
    A.result + N ≤ 2 ^ E.W →
    (∀ j : Fin (H.rows X Y),
      D.placement.threshold node j.val + (H.Nmax N X Y + 1) * (H.BY N X Y + 1) ≤ 2 ^ E.W) →
    (∀ j : Fin D.events.length, first ≤ j.val → j.val < first + sch.m →
      hintEventDescriptor header D.events (hintEventRecord S H D.placement) j.val + 31 ≤ 2 ^ E.W) →
    (∀ m m', (∀ a, (a < start ∨ scratchEnd ≤ a) → (a < A.result ∨ A.result + N ≤ a) → m' a = m a) →
      keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintDecoderPhase S H D E header first sch.m
      (fun m => HintBitmap m A.hints N J ∧ HintTranscriptBinary sch A.transcript sch.ℓ m ∧ keep m)
      (fun m => HintBinaryMemory m A.result N ∧ keep m) := by
  let sch := H.scheme N X Y
  let A := D.placement.arena node
  let start := D.placement.rowScratch
  let scratchEnd := hintFinalScratchEnd H start N X Y
  let inv := fun i m => HintBitmap m A.hints N J ∧
    HintTranscriptBinary sch A.transcript sch.ℓ m ∧
    (∀ a : Fin N, (lr.1 a).val % sch.m < i → m (A.result + a.val) < 2) ∧ keep m
  let budget := fun j =>
    let h := (hintRowMembers N sch.m j lr.1 J).length
    let Nj := rowLen N sch.m j
    let w := hintRowWorkspace start sch.ℓ (H.Nmax N X Y) (H.BY N X Y) seed j sch.ℓ h
    hintFinalCallCost w.gauss Nj (min (H.BY N X Y) (Nj - h))
  dsimp only
  intro hCtrlStart hCtrlTran hSpace hScratch hTran hHint hOut hThreshold hDescriptors hKeep hKeepCursor
  change D.control + 2 < start at hCtrlStart
  change D.control + 2 < A.transcript at hCtrlTran
  change scratchEnd < 2 ^ E.W at hSpace
  change scratchEnd ≤ A.transcript at hScratch
  change A.transcript + sch.ℓ * sch.m ≤ A.hints at hTran
  change A.hints + N ≤ A.result at hHint
  change A.result + N ≤ 2 ^ E.W at hOut
  have hBeforeHint : D.control + 2 < A.hints := by omega
  have hBeforeResult : D.control + 2 < A.result := by omega
  have hAfterHint : scratchEnd ≤ A.hints := by omega
  have hCtrlWord : D.placement.control < 2 ^ E.W := by rw [hControl]; omega
  let target := fun m => HintBinaryMemory m A.result N ∧ keep m
  -- At the last boundary the row-local data is no longer required.
  let phaseInv := fun i m => if i = sch.m then target m else inv i m
  refine ⟨budget, phaseInv, ?_, ?_, ?_, ?_⟩
  · intro m
    have hne : 0 ≠ sch.m := Nat.ne_of_lt hmPos
    simp only [phaseInv, if_neg hne]
    constructor
    · rintro ⟨hJ, hT, _, hK⟩
      exact ⟨hJ, hT, hK⟩
    · rintro ⟨hJ, hT, hK⟩
      exact ⟨hJ, hT, fun _ h => (Nat.not_lt_zero _ h).elim, hK⟩
  · intro m
    change phaseInv sch.m m ↔ target m
    simp only [phaseInv, if_pos rfl]
  · intro i m v h
    by_cases hi : i = sch.m
    · simp only [phaseInv, if_pos hi] at h ⊢
      obtain ⟨hR, hK⟩ := h
      refine ⟨?_, hKeepCursor m v hK⟩
      intro a ha
      rw [Function.update_of_ne (by omega : A.result + a ≠ D.control + 2)]
      exact hR a ha
    · simp only [phaseInv, if_neg hi] at h ⊢
      obtain ⟨hJ, hT, hA, hK⟩ := h
      refine ⟨?_, ?_, ?_, hKeepCursor m v hK⟩
      · intro a ha
        rw [Function.update_of_ne (by omega : A.hints + a ≠ D.control + 2)]
        exact hJ a ha
      · intro j s hs
        rw [Function.update_of_ne (by unfold hintTranscriptCell; omega :
          hintTranscriptCell A.transcript sch.m j.val s.val ≠ D.control + 2)]
        exact hT j s hs
      · intro a ha
        rw [Function.update_of_ne (by omega : A.result + a.val ≠ D.control + 2)]
        exact hA a ha
  · intro i hi pos hPos act base state
    dsimp only
    intro hSelect _ hAt hPc hArg hCtx _ hInv hRecord
    let j : Fin (H.rows X Y) := ⟨i, hi⟩
    have hEv := (List.getElem?_eq_getElem (l := D.events) pos.isLt).symm.trans
      (by rw [hPos]; exact hMap i hi : D.events[pos.val]? = some (.finishRow node seed i))
    have hEq := Option.some.inj hEv
    have hTag : D.events[pos.val].tag = 3 := by rw [hEq]; rfl
    rw [hTag] at hSelect
    have hAct : act = hintRunFinal := (Option.some.inj hSelect).symm
    subst act
    have hNe : i ≠ sch.m := Nat.ne_of_lt hi
    simp only [phaseInv, if_neg hNe] at hInv
    obtain ⟨hJ, hT, hPrev, hK⟩ := hInv
    rw [hEq] at hRecord
    have hBlock : (hintRowEventBlock H D.placement node seed j.val sch.ℓ A.result 0).At E
        (hintEventDescriptor header D.events (hintEventRecord S H D.placement) pos.val) := by
      simp only [hintEventRecord, hInfoN, hInfoXY, Option.getD_some] at hRecord
      exact hRecord
    have hBound := hDescriptors pos (by omega) (by omega)
    have hCoeffAddr : (j.val + 1) * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ E.W :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ j.isLt)).trans hCoeffSpace
    have hReadSpan : A.transcript + j.val + sch.ℓ * sch.m ≤ 2 ^ E.W := by
      have hj := j.isLt.trans_le hm
      omega
    have hObs (a : ℕ) (ha : a < sch.ℓ) :
        state.mem (A.transcript + j.val + a * sch.m) < 2 := by
      rw [Nat.add_right_comm A.transcript j.val (a * sch.m)]
      exact hT j ⟨a, ha⟩ ha
    have hRun := hintFinalPlaced_binary_step H D.placement N X Y node seed _ base j lr J
      (hintNativeProgram S) E state hInfoN hInfoXY hAt hPc hArg (hCtx.trans hControl.symm) hm hSteps hWord
      hBound hCtrlWord hSeedFit hKFit hStepsFit hBXFit hBYFit hCoeffAddr (hCoeff j) hPerm
      (hintRowLen_le_Nmax H N X Y j) hBlock (fun a => hJ a.val a.isLt) hObs hPrev hSpace hScratch
      hReadSpan hTran hHint hOut (hThreshold j)
    apply Sem.mono hRun
    rintro k out ⟨hk, hc, hRows, hf⟩
    have hFrame : ∀ a, (a < start ∨ scratchEnd ≤ a) → (a < A.result ∨ A.result + N ≤ a) → out.mem a = state.mem a := hf
    have hKeepOut := hKeep _ _ hFrame hK
    refine ⟨hk, ?_, hc.trans hControl, ?_⟩
    · by_cases hlast : i + 1 = sch.m
      · simp only [phaseInv, if_pos hlast, target]
        refine ⟨?_, hKeepOut⟩
        intro a ha
        apply hRows ⟨a, ha⟩
        change (lr.1 (⟨a, ha⟩ : Fin N)).val % sch.m < i + 1
        rw [hlast]
        exact Nat.mod_lt _ hmPos
      · simp only [phaseInv, if_neg hlast]
        refine ⟨?_, ?_, hRows, hKeepOut⟩
        · intro a ha
          rw [hFrame (A.hints + a) (Or.inr (by omega)) (Or.inl (by omega))]
          exact hJ a ha
        · intro j' s hs
          have hAddr := hintPairOffset_lt s j'
          rw [hFrame (hintTranscriptCell A.transcript sch.m j'.val s.val)
            (Or.inr (by unfold hintTranscriptCell; omega)) (Or.inl (by unfold hintTranscriptCell; omega))]
          exact hT j' s hs
    · intro a _ ha
      exact hFrame a (Or.inl (ha.trans_lt hCtrlStart)) (Or.inl (ha.trans_lt hBeforeResult))

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintFinalBinaryRows_phase
end S_HintFinalBinaryRows20261120
section S_HintRowCostCap20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

def hintScanCostCap (U : ℕ) : ℕ :=
  11 * U * U + 23 * U + 52 + (9 * U + 23 + (20 * U + 50) * U + 512 * (U + U + 1) ^ 3)

def hintRowIterationCap (U R : ℕ) : ℕ :=
  50 * U + 200 + 2 * ((hintScanCostCap U + 2) * (U + 1) ^ R)

def hintRowCallCap (U R : ℕ) : ℕ :=
  let B := (R + 1) * hintRowIterationCap U R
  (B + 2) * (R + 1) + B + 64 * U + 8 * R + 470

theorem hintRowCallCost_le (G : HintGaussArea) (Nj maxR U R : ℕ)
    (hA : G.rows ≤ U) (hH : G.hints ≤ U) (hNj : Nj ≤ U) (hR : maxR ≤ R)
    (hRU : R ≤ U) :
    hintPredictCallCost G Nj maxR ≤ hintRowCallCap U R ∧
      hintFinalCallCost G Nj maxR ≤ hintRowCallCap U R := by
  have hBody (r : ℕ) (hr : r ≤ R) : hintScanBodyTime G r ≤ hintScanCostCap U := by
    have hu := hr.trans hRU
    unfold hintScanBodyTime hintScanCostCap
    gcongr
  have hPow (r : ℕ) (hr : r ≤ R) : Nj ^ r ≤ (U + 1) ^ R :=
    (Nat.pow_le_pow_left (hNj.trans (Nat.le_add_right _ _)) _).trans
      (pow_le_pow_right₀ (by omega) hr)
  have hFull (r : ℕ) (hr : r ≤ R) :
      (hintScanBodyTime G r + 2) * Nj ^ r ≤ (hintScanCostCap U + 2) * (U + 1) ^ R :=
    Nat.mul_le_mul (Nat.add_le_add_right (hBody r hr) 2) (hPow r hr)
  have hPredict (r : ℕ) (hr : r ≤ R) :
      hintRowOuterStepTime G Nj r ≤ hintRowIterationCap U R := by
    unfold hintRowOuterStepTime hintRowIterationCap
    have hSmall : 7 * Nj + 20 * G.hints + 23 * r + 152 ≤ 50 * U + 200 := by
      have hu := hr.trans hRU
      omega
    exact Nat.add_le_add hSmall (Nat.mul_le_mul_left _ (hFull r hr))
  have hFinal (r : ℕ) (hr : r ≤ R) :
      hintFinalBodyTime G Nj r ≤ hintRowIterationCap U R := by
    unfold hintFinalBodyTime hintRowIterationCap
    have hSmall : 7 * r + 73 ≤ 50 * U + 200 := by
      have hu := hr.trans hRU
      omega
    exact Nat.add_le_add hSmall ((hFull r hr).trans (by omega))
  let B := (R + 1) * hintRowIterationCap U R
  have hSum (f : ℕ → ℕ) (hf : ∀ r ≤ R, f r ≤ hintRowIterationCap U R) :
      ∑ r ∈ Finset.range (maxR + 1), f r ≤ B := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (maxR + 1), hintRowIterationCap U R := by
        apply Finset.sum_le_sum
        intro r hr
        exact hf r (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) hR)
      _ = (maxR + 1) * hintRowIterationCap U R := by simp
      _ ≤ B := Nat.mul_le_mul_right _ (Nat.succ_le_succ hR)
  have hPB : hintRowOuterBudget G Nj maxR ≤ B := hSum _ hPredict
  have hFB : hintFinalBudget G Nj maxR ≤ B := hSum _ hFinal
  have hP := Nat.mul_le_mul (Nat.add_le_add_right hPB 2) (Nat.succ_le_succ hR)
  have hF := Nat.mul_le_mul (Nat.add_le_add_right hFB 2) (Nat.succ_le_succ hR)
  change (hintRowOuterBudget G Nj maxR + 2) * (maxR + 1) ≤ (B + 2) * (R + 1) at hP
  change (hintFinalBudget G Nj maxR + 2) * (maxR + 1) ≤ (B + 2) * (R + 1) at hF
  change (_ : ℕ) ≤ (B + 2) * (R + 1) + B + 64 * U + 8 * R + 470 ∧
    (_ : ℕ) ≤ (B + 2) * (R + 1) + B + 64 * U + 8 * R + 470
  constructor
  · unfold hintPredictCallCost
    omega
  · unfold hintFinalCallCost
    omega

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintRowCallCost_le
end S_HintRowCostCap20261120


