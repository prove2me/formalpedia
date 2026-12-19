-- Prove2me | Definitions.hex_d4.hex_da.Def_CVQC_GraphState_94d82c45bb
-- name    : CVQC_GraphState_94d82c45bb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T10:11:30.732406+00:00
-- url     : https://prove2.me/theorems/d4da899f-171c-5352-9625-76a8a2b72fff
-- title:
--   Original Ranked Graph Packed Coefficient
-- statement:
--   - **Original Ranked Graph Packed Coefficient.** This is the literal active first-reply word from the packed source record. The request's mode book does not enter the recorded raw word.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalRankedGraphPackedCoefficient](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphPackedCoefficient.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphPackedCoefficient.lean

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

import Definitions.hex_95.hex_06.Def_CVQC_OriginalGraphAxisOperator
import Definitions.hex_7f.hex_cc.Def_CVQC_GraphState_d29a2d99a0
import Definitions.hex_44.hex_0f.Def_CVQC_GraphState_e96e83f9b5

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

noncomputable section

universe u

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4

namespace NativeSourcePristineGraphRawCell

variable {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ}
    {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}

abbrev originalCopied (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    Fin (p.side*p.side) → Bool :=
  cell.2.2.2.2.2.2.2.1

abbrev originalMarkedPositions (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :=
  cell.marked.map (rspTagVertexOrder p.side).toEmbedding

abbrev originalRawIndex (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (j : Fin (p.side*p.side)) :=
  NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P cell.windows false j.val)

abbrev OriginalRawArm (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :=
  (∀ i : Fin (p.side*p.side), Qubits 9 ⊕ (cell.originalRawIndex i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth P.n (p.side*p.side)) //
      j ∉ Set.range (nativeSourceLiveCore P.n (p.side*p.side))} → Bool)

abbrev OriginalSourceOperator :=
  Matrix (Qubits P.n) ((RSPTagVertex p.side → Bool) × (Qubits P.n × (RSPTagVertex p.side × Fin 8 → Bool))) ℂ

/-- This is the literal active first-reply word from the packed source
record. The request's mode book does not enter the recorded raw word. -/
def originalActiveReply (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (j : ↥cell.originalActiveSlots) : Bool :=
  originalGraphRecordedActiveReply hSize (hSize.trans cell.2.1.symm.le) cell.marked (cell.originalBase p.modes) j

/-- The original reticketing uses exactly the retained graph attempt
embedding on the packed source schedule. -/
def originalReticketSites (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    Fin m ↪ ℕ :=
  let hFit : m ≤ (rspKeptIndices cell.pick (p.side*p.side) N).length :=
    (hSize.trans cell.2.1.symm.le).trans (by rw [← (rspSourceKeepWindows_spec cell.pick (p.side*p.side) N).1,List.length_map])
  originalGraphRetainedAttemptEmbedding cell.pick (p.side*p.side) N m hFit

/-- The source operator on the authenticated graph axis book fixes the
same original raw Kraus word and replaces only the supplied tickets. -/
def originalSourceOperator (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (tickets : Fin m → Ticket)
    (fresh : ∀ i, NativeSourceLowFreshLabel (cell.defects i)) (side : Bool) (z : cell.OriginalRawArm) :
    OriginalSourceOperator (P := P) (p := p) :=
  originalGraphRecordedAxisOperator P p modes cell.2.1 cell.originalReticketSites cell.baselineCoins
    (cell.originalBase modes) cell.originalMarkedPositions cell.originalCopied tickets fresh side z

theorem originalMarkedPositions_iff (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (i : Fin (p.side*p.side)) : i ∈ cell.originalMarkedPositions ↔ (cell.defects (Fin.cast cell.2.1.symm i)).isSome = true := by
  have hD : cell.originalMarkedPositions = T.map (finCongr hK).toEmbedding :=
    nativeSourceCanonicalRawCell_markedPositions (show K = K from rfl) T f hK
  have hIndex : Fin.cast (cell.2.1.trans hK.symm) (Fin.cast cell.2.1.symm i) = (finCongr hK).symm i := Fin.ext rfl
  have hDefect (j : Fin cell.windows.before.length) :
      (cell.defects j).isSome = true ↔ Fin.cast (cell.2.1.trans hK.symm) j ∈ T := by
    unfold defects
    split <;> simp_all
  rw [hD,Finset.mem_map_equiv,hDefect,hIndex]

theorem originalMarkedPositions_profile (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode)
    (h : originalGraphMarkedModeProfile T left = originalGraphMarkedModeProfile T right) :
    originalGraphMarkedModeProfile cell.originalMarkedPositions left =
      originalGraphMarkedModeProfile cell.originalMarkedPositions right := by
  have hD : cell.originalMarkedPositions = T.map (finCongr hK).toEmbedding :=
    nativeSourceCanonicalRawCell_markedPositions (show K = K from rfl) T f hK
  funext j
  let i := cell.originalMarkedPositions.orderIsoOfFin rfl j
  have hAt (j : Fin (p.side*p.side)) : j ∈ cell.originalMarkedPositions ↔ (finCongr hK).symm j ∈ T := by
    rw [hD,Finset.mem_map_equiv]
  have hi := (hAt i.val).mp i.property
  have hm := originalGraphMarkedModeProfile_mode_eq T left right h ((finCongr hK).symm i.val) hi
  change left.getD i.val.val .computational = right.getD i.val.val .computational at hm
  change decide (left.getD i.val.val .computational = .equatorial) =
    decide (right.getD i.val.val .computational = .equatorial)
  rw [hm]

/-- Matching original source profiles agree on the guarded physical
operator at each chronological key and each original Kraus coordinate. -/
theorem originalSourceOperator_guarded_agree (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (hLeft : left.length = K) (hRight : right.length = K)
    (hTail : left.drop m = right.drop m)
    (hProfile : originalGraphMarkedModeProfile T left = originalGraphMarkedModeProfile T right)
    (freshL freshR : ∀ i, NativeSourceLowFreshLabel (cell.defects i)) (side : Bool) :
    let mode (book : List RSPComputationMode) (j : Fin m) := decide (book.getD j.val .computational = .computational)
    let ticket (book : List RSPComputationMode) (key : Fin m → Key) := originalRSPGraphSeedTickets (mode book) key
    let guard (book : List RSPComputationMode) (key : Fin m → Key) := ∀ j : ↥cell.originalActiveSlots,
      (ticket book key j.val).1.2 = cell.originalActiveReply j
    ∀ key, (guard left key ↔ guard right key) ∧
      ∀ z : cell.OriginalRawArm,
        (if guard left key then cell.originalSourceOperator left (ticket left key) freshL side z else 0) =
        (if guard right key then cell.originalSourceOperator right (ticket right key) freshR side z else 0) := by
  intro mode ticket guard
  let step (book : List RSPComputationMode) (fresh : ∀ i, NativeSourceLowFreshLabel (cell.defects i))
      (key : Fin m → Key) (z : cell.OriginalRawArm) :=
    if guard book key then cell.originalSourceOperator book (ticket book key) fresh side z else 0
  exact cell.originalBase_coefficients left right hLeft hRight hTail
    (cell.originalBase left) (hSize.trans cell.2.1.symm.le) cell.2.1 cell.originalMarkedPositions
    cell.originalMarkedPositions_iff (cell.originalMarkedPositions_profile left right hProfile)
    cell.originalActiveSlots cell.originalActiveSlots_iff cell.originalActiveReply freshL freshR cell.originalCopied side
    (step left freshL) (step right freshR) (fun _ _ => rfl) (fun _ _ => rfl)

end NativeSourcePristineGraphRawCell

/-- The original callback's exact axis and first-reply laws, expressed
on its literal chronological source keys. -/
structure OriginalPackedGraphSourceBook {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (side : Bool) (L : Type*) where
  word : (Fin m → Key) → L
  coefficient : L → cell.OriginalRawArm → NativeSourcePristineGraphRawCell.OriginalSourceOperator (P := P) (p := p)
  allow : L → Prop
  axis : (Fin m → Axis) → cell.OriginalRawArm → NativeSourcePristineGraphRawCell.OriginalSourceOperator (P := P) (p := p)
  keyed : ∀ key,
    let data (j : Fin m) := nativeSourceComputationKeyAxisReply (decide (modes.getD j.val .computational = .computational)) (key j)
    let guard := (fun j : ↥cell.originalActiveSlots => (data j.val).2) = cell.originalActiveReply
    (allow (word key) ↔ guard) ∧
      ∀ z, coefficient (word key) z = if guard then axis (fun j => (data j).1) z else 0
  ticketed : ∀ (tickets : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (cell.defects i)),
    axis (fun j => (modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1)) =
      cell.originalSourceOperator modes tickets fresh side

/-- The two actual source books agree on every guarded coefficient
of their common physical raw cell at the same original long key. -/
theorem OriginalPackedGraphSourceBook.agrees {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    {cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f}
    {left right : List RSPComputationMode} {side : Bool} {L R : Type u}
    (LBook : OriginalPackedGraphSourceBook cell left side L) (RBook : OriginalPackedGraphSourceBook cell right side R)
    (hLeft : left.length = K) (hRight : right.length = K) (hTail : left.drop m = right.drop m)
    (hProfile : originalGraphMarkedModeProfile T left = originalGraphMarkedModeProfile T right)
    (freshL freshR : ∀ i, NativeSourceLowFreshLabel (cell.defects i)) :
    ∀ key, (LBook.allow (LBook.word key) ↔ RBook.allow (RBook.word key)) ∧
      (if LBook.allow (LBook.word key) then LBook.coefficient (LBook.word key) else 0) =
        (if RBook.allow (RBook.word key) then RBook.coefficient (RBook.word key) else 0) := by
  let mode (book : List RSPComputationMode) (j : Fin m) := decide (book.getD j.val .computational = .computational)
  let ticket (book : List RSPComputationMode) (key : Fin m → Key) := originalRSPGraphSeedTickets (mode book) key
  let guard (book : List RSPComputationMode) (key : Fin m → Key) := ∀ j : ↥cell.originalActiveSlots,
    (ticket book key j.val).1.2 = cell.originalActiveReply j
  intro key
  have hKey {A : Type u} {book : List RSPComputationMode} (B : OriginalPackedGraphSourceBook cell book side A)
      (fresh : ∀ i, NativeSourceLowFreshLabel (cell.defects i)) :
      (B.allow (B.word key) ↔ guard book key) ∧
      (if B.allow (B.word key) then B.coefficient (B.word key) else 0) =
        if guard book key then cell.originalSourceOperator book (ticket book key) fresh side else 0 := by
    apply originalCanonicalGraphSourceCoefficient_ofDescription B.word book cell.originalActiveSlots
      cell.originalActiveReply B.coefficient B.allow B.axis (fun ts => cell.originalSourceOperator book ts fresh side)
    · intro k
      exact ⟨(B.keyed k).1,funext fun z => by simpa only [ite_apply,Pi.zero_apply] using (B.keyed k).2 z⟩
    · intro ts
      exact B.ticketed ts fresh
  have hL := hKey LBook freshL
  have hR := hKey RBook freshR
  have h := cell.originalSourceOperator_guarded_agree left right hLeft hRight hTail hProfile freshL freshR side key
  exact ⟨hL.1.trans (h.1.trans hR.1.symm),
    hL.2.trans ((funext fun z => by simpa only [ite_apply,Pi.zero_apply] using h.2 z).trans hR.2.symm)⟩

/-- Express the two authenticated axis and reply laws on the common
chronological key chart. -/
def OriginalPackedGraphSourceBook.ofCallback
    {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ}
    {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) {B L : Type*} (keys : B ≃ (Fin m → Key)) (describe : B → L)
    (left right : L → cell.OriginalRawArm → NativeSourcePristineGraphRawCell.OriginalSourceOperator (P := P) (p := p))
    (allowL allowR : L → Prop)
    (axisL axisR : (Fin m → Axis) → cell.OriginalRawArm → NativeSourcePristineGraphRawCell.OriginalSourceOperator (P := P) (p := p))
    (hAxis : ∀ (tickets : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (cell.defects i)),
      let axes (j : Fin m) := (modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1)
      axisL axes = cell.originalSourceOperator modes tickets fresh false ∧
        axisR axes = cell.originalSourceOperator modes tickets fresh true)
    (hBook : ∀ book,
      let key := keys book
      let data (j : Fin m) := nativeSourceComputationKeyAxisReply (decide (modes.getD j.val .computational = .computational)) (key j)
      let guard := (fun j : ↥cell.originalActiveSlots => (data j.val).2) = cell.originalActiveReply
      (allowL (describe book) ↔ guard) ∧ (allowR (describe book) ↔ guard) ∧
        (∀ z, left (describe book) z = if guard then axisL (fun j => (data j).1) z else 0) ∧
        ∀ z, right (describe book) z = if guard then axisR (fun j => (data j).1) z else 0) :
    OriginalPackedGraphSourceBook cell modes false L × OriginalPackedGraphSourceBook cell modes true L := by
  let word := describe ∘ keys.symm
  refine ⟨⟨word,left,allowL,axisL,?_, fun tickets fresh => (hAxis tickets fresh).1⟩,
    ⟨word,right,allowR,axisR,?_, fun tickets fresh => (hAxis tickets fresh).2⟩⟩
  · intro key
    have h := hBook (keys.symm key)
    dsimp only at h
    rw [keys.apply_symm_apply] at h
    exact ⟨h.1,h.2.2.1⟩
  · intro key
    have h := hBook (keys.symm key)
    dsimp only at h
    rw [keys.apply_symm_apply] at h
    exact ⟨h.2.1,h.2.2.2⟩

/-- Transport the original coefficient book from a roster's exact
mode width and attempt count to the common packed raw cell. -/
def OriginalPackedGraphSourceBook.onCommonCell {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) (side : Bool) (L : Type*) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    OriginalPackedGraphSourceBook actual modes side L ≃ OriginalPackedGraphSourceBook cell modes side L := by
  intro actual
  subst N'
  subst m'
  cases hModes
  exact ⟨fun book => ⟨book.word,book.coefficient,book.allow,book.axis,book.keyed,book.ticketed⟩,
    fun book => ⟨book.word,book.coefficient,book.allow,book.axis,book.keyed,book.ticketed⟩,
    fun _ => rfl,fun _ => rfl⟩

/-- Transport to the common cell preserves the decoded letters and
guards, and the literal source matrix at every original key. -/
theorem OriginalPackedGraphSourceBook.onCommonCell_fields {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) (side : Bool) (L : Type*) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    ∀ (book : OriginalPackedGraphSourceBook actual modes side L),
      let shared := onCommonCell P p hN hm hK hSize modes hModes cipher reference T f cell side L book
      shared.allow = book.allow ∧ HEq shared.coefficient book.coefficient ∧
      ∀ key, shared.word key = book.word (key ∘ (finCongr hm).symm) := by
  intro actual book shared
  subst N'
  subst m'
  cases hModes
  exact ⟨rfl,HEq.rfl,fun _ => rfl⟩

/-- The source Kraus coordinates are retained when the actual
mode book is installed on the common packed source cell. -/
def nativeSourcePristineGraphRawCell_originalBook_rawArmEquiv {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    cell.OriginalRawArm ≃ actual.OriginalRawArm := by
  intro actual
  subst N'
  subst m'
  cases hModes
  exact Equiv.refl _

/-- On the exact shared Kraus coordinate, the transported coefficient
is the literal original operator of the private book. -/
theorem OriginalPackedGraphSourceBook.onCommonCell_apply {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) (side : Bool) (L : Type*) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    ∀ (book : OriginalPackedGraphSourceBook actual modes side L) (ν : L) (z : cell.OriginalRawArm),
      let shared := onCommonCell P p hN hm hK hSize modes hModes cipher reference T f cell side L book
      let carry := nativeSourcePristineGraphRawCell_originalBook_rawArmEquiv P p hN hm hK hSize modes hModes cipher reference T f cell
      shared.coefficient ν z = book.coefficient ν (carry z) := by
  intro actual book ν z shared carry
  subst N'
  subst m'
  cases hModes
  rfl

end

end QSampVerif.HNTest.NativeMeasurement


