-- Prove2me | Definitions.hex_96.hex_48.Def_CVQC_GraphState_72b31024c2
-- name    : CVQC_GraphState_72b31024c2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:48:20.600156+00:00
-- url     : https://prove2.me/theorems/964876fb-3fad-5e82-9b1e-96149d23a5de
-- title:
--   MBQC Original Selected Records
-- statement:
--   - **MBQC Original Selected Records.** The strictly accepted original graph records can be summed as independent copied clear records at the actual selected terminal. Both arms keep their physical Pauli and Fourier coefficients and the original terminal ciphertext response, which is shared across all private decoded records.
--   - **MBQC Original Selected Column Restriction.** Fixing the discarded clear word leaves exactly the supplied ideal column on the retained coordinates of a clean original copy.
--   - **MBQC Original Selected Word Pads.** The original selected terminal pad on the complete leaf register acts as the exact ordered word pad on each resource leaf, keeping the common separately carried reference.
--   - **MBQC Original Source Majority Placement.** Reindex the entire original roster to its original source ordinals, preserving the graph's actual assignment from copies, rows and columns to the retained source log.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalSelectedRecords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSelectedRecords.lean), [Lem_QSampVerif_NativeMBQCOriginalSelectedColumnRestriction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSelectedColumnRestriction.lean), [Lem_QSampVerif_NativeMBQCOriginalSelectedWordPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSelectedWordPads.lean), [Lem_QSampVerif_NativeMBQCOriginalSourceMajorityPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSourceMajorityPlacement.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSelectedRecords.lean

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

import Definitions.hex_a7.hex_83.Def_CVQC_GraphState_7d4b252c36
import Definitions.hex_de.hex_04.Def_CVQC_GraphState_397a6d36e6
import Definitions.hex_6e.hex_91.Def_CVQC_GraphState_5ef79d6287
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedRecords


set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 12200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate1_I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev cvqcPrivate1_Rows (plans : List MBQCCopyPlan) := Σ i : cvqcPrivate1_I plans, Fin plans[i].shape.rows
private abbrev cvqcPrivate1_Basis (A S : Type*) := (A → Bool) × S
private abbrev cvqcPrivate1_W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private theorem cvqcPrivate1_strictSum_recordedProduct {M C : Type*} [AddCommMonoid M] [Zero C]
    (m : ℕ → ℕ) (accept : ∀ j, Finset (NativeMeasuredWord (m j))) (k h : ℕ)
    (combine : C → C → M) (left right leftRecorded rightRecorded : MBQCOriginalDecodedWords m k h → C)
    (hZero : ∀ c, combine 0 c = 0)
    (hL : ∀ d, (if mbqcOriginalDecodedWordsPass m accept k h d then left d else 0) = leftRecorded d)
    (hR : ∀ d, (if mbqcOriginalDecodedWordsPass m accept k h d then right d else 0) = rightRecorded d) :
    (∑ d : NativeFramedOutcomes m accept k h,
        let p := (mbqcOriginalStrictRecordEquiv m accept k h d).val
        combine (left p) (right p)) = ∑ d, combine (leftRecorded d) (rightRecorded d) := by
  rw [mbqcOriginalStrictRecord_sum m accept k h (fun p => combine (left p) (right p))]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← hL d,← hR d]
  by_cases hs : mbqcOriginalDecodedWordsPass m accept k h d
  · simp only [if_pos hs]
  · simp only [if_neg hs,hZero]

/-- The strictly accepted original graph records can be summed as
independent copied clear records at the actual selected terminal. Both
arms keep their physical Pauli and Fourier coefficients and the
original terminal ciphertext response, which is shared across all
private decoded records. -/
theorem mbqcOriginalRosterSelectedRecord_sum {n k h : ℕ} {A S : Type*}
    [Fintype A] [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : cvqcPrivate1_I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, cvqcPrivate1_W (mbqcOriginalRosterCuts plans S cap mode step j) × cvqcPrivate1_W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b c : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (hCols : ∀ i : cvqcPrivate1_I plans, 0 < plans[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide n plans S k)
    (a f : ∀ i, MBQCOriginalCopyFactor plans k i) (η ξ : S → ℂ)
    (hU : u.clear = mbqcOriginalRosterClearProduct (fun i => (a i).clear) η)
    (hV : v.clear = mbqcOriginalRosterClearProduct (fun i => (f i).clear) ξ)
    (hUC : u.charge = fun i => (a i).charge) (hVC : v.charge = fun i => (f i).charge)
    (selected : A ↪ cvqcPrivate1_Rows plans) (τ : cvqcPrivate1_Rows plans → ZMod 4)
    (p : A → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ)
    (response : Matrix (Qubits n) (Qubits n) ℂ) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let owner := mbqcOriginalGraphRecordOwner plans
    let _valid (j : ℕ) (_ : k ≤ j) (hj : j < k+h) : ∃ i, owner j = some i :=
      ⟨mbqcOriginalEdgeCopy plans (hj.trans_le hTime),mbqcOriginalGraphRecordOwner_of_lt plans (hj.trans_le hTime)⟩
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hEnd hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hEnd hCols
    let q := MBQCOriginalCopyChoices.padTape pauli k h
    let B := MBQCOriginalCopyChoices.ofFunction b k h
    let C := MBQCOriginalCopyChoices.ofFunction c k h
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    let next (w : MBQCOriginalRosterCoherentSide n plans S k) (s : MBQCOriginalCopyChoices (fun _ => Bool) k h)
        (d : MBQCOriginalDecodedWords m k h) := mbqcOriginalDecodedWordsRun m advance k h q d s w
    let default := MBQCOriginalCopyChoices.ofFunction (fun _ => 0 : ∀ j, NativeMeasuredWord (m j)) k h
    let K (w : MBQCOriginalRosterCoherentSide n plans S (physicalReadPathEnd k h)) :=
      (response * w.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    let G := mbqcOriginalTerminalSelectedOperator selected τ (K (next u B default)) (F (next u B default).charge)
    let H := mbqcOriginalTerminalSelectedOperator selected τ (K (next v C default)) (F (next v C default).charge)
    let L (record : ∀ i, MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h)
        (x : cvqcPrivate1_Basis (cvqcPrivate1_Rows plans) S) :=
      (∏ i, mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b hEnd i (hCols i) (a i)
        (record i,fun j => x.1 ⟨i,j⟩)) * η x.2
    let R (record : ∀ i, MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h)
        (x : cvqcPrivate1_Basis (cvqcPrivate1_Rows plans) S) :=
      (∏ i, mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli c hEnd i (hCols i) (f i)
        (record i,fun j => x.1 ⟨i,j⟩)) * ξ x.2
    (∑ d : NativeFramedOutcomes m accept k h,
      let left := nativeOriginalCoherentSidePath m accept advance k h q d B u
      let right := nativeOriginalCoherentSidePath m accept advance k h q d C v
      mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (K left) (K right)
        (left.clear ∘ E.symm) (right.clear ∘ E.symm) (F left.charge) (F right.charge)) =
      ∑ record : ∀ i, MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h,
        mbqcOriginalTerminalSelectedGauged selected (mbqcOriginalTerminalBankPauli p aux) G H (L record) (R record) := by
  intro D m accept owner valid E F q B C advance next default K G H L R
  let split := mbqcOriginalAddressedRecords owner m k h valid
  let frame := mbqcOriginalTerminalSelectedGauged selected (mbqcOriginalTerminalBankPauli p aux) G H
  let clear (w : MBQCOriginalRosterCoherentSide n plans S (physicalReadPathEnd k h)) :=
    mbqcOriginalTerminalCharacterGauge (F w.charge) *ᵥ (w.clear ∘ E.symm)
  have hPoint (d : NativeFramedOutcomes m accept k h) :
      let x := nativeOriginalCoherentSidePath m accept advance k h q d B u
      let y := nativeOriginalCoherentSidePath m accept advance k h q d C v
      let t := (mbqcOriginalStrictRecordEquiv m accept k h d).val
      mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (K x) (K y)
        (x.clear ∘ E.symm) (y.clear ∘ E.symm) (F x.charge) (F y.charge) = frame (clear (next u B t)) (clear (next v C t)) := by
    intro x y t
    have hx : x = next u B t := nativeOriginalCoherentSidePath_eq_decodedWordsRun m accept advance k h q d B u
    have hy : y = next v C t := nativeOriginalCoherentSidePath_eq_decodedWordsRun m accept advance k h q d C v
    obtain ⟨hUL,hUC'⟩ := mbqcOriginalRosterDecodedWords_cipherFrame plans cap mode step raw angle k h hTime u u rfl rfl q t default B
    obtain ⟨hVR,hVC'⟩ := mbqcOriginalRosterDecodedWords_cipherFrame plans cap mode step raw angle k h hTime v v rfl rfl q t default C
    have hG : mbqcOriginalTerminalSelectedOperator selected τ (K x) (F x.charge) = G := by
      change (next u B t).cipher = (next u B default).cipher at hUL
      change (next u B t).charge = (next u B default).charge at hUC'
      simp only [K,G,hx,hUL,hUC']
    have hH : mbqcOriginalTerminalSelectedOperator selected τ (K y) (F y.charge) = H := by
      change (next v C t).cipher = (next v C default).cipher at hVR
      change (next v C t).charge = (next v C default).charge at hVC'
      simp only [K,H,hy,hVR,hVC']
    have he := mbqcOriginalTerminalSelectedCoherentAt_gauged selected τ p aux (K x) (K y)
      (x.clear ∘ E.symm) (y.clear ∘ E.symm) (F x.charge) (F y.charge)
    rw [hG,hH] at he
    exact he.trans (by unfold frame clear; rw [hx,hy])
  have hL (d : MBQCOriginalDecodedWords m k h) :
      (if mbqcOriginalDecodedWordsPass m accept k h d then clear (next u B d) else 0) = L (split d) :=
    mbqcOriginalRosterTerminalRecordedProduct plans cap mode step raw angle pauli b hTime hEnd hCols u a η hU hUC d
  have hR (d : MBQCOriginalDecodedWords m k h) :
      (if mbqcOriginalDecodedWordsPass m accept k h d then clear (next v C d) else 0) = R (split d) :=
    mbqcOriginalRosterTerminalRecordedProduct plans cap mode step raw angle pauli c hTime hEnd hCols v f ξ hV hVC d
  calc
    _ = ∑ d : NativeFramedOutcomes m accept k h,
        let t := (mbqcOriginalStrictRecordEquiv m accept k h d).val
        frame (clear (next u B t)) (clear (next v C t)) := Finset.sum_congr rfl (fun d _ => hPoint d)
    _ = ∑ d : MBQCOriginalDecodedWords m k h, frame (L (split d)) (R (split d)) :=
      cvqcPrivate1_strictSum_recordedProduct m accept k h frame (fun t => clear (next u B t)) (fun t => clear (next v C t))
        (L ∘ split) (R ∘ split) (mbqcOriginalTerminalSelectedGauged_zero_left selected _ G H) hL hR
    _ = _ := split.sum_comp (fun r => frame (L r) (R r))

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedColumnRestriction


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

/-- Fixing the discarded clear word leaves exactly the supplied ideal
column on the retained coordinates of a clean original copy. -/
theorem mbqcOriginalSelectedLeafColumn_of_restriction {J I : Type*}
    (U : J → Type*) (W : I → Type*) (copy : J ↪ I) (rows : (Σ j, U j) ↪ (Σ i, W i))
    (factor : ∀ i, (W i → Bool) → ℂ) (d : {i : Σ i, W i // i ∉ Set.range rows} → Bool)
    (j : J) (t : U j → W (copy j)) (ideal : (U j → Bool) → ℂ) (c : ℂ)
    (hRow : ∀ r, rows ⟨j,r⟩ = ⟨copy j,t r⟩)
    (hFactor : ∀ b, factor (copy j) b = c * ideal (b ∘ t)) :
    mbqcOriginalSelectedLeafColumn U W copy rows factor d j = c • ideal := by
  funext u
  let E := mbqcOriginalTerminalSelectionBasis rows Unit
  let bits (a : Σ j, U j) := if h : a.1 = j then u (h ▸ a.2) else false
  let b := E.symm (d,bits,())
  have hb (r : U j) : b.1 ⟨copy j,t r⟩ = u r := by
    have h := mbqcOriginalTerminalSelectionBasis_selected rows b ⟨j,r⟩
    change (E b).2.1 ⟨j,r⟩ = b.1 (rows ⟨j,r⟩) at h
    rw [show E b = (d,bits,()) from E.apply_symm_apply _,hRow r] at h
    exact h.symm.trans (dif_pos rfl)
  change factor (copy j) (fun r => b.1 ⟨copy j,r⟩) = c * ideal u
  rw [hFactor]
  exact congrArg (fun x => c * ideal x) (funext hb)

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedWordPads


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation PauliBinary
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2

private theorem cvqcPrivate3_selectedRowPad_entry (x z : ZMod 2) (a b : Bool) :
    (pauliX ^ x.val * pauliZ ^ z.val) a b =
      if (if b then (1 : ZMod 2) else 0) = (if a then (1 : ZMod 2) else 0)+x then
        PauliBinary.sign (z * (if b then (1 : ZMod 2) else 0)) else 0 := by
  have hBit : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases hBit x with rfl | rfl <;> rcases hBit z with rfl | rfl <;> cases a <;> cases b <;>
    simp [pauliX,pauliZ,Matrix.mul_apply,PauliBinary.sign,ZMod.val_one,show (1 : ZMod 2)+1 = 0 by decide]

private theorem cvqcPrivate3_selectedWordPad_entry {n : ℕ} (p : Fin n → ZMod 2 × ZMod 2) (x y : Qubits n) :
    (∏ i, (pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val) (x i) (y i)) =
      wordPadMatrix ((fun i => (p i).1),(fun i => (p i).2)) ((bitsEquiv _).symm x) ((bitsEquiv _).symm y) := by
  let b (a : Qubits n) := (bitsEquiv n).symm a
  have hBits (a : Qubits n) (i : Fin n) : b a i = if a i then 1 else 0 := rfl
  rw [wordPadMatrix_entry]
  have hShift : b y = b x + (fun i => (p i).1) ↔ ∀ i, b y i = b x i+(p i).1 :=
    ⟨fun h i => congrFun h i,funext⟩
  simp only [cvqcPrivate3_selectedRowPad_entry,← hBits]
  by_cases h : ∀ i, b y i = b x i+(p i).1
  · rw [if_pos (hShift.mpr h)]
    rw [show (bitsEquiv n).symm y = b y from rfl]
    simp only [h,if_true,dotProduct,PauliBinary.sign_sum]
  · rw [if_neg (hShift.not.mpr h)]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The original selected terminal pad on the complete leaf register
acts as the exact ordered word pad on each resource leaf, keeping the
common separately carried reference. -/
theorem mbqcOriginalTerminalBankPauli_leafColumns
    {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
    (width : J → ℕ) (p : (Σ j, Fin (width j)) → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ)
    (columns : ∀ j, cvqcPrivate3_Word (width j) → ℂ) (η : S → ℂ) (x : ((Σ j, Fin (width j)) → Bool) × S) :
    let leafWord (b : (Σ j, Fin (width j)) → Bool) (j : J) := (bitsEquiv _).symm (fun i => b ⟨j,i⟩)
    let key (j : J) := ((fun i => (p ⟨j,i⟩).1),(fun i => (p ⟨j,i⟩).2))
    (mbqcOriginalTerminalBankPauli p aux *ᵥ
      (fun z => (∏ j, columns j (leafWord z.1 j)) * η z.2)) x =
      (∏ j, (wordPadMatrix (key j) *ᵥ columns j) (leafWord x.1 j)) * (aux *ᵥ η) x.2 := by
  intro leafWord key
  let E : ((Σ j, Fin (width j)) → Bool) ≃ ∀ j, cvqcPrivate3_Word (width j) :=
    (Equiv.piCurry (fun j : J => fun _ : Fin (width j) => Bool)).trans
      (Equiv.piCongrRight (fun j => (bitsEquiv (width j)).symm))
  have hWord (a : (Σ j, Fin (width j)) → Bool) : E a = leafWord a := rfl
  let term (u : ∀ j, cvqcPrivate3_Word (width j)) (r : S) :=
    (∏ j, wordPadMatrix (key j) (leafWord x.1 j) (u j) * columns j (u j)) * (aux x.2 r * η r)
  have hEntry (a : ((Σ j, Fin (width j)) → Bool) × S) :
      mbqcOriginalTerminalBankPauli p aux x a * ((∏ j, columns j (leafWord a.1 j)) * η a.2) =
        term (E a.1) a.2 := by
    simp only [mbqcOriginalTerminalBankPauli,Matrix.kroneckerMap_apply,rowTensor,Matrix.of_apply,
      Fintype.prod_sigma,hWord,term]
    have hRow (j : J) : (∏ i : Fin (width j), (pauliX ^ (p ⟨j,i⟩).1.val * pauliZ ^ (p ⟨j,i⟩).2.val)
        (x.1 ⟨j,i⟩) (a.1 ⟨j,i⟩)) = wordPadMatrix (key j) (leafWord x.1 j) (leafWord a.1 j) :=
      cvqcPrivate3_selectedWordPad_entry (fun i => p ⟨j,i⟩) (fun i => x.1 ⟨j,i⟩) (fun i => a.1 ⟨j,i⟩)
    simp only [hRow,Finset.prod_mul_distrib]
    ring
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row,hEntry,Fintype.sum_prod_type]
  rw [E.sum_comp (fun u => ∑ r : S, term u r)]
  rw [Fintype.prod_sum]
  simp only [term,← Finset.mul_sum,Finset.sum_mul]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceMajorityPlacement


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

/-- Reindex the entire original roster to its original source ordinals,
preserving the graph's actual assignment from copies, rows and columns
to the retained source log. -/
def mbqcOriginalSourceMajorityInputEquiv (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r]
    (hSites : mbqcPlanVertices plans = r*r) (S : Type*) :
    MBQCOriginalRosterBasis plans S 0 ≃ (RSPTagVertex r → Bool) × S :=
  (mbqcOriginalRosterInputEquiv plans S).trans
    ((Equiv.arrowCongr ((finCongr hSites).trans (rspTagVertexOrder r).symm) (Equiv.refl Bool)).prodCongr
      (Equiv.refl S))

/-- The original ordered source key table attaches its exact long pad
to each supplied majority computation coordinate, and acts trivially
on the full entangled source reference. -/
theorem mbqcOriginalSourceMajorityInputEquiv_pad
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r] (hSites : mbqcPlanVertices plans = r*r)
    (S : Type*) [DecidableEq S] (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (sourceKey : RSPTagVertex r → Key)
    (hKey : ∀ v, sourceKey v = keys.getD (rspTagVertexOrder r v).val (0,0)) :
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let E := mbqcOriginalSourceMajorityInputEquiv plans hSites S
    let G := orientationProduct (fun v => padXT (sourceKey v).1 (sourceKey v).2)
    mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix S S ℂ) =
      (G ⊗ₖ (1 : Matrix S S ℂ)).submatrix E E := by
  intro B E G
  rw [mbqcOriginalRosterReplayKeys_input_bank]
  let s := mbqcOriginalRosterInputEquiv plans S
  let addr := (finCongr hSites).trans (rspTagVertexOrder r).symm
  ext u v
  let coeff (w : RSPTagVertex r) := padXT (sourceKey w).1 (sourceKey w).2
    ((s u).1 (addr.symm w)) ((s v).1 (addr.symm w))
  have hCoeff (i : Fin (mbqcPlanVertices plans)) : sourceKey (addr i) = keys.getD i.val (0,0) := by
    rw [hKey]
    change keys.getD (rspTagVertexOrder r ((rspTagVertexOrder r).symm ((finCongr hSites) i))).val (0,0) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hProd : (∏ w, coeff w) = ∏ i : Fin (mbqcPlanVertices plans), padXT
      (keys.getD i.val (0,0)).1 (keys.getD i.val (0,0)).2 ((s u).1 i) ((s v).1 i) := by
    rw [← addr.prod_comp coeff]
    simp only [coeff,Equiv.symm_apply_apply,hCoeff]
  change ((∏ i : Fin (mbqcPlanVertices plans), padXT (keys.getD i.val (0,0)).1 (keys.getD i.val (0,0)).2
    ((s u).1 i) ((s v).1 i)) * (1 : Matrix S S ℂ) (s u).2 (s v).2) =
      (∏ w, coeff w) * (1 : Matrix S S ℂ) (s u).2 (s v).2
  rw [hProd]

theorem nativeSourceInputPad_dyad {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Matrix A A ℂ) (ψ : A → ℂ) (ρ : Matrix B B ℂ) :
    Matrix.vecMulVec (G *ᵥ ψ) (star (G *ᵥ ψ)) ⊗ₖ ρ =
      (G ⊗ₖ (1 : Matrix B B ℂ)) * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ ρ) * (G ⊗ₖ (1 : Matrix B B ℂ))ᴴ := by
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- The supplied majority state becomes an original graph plaintext
product encrypted by the literal graph pad book, with the same
arbitrary reference density and original source ordering. -/
theorem mbqcOriginalSourceMajorityInput_density
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r] (hSites : mbqcPlanVertices plans = r*r)
    {S : Type*} [Fintype S] [DecidableEq S] (ρ : Matrix S S ℂ)
    (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool) (label : RSPTagVertex r → Axis × Bool)
    (seedX : RSPTagVertex r → Bool) (seedT : RSPTagVertex r → ZMod 8)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (hKey : ∀ v, let p := computationSiteLabel (label v).1 (label v).2
      let orient := if v ∈ marks then s v else nativeSourceMajority r marks s
      rspInitialPadKey (if orient then p.conjugate else p) (seedX v) (seedT v) =
        keys.getD (rspTagVertexOrder r v).val (0,0)) :
    let E := mbqcOriginalSourceMajorityInputEquiv plans hSites S
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let ψ (k : RSPTagVertex r → Bool) := ∏ v, (computationSiteLabel (label v).1 (label v).2).unpadded (k v)
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ ρ).submatrix E E
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix S S ℂ)
    (orientationProduct (nativeSourceMajorityComputation r marks s label) ⊗ₖ ρ).submatrix E E =
      pad * clear * padᴴ := by
  intro E B ψ clear pad
  let key (v : RSPTagVertex r) := let p := computationSiteLabel (label v).1 (label v).2
    let orient := if v ∈ marks then s v else nativeSourceMajority r marks s
    rspInitialPadKey (if orient then p.conjugate else p) (seedX v) (seedT v)
  let G := orientationProduct (fun v => padXT (key v).1 (key v).2)
  have hState : orientationProduct (nativeSourceMajorityComputation r marks s label) =
      Matrix.vecMulVec (G *ᵥ ψ) (star (G *ᵥ ψ)) :=
    nativeSourceMajorityComputation_initialPad r marks s label seedX seedT
  have hPad : pad = (G ⊗ₖ (1 : Matrix S S ℂ)).submatrix E E :=
    mbqcOriginalSourceMajorityInputEquiv_pad plans hSites S keys mask V x tr key hKey
  rw [hState,nativeSourceInputPad_dyad,hPad,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

end

end QSampVerif.HNTest.NativeLabel

end


