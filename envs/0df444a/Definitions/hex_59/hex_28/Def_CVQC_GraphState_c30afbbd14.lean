-- Prove2me | Definitions.hex_59.hex_28.Def_CVQC_GraphState_c30afbbd14
-- name    : CVQC_GraphState_c30afbbd14
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:36:04.430012+00:00
-- url     : https://prove2.me/theorems/5928d02d-41fc-53e5-b059-1cfd5fdca11c
-- title:
--   MBQC Original Copy Plain
-- statement:
--   - **MBQC Original Copy Plain.** The exact prescribed plaintext step on the original live chart. A horizontal gate consumes the actual private clear row and a chosen formal measured Pauli.
--   - **MBQC Original Fixed Raw Horizontal.** The copied decoded read of the original horizontal instrument is supported exactly on the word obtained from the actual clipped raw reply and the original consumed mask.
--   - **MBQC Original Copy Cipher.** The exact auxiliary reference and the clear graph have the same original horizontal and vertical positions.
--   - **MBQC Original Fixed Raw Placed.** The exact original graph cut, for an actual fixed raw reply and every surviving original pad entry. This form feeds the chronological physical recursion with the original live basis at each cut.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalCopyPlain](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyPlain.lean), [Lem_QSampVerif_NativeMBQCOriginalFixedRawHorizontal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalFixedRawHorizontal.lean), [Lem_QSampVerif_NativeMBQCOriginalCopyCipher](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyCipher.lean), [Lem_QSampVerif_NativeMBQCOriginalFixedRawPlaced](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalFixedRawPlaced.lean), [Lem_QSampVerif_NativeMBQCOriginalHorizontalOuter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalHorizontalOuter.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyPlain.lean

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

import Definitions.hex_cb.hex_1d.Def_CVQC_GraphState_6b7063d1db
import Definitions.hex_ae.hex_40.Def_CVQC_GraphState_638aee9bad
import Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyPlain


set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

private abbrev cvqcPrivate1_W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

/-- The exact prescribed plaintext step on the original live chart.
A horizontal gate consumes the actual private clear row and a chosen
formal measured Pauli. A vertical gate updates the clear column and
preserves the original coordinate table. -/
noncomputable def mbqcOriginalCopyPlainAdvance (rows cols : ℕ) (S : Type*) [Fintype S] [DecidableEq S]
    (mode : ℕ → ℕ → MBQCHorizontalMode) (k : ℕ) (ψ : MBQCOriginalCopyBasis rows cols S k → ℂ)
    (q : cvqcPrivate1_W rows cols k × cvqcPrivate1_W rows cols k) (d : cvqcPrivate1_W rows cols k) :
    MBQCOriginalCopyBasis rows cols S (k+1) → ℂ :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) =>
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let eIn := mbqcOriginalHorizontalInputChart h S
    let eOut := mbqcOriginalHorizontalOutputChart h S
    let word := mbqcOriginalCopyHorizontalWord h
    nativeMBQCOriginalHorizontalClearRow (mode r c) (ψ ∘ eIn.symm) (word q.1,word q.2) (word d) ∘ eOut
  | some (.vertical _ _) =>
    (mbqcOriginalVerticalPlacedUndo h S *ᵥ ψ) ∘ mbqcOriginalCopyVerticalEquiv S h
  | none =>
    have hLe := List.getElem?_eq_none_iff.mp h
    have he : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k :=
      (List.take_of_length_le (hLe.trans (Nat.le_succ k))).trans (List.take_of_length_le hLe).symm
    ψ ∘ Equiv.cast (congrArg (fun p => (MBQCOriginalLiveVertex rows cols p → Bool) × S) he)

/-- A checked original graph turn keeps exactly its legal private clear
words in the chronological native Pauli expansion. -/
noncomputable def mbqcOriginalCopyAccept (rows cols : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (k : ℕ) :
    Finset (cvqcPrivate1_W rows cols k) :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) =>
    Finset.univ.filter fun d => nativeMBQCOriginalHorizontalPass (mode r c) (mbqcOriginalCopyHorizontalWord h d)
  | some (.vertical _ _) => Finset.univ
  | none => Finset.univ

/-- The public message in a reindexed original graph history is the
published angle at the horizontal clock and the original empty
instruction at a vertical clock. -/
def mbqcOriginalCopyPublicMessage (rows cols : ℕ) (angles : ∀ k, mbqcOriginalCopyPublicAngle rows cols k)
    (k : ℕ) : Str :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) =>
    let e : mbqcOriginalCopyPublicAngle rows cols k = ZMod 8 := by
      simp only [mbqcOriginalCopyPublicAngle,h]
    List.ofFn (phaseBits (cast e (angles k)))
  | _ => []

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawHorizontal


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9100

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate2_W := Fin 1 → ZMod 2

private theorem cvqcPrivate2_openingRaw_iff {m : ℕ}
    (a : Qubits m) (cap : ℕ) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (survivor : Key) (p : cvqcPrivate2_W × cvqcPrivate2_W) (d : cvqcPrivate2_W) :
    let openKey := mbqcOriginalHorizontalOpening mode δ survivor p d
    ((fun _ : Fin 1 => (openKey.raw.toNat : ZMod 2)) = nativeMBQCDirectClippedWord cap a) ↔
      d = nativeMBQCDirectClippedWord cap a+p.1 := by
  intro openKey
  have hRaw : (fun _ : Fin 1 => (openKey.raw.toNat : ZMod 2)) = d+p.1 := by
    funext i
    rw [Fin.eq_zero i]
    exact (mbqcOriginalHorizontalOpening_data mode δ survivor p d).2.2.1
  rw [hRaw]
  have hSelf : p.1+p.1 = 0 := by
    funext i
    exact (by decide : ∀ z : ZMod 2, z+z = 0) (p.1 i)
  constructor
  · intro h
    have hc := congrArg (fun x : cvqcPrivate2_W => x+p.1) h
    rwa [add_assoc,hSelf,add_zero] at hc
  · intro h
    rw [h,add_assoc,hSelf,add_zero]

/-- The copied decoded read of the original horizontal instrument is
supported exactly on the word obtained from the actual clipped raw
reply and the original consumed mask. -/
theorem nativeMBQCOriginalDirectHorizontalBranch_raw {n : ℕ} {R : Type*} [Fintype R]
    (s : RoundStep n) (cap : ℕ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (survivor : Key) (p : cvqcPrivate2_W × cvqcPrivate2_W) (d : cvqcPrivate2_W)
    (rest : Matrix R R ℂ) (K : Matrix (Qubits n) (cvqcPrivate2_W × (Bool × R)) ℂ) :
    let o := mbqcOriginalHorizontalOpening mode δ survivor p d
    let e := nativeMBQCMeasuredChart R
    let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix e e
    let msg := List.ofFn (phaseBits δ)
    nativeMBQCOriginalDirectHorizontalBranch s cap K a mode δ survivor p d rest =
      if d = nativeMBQCDirectClippedWord cap a+p.1 then answerOperator s msg a * K * old else 0 := by
  intro o e old msg
  let raw := fun _ : Fin 1 => (o.raw.toNat : ZMod 2)
  let Kraw := nativeMBQCDirectRound s cap msg K a
  change (Kraw * old).submatrix (fun y => (raw,y)) id = _
  rw [Matrix.submatrix_mul Kraw old (fun y => (raw,y)) id id Function.bijective_id,Matrix.submatrix_id_id]
  have h : Kraw.submatrix (fun y => (raw,y)) id =
      if d = nativeMBQCDirectClippedWord cap a+p.1 then answerOperator s msg a * K else 0 := by
    ext i j
    change Kraw (raw,i) j = _
    unfold Kraw
    rw [nativeMBQCDirectRound_apply]
    by_cases hd : d = nativeMBQCDirectClippedWord cap a+p.1
    · rw [if_pos hd,if_pos ((cvqcPrivate2_openingRaw_iff a cap mode δ survivor p d).2 hd)]
    · rw [if_neg hd,if_neg (fun h => hd ((cvqcPrivate2_openingRaw_iff a cap mode δ survivor p d).1 h))]
      rfl
  rw [h]
  by_cases hd : d = nativeMBQCDirectClippedWord cap a+p.1
  · simp only [if_pos hd]
  · simp only [if_neg hd,Matrix.zero_mul]

/-- The exact original one-cut plaintext/ciphertext twirl, with the
complete actual raw reply fixed and the next live pad carried unchanged.
The physically compatible private decoded row is determined by the old
measured mask and the actual clipped raw bit. -/
theorem nativeMBQCOriginalFixedRawHorizontal_rows {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (a : Qubits s.outW.length) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (survivor : Key) (rest : Matrix R R ℂ) (G H : Matrix (Qubits n) (cvqcPrivate2_W × (Bool × R)) ℂ)
    (ψ φ : cvqcPrivate2_W × (Bool × R) → ℂ) :
    let pass := nativeMBQCOriginalHorizontalPass mode
    let e := nativeMBQCMeasuredChart R
    let msg := List.ofFn (phaseBits δ)
    let new := padXT survivor.1 survivor.2 ⊗ₖ rest
    let decoded (p : cvqcPrivate2_W × cvqcPrivate2_W) := nativeMBQCDirectClippedWord cap a+p.1
    let old (p : cvqcPrivate2_W × cvqcPrivate2_W) :=
      let o := mbqcOriginalHorizontalOpening mode δ survivor p (decoded p)
      ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix e e
    (Fintype.card (cvqcPrivate2_W × cvqcPrivate2_W) : ℂ)⁻¹ • (∑ p : cvqcPrivate2_W × cvqcPrivate2_W, if pass (decoded p) then
      Matrix.vecMulVec ((answerOperator s msg a * G * old p) *ᵥ ψ)
        (star ((answerOperator s msg a * H * old p) *ᵥ φ)) else 0) =
      ∑ q : cvqcPrivate2_W × cvqcPrivate2_W, ∑ d : cvqcPrivate2_W, if pass d then
        Matrix.vecMulVec
          (nativeMBQCOriginalHorizontalOuter s cap δ G a q *ᵥ (new *ᵥ nativeMBQCOriginalHorizontalClearRow mode ψ q d))
          (star (nativeMBQCOriginalHorizontalOuter s cap δ H a q *ᵥ (new *ᵥ nativeMBQCOriginalHorizontalClearRow mode φ q d)))
        else 0 := by
  intro pass e msg new decoded old
  let branch (K : Matrix (Qubits n) (cvqcPrivate2_W × (Bool × R)) ℂ) (p : cvqcPrivate2_W × cvqcPrivate2_W) (d : cvqcPrivate2_W) :=
    nativeMBQCOriginalDirectHorizontalBranch s cap K a mode δ survivor p d rest
  have hPhysical (p : cvqcPrivate2_W × cvqcPrivate2_W) : (if pass (decoded p) then
      Matrix.vecMulVec ((answerOperator s msg a * G * old p) *ᵥ ψ)
        (star ((answerOperator s msg a * H * old p) *ᵥ φ)) else 0) =
    ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (branch G p d *ᵥ ψ) (star (branch H p d *ᵥ φ)) := by
    have hTerm (d : cvqcPrivate2_W) : Matrix.vecMulVec (branch G p d *ᵥ ψ) (star (branch H p d *ᵥ φ)) =
        if d = decoded p then Matrix.vecMulVec ((answerOperator s msg a * G * old p) *ᵥ ψ)
          (star ((answerOperator s msg a * H * old p) *ᵥ φ)) else 0 := by
      by_cases he : d = decoded p
      · subst d
        simp only [branch,nativeMBQCOriginalDirectHorizontalBranch_raw,decoded,if_pos rfl,msg,old,e,if_true]
      · simp only [branch,nativeMBQCOriginalDirectHorizontalBranch_raw,show ¬ d = nativeMBQCDirectClippedWord cap a+p.1 from he,
          if_false,Matrix.zero_mulVec,star_zero,Matrix.vecMulVec_zero,he]
    simp only [hTerm,Finset.sum_ite_eq',Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [hPhysical]
  have h := nativeMBQCOriginalDirectHorizontal_twirl s cap G H a mode δ survivor rest ψ φ pass
  dsimp only at h
  refine Eq.trans h ?_
  apply Finset.sum_congr rfl
  intro q _
  let g := nativeMBQCOriginalHorizontalOuter s cap δ G a q
  let h := nativeMBQCOriginalHorizontalOuter s cap δ H a q
  let u := nativeMBQCOriginalHorizontalClearRow mode ψ q
  let v := nativeMBQCOriginalHorizontalClearRow mode φ q
  change (g * new) * traceExtracted (Matrix.vecMulVec (decodedCopyVector pass u) (star (decodedCopyVector pass v))) *
    (h * new)ᴴ = _
  rw [← traceExtracted_decodedCopyVector_apply_cross,traceExtracted_decodedCopyVector_cross]
  simp only [← Matrix.mulVec_mulVec,g,h,u,v]

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyCipher


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev cvqcPrivate3_W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

/-- The exact auxiliary reference and the clear graph have the same
original horizontal and vertical positions. -/
theorem mbqcOriginalCopyReferenceWidth (rows cols : ℕ) (S : Type*) (k : ℕ) :
    (mbqcOriginalCopyReferenceLayout rows cols S k).measuredWidth =
      mbqcOriginalCopyMeasuredWidth rows cols k := by
  unfold mbqcOriginalCopyReferenceLayout mbqcOriginalCopyMeasuredWidth
  split <;> simp only [*,NativeMBQCReferenceLayout.measuredWidth]

/-- The public horizontal angle on the original graph. A vertical
operation does not read this coordinate. -/
def mbqcOriginalCopyAngleAt (rows cols : ℕ) (angles : ∀ k, mbqcOriginalCopyPublicAngle rows cols k) (k : ℕ) :
    ZMod 8 :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) =>
    let e : mbqcOriginalCopyPublicAngle rows cols k = ZMod 8 := by
      simp only [mbqcOriginalCopyPublicAngle,h]
    cast e (angles k)
  | _ => 0

/-- The common ciphertext after one actual original full raw reply is
its physical arbitrary-prover coefficient composed with the published
inverse, on the exact chronological physical chart. -/
noncomputable def mbqcOriginalCopyCipherAdvance {n : ℕ} (rows cols : ℕ) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (angles : ∀ k, mbqcOriginalCopyPublicAngle rows cols k) (k : ℕ)
    (s : RoundStep n) (raw : Qubits s.outW.length)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (q : cvqcPrivate3_W rows cols k × cvqcPrivate3_W rows cols k) :
    Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S (k+1)) ℂ :=
  let L := mbqcOriginalCopyReferenceLayout rows cols S k
  let eq : mbqcOriginalCopyMeasuredWidth rows cols k = L.measuredWidth := (mbqcOriginalCopyReferenceWidth rows cols S k).symm
  let reindex := Equiv.cast (congrArg (fun m => NativeMeasuredWord m × NativeMeasuredWord m) eq)
  let U := mbqcOriginalCopyPlacedUndo rows cols S (mbqcOriginalCopyAngleAt rows cols angles) (fun _ => 0) k
  L.directBranch s cap (mbqcOriginalCopyPublicMessage rows cols angles k) G U (L.labelWordEquiv.symm (reindex q)) raw

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawPlaced


set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate4_W := Fin 1 → ZMod 2
private abbrev cvqcPrivate4_At (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

/-- The exact original graph cut, for an actual fixed raw reply and
every surviving original pad entry. This form feeds the chronological
physical recursion with the original live basis at each cut. -/
theorem nativeMBQCOriginalFixedRawHorizontal_placed {n rows cols k r c : ℕ}
    {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (s : RoundStep n) (cap : ℕ) (raw : Qubits s.outW.length) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (key : cvqcPrivate4_At rows cols (k+1) → Key) (aux : Matrix S S ℂ)
    (G H : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ψ φ : MBQCOriginalCopyBasis rows cols S k → ℂ) :
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let E := mbqcOriginalHorizontalInputChart h S
    let F := mbqcOriginalHorizontalOutputChart h S
    let msg := List.ofFn (phaseBits δ)
    let read (p : cvqcPrivate4_W × cvqcPrivate4_W) := nativeMBQCDirectClippedWord cap raw+p.1
    let original (p : cvqcPrivate4_W × cvqcPrivate4_W) := mbqcOriginalPadBank
      ((mbqcOriginalHorizontalKeyCut h mode).symm (key,δ,p,read p)).1 aux
    let pass := nativeMBQCOriginalHorizontalPass mode
    let pad := mbqcOriginalPadBank key aux
    let phys (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) (q : cvqcPrivate4_W × cvqcPrivate4_W) :=
      (nativeMBQCOriginalHorizontalOuter s cap δ (K.submatrix id E.symm) raw q).submatrix id F
    let plain (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (q : cvqcPrivate4_W × cvqcPrivate4_W) (d : cvqcPrivate4_W) :=
      nativeMBQCOriginalHorizontalClearRow mode (u ∘ E.symm) q d ∘ F
    (Fintype.card (cvqcPrivate4_W × cvqcPrivate4_W) : ℂ)⁻¹ • (∑ p : cvqcPrivate4_W × cvqcPrivate4_W, if pass (read p) then
      Matrix.vecMulVec ((answerOperator s msg raw * G * original p) *ᵥ ψ)
        (star ((answerOperator s msg raw * H * original p) *ᵥ φ)) else 0) =
      ∑ q : cvqcPrivate4_W × cvqcPrivate4_W, ∑ d : cvqcPrivate4_W, if pass d then
        Matrix.vecMulVec (phys G q *ᵥ (pad *ᵥ plain ψ q d))
          (star (phys H q *ᵥ (pad *ᵥ plain φ q d))) else 0 := by
  intro R _ E F msg read original pass pad phys plain
  let survivor := key (mbqcOriginalHorizontalRight h)
  let rest : Matrix R R ℂ := mbqcOriginalPadBank (fun i => key i.val) aux
  let nativePad := padXT survivor.1 survivor.2 ⊗ₖ rest
  let pos := nativeMBQCMeasuredChart R
  let oldPad (p : cvqcPrivate4_W × cvqcPrivate4_W) :=
    let o := mbqcOriginalHorizontalOpening mode δ survivor p (read p)
    ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix pos pos
  have hOld (p : cvqcPrivate4_W × cvqcPrivate4_W) : (original p).submatrix E.symm E.symm = oldPad p := by
    let q := ((mbqcOriginalHorizontalKeyCut h mode).symm (key,δ,p,read p)).1
    let o := mbqcOriginalHorizontalOpening mode δ survivor p (read p)
    obtain ⟨hLeft,hRight,_,hOther⟩ := mbqcOriginalHorizontalKeyCut_inverse h mode key δ p (read p)
    change q (mbqcOriginalHorizontalLeft h) = o.left at hLeft
    change mbqcOriginalHorizontalRightKey h q = o.right at hRight
    have hRest : (fun j : {v : cvqcPrivate4_At rows cols (k+1) // v ≠ mbqcOriginalHorizontalRight h} =>
        mbqcOriginalHorizontalSurvivorKeys h q j.val) = (fun i => key i.val) := funext hOther
    have he := mbqcOriginalPadBank_horizontalPair h q aux
    change original p = (((padXT (q (mbqcOriginalHorizontalLeft h)).1 (q (mbqcOriginalHorizontalLeft h)).2 ⊗ₖ
      padXT (mbqcOriginalHorizontalRightKey h q).1 (mbqcOriginalHorizontalRightKey h q).2) ⊗ₖ
      mbqcOriginalPadBank (fun j => mbqcOriginalHorizontalSurvivorKeys h q j.val) aux).submatrix
      (E.trans pos) (E.trans pos)) at he
    rw [hLeft,hRight,hRest] at he
    rw [he]
    ext x y
    simp only [Matrix.submatrix_apply,Equiv.trans_apply,Equiv.apply_symm_apply,oldPad,rest,o]
  have hNext : pad = nativePad.submatrix F F := mbqcOriginalPadBank_focus (mbqcOriginalHorizontalRight h) key aux
  let eval (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) :=
    (answerOperator s msg raw * K).submatrix id E.symm
  have hEval (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) :
      eval K = answerOperator s msg raw * K.submatrix id E.symm := by
    unfold eval
    rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id,Matrix.submatrix_id_id]
  have hInput (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
      (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (p : cvqcPrivate4_W × cvqcPrivate4_W) :
      (answerOperator s msg raw * K * original p) *ᵥ u = (eval K * oldPad p) *ᵥ (u ∘ E.symm) := by
    rw [← hOld]
    exact (mbqcPad_mulVec_pullback E (answerOperator s msg raw * K) (original p) u).symm
  have hRows := nativeMBQCOriginalFixedRawHorizontal_rows s cap raw mode δ survivor rest
    (G.submatrix id E.symm) (H.submatrix id E.symm) (ψ ∘ E.symm) (φ ∘ E.symm)
  have hOut (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
      (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (q : cvqcPrivate4_W × cvqcPrivate4_W) (d : cvqcPrivate4_W) :
      phys K q *ᵥ (pad *ᵥ plain u q d) =
        nativeMBQCOriginalHorizontalOuter s cap δ (K.submatrix id E.symm) raw q *ᵥ
          (nativePad *ᵥ nativeMBQCOriginalHorizontalClearRow mode (u ∘ E.symm) q d) := by
    rw [hNext]
    simp only [phys,plain,Matrix.mulVec_mulVec]
    exact mbqcPad_mulVec_pullback F.symm _ _ _
  simp only [hInput,hEval,hOut]
  exact hRows

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalOuter


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate5_W := Fin 1 → ZMod 2

theorem nativePacketResponsePauli_reindex_column {n width : ℕ} {A B : Type*}
    (s : RoundStep n) (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (G : Matrix (Qubits n) (NativeMeasuredWord width × B) ℂ)
    (a : Qubits s.outW.length) (q : NativeMeasuredWord width × NativeMeasuredWord width) (e : A → B) :
    (nativePacketResponsePauli s select msg G a q).submatrix id e =
      nativePacketResponsePauli s select msg (G.submatrix id (Prod.map id e)) a q := by
  ext i j
  simp only [nativePacketResponsePauli,measuredPauliCoeff,Matrix.submatrix_apply,Matrix.of_apply,Matrix.mul_apply,
    Prod.map_apply,id_eq]

/-- The original horizontal ciphertext coefficient in the common outer
family agrees with the exact fixed-command Pauli response, transported
through the actual before and survivor charts. -/
theorem mbqcOriginalHorizontalOuter_eq_directBranch {n rows cols k r c : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (s : RoundStep n) (cap : ℕ) (δ : ZMod 8)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (a : Qubits s.outW.length) (q : cvqcPrivate5_W × cvqcPrivate5_W) :
    let R0 := MBQCOriginalHorizontalRest h S
    let _ : Fintype R0 := Fintype.ofFinite _
    let eIn := mbqcOriginalHorizontalInputChart h S
    let eOut := mbqcOriginalHorizontalOutputChart h S
    let undo := mbqcOriginalHorizontalPlacedUndo h S δ
    (nativeMBQCOriginalHorizontalOuter s cap δ (G.submatrix id eIn.symm) a q).submatrix id eOut =
      (NativeMBQCReferenceLayout.measured (mbqcOriginalCopyMeasuredEquiv S h).symm).directBranch
        s cap (List.ofFn (MBQCPadWord.phaseBits δ)) G undo q a := by
  intro R0 _ eIn eOut undo
  let physical := nativeMBQCMeasuredChart R0
  let U := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R0 R0 ℂ)).submatrix physical physical
  have hU : undo = U.submatrix eIn eIn := by
    ext i j
    let E := eIn.trans physical
    by_cases hij : (E i).2 = (E j).2 <;> simp only [undo,mbqcOriginalHorizontalPlacedUndo,U,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,Matrix.one_apply,← Equiv.trans_apply,show mbqcOriginalHorizontalInputChart h S = eIn from rfl,
      show nativeMBQCMeasuredChart (MBQCOriginalHorizontalRest h S) = physical from rfl,E,hij,if_true,if_false]
  have hCast (x : cvqcPrivate5_W × MBQCOriginalCopyBasis rows cols S (k+1)) :
      eIn.symm (Prod.map id eOut x) = (mbqcOriginalCopyMeasuredEquiv S h).symm x := by
    have hx := eIn.symm_apply_apply ((mbqcOriginalCopyMeasuredEquiv S h).symm x)
    have hEq : eIn ((mbqcOriginalCopyMeasuredEquiv S h).symm x) = Prod.map id eOut x := by
      change Prod.map id eOut (mbqcOriginalCopyMeasuredEquiv S h ((mbqcOriginalCopyMeasuredEquiv S h).symm x)) = _
      rw [Equiv.apply_symm_apply]
    rwa [hEq] at hx
  have hG : (G.submatrix id eIn.symm * U).submatrix id (Prod.map id eOut) =
      (G * undo).submatrix id (mbqcOriginalCopyMeasuredEquiv S h).symm := by
    rw [← mbqcPad_mul_reindex eIn G U,← hU]
    ext i j
    simp only [Matrix.submatrix_apply,id_eq,hCast]
  let select : Qubits s.outW.length → cvqcPrivate5_W := nativeMBQCDirectClippedWord cap
  let msg := List.ofFn (MBQCPadWord.phaseBits δ)
  change (nativePacketResponsePauli s select msg (G.submatrix id eIn.symm * U) a q).submatrix id eOut =
    nativePacketResponsePauli s select msg ((G * undo).submatrix id (mbqcOriginalCopyMeasuredEquiv S h).symm) a q
  rw [nativePacketResponsePauli_reindex_column,hG]

end QSampVerif

end


