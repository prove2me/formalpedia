-- Prove2me | Definitions.hex_b8.hex_cc.Def_CVQC_GraphState_c29a996ab2
-- name    : CVQC_GraphState_c29a996ab2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:44:07.64156+00:00
-- url     : https://prove2.me/theorems/b8cccf4b-ee9d-5881-b9e9-e2fcd1f81011
-- title:
--   MBQC Original Copy Chronology
-- statement:
--   - **MBQC Original Copy Chronology.** Each original graph cut has the exact accepted pure-state expansion at fixed complete raw reply, public angle, and surviving key table.
--   - **MBQC Original Copy Raw Tape.** An original fresh horizontal mask is one bit. A vertical turn has no private choice.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalCopyChronology](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyChronology.lean), [Lem_QSampVerif_NativeMBQCOriginalCopyRawTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyRawTape.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyChronology.lean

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

import Definitions.hex_16.hex_09.Def_CVQC_GraphState_b509385523
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91
import Definitions.hex_8e.hex_ff.Def_CVQC_GraphState_b549520de2


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyChronology


set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private abbrev cvqcPrivate1_W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev cvqcPrivate1_Pad (rows cols k : ℕ) := cvqcPrivate1_W rows cols k × cvqcPrivate1_W rows cols k
private abbrev cvqcPrivate1_Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key

/-- Each original graph cut has the exact accepted pure-state expansion
at fixed complete raw reply, public angle, and surviving key table. -/
theorem nativeMBQCOriginalCopyStep_average {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (hk : k < (brickworkEdges rows cols).length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (s : RoundStep n) (raw : Qubits s.outW.length) (next : cvqcPrivate1_Keys rows cols (k+1)) (aux : Matrix S S ℂ)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) (ψ : MBQCOriginalCopyBasis rows cols S k → ℂ) :
    let select := mbqcOriginalCopyProjectedRaw rows cols cap k s
    let msg := mbqcOriginalCopyPublicMessage rows cols angles k
    let accept := mbqcOriginalCopyAccept rows cols mode k
    let initial (p : cvqcPrivate1_Pad rows cols k) :=
      (mbqcOriginalCopyInverseKeyStep rows cols mode k (angles k) p (select raw+p.1) next).1
    (Fintype.card (cvqcPrivate1_Pad rows cols k) : ℂ)⁻¹ • (∑ p : cvqcPrivate1_Pad rows cols k, if select raw+p.1 ∈ accept then
      amplitudeDensity (answerOperator s msg raw *ᵥ (G *ᵥ (mbqcOriginalPadBank (initial p) aux *ᵥ ψ))) else 0) =
    ∑ q : cvqcPrivate1_Pad rows cols k, ∑ d ∈ accept,
      amplitudeDensity (mbqcOriginalCopyCipherAdvance rows cols S cap angles k s raw G q *ᵥ
        (mbqcOriginalPadBank next aux *ᵥ mbqcOriginalCopyPlainAdvance rows cols S mode k ψ q d)) := by
  intro select msg accept initial
  have hGet : (brickworkEdges rows cols)[k]? = some (brickworkEdges rows cols)[k] := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k]
  case horizontal r c =>
    have h := hGet.trans (congrArg some he)
    let word := mbqcOriginalCopyHorizontalWord h
    let pair := word.prodCongr word
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let E := mbqcOriginalHorizontalInputChart h S
    let F := mbqcOriginalHorizontalOutputChart h S
    let δ := mbqcOriginalCopyAngleAt rows cols angles k
    let pass := nativeMBQCOriginalHorizontalPass (mode r c)
    have hAccept : accept = Finset.univ.filter (fun d => pass (word d)) := mbqcOriginalCopyAccept_horizontal h mode
    have hRaw (p : cvqcPrivate1_Pad rows cols k) : word (select raw+p.1) = nativeMBQCDirectClippedWord cap raw + (pair p).1 :=
      mbqcOriginalCopyProjectedRaw_add_horizontal h s raw p.1
    have hKey (p : cvqcPrivate1_Pad rows cols k) : initial p = ((mbqcOriginalHorizontalKeyCut h (mode r c)).symm
        (next,δ,pair p,nativeMBQCDirectClippedWord cap raw + (pair p).1)).1 := by
      unfold initial
      rw [mbqcOriginalCopyInverseKeyStep_horizontal h,← hRaw]
      rfl
    have hMsg : msg = List.ofFn (MBQCPadWord.phaseBits δ) := mbqcOriginalCopyPublicMessage_horizontal angles h
    have hPlain (q : cvqcPrivate1_Pad rows cols k) (d : cvqcPrivate1_W rows cols k) :
        mbqcOriginalCopyPlainAdvance rows cols S mode k ψ q d =
          nativeMBQCOriginalHorizontalClearRow (mode r c) (ψ ∘ E.symm) (pair q) (word d) ∘ F :=
      mbqcOriginalCopyPlainAdvance_horizontal h mode ψ q d
    have hCipher (q : cvqcPrivate1_Pad rows cols k) : mbqcOriginalCopyCipherAdvance rows cols S cap angles k s raw G q =
        (nativeMBQCOriginalHorizontalOuter s cap δ (G.submatrix id E.symm) raw (pair q)).submatrix id F :=
      mbqcOriginalCopyCipherAdvance_horizontal h angles s raw G q
    rw [hMsg,hAccept]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.sum_filter,hRaw,hKey,hCipher,hPlain]
    rw [Fintype.card_congr pair]
    let left (p : NativeMeasuredWord 1 × NativeMeasuredWord 1) :=
      let d := nativeMBQCDirectClippedWord cap raw + p.1
      if pass d then amplitudeDensity (answerOperator s (List.ofFn (MBQCPadWord.phaseBits δ)) raw *ᵥ
        (G *ᵥ (mbqcOriginalPadBank ((mbqcOriginalHorizontalKeyCut h (mode r c)).symm (next,δ,p,d)).1 aux *ᵥ ψ))) else 0
    let right (q : NativeMeasuredWord 1 × NativeMeasuredWord 1) (d : NativeMeasuredWord 1) :=
      if pass d then amplitudeDensity ((nativeMBQCOriginalHorizontalOuter s cap δ (G.submatrix id E.symm) raw q).submatrix id F *ᵥ
        (mbqcOriginalPadBank next aux *ᵥ (nativeMBQCOriginalHorizontalClearRow (mode r c) (ψ ∘ E.symm) q d ∘ F))) else 0
    change _ • (∑ p : cvqcPrivate1_Pad rows cols k, left (pair p)) = ∑ q : cvqcPrivate1_Pad rows cols k, ∑ d : cvqcPrivate1_W rows cols k, right (pair q) (word d)
    rw [pair.sum_comp left]
    have hSum (q : cvqcPrivate1_Pad rows cols k) : (∑ d : cvqcPrivate1_W rows cols k, right (pair q) (word d)) = ∑ d, right (pair q) d :=
      word.sum_comp (right (pair q))
    simp only [hSum]
    rw [pair.sum_comp (fun q => ∑ d, right q d)]
    simpa only [left,right,amplitudeDensity,Matrix.mulVec_mulVec,Matrix.mul_assoc] using
      nativeMBQCOriginalFixedRawHorizontal_placed h s cap raw (mode r c) δ next aux G G ψ ψ
  case vertical r c =>
    have h := hGet.trans (congrArg some he)
    have hWidth : mbqcOriginalCopyMeasuredWidth rows cols k = 0 := by
      simp only [mbqcOriginalCopyMeasuredWidth,h]
    let e : cvqcPrivate1_W rows cols k ≃ NativeMeasuredWord 0 := Equiv.cast (congrArg NativeMeasuredWord hWidth)
    let _ : Subsingleton (cvqcPrivate1_W rows cols k) := e.injective.subsingleton
    let _ : Unique (cvqcPrivate1_W rows cols k) := uniqueOfSubsingleton 0
    let _ : Unique (cvqcPrivate1_Pad rows cols k) := uniqueOfSubsingleton (0,0)
    let old := (mbqcOriginalVerticalKeyCut h).symm next
    have hKey (p : cvqcPrivate1_Pad rows cols k) : initial p = old := mbqcOriginalCopyInverseKeyStep_vertical h mode (angles k) p _ next
    have hAccept : accept = Finset.univ := mbqcOriginalCopyAccept_vertical h mode
    have hMsg : msg = [] := mbqcOriginalCopyPublicMessage_vertical angles h
    rw [hAccept,hMsg]
    simp only [Finset.mem_univ,if_true,Fintype.sum_unique,Fintype.card_unique,Nat.cast_one,inv_one,one_smul,
      hKey,mbqcOriginalCopyCipherAdvance_vertical h,mbqcOriginalCopyPlainAdvance_vertical h]
    have hStep := nativeMBQCOriginalFixedRawVertical h s raw old aux G G ψ ψ
    simpa only [old,Equiv.apply_symm_apply,amplitudeDensity,Matrix.mulVec_mulVec,Matrix.mul_assoc] using hStep

/-- All literal graph responses compose with the carried original live
keys, public inverses and clear branch. Future pad choices remain fixed
through each native response, including its full raw reply. -/
theorem nativeMBQCOriginalCopySuffix_density {n rows cols : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (finish : ∀ j, cvqcPrivate1_Keys rows cols j) (aux : Matrix S S ℂ) (k h : ℕ) (hk : k+h ≤ (brickworkEdges rows cols).length)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) (ψ : MBQCOriginalCopyBasis rows cols S k → ℂ) :
    let m := mbqcOriginalCopyMeasuredWidth rows cols
    let msg := mbqcOriginalCopyPublicMessage rows cols angles
    let select j := mbqcOriginalCopyProjectedRaw rows cols cap j (step j)
    let accept := mbqcOriginalCopyAccept rows cols mode
    let cipher j (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S j) ℂ)
        (_ : MBQCOriginalCopyBasis rows cols S j → ℂ) :=
      mbqcOriginalCopyCipherAdvance rows cols S cap angles j (step j) (raw j) K
    let plain := mbqcOriginalCopyPlainAdvance rows cols S mode
    let seed (j l : ℕ) (t : FutureUseMasks m j l) (u : MBQCOriginalCopyBasis rows cols S j → ℂ) :=
      mbqcOriginalPadBank (mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angles finish j l t) aux *ᵥ u
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ • (∑ tape : FutureUseMasks m k h,
      nativePacketPhysicalSuffix m step msg raw select accept k h tape (amplitudeDensity (G *ᵥ seed k h tape ψ))) =
    nativeFourFramedSuffix m accept cipher plain (fun j => seed j 0 ()) k h G ψ := by
  intro m msg select accept cipher plain seed
  apply nativeFourFramedSuffix_eq_original m step msg raw select accept cipher plain seed (brickworkEdges rows cols).length _ k h hk G ψ
  intro j l hj tail K u
  exact nativeMBQCOriginalCopyStep_average cap (by omega) mode angles (step j) (raw j)
    (mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angles finish (j+1) l tail) aux K u

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyRawTape


set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 9400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical

private abbrev cvqcPrivate2_Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key
private abbrev cvqcPrivate2_Angle := mbqcOriginalCopyPublicAngle
private abbrev cvqcPrivate2_W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev cvqcPrivate2_Pad (rows cols k : ℕ) := cvqcPrivate2_W rows cols k × cvqcPrivate2_W rows cols k

/-- An original fresh horizontal mask is one bit. A vertical turn
has no private choice. -/
def mbqcOriginalCopyFreshMask (rows cols k : ℕ) : Type :=
  match (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) => Bool
  | _ => Unit

noncomputable instance mbqcOriginalCopyFreshMask_fintype (rows cols k : ℕ) :
    Fintype (mbqcOriginalCopyFreshMask rows cols k) := by
  unfold mbqcOriginalCopyFreshMask
  split <;> infer_instance

noncomputable instance mbqcOriginalCopyPublicAngle_fintype (rows cols k : ℕ) :
    Fintype (mbqcOriginalCopyPublicAngle rows cols k) := by
  unfold mbqcOriginalCopyPublicAngle
  split <;> infer_instance

private theorem cvqcPrivate2_width_vertical {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) : mbqcOriginalCopyMeasuredWidth rows cols k = 0 := by
  simp only [mbqcOriginalCopyMeasuredWidth,h]

private noncomputable def cvqcPrivate2_fixedRoundHorizontal {n rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (cap : ℕ)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length) :
    (cvqcPrivate2_Keys rows cols k × mbqcOriginalCopyFreshMask rows cols k) ≃ cvqcPrivate2_Keys rows cols (k+1) × cvqcPrivate2_Angle rows cols k × cvqcPrivate2_Pad rows cols k :=
  let mask : mbqcOriginalCopyFreshMask rows cols k ≃ Bool := Equiv.cast (by simp only [mbqcOriginalCopyFreshMask,h])
  let angle : cvqcPrivate2_Angle rows cols k ≃ ZMod 8 := Equiv.cast (by simp only [cvqcPrivate2_Angle,mbqcOriginalCopyPublicAngle,h])
  let word := mbqcOriginalCopyHorizontalWord h
  ((Equiv.refl _).prodCongr mask).trans ((mbqcOriginalHorizontalFixedRawKeyCut h (mode r c) (nativeMBQCClippedFirst cap raw)).trans
    ((Equiv.refl _).prodCongr (angle.symm.prodCongr (word.prodCongr word).symm)))

private noncomputable def cvqcPrivate2_fixedRoundVertical {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    (cvqcPrivate2_Keys rows cols k × mbqcOriginalCopyFreshMask rows cols k) ≃ cvqcPrivate2_Keys rows cols (k+1) × cvqcPrivate2_Angle rows cols k × cvqcPrivate2_Pad rows cols k :=
  let mask : mbqcOriginalCopyFreshMask rows cols k ≃ Unit := Equiv.cast (by simp only [mbqcOriginalCopyFreshMask,h])
  let angle : cvqcPrivate2_Angle rows cols k ≃ Unit := Equiv.cast (by simp only [cvqcPrivate2_Angle,mbqcOriginalCopyPublicAngle,h])
  let e : cvqcPrivate2_W rows cols k ≃ NativeMeasuredWord 0 := Equiv.cast (congrArg NativeMeasuredWord (cvqcPrivate2_width_vertical h))
  let _ : Subsingleton (cvqcPrivate2_W rows cols k) := e.injective.subsingleton
  let _ : Unique (Unit × cvqcPrivate2_Pad rows cols k) := uniqueOfSubsingleton ((),0,0)
  (mbqcOriginalVerticalKeyCut h).prodCongr (mask.trans (Equiv.ofUnique Unit (Unit × cvqcPrivate2_Pad rows cols k) |>.trans
    (angle.symm.prodCongr (Equiv.refl _))))

/-- This is the original preparation key cut restricted to the actual
complete raw reply. It has no independent simulated raw bit. -/
noncomputable def mbqcOriginalCopyFixedRawKeyStep {n rows cols k : ℕ} (hk : k < (brickworkEdges rows cols).length)
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length) :
    (cvqcPrivate2_Keys rows cols k × mbqcOriginalCopyFreshMask rows cols k) ≃ cvqcPrivate2_Keys rows cols (k+1) × cvqcPrivate2_Angle rows cols k × cvqcPrivate2_Pad rows cols k :=
  match h : (brickworkEdges rows cols)[k] with
  | .horizontal _ _ => cvqcPrivate2_fixedRoundHorizontal ((List.getElem?_eq_getElem hk).trans (congrArg some h)) cap mode s raw
  | .vertical _ _ => cvqcPrivate2_fixedRoundVertical ((List.getElem?_eq_getElem hk).trans (congrArg some h))

private theorem cvqcPrivate2_fixedRawKeyStep_horizontal {n rows cols k r c : ℕ} (hk : k < (brickworkEdges rows cols).length)
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length) :
    mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw = cvqcPrivate2_fixedRoundHorizontal h cap mode s raw := by
  have hAt := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h)
  unfold mbqcOriginalCopyFixedRawKeyStep
  split
  · rename_i hH
    have he := hAt.symm.trans hH
    simp only [BrickworkEdge.horizontal.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl
  · rename_i hV
    cases hAt.symm.trans hV

private theorem cvqcPrivate2_fixedRawKeyStep_vertical {n rows cols k r c : ℕ} (hk : k < (brickworkEdges rows cols).length)
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length) :
    mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw = cvqcPrivate2_fixedRoundVertical h := by
  have hAt := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h)
  unfold mbqcOriginalCopyFixedRawKeyStep
  split
  · rename_i hH
    cases hAt.symm.trans hH
  · rename_i hV
    have he := hAt.symm.trans hV
    simp only [BrickworkEdge.vertical.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl

/-- At a real original horizontal clock, the full fixed-raw key
fiber uses exactly its original new table and published phase. -/
theorem mbqcOriginalCopyFixedRawKeyStep_horizontal_values {n rows cols k r c : ℕ}
    (hk : k < (brickworkEdges rows cols).length) (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (old : cvqcPrivate2_Keys rows cols k) (mask : mbqcOriginalCopyFreshMask rows cols k) :
    let v := mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw (old,mask)
    let e : mbqcOriginalCopyFreshMask rows cols k ≃ Bool := Equiv.cast (by simp only [mbqcOriginalCopyFreshMask,h])
    let a : cvqcPrivate2_Angle rows cols k ≃ ZMod 8 := Equiv.cast (by simp only [cvqcPrivate2_Angle,mbqcOriginalCopyPublicAngle,h])
    let t := mbqcOriginalHorizontalFixedRawKeyCut h (mode r c) (nativeMBQCClippedFirst cap raw) (old,e mask)
    (v.1,a v.2.1) = (t.1,t.2.1) := by
  intro v e a t
  unfold v
  rw [cvqcPrivate2_fixedRawKeyStep_horizontal hk h]
  change (t.1,a (a.symm t.2.1)) = _
  rw [Equiv.apply_symm_apply]

/-- The two consumed measured pad coordinates of the original
fixed-raw fiber are preserved by its one-bit width transport. -/
theorem mbqcOriginalCopyFixedRawKeyStep_horizontal_pad {n rows cols k r c : ℕ}
    (hk : k < (brickworkEdges rows cols).length) (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (old : cvqcPrivate2_Keys rows cols k) (mask : mbqcOriginalCopyFreshMask rows cols k) :
    let v := mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw (old,mask)
    let e : mbqcOriginalCopyFreshMask rows cols k ≃ Bool := Equiv.cast (by simp only [mbqcOriginalCopyFreshMask,h])
    let t := mbqcOriginalHorizontalFixedRawKeyCut h (mode r c) (nativeMBQCClippedFirst cap raw) (old,e mask)
    let W := mbqcOriginalCopyHorizontalWord h
    (W v.2.2.1,W v.2.2.2) = t.2.2 := by
  intro v e t W
  unfold v
  rw [cvqcPrivate2_fixedRawKeyStep_horizontal hk h]
  change (W (W.symm t.2.2.1),W (W.symm t.2.2.2)) = t.2.2
  simp only [Equiv.apply_symm_apply,Prod.eta]

/-- The zero-mask vertical fiber is the original CZ rekey on the
retained chart, with no hidden measurement outcome. -/
theorem mbqcOriginalCopyFixedRawKeyStep_vertical_key {n rows cols k r c : ℕ}
    (hk : k < (brickworkEdges rows cols).length) (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (old : cvqcPrivate2_Keys rows cols k) (mask : mbqcOriginalCopyFreshMask rows cols k) :
    (mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw (old,mask)).1 = mbqcOriginalVerticalKeyCut h old := by
  rw [cvqcPrivate2_fixedRawKeyStep_vertical hk h]
  rfl

/-- The fixed-raw reindexing and the backwards graph evaluator recover
exactly the same original live key table at each cut. -/
theorem mbqcOriginalCopyFixedRawKeyStep_inverse {n rows cols k : ℕ} (hk : k < (brickworkEdges rows cols).length)
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, cvqcPrivate2_Angle rows cols j)
    (s : RoundStep n) (raw : Qubits s.outW.length) (next : cvqcPrivate2_Keys rows cols (k+1)) (p : cvqcPrivate2_Pad rows cols k) :
    ((mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw).symm (next,angles k,p)).1 =
      (mbqcOriginalCopyInverseKeyStep rows cols mode k (angles k) p (mbqcOriginalCopyProjectedRaw rows cols cap k s raw+p.1) next).1 := by
  have hGet : (brickworkEdges rows cols)[k]? = some (brickworkEdges rows cols)[k] := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k]
  case vertical r c =>
    have h := hGet.trans (congrArg some he)
    rw [cvqcPrivate2_fixedRawKeyStep_vertical hk h,mbqcOriginalCopyInverseKeyStep_vertical h]
    rfl
  case horizontal r c =>
    have h := hGet.trans (congrArg some he)
    rw [cvqcPrivate2_fixedRawKeyStep_horizontal hk h,mbqcOriginalCopyInverseKeyStep_horizontal h,mbqcOriginalCopyProjectedRaw_add_horizontal h]
    let angle : cvqcPrivate2_Angle rows cols k ≃ ZMod 8 := Equiv.cast (by simp only [cvqcPrivate2_Angle,mbqcOriginalCopyPublicAngle,h])
    let word := mbqcOriginalCopyHorizontalWord h
    have hδ : angle (angles k) = mbqcOriginalCopyAngleAt rows cols angles k := by
      rw [mbqcOriginalCopyAngleAt.eq_1]
      split
      · rfl
      · rename_i hNo
        exact (hNo r c h).elim
    rw [← hδ]
    exact mbqcOriginalHorizontalFixedRawKeyCut_native (cap := cap) h (mode r c) raw next (angle (angles k)) (word p.1,word p.2)

end QSampVerif

end


