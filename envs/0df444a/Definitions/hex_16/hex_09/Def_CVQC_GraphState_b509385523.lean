-- Prove2me | Definitions.hex_16.hex_09.Def_CVQC_GraphState_b509385523
-- name    : CVQC_GraphState_b509385523
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:36:51.268878+00:00
-- url     : https://prove2.me/theorems/16096cad-4a9d-5309-b7ee-c568e5602c47
-- title:
--   Native graph-copy steps on horizontal and vertical edges
-- statement:
--   These results identify the public messages, projected replies, and ciphertext actions for horizontal and vertical steps of each original graph-state copy. They connect the inverse key updates and plaintext evolution to the corresponding recorded acceptance tests.
--
--   [NativeMBQCOriginalCopyStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyStep.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyStep.lean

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

import Definitions.hex_59.hex_28.Def_CVQC_GraphState_c30afbbd14
import Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d



set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

private theorem measured_horizontal {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    mbqcOriginalCopyMeasuredWidth rows cols k = 1 := by
  simp only [mbqcOriginalCopyMeasuredWidth,h]

private theorem measuredCast_add {m n : ℕ} (h : m = n) (a b : NativeMeasuredWord m) :
    Equiv.cast (congrArg NativeMeasuredWord h) (a+b) =
      Equiv.cast (congrArg NativeMeasuredWord h) a + Equiv.cast (congrArg NativeMeasuredWord h) b := by
  subst n
  rfl

theorem mbqcOriginalCopyProjectedRaw_horizontal {n rows cols cap k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (s : RoundStep n) (raw : Qubits s.outW.length) :
    mbqcOriginalCopyHorizontalWord h (mbqcOriginalCopyProjectedRaw rows cols cap k s raw) = nativeMBQCDirectClippedWord cap raw := by
  rw [mbqcOriginalCopyProjectedRaw.eq_1]
  simp only [id_eq]
  split
  · exact Equiv.apply_symm_apply (mbqcOriginalCopyHorizontalWord h) _
  all_goals
    rename_i he
    have hc := h.symm.trans he
    cases hc

theorem mbqcOriginalCopyProjectedRaw_add_horizontal {n rows cols cap k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (s : RoundStep n) (raw : Qubits s.outW.length) (pad : W rows cols k) :
    mbqcOriginalCopyHorizontalWord h (mbqcOriginalCopyProjectedRaw rows cols cap k s raw + pad) =
      nativeMBQCDirectClippedWord cap raw + mbqcOriginalCopyHorizontalWord h pad := by
  have he := measuredCast_add (measured_horizontal h) (mbqcOriginalCopyProjectedRaw rows cols cap k s raw) pad
  change mbqcOriginalCopyHorizontalWord h _ = mbqcOriginalCopyHorizontalWord h _ + mbqcOriginalCopyHorizontalWord h pad at he
  rw [he,mbqcOriginalCopyProjectedRaw_horizontal h]

private theorem layout_vertical {rows cols k r c : ℕ} (S : Type*)
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalCopyReferenceLayout rows cols S k = .raw (mbqcOriginalCopyVerticalEquiv S h) := by
  unfold mbqcOriginalCopyReferenceLayout
  split
  · rename_i he
    cases h.symm.trans he
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.vertical.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  · rename_i he
    cases h.symm.trans he

private theorem layout_horizontal {rows cols k r c : ℕ} (S : Type*)
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    mbqcOriginalCopyReferenceLayout rows cols S k = .measured (mbqcOriginalCopyMeasuredEquiv S h).symm := by
  unfold mbqcOriginalCopyReferenceLayout
  split
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.horizontal.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  all_goals
    rename_i he
    cases h.symm.trans he

private theorem undo_vertical {rows cols k r c : ℕ} (S : Type*) [DecidableEq S]
    (angle : ℕ → ZMod 8) (corr : Fin rows → ZMod 4)
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalCopyPlacedUndo rows cols S angle corr k = mbqcOriginalVerticalPlacedUndo h S := by
  unfold mbqcOriginalCopyPlacedUndo
  split
  · rename_i he
    cases h.symm.trans he
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.vertical.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  · rename_i he
    cases h.symm.trans he

private theorem undo_horizontal {rows cols k r c : ℕ} (S : Type*) [DecidableEq S]
    (angle : ℕ → ZMod 8) (corr : Fin rows → ZMod 4)
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    mbqcOriginalCopyPlacedUndo rows cols S angle corr k = mbqcOriginalHorizontalPlacedUndo h S (angle k) := by
  unfold mbqcOriginalCopyPlacedUndo
  split
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.horizontal.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  all_goals
    rename_i he
    cases h.symm.trans he

theorem mbqcOriginalCopyPublicMessage_vertical {rows cols k r c : ℕ} (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalCopyPublicMessage rows cols angles k = [] := by
  unfold mbqcOriginalCopyPublicMessage
  split <;> simp_all

theorem mbqcOriginalCopyPublicMessage_horizontal {rows cols k r c : ℕ} (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    mbqcOriginalCopyPublicMessage rows cols angles k = List.ofFn (phaseBits (mbqcOriginalCopyAngleAt rows cols angles k)) := by
  unfold mbqcOriginalCopyPublicMessage mbqcOriginalCopyAngleAt
  split <;> simp_all

private theorem directBranch_transport {n m : ℕ} {A B : Type*} [Fintype A]
    (L L' : NativeMBQCReferenceLayout A B) (h : L = L') (w : m = L.measuredWidth) (w' : m = L'.measuredWidth)
    (s : RoundStep n) (cap : ℕ) (msg : Str) (G : Matrix (Qubits n) A ℂ) (U : Matrix A A ℂ)
    (q : NativeMeasuredWord m × NativeMeasuredWord m) (raw : Qubits s.outW.length) :
    L.directBranch s cap msg G U (L.labelWordEquiv.symm (Equiv.cast (congrArg
      (fun j => NativeMeasuredWord j × NativeMeasuredWord j) w) q)) raw =
      L'.directBranch s cap msg G U (L'.labelWordEquiv.symm (Equiv.cast (congrArg
        (fun j => NativeMeasuredWord j × NativeMeasuredWord j) w') q)) raw := by
  subst L'
  rfl

private theorem measuredCast_pair {m m' : ℕ} (e : m = m') (q : NativeMeasuredWord m × NativeMeasuredWord m) :
    Equiv.cast (congrArg (fun j => NativeMeasuredWord j × NativeMeasuredWord j) e) q =
      (Equiv.cast (congrArg NativeMeasuredWord e) q.1,Equiv.cast (congrArg NativeMeasuredWord e) q.2) := by
  subst m'
  rfl

theorem mbqcOriginalCopyCipherAdvance_vertical {n rows cols cap k r c : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j) (s : RoundStep n) (raw : Qubits s.outW.length)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) (q : W rows cols k × W rows cols k) :
    mbqcOriginalCopyCipherAdvance rows cols S cap angles k s raw G q =
      answerOperator s [] raw * (G * mbqcOriginalVerticalPlacedUndo h S).submatrix id (mbqcOriginalCopyVerticalEquiv S h) := by
  unfold mbqcOriginalCopyCipherAdvance
  rw [mbqcOriginalCopyPublicMessage_vertical angles h,undo_vertical S _ _ h]
  exact directBranch_transport _ _ (layout_vertical S h) (mbqcOriginalCopyReferenceWidth rows cols S k).symm
    (show mbqcOriginalCopyMeasuredWidth rows cols k = 0 by simp only [mbqcOriginalCopyMeasuredWidth,h])
    s cap [] G _ q raw

theorem mbqcOriginalCopyCipherAdvance_horizontal {n rows cols cap k r c : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j) (s : RoundStep n) (raw : Qubits s.outW.length)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) (q : W rows cols k × W rows cols k) :
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let E := mbqcOriginalHorizontalInputChart h S
    let F := mbqcOriginalHorizontalOutputChart h S
    mbqcOriginalCopyCipherAdvance rows cols S cap angles k s raw G q =
      (nativeMBQCOriginalHorizontalOuter s cap (mbqcOriginalCopyAngleAt rows cols angles k)
        (G.submatrix id E.symm) raw ((mbqcOriginalCopyHorizontalWord h) q.1,(mbqcOriginalCopyHorizontalWord h) q.2)).submatrix id F := by
  intro R _ E F
  rw [mbqcOriginalHorizontalOuter_eq_directBranch h]
  unfold mbqcOriginalCopyCipherAdvance
  rw [mbqcOriginalCopyPublicMessage_horizontal angles h,undo_horizontal S _ _ h]
  rw [directBranch_transport _ _ (layout_horizontal S h) (mbqcOriginalCopyReferenceWidth rows cols S k).symm
    (measured_horizontal h)]
  unfold mbqcOriginalCopyHorizontalWord
  exact congrArg (fun a => (NativeMBQCReferenceLayout.measured (mbqcOriginalCopyMeasuredEquiv S h).symm).directBranch
    s cap (List.ofFn (phaseBits (mbqcOriginalCopyAngleAt rows cols angles k))) G
    (mbqcOriginalHorizontalPlacedUndo h S (mbqcOriginalCopyAngleAt rows cols angles k)) a raw)
    (measuredCast_pair (measured_horizontal h) q)

private abbrev Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key

private theorem castEquiv_symm {A A' B B' : Type} (eA : A' = A) (eB : B' = B)
    (f : A ≃ B) (y : B') :
    ((congrArg₂ (fun X Y => X ≃ Y) eA eB).mpr f).symm y = eA.mpr (f.symm (eB.mp y)) := by
  subst A'
  subst B'
  rfl

private theorem castProd {A A' B B' : Type} (eA : A = A') (eB : B = B') (x : A) (y : B) :
    (congrArg₂ (fun X Y => X × Y) eA eB).mp (x,y) = (eA.mp x,eB.mp y) := by
  subst A'
  subst B'
  rfl

private theorem castProd_keep {A B B' : Type} (e : B' = B) (x : A × B) :
    ((congrArg (fun X => A × X) e).mpr x).1 = x.1 := by
  subst B'
  rfl

private theorem castRefl_symm {A B : Type} (e : A = B) (y : B) :
    e.mp (e.mpr ((Equiv.refl B).symm y)) = y := by
  subst A
  rfl

theorem mbqcOriginalCopyInverseKeyStep_horizontal {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) (next : Keys rows cols (k+1)) :
    (mbqcOriginalCopyInverseKeyStep rows cols mode k (angles k) q d next).1 =
      ((mbqcOriginalHorizontalKeyCut h (mode r c)).symm (next,mbqcOriginalCopyAngleAt rows cols angles k,
        ((mbqcOriginalCopyHorizontalWord h) q.1,(mbqcOriginalCopyHorizontalWord h) q.2),(mbqcOriginalCopyHorizontalWord h) d)).1 := by
  unfold mbqcOriginalCopyInverseKeyStep
  rw [mbqcOriginalCopyKeyStep.eq_1,mbqcOriginalCopyRefinementSplit.eq_1,mbqcOriginalCopyAngleAt.eq_1]
  split
  · split
    · rename_i r' c' he row' col' heAngle
      have hc := h.symm.trans he
      simp only [Option.some.injEq,BrickworkEdge.horizontal.injEq] at hc
      obtain ⟨rfl,rfl⟩ := hc
      let a : mbqcOriginalCopyOpening rows cols k = (Bool × Bool) := by
        simp only [mbqcOriginalCopyOpening,h]
      let b : mbqcOriginalCopyRefinement rows cols k = (ZMod 8 × (NativeMeasuredWord 1 × NativeMeasuredWord 1) × NativeMeasuredWord 1) := by
        simp only [mbqcOriginalCopyRefinement,h]
      let e : mbqcOriginalCopyPublicAngle rows cols k = ZMod 8 := by
        simp only [mbqcOriginalCopyPublicAngle,h]
      let w := congrArg NativeMeasuredWord (measured_horizontal h)
      let p := congrArg (fun j => NativeMeasuredWord j × NativeMeasuredWord j) (measured_horizontal h)
      let t := congrArg₂ (fun X Y => X × Y) e (congrArg₂ (fun X Y => X × Y) p w)
      rw [castEquiv_symm (congrArg (fun T => Keys rows cols k × T) a) (congrArg (fun T => Keys rows cols (k+1) × T) b)]
      rw [castProd_keep a,castProd rfl b,castEquiv_symm b t]
      rw [castRefl_symm b]
      change ((mbqcOriginalHorizontalKeyCut h (mode r c)).symm (next,t.mp (angles k,q,d))).1 = _
      rw [castProd e (congrArg₂ (fun X Y => X × Y) p w),castProd p w]
      change ((mbqcOriginalHorizontalKeyCut h (mode r c)).symm (next,e.mp (angles k),
        Equiv.cast p q,Equiv.cast w d)).1 = _
      rw [measuredCast_pair (measured_horizontal h)]
      rfl
    · rename_i he
      exact (he r c h).elim
  all_goals
    rename_i he
    cases h.symm.trans he

theorem mbqcOriginalCopyInverseKeyStep_vertical {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angle : mbqcOriginalCopyPublicAngle rows cols k)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) (next : Keys rows cols (k+1)) :
    (mbqcOriginalCopyInverseKeyStep rows cols mode k angle q d next).1 = (mbqcOriginalVerticalKeyCut h).symm next := by
  unfold mbqcOriginalCopyInverseKeyStep
  rw [mbqcOriginalCopyKeyStep.eq_1,mbqcOriginalCopyRefinementSplit.eq_1]
  split
  · rename_i he
    cases h.symm.trans he
  · rename_i r' c' he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.vertical.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    let a : mbqcOriginalCopyOpening rows cols k = Unit := by
      simp only [mbqcOriginalCopyOpening,h]
    let b : mbqcOriginalCopyRefinement rows cols k = Unit := by
      simp only [mbqcOriginalCopyRefinement,h]
    rw [castEquiv_symm (congrArg (fun T => Keys rows cols k × T) a) (congrArg (fun T => Keys rows cols (k+1) × T) b)]
    rw [castProd_keep a,castProd rfl b]
    rfl
  · rename_i he
    cases h.symm.trans he

theorem mbqcOriginalCopyPlainAdvance_horizontal {rows cols k r c : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (mode : ℕ → ℕ → MBQCHorizontalMode) (ψ : MBQCOriginalCopyBasis rows cols S k → ℂ)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) :
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let word := mbqcOriginalCopyHorizontalWord h
    mbqcOriginalCopyPlainAdvance rows cols S mode k ψ q d =
      nativeMBQCOriginalHorizontalClearRow (mode r c) (ψ ∘ (mbqcOriginalHorizontalInputChart h S).symm)
        (word q.1,word q.2) (word d) ∘ mbqcOriginalHorizontalOutputChart h S := by
  intro R _ word
  rw [mbqcOriginalCopyPlainAdvance.eq_1]
  split
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.horizontal.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  all_goals
    rename_i he
    cases h.symm.trans he

theorem mbqcOriginalCopyPlainAdvance_vertical {rows cols k r c : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (mode : ℕ → ℕ → MBQCHorizontalMode) (ψ : MBQCOriginalCopyBasis rows cols S k → ℂ)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) :
    mbqcOriginalCopyPlainAdvance rows cols S mode k ψ q d =
      (mbqcOriginalVerticalPlacedUndo h S *ᵥ ψ) ∘ mbqcOriginalCopyVerticalEquiv S h := by
  rw [mbqcOriginalCopyPlainAdvance.eq_1]
  split
  · rename_i he
    cases h.symm.trans he
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.vertical.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  · rename_i he
    cases h.symm.trans he

theorem mbqcOriginalCopyAccept_horizontal {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : ℕ → ℕ → MBQCHorizontalMode) :
    mbqcOriginalCopyAccept rows cols mode k =
      Finset.univ.filter (fun d => nativeMBQCOriginalHorizontalPass (mode r c) ((mbqcOriginalCopyHorizontalWord h) d)) := by
  rw [mbqcOriginalCopyAccept.eq_1]
  split
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.horizontal.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  all_goals
    rename_i he
    cases h.symm.trans he

theorem mbqcOriginalCopyAccept_vertical {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (mode : ℕ → ℕ → MBQCHorizontalMode) :
    mbqcOriginalCopyAccept rows cols mode k = Finset.univ := by
  rw [mbqcOriginalCopyAccept.eq_1]
  split
  · rename_i he
    cases h.symm.trans he
  · rfl
  · rename_i he
    cases h.symm.trans he

end QSampVerif


