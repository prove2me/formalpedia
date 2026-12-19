-- Prove2me | Definitions.hex_8e.hex_ff.Def_CVQC_GraphState_b549520de2
-- name    : CVQC_GraphState_b549520de2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:07:41.257814+00:00
-- url     : https://prove2.me/theorems/8eff93d7-cfd3-51d3-84eb-8fc8f486e912
-- title:
--   MBQC Original Fixed Raw Keys
-- statement:
--   - **MBQC Original Fixed Raw Keys.** A horizontal turn with fixed actual raw bit uses exactly the old pad and fresh mask ensemble. The same ensemble can be indexed by all surviving keys, its public angle and the consumed two-bit Pauli pad.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalFixedRawKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalFixedRawKeys.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalFixedRawKeys.lean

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
import Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d



set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8800

namespace QSampVerif

open QAlgorithms NativeFixedTranscript MBQCPadWord
open scoped Classical

private abbrev W := Fin 1 → ZMod 2
private abbrev Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key

private def bitWord (b : Bool) : W := fun _ => (b.toNat : ZMod 2)

private theorem bitWord_injective : Function.Injective bitWord := by
  intro a b he
  have h0 := congrFun he 0
  cases a <;> cases b
  · rfl
  · exact ((by decide : bitWord false 0 ≠ bitWord true 0) h0).elim
  · exact ((by decide : bitWord true 0 ≠ bitWord false 0) h0).elim
  · rfl

private theorem add_cancel_bit (d p : W) : (d+p)+p = d := by
  have h : ∀ a b : ZMod 2, (a+b)+b = a := by decide
  funext i
  exact h (d i) (p i)

private theorem horizontalOldRaw {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode)
    (next : Keys rows cols (k+1)) (δ : ZMod 8) (p : W × W) (d : W) :
    bitWord ((mbqcOriginalHorizontalKeyCut h mode).symm (next,δ,p,d)).2.2 = d+p.1 := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact (mbqcOriginalHorizontalKeyCut_replay h mode next δ p d).2.1

/-- A horizontal turn with fixed actual raw bit uses exactly the old
pad and fresh mask ensemble. The same ensemble can be indexed by all
surviving keys, its public angle and the consumed two-bit Pauli pad. -/
noncomputable def mbqcOriginalHorizontalFixedRawKeyCut {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode) (b : Bool) :
    (Keys rows cols k × Bool) ≃ Keys rows cols (k+1) × ZMod 8 × (W × W) :=
  let e := mbqcOriginalHorizontalKeyCut h mode
  { toFun := fun ⟨old,s⟩ => let v := e (old,s,b); (v.1,v.2.1,v.2.2.1)
    invFun := fun ⟨next,δ,p⟩ => let x := e.symm (next,δ,p,bitWord b+p.1); (x.1,x.2.1)
    left_inv := by
      rintro ⟨old,s⟩
      dsimp only
      let v := e (old,s,b)
      have hRaw := horizontalOldRaw h mode v.1 v.2.1 v.2.2.1 v.2.2.2
      change bitWord (e.symm v).2.2 = v.2.2.2 + v.2.2.1.1 at hRaw
      have he : e.symm v = (old,s,b) := e.symm_apply_apply _
      rw [he] at hRaw
      have hd : bitWord b + v.2.2.1.1 = v.2.2.2 := by
        rw [show bitWord b = v.2.2.2+v.2.2.1.1 from hRaw,add_cancel_bit]
      change ((e.symm (v.1,v.2.1,v.2.2.1,bitWord b+v.2.2.1.1)).1,
        (e.symm (v.1,v.2.1,v.2.2.1,bitWord b+v.2.2.1.1)).2.1) = (old,s)
      rw [hd]
      exact congrArg (fun x => (x.1,x.2.1)) he
    right_inv := by
      rintro ⟨next,δ,p⟩
      let v := (next,δ,p,bitWord b+p.1)
      let x := e.symm v
      have hRaw := horizontalOldRaw h mode next δ p (bitWord b+p.1)
      change bitWord x.2.2 = (bitWord b+p.1)+p.1 at hRaw
      rw [add_cancel_bit] at hRaw
      have he : (x.1,x.2.1,b) = x := Prod.ext rfl (Prod.ext rfl (bitWord_injective hRaw).symm)
      change ((e (x.1,x.2.1,b)).1,(e (x.1,x.2.1,b)).2.1,(e (x.1,x.2.1,b)).2.2.1) = (next,δ,p)
      rw [he]
      exact congrArg (fun y => (y.1,y.2.1,y.2.2.1)) (e.apply_symm_apply v) }

/-- The fixed-raw inverse of the original pad reindexing is the same
local key reconstruction used by the chronological ciphertext expansion. -/
theorem mbqcOriginalHorizontalFixedRawKeyCut_native {n rows cols k r c cap : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode)
    (raw : Qubits n) (next : Keys rows cols (k+1)) (δ : ZMod 8) (p : W × W) :
    ((mbqcOriginalHorizontalFixedRawKeyCut h mode (nativeMBQCClippedFirst cap raw)).symm (next,δ,p)).1 =
      ((mbqcOriginalHorizontalKeyCut h mode).symm (next,δ,p,nativeMBQCDirectClippedWord cap raw+p.1)).1 := rfl

/-- A fixed real raw reply changes only the surviving horizontal
endpoint's key. All other live keys keep their original vertex. -/
theorem mbqcOriginalHorizontalFixedRawKeyCut_away {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode)
    (raw : Bool) (old : Keys rows cols k) (mask : Bool)
    (i : {v : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1)) //
      v ≠ mbqcOriginalHorizontalRight h}) :
    (mbqcOriginalHorizontalFixedRawKeyCut h mode raw (old,mask)).1 i.val =
      mbqcOriginalHorizontalSurvivorKeys h old i.val := by
  let e := mbqcOriginalHorizontalKeyCut h mode
  let t := e (old,mask,raw)
  have hKeep := (mbqcOriginalHorizontalKeyCut_inverse h mode t.1 t.2.1 t.2.2.1 t.2.2.2).2.2.2 i
  change mbqcOriginalHorizontalSurvivorKeys h (e.symm t).1 i.val = t.1 i.val at hKeep
  have hOld : e.symm t = (old,mask,raw) := e.symm_apply_apply _
  rw [hOld] at hKeep
  exact hKeep.symm

/-- The fresh mask and all pads in the fixed-raw fiber produce the
actual public command and the true private update on that reply. -/
theorem mbqcOriginalHorizontalFixedRawKeyCut_replay {n rows cols k r c cap : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode)
    (s : RoundStep n) (raw : Qubits s.outW.length) (old : Keys rows cols k) (mask : Bool) :
    let b := nativeMBQCClippedFirst cap raw
    let t := mbqcOriginalHorizontalFixedRawKeyCut h mode b (old,mask)
    let d := nativeMBQCDirectClippedWord cap raw+t.2.2.1
    let left := old (mbqcOriginalHorizontalLeft h)
    let right := mbqcOriginalHorizontalRightKey h old
    let pass := match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)
    mbqcHorizontalInstruction mode left right mask = t.2.1 ∧
      mbqcHorizontalResult mode left right mask b = (t.1 (mbqcOriginalHorizontalRight h),pass) := by
  intro b t d left right pass
  let e := mbqcOriginalHorizontalFixedRawKeyCut h mode b
  let f := mbqcOriginalHorizontalKeyCut h mode
  let openKeys := f.symm (t.1,t.2.1,t.2.2,d)
  have hOld : (openKeys.1,openKeys.2.1) = (old,mask) := e.symm_apply_apply (old,mask)
  have hBit : openKeys.2.2 = b := by
    apply bitWord_injective
    rw [horizontalOldRaw h mode,show d = bitWord b+t.2.2.1 from rfl,add_cancel_bit]
  have hOldKeys : openKeys.1 = old := congrArg Prod.fst hOld
  have hMask : openKeys.2.1 = mask := congrArg Prod.snd hOld
  obtain ⟨hMsg,_,hNext⟩ := mbqcOriginalHorizontalKeyCut_replay h mode t.1 t.2.1 t.2.2 d
  change mbqcHorizontalInstruction mode (openKeys.1 (mbqcOriginalHorizontalLeft h))
    (mbqcOriginalHorizontalRightKey h openKeys.1) openKeys.2.1 = t.2.1 at hMsg
  change mbqcHorizontalResult mode (openKeys.1 (mbqcOriginalHorizontalLeft h))
    (mbqcOriginalHorizontalRightKey h openKeys.1) openKeys.2.1 openKeys.2.2 = (t.1 (mbqcOriginalHorizontalRight h),pass) at hNext
  rw [hOldKeys,hMask] at hMsg
  rw [hOldKeys,hMask,hBit] at hNext
  exact ⟨hMsg,hNext⟩

end QSampVerif


