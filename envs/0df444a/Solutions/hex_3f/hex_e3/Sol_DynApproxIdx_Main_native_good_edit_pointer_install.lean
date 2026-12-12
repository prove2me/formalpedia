-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_edit_pointer_install
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T02:08:56.145656+00:00
-- url     : https://prove2.me/submissions/e7400199-27e3-4d6f-8544-a9cc1cb34e23

import Definitions.hex_d1.hex_92.Def_DynApproxIdx_Main_NativeGoodEditPointerInstall
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

open DynApproxIdx.Main
open RangeTree.RAM SignatureArena SignatureProvenance
open NativeGoodEditIngress NativeRejectedLive NativeGoodEditPointerInstall
open NativeLetterIngress NativePatchRelay NativeNumericFormation
open NativeEnterRejectedMode DualPatchFringes NativeFallbackEditFrame NativeRejectedHardQuery
open FixedScaleController (header directory)

private theorem rootFrame {R B top ptr : ℕ} {s d : NatState} (x : Option Bin)
    (placed : NativeLetterIngress.rootAt B R top s ptr x)
    (high : NativeLetterIngress.highAt s ptr x)
    (frame : ∀ j, j ≠ oldMiddle → j ≠ newMiddle → d.mem j = s.mem j) :
    NativeLetterIngress.rootAt B R top d ptr x ∧ NativeLetterIngress.highAt d ptr x := by
  cases x with
  | none =>
      simpa [NativeLetterIngress.rootAt, NativeLetterIngress.highAt] using
        (And.intro placed (show True from trivial))
  | some tree =>
      change SignatureArena.placed B R top s.mem ptr tree at placed
      have low : ∀ j, j ∈ SignatureProvenance.roots s.mem ptr tree → 161 ≤ j := by
        intro j hj
        exact Nat.succ_le_of_lt (high j hj)
      have recFrame : ∀ j, 161 ≤ j → j < top → d.mem j = s.mem j := by
        intro j hj ht
        apply frame j
        · norm_num [oldMiddle] at *
          omega
        · norm_num [newMiddle] at *
          omega
      obtain ⟨placed', rootsEq⟩ :=
        native_preserve_signature_heap_frame B R top 161 B top ptr s d tree placed
          (by rfl) (by rfl) low recFrame
      refine ⟨placed', ?_⟩
      intro j hj
      rw [rootsEq] at hj
      exact high j hj

private theorem liveFrame {R U inv B top : ℕ} {t old : OrderedNameTable.Table}
    {L : List ParseSymbol} {T : List ℕ} {s d : NatState}
    (live : NativeRejectedLive.Live R U inv B top t L old T s)
    (frame : ∀ j, j ≠ oldMiddle → j ≠ newMiddle → d.mem j = s.mem j) :
    NativeRejectedLive.Live R U inv B top t L old T d := by
  rcases live with ⟨scale, arena, config, flag, cursor, dict, model, tree, sound, text,
    inverse, widths, raw⟩
  have f137 : d.mem 137 = s.mem 137 := frame 137 (by decide) (by decide)
  have fdir : d.mem directory = s.mem directory := frame directory (by decide) (by decide)
  have dict' := rootFrame (t.map SignatureArena.encode) dict.1 dict.2 frame
  have tree' := rootFrame (old.map SignatureArena.encode) tree.1 tree.2 frame
  have dictRoot : d.mem 137 = s.mem 137 := f137
  have treeRoot : d.mem directory = s.mem directory := fdir
  have dict'' : NativeLetterIngress.rootAt B R top d (d.mem 137) (t.map SignatureArena.encode) ∧
      NativeLetterIngress.highAt d (d.mem 137) (t.map SignatureArena.encode) := by
    simpa [dictRoot] using dict'
  have tree'' : NativeLetterIngress.rootAt B R top d (d.mem directory) (old.map SignatureArena.encode) ∧
      NativeLetterIngress.highAt d (d.mem directory) (old.map SignatureArena.encode) := by
    simpa [treeRoot] using tree'
  refine ⟨scale, arena, ?_, ?_, ?_, dict'', model, tree'', sound, text, ?_, ?_, raw⟩
  · intro j hj
    have hj8 : j < 8 := by simpa [NativeEnterRejectedMode.config] using hj
    have same := frame (NativeFallbackEditFrame.base+j)
      (by norm_num [NativeFallbackEditFrame.base, oldMiddle]; omega)
      (by norm_num [NativeFallbackEditFrame.base, newMiddle]; omega)
    have hj' : j < (NativeEnterRejectedMode.config U inv (s.mem directory)).length := by
      simpa [NativeEnterRejectedMode.config] using hj
    calc
      d.mem (NativeFallbackEditFrame.base+j) = s.mem (NativeFallbackEditFrame.base+j) := same
      _ = (NativeEnterRejectedMode.config U inv (s.mem directory))[j]! := config j hj'
      _ = (NativeEnterRejectedMode.config U inv (d.mem directory))[j]! := by rw [← treeRoot]
  · exact (frame flagCell (by decide) (by decide)).trans flag
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (frame 136 (by decide) (by decide)).trans cursor.1
    · exact (frame 138 (by decide) (by decide)).trans cursor.2.1
    · exact (frame (header+3) (by decide) (by decide)).trans cursor.2.2.1
    · exact (frame (header+7) (by decide) (by decide)).trans cursor.2.2.2
  · intro id a eq
    have invHigh : 160 < inv := by
      have Uge := scale.1
      have invge := scale.2.1
      dsimp [NativeEnterRejectedMode.descriptor] at invge
      omega
    have same := frame (inv+id) (by norm_num [oldMiddle]; omega)
      (by norm_num [newMiddle]; omega)
    rw [same]
    exact inverse id a eq
  · intro i x eq
    have widthHigh : 160 < NativeEnterRejectedMode.width U := by
      have Uge := scale.1
      dsimp [NativeEnterRejectedMode.width]
      omega
    have same := frame (NativeEnterRejectedMode.width U+i) (by norm_num [oldMiddle]; omega)
      (by norm_num [newMiddle]; omega)
    rw [same]
    exact widths i x eq

theorem solution : NativeGoodEditPointerInstall.Spec := by
  intro R U inv B top t L old T s hgood
  let a := s.put oldMiddle (NativeEnterRejectedMode.middle U)
  let d := a.put newMiddle (NativeEnterRejectedMode.middle U)
  have hU : 256 ≤ U := hgood.2.scale.1
  have hinv : 69*U+22 ≤ inv := by
    simpa [NativeEnterRejectedMode.descriptor] using hgood.2.scale.2.1
  have hmid : NativeEnterRejectedMode.middle U < R := by
    have hroom := hgood.2.scale.2.2
    dsimp [NativeEnterRejectedMode.middle, NativeEnterRejectedMode.scratch] at hroom ⊢
    omega
  have hR : 160 < R := by
    have hroom := hgood.2.scale.2.2
    dsimp [NativeEnterRejectedMode.scratch] at hroom
    omega
  have hfirst : BEval R (.store (.lit oldMiddle) (.lit (NativeEnterRejectedMode.middle U))) s 1 a := by
    change BEval R (.store (.lit oldMiddle) (.lit (NativeEnterRejectedMode.middle U))) s 1
      (s.put oldMiddle (NativeEnterRejectedMode.middle U))
    have addrFit : 149 < R := by norm_num [oldMiddle]; omega
    exact .store (by simpa [Expr.small, oldMiddle] using addrFit)
      (.inr (by decide : 128 ≤ oldMiddle)) hmid
  have hsecond : BEval R (.store (.lit newMiddle) (.lit (NativeEnterRejectedMode.middle U))) a 1 d := by
    change BEval R (.store (.lit newMiddle) (.lit (NativeEnterRejectedMode.middle U))) a 1
      (a.put newMiddle (NativeEnterRejectedMode.middle U))
    have addrFit : 150 < R := by norm_num [newMiddle]; omega
    exact .store (by simpa [Expr.small, newMiddle] using addrFit)
      (.inr (by decide : 128 ≤ newMiddle)) hmid
  have run : BEval R (program U) s 2 d := by
    exact Executes.seq hfirst hsecond
  have memFrame : ∀ j, j ≠ oldMiddle → j ≠ newMiddle → d.mem j = s.mem j := by
    intro j hOld hNew
    simp [d, a, NatState.put, Function.update_of_ne hOld, Function.update_of_ne hNew]
  have raisedFrame : ∀ j, j ≠ oldMiddle → j ≠ newMiddle →
      (d.put flagCell 1).mem j = (s.put flagCell 1).mem j := by
    intro j hOld hNew
    by_cases hFlag : j = flagCell
    · subst j
      simp [NatState.put, Function.update_of_ne (by decide : flagCell ≠ oldMiddle),
        Function.update_of_ne (by decide : flagCell ≠ newMiddle)]
    · have hleft : (d.put flagCell 1).mem j = d.mem j := by
        simp [NatState.put, Function.update_of_ne (by omega : j ≠ flagCell)]
      have hright : (s.put flagCell 1).mem j = s.mem j := by
        simp [NatState.put, Function.update_of_ne (by omega : j ≠ flagCell)]
      rw [hleft, hright]
      exact memFrame j hOld hNew
  have live' := liveFrame hgood.2 raisedFrame
  have flag' : d.mem flagCell = 0 := by
    have same := memFrame flagCell (by decide) (by decide)
    rw [same]
    exact hgood.1
  have ptrOld : d.mem oldMiddle = NativeEnterRejectedMode.middle U := by
    simp [d, a, NatState.put, oldMiddle, newMiddle]
  have ptrNew : d.mem newMiddle = NativeEnterRejectedMode.middle U := by
    simp [d, a, NatState.put, oldMiddle, newMiddle]
  exact ⟨d, run, ⟨flag', live'⟩, ptrOld, ptrNew⟩

