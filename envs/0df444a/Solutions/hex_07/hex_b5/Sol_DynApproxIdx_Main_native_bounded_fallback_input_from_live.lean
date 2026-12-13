-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_input_from_live
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T18:13:33.087112+00:00
-- url     : https://prove2.me/submissions/ceb5d027-3d91-4e37-9072-bde32cc6c5c1

import Definitions.hex_46.hex_07.Def_DynApproxIdx_Main_NativeBoundedFallbackInputFromLive

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackInputFromLive
open DynApproxIdx.Main.NativeRejectedLive (Live)
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input cutoff)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch config)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeBoundedFallbackInputFromLive.Spec := by
  intro R U inv B top k t L old T P tail κ s u live topInv lenK letters pLen kFit rootFit
    uIn u0 u4 u5 u6 heap
  have aLow : 128≤pattern U inv := by
    have uLarge := live.scale.1
    have := live.scale.2.1
    unfold pattern
    omega
  have ptrs : pattern U inv < snapshot U inv ∧ snapshot U inv < scratch U inv ∧ scratch U inv<R ∧ inv<R := by
    have uLarge := live.scale.1
    have invLow := live.scale.2.1
    have scratchRoom := live.scale.2.2
    unfold NativeEnterRejectedMode.scratch at scratchRoom
    unfold pattern snapshot scratch
    omega
  have cutoffLe : cutoff κ T.length k≤T.length+k := by
    by_cases h : ShortWindow.canEdit κ <;> simp [cutoff,h] <;> omega
  have bufferRoom : pattern U inv+cutoff κ T.length k<R := by
    have cutoffBound : cutoff κ T.length k≤U := (cutoffLe.trans lenK)
    have ab : NativeEnterRejectedMode.pattern U inv+cutoff κ T.length k≤
        NativeEnterRejectedMode.snapshot U inv := by
      unfold NativeEnterRejectedMode.pattern NativeEnterRejectedMode.snapshot
      omega
    exact lt_of_le_of_lt ab (lt_trans ptrs.2.1 ptrs.2.2.1)
  have frameBounds : 128≤base ∧ base+5<R := by
    have := live.scale.2.1
    have hR := live.scale.2.2
    unfold base scratch at *
    omega
  have cfg : wordsAt u.mem base [pattern U inv,snapshot U inv,scratch U inv,
      s.mem FixedScaleController.directory,inv] := by
    intro i hi
    have memEq := heap (base+i) (by omega)
    calc
      u.mem (base+i)=s.mem (base+i) := memEq
      _=(NativeEnterRejectedMode.config U inv (s.mem FixedScaleController.directory))[i]! :=
        live.config i (by simp [NativeEnterRejectedMode.config] at hi ⊢; omega)
      _=([pattern U inv,snapshot U inv,scratch U inv,
          s.mem FixedScaleController.directory,inv] : List ℕ)[i]! := by
        have hi5 : i<5 := by simpa using hi
        interval_cases i <;>
          simp [NativeEnterRejectedMode.config,NativeEnterRejectedMode.pattern,
            NativeEnterRejectedMode.snapshot,NativeEnterRejectedMode.scratch]
  have vals : ∀j∈[pattern U inv,snapshot U inv,scratch U inv,
      s.mem FixedScaleController.directory,inv,k,T.length],j<R := by
    intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact lt_trans ptrs.1 (lt_trans ptrs.2.1 ptrs.2.2.1)
    · exact lt_trans ptrs.2.1 ptrs.2.2.1
    · exact ptrs.2.2.1
    · exact rootFit
    · exact ptrs.2.2.2
    · exact kFit
    · have raw := live.raw.2.1
      omega
  refine ⟨frameBounds,aLow,bufferRoom,cfg,⟨u0,u4,u5,u6⟩,vals,uIn,letters,
    ⟨pLen,by omega⟩⟩
