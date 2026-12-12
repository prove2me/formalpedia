-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_prepared_edit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:20:49.279668+00:00
-- url     : https://prove2.me/submissions/3200c0df-149c-4e85-b200-6e1b237ea8a0

import Definitions.hex_5f.hex_6f.Def_DynApproxIdx_Main_NativeGoodEmptyPreparedEdit
import Theorems.hex_76.hex_de.Thm_DynApproxIdx_Main_native_good_empty_live_setup
import Theorems.hex_fe.hex_e7.Thm_DynApproxIdx_Main_native_good_edit_start_prepared_with_pointer_install

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodEmptyPreparedEdit DynApproxIdx.Main.NativeGoodEmptyLiveSetup DynApproxIdx.Main.NativeGoodEmptyLiveSeed
open DynApproxIdx.Main.NativeGoodEditStartPreparedWithPointerInstall DynApproxIdx.Main.NativeGoodEditIngress
open DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeRawBaseReplacement
open DynApproxIdx.Main.NativeRunRejectedEdit DynApproxIdx.Main.NativeEnterRejectedMode DynApproxIdx.Main.NativeRejectedHardQuery
open DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.NativeRawBaseEditMeaning DynApproxIdx.Main.OrderedNameTable RangeTree.RAM

theorem solution : DynApproxIdx.Main.NativeGoodEmptyPreparedEdit.Spec := by
  intro R U inv B top i s e hU hinv hscratch htop htopR hB hBR hroom hR hinvR
    hdir hlen hhigh hflag valid radixFit roomBound reserve sTag sPos sRaw
  obtain ⟨seedRun, good⟩ := native_good_empty_live_setup R U inv B top s
    hU hinv hscratch htop htopR hB hBR hroom hR hinvR hdir hlen hhigh hflag
  obtain ⟨cost, words, s₀, u, d, L', costBound, wordBound, prepRun, prepared⟩ :=
    native_good_edit_start_prepared_with_pointer_install R U inv B top i none [] none [] e
      (seed U inv B top s) good valid radixFit roomBound reserve sTag sPos sRaw
  have total := Executes.seq seedRun prepRun
  have total' : BEval R (NativeGoodEmptyPreparedEdit.program U inv B top) s
      (18 + cost) d := by
    change BEval R
      (Cmd.seq (NativeGoodEmptyLiveSetup.program U inv B top)
        (NativeGoodEditStartPreparedWithPointerInstall.program U inv)) s
      (11 + (7 + cost)) d at total
    have hc : 11 + (7 + cost) = 18 + cost := by omega
    rw [hc] at total
    simpa [NativeGoodEmptyPreparedEdit.program] using total
  exact ⟨cost, words, s₀, u, d, L', costBound, wordBound, total', prepared⟩

