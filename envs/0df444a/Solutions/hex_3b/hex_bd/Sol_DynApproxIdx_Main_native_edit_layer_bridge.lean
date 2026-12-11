-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_bridge
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:31:48.726255+00:00
-- url     : https://prove2.me/submissions/56244a7f-c0e0-49ff-b739-105a878648a2

import Definitions.hex_d6.hex_2a.Def_DynApproxIdx_Main_NativeEditLayerBridge
import Theorems.hex_07.hex_19.Thm_DynApproxIdx_Main_native_edit_layer_persist
import Theorems.hex_23.hex_4e.Thm_DynApproxIdx_Main_native_parse_levels_grow
import Theorems.hex_df.hex_82.Thm_DynApproxIdx_Main_native_parse_levels_advance
import Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeEditLayerBridge
open DynApproxIdx.Main.DirectoryParseRepair (minSource)
open DynApproxIdx.Main.NativeParseLevels (arenaAt doneAt)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)

set_option maxHeartbeats 4000000

theorem solution : NativeEditLayerBridge.Spec := by
  intro w N pc p W cache P ω c cost wo wn words root so sn L' L'' u v start beforeCommit commitOut done ops arenas D H U rows xs
    dones decs names j hi dec name a e b trace d out fr img high sep hj hmode harena hpass hlayers htable hrow hold hU fit hUhi hhi
    hplanes ho hn hso hsn hpk hwk hjn hlog fa
  obtain ⟨_,_,em,_,_,_,outp,mat,_,_,_,_,_,_,_,_,keepStart,_,_,_,_,_,_,_,_⟩:=out
  have hD : 160 ≤ D := img.directory
  have fit' : p.current.top+wo+wn+words ≤ U := fit
  have hU' : p.current.U=U := hU
  have msTop : minSource D H ≤ a.top := img.sourceFloor
  unfold minSource at msTop
  have pers := native_edit_layer_persist w p W cache ω c u v so sn wo wn root L' L'' beforeCommit D hi em fr hD
    (by rw [hU'];omega) (by rw [hU'];exact hUhi) (by rw [hU'];exact hhi) ho hn hso hsn hpk hwk hjn hlog
  have planeIn : ∀ l<H,∀ q<(arenaAt ops arenas l).limit,∀ k<32,
      U ≤ base (arenaAt ops arenas l).C q+k ∧ base (arenaAt ops arenas l).C q+k < hi := by
    intro l hl q hq k hk
    obtain ⟨en,_,lim,_⟩:=img.levels l hl
    have C1 := en.2.2.1
    have := hplanes l hl
    unfold base at *;constructor <;> nlinarith
  -- the parse at the state before the row commit
  have img2 := native_parse_levels_grow ops arenas D H a.top U rows xs dones decs names (TemporarySideJournal.observe c) beforeCommit
    (a.top+wo+wn) img high (by omega) (by omega) (fun i h1 h2=>pers i h1 (.inl h2))
    (fun l hl q hq k hk=>by
      obtain ⟨g1,g2⟩:=planeIn l hl q hq k hk
      exact pers _ (by omega) (.inr ⟨by rw [hU'];exact g1,g2⟩))
  -- the row commit
  change DirectoryParseRepair.Output a.mode a.arena a.pass a.layers a.table (a.top+wo+wn) words a.row e.result a.old done beforeCommit commitOut at outp
  rw [hmode,harena,hpass,hlayers,htable,hrow,hold] at outp
  obtain ⟨img3,high3⟩:=native_parse_levels_advance ops arenas D H (a.top+wo+wn) U rows xs dones decs names beforeCommit commitOut j words
    e.result done dec name img2 hj sep high (by omega) outp fa
  refine ⟨?_,high3⟩
  -- the output state agrees with the commit's result on the parse region
  have eqAll : ∀ i,D ≤ i → (TemporarySideJournal.observe d).mem i=commitOut.mem i := by
    intro i hi'
    have m1 := mat.mem i (.inr (by omega))
    have m2 := keepStart i (by unfold DirectoryParseRepair.cutCell;omega) (by unfold DirectoryParseRepair.removeCell;omega)
      (by unfold DirectoryParseRepair.arrayCell;omega) (by unfold DirectoryParseRepair.lengthCell;omega)
    simp only [TemporarySideJournal.observe];rw [← m2];exact m1
  exact native_parse_levels_frame ops arenas D H (a.top+wo+wn+words) U _ _ _ _ _ commitOut (TemporarySideJournal.observe d) img3 high3
    (fun i h1 _=>eqAll i h1)
    (fun l hl q hq k hk=>eqAll _ (by obtain ⟨g1,_⟩:=planeIn l hl q hq k hk;omega))
