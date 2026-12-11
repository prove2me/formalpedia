-- Prove2me | solution 1 for DynApproxIdx.Main.native_relay_commit_edit_patch_framed
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:21:02.260123+00:00
-- url     : https://prove2.me/submissions/6b40976b-5170-4b12-9188-499125295b26

import Definitions.hex_91.hex_2e.Def_DynApproxIdx_Main_NativeRelayCommitPatchFramed
import Theorems.hex_d5.hex_87.Thm_DynApproxIdx_Main_native_relay_both_serialized_patches
import Theorems.hex_64.hex_96.Thm_DynApproxIdx_Main_native_commit_parse_row_and_advance_patch
open DynBrooks DynApproxIdx.Main RangeTree.RAM FixedScaleController DirectoryParseRepair NativePatchWindowLoad DualPatchFringes
open NativeMeasuredSplice MeasuredSequence NativeNumericFormation NativeReplacementTree NativePatchRelay NativeRelayLoadedPatch NativeRelayPatchPair
open NativeNumericBatch NativeInternedParsePass NumericParsePass OrderedNameTable NativeRelayCommitPatch
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private theorem keepAfter (a : Arena) (top H words i : ℕ) (hi:words ≤ charge H) (lo:keepFrom a top H ≤ i) (big:160 ≤ i) :
    ¬NativeCompiledParseEdit.changed a top (top+words) i := by
  have lowRegs : ∀j∈NativeMeasuredSplice.registers,j<64 := by decide
  have lowReplace : ∀j∈NativeReplacementTree.regs,j<64 := by decide
  have hp := le_trans (le_max_left (top+charge H) _) lo
  have hq := le_trans (le_trans (le_max_left (MeasuredSpliceCompanion.base a.C (top+charge H)) _) (le_max_right (top+charge H) _)) lo
  have hr := le_trans (le_trans (le_max_right (MeasuredSpliceCompanion.base a.C (top+charge H)) (a.jobs+charge H)) (le_max_right (top+charge H) _)) lo
  rintro (touch|extra|other)
  · rcases touch with h|h|h|h
    · have h':=lowRegs i h;omega
    · omega
    · unfold MeasuredSpliceCompanion.base at hq h
      omega
    · omega
  · have h:=lowReplace i extra;omega
  · simp only [Finset.mem_insert,Finset.mem_singleton] at other;omega

theorem solution : NativeRelayCommitPatchFramed.Spec := by
  intro mode a j H D top U q row x i n inputW inputSide rs old rank removed start added oldSrc oldDst newSrc newDst bits w side t oldRows newRows L L' L'' symbols more s x' limit oldIDs newIDs first again p0 p1 p2 ready
  obtain ⟨u,tr,ui,uo,oldWords,newWords,widths',frame⟩:=native_relay_both_serialized_patches.1 a.R U oldSrc oldDst newSrc newDst bits w side t oldRows newRows L L' L'' symbols more s first again
  obtain ⟨arg,counts,cap,rf,of_,sf,af,r0,r1,r2,r3⟩:=ready u oldWords newWords widths' frame
  obtain ⟨room,k,words,v,d,done,exec,kt,wt,out,pass,cursor,dir,depth,cut,rem,array,len,rows,di,doo,after⟩:=native_commit_parse_row_and_advance_patch mode a j H D top U q row x i n inputW inputSide rs old u rank removed start added
    arg counts cap rf of_ sf af r0 r1 r2 r3
  change words ≤ charge H at wt
  have topLo : 160 ≤ top := by have a:=arg.floor;have b:=arg.directory;unfold minSource at a;omega
  have high : top ≤ limit := le_trans (Nat.le_add_right top (charge H)) (le_max_left _ _)
  have keep (i:ℕ) (lo:limit ≤ i) : d.mem i=u.mem i := by
    have big : 160 ≤ i := by omega
    have addr : rowAddress D j+1 < top := by
      have a:=arg.floor
      have b:=arg.ordinal
      unfold minSource rowAddress at *
      omega
    have post := out.2.2.2.2.2.2.2 i (by omega) (by change i≠142;omega) (by change i≠136;omega)
      (by omega) (by omega) (keepAfter a top H words i wt lo big)
    exact (after i (by change i≠145;omega) (by change i≠146;omega) (by change i≠147;omega) (by change i≠148;omega)).trans post
  refine ⟨⟨native_relay_both_serialized_patches.2,room⟩,_,words,u,v,d,done,?_,wt,.seq tr exec,out,frame,pass,cursor,dir,depth,cut,rem,array,len,after,rows,?_,?_,?_,di.trans ui,doo.trans uo,?_⟩
  · omega
  · exact fun i hi=>(keep _ (by omega)).trans (oldWords i hi)
  · exact fun i hi=>(keep _ (by omega)).trans (newWords i hi)
  · exact fun i s hi=>(keep _ (by omega)).trans (widths' i s hi)
  · intro j low old new a b
    have big : 128 ≤ j := by omega
    have quiet : j∉NativeRelayLoadedPatch.changed := by
      have regs : ∀j∈NativeRelayLoadedPatch.changed,j<64 := by decide
      intro h;have hi:=regs j h;omega
    exact (keep j low).trans (frame j quiet old new a b)
