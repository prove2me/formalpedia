-- Prove2me | solution 1 for DynApproxIdx.Main.native_correct_errata_depth_root
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:48:02.518626+00:00
-- url     : https://prove2.me/submissions/24537b83-e348-4c4c-8663-a1fc00fd156e

import Definitions.hex_59.hex_16.Def_DynApproxIdx_Main_NativeErrataCorrectDepthRoot
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_c4.hex_8b.Thm_DynApproxIdx_Main_native_materialize_retained_majority_row
import Theorems.hex_c4.hex_7f.Thm_DynApproxIdx_Main_native_init_errata_depth_bucket_pass
import Theorems.hex_9f.hex_07.Thm_DynApproxIdx_Main_native_run_errata_depth_bucket_pass
import Theorems.hex_37.hex_d5.Thm_DynApproxIdx_Main_native_pack_errata_corrected_bank

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCorrectDepthRoot DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativePackedSymbolRouting (arenaEnd buckets projection queue nodes tags ranks other)
open DynApproxIdx.Main.NativeGroupAndRouteNumericTags (queueWords nodeWords)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · exact preserve

private theorem small (r : ℕ) (h : r∈([10,14,16] : List ℕ)) : r < 63 := by simp at h;omega

private theorem highOutside (j : ℕ) (h : 128 ≤ j) : j∉NativeRetainedMajorityRow.scratch := by
  simp [NativeRetainedMajorityRow.scratch,NativeCatalogSliceWindow.scratch]
  omega

theorem solution : NativeErrataCorrectDepthRoot.Spec := by
  constructor
  · intro back edit R frame g n bank source id keep dst row link correctedTable bs trace ids key h dbs V s ready ref corrected total
    obtain ⟨floor,room⟩:=ready.frameBounds
    obtain ⟨where_,writes⟩:=ready.header
    obtain ⟨dstFit,rowFit,linkFit⟩:=ready.destinations
    have gLo:=ready.floor
    have gFit:=ready.arena
    have sizeBound := gFit
    unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at sizeBound
    have gAt : wordsAt s.mem (frame+32) [g] := by
      intro i ib
      have zero : i=0 := by change i < 1 at ib;omega
      subst i
      simpa using where_
    obtain ⟨u,first,gotG,u63,ui,uo,heapU⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=32) (rs:=[6]) (xs:=[g]) floor (by change frame+32+1 < R;omega)
      ready.ptr rfl (by decide) (by intro j b;simp at b;omega) (by intro j b;simp at b;omega) gAt
    have u6 : u.mem 6=g := by simpa using gotG
    have carry (j : ℕ) (lo : 128 ≤ j) : u.mem j=s.mem j := heapU j (by simp <;> omega)
    have data : wordsAt u.mem (frame+35) [dst,row,link] := fun j jb=>(carry _ (by omega)).trans (writes j jb)
    have valArgs (j : ℕ) (mem : j∈([dst,row,link] : List ℕ)) : j < R := by simp at mem;omega
    obtain ⟨v,second,got,v63,vi,vo,heapV⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=35) (rs:=[10,14,16]) (xs:=[dst,row,link]) floor (by exact room)
      u63 rfl (by decide) small valArgs data
    have regs : v.mem 10=dst ∧ v.mem 14=row ∧ v.mem 16=link := by simpa using got
    have full := ready.decode v v63 ((heapV 6 (by decide)).trans u6) regs.1 regs.2.1 regs.2.2
      (fun j lo=>(heapV j (fun hj=>by have := small j hj;omega)).trans (carry j lo))
    obtain ⟨a,w,ab,clip,meaning,size,rowAt,linkAt,vectorAt,_,wi,wo,held⟩:=native_materialize_retained_majority_row.1
      back R g source id keep dst row link key v full
    have w63 : w.mem 63=frame :=
      (held 63 (by decide) (by have := full.publish.2.2.1;omega) (Or.inl (by have := full.publish.1;omega))
        (Or.inl (by have := full.vector.2.2.1;omega))).trans v63
    have retain : Preserved link row dst key s w := by
      intro j low ne offRows offVectors
      exact (held j (highOutside j low) ne offRows offVectors).trans
        ((heapV j (fun hj=>by have := small j hj;omega)).trans (carry j low))
    obtain ⟨gAt,nAt,bankAt,visits,log⟩:=ready.readPass w w63 retain
    obtain ⟨x,reset,layout,x6,xi,xo,heapX⟩:=native_init_errata_depth_bucket_pass.1 R frame g n bank bs trace
      w floor (by omega) gLo gFit ready.bankFit ready.size w63 gAt nAt bankAt visits log
    have rRow : wordsAt x.mem row ((material back row dst keep key).descriptor back) :=
      fun j jb=>(heapX _ (by have := full.publish.1;omega)).trans (rowAt j jb)
    have rLink : x.mem link=row := (heapX _ full.publish.2.2.1).trans linkAt
    have rVec : wordsAt x.mem dst (NativeCatalogSliceWindow.data (material back row dst keep key).key.slices) :=
      fun j jb=>(heapX _ (by have := full.vector.2.2.1;omega)).trans (vectorAt j jb)
    have preserveX : Preserved link row dst key s x :=
      fun j lo a b c=>(heapX j lo).trans (retain j lo a b c)
    have pass:=ready.correct x layout x6 preserveX rRow rLink rVec
    obtain ⟨b,d,bb,run,final,out,valid,di,doo⟩:=native_run_errata_depth_bucket_pass.1 back edit R frame correctedTable
      (buckets g n) (projection g n) bank h bs ids ref dbs V x pass
    obtain ⟨keys,massEq,records,packed⟩:=native_pack_errata_corrected_bank back edit frame correctedTable h bs ref dbs d pass.sizes out
    have finished : d.mem (frame+20)=total := out.1.trans massEq.symm
    exact ⟨4+(a+(7+b)),d,by omega,.seq (.seq first second) (.seq clip (.seq reset run)),meaning,size,out,valid,
      keys,records,packed,finished,di.trans (xi.trans (wi.trans (vi.trans ui))),doo.trans (xo.trans (wo.trans (vo.trans uo)))⟩
  · intro back
    have first:=(native_save_and_restore_errata_call_frame.2.2 32 [6] (by simp)).2
    have second:=(native_save_and_restore_errata_call_frame.2.2 35 [10,14,16] small).2
    exact ⟨⟨first,second⟩,native_materialize_retained_majority_row.2 back,native_init_errata_depth_bucket_pass.2,
      native_run_errata_depth_bucket_pass.2 back⟩
