-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_tail_output_span
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:45:51.663763+00:00
-- url     : https://prove2.me/submissions/8e500a72-1fcc-4517-885e-c2190bfb9f00

import Definitions.hex_f4.hex_9a.Def_DynApproxIdx_Main_NativeErrataTailOutputSpan
import Theorems.hex_ac.hex_94.Thm_DynApproxIdx_Main_native_prepare_errata_payload_call
import Theorems.hex_51.hex_e4.Thm_DynApproxIdx_Main_native_emit_packed_errata_tail_group

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTailOutputSpan DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem highOutside {j : ℕ} (hj : 128 ≤ j) : j∉NativeErrataBucketCopies.scratch := by
  simp [NativeErrataBucketCopies.scratch,NativeErrataPayloadRowInput.scratch,NativeErrataDivergenceEntries.scratch,
    NativeConstructErrataEntry.scratch,NativeCatalogSliceBatch.scratch,NativeCatalogSliceWindow.scratch]
  omega

private theorem sizeLimit (back : Bool) (db : List NativePublishTerminalCatalog.Entry) :
    (NativeErrataPackedGroup.contents (NativeErrataTailFilter.recipe back) db).length ≤ 3*db.length := by
  induction db with
  | nil => simp [NativeErrataPackedGroup.contents]
  | cons x xs ih =>
    have count : ((NativeErrataTailFilter.recipe back).forms x).length ≤ 1 := by
      dsimp [NativeErrataTailFilter.recipe]
      split <;> decide
    change (((NativeErrataTailFilter.recipe back).forms x).map (fun f=>(x,f))++
      NativeErrataPackedGroup.contents (NativeErrataTailFilter.recipe back) xs).length ≤ 3*(xs.length+1)
    rw [List.length_append,List.length_map]
    omega

theorem solution : NativeErrataTailOutputSpan.Spec := by
  constructor
  · intro back R frame ordered tag h ref db I s ready rows links vectors out
    obtain ⟨floor,space⟩:=ready.frameFit
    obtain ⟨frameR,rankR,countR,tagR⟩:=ready.regs
    obtain ⟨rankFit,countFit,tagFit⟩:=ready.sizes
    obtain ⟨u,start,regs,ui,uo,preserve⟩:=native_prepare_errata_payload_call.1 R frame ordered db.length tag h s
      floor space frameR rankR countR tagR rankFit countFit tagFit ready.values ready.arguments
    let v:=u.put 34 0
    have zero : BEval R (.set 34 0) u 1 v := .set (by change 0 < R;omega)
    have core := ready.decode u regs preserve
    obtain ⟨cost,d,cb,run,final,refs,records,meaning,valid,di,doo,done⟩:=native_emit_packed_errata_tail_group.1
      back R ordered h.parent rows links vectors h.stride h.scratch ref db I v core
    obtain ⟨rowsLo,linksLo,vectorsLo,tableLo⟩:=core.layout.low
    have held (j : ℕ) (ne : j≠34) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne ne]
    have frame : d.mem 63=frame := (done 63 (by decide) (Or.inl (by change 63 < NativeErrataDivergenceEntries.rowAt h.rows h.written;omega))
      (Or.inl (by omega)) (Or.inl (by change 63 < NativeErrataDivergenceEntries.vectorAt h.vectors h.stride h.written;omega)) (Or.inl (by omega))).trans ((held 63 (by decide)).trans regs.1)
    have linkU : u.mem 52=links := regs.2.2.2.2.2.2.2.2.2.1
    have d52 : d.mem 52=links := (done 52 (by decide) (Or.inl (by change 52 < NativeErrataDivergenceEntries.rowAt h.rows h.written;omega))
      (Or.inl (by omega)) (Or.inl (by change 52 < NativeErrataDivergenceEntries.vectorAt h.vectors h.stride h.written;omega))
      (Or.inl (by omega))).trans ((held 52 (by decide)).trans linkU)
    have outputFits : links+3*db.length < R := core.layout.high.2.1
    have slots : out.length ≤ 3*db.length := sizeLimit back db
    let e:=d.put 8 links
    let w:=e.put 9 out.length
    have first : BEval R (.set 8 (reg 52)) d 1 e := by
      have body : BEval R (.set 8 (reg 52)) d 1 (d.put 8 (d.mem 52)) :=
        .set ⟨Or.inl (by decide),d52.symm ▸ (by omega : links < R)⟩
      simpa only [d52] using body
    have e50 : e.mem 50=out.length := by simpa [e,NatState.put] using final
    have next : BEval R (.set 9 (reg 50)) e 1 w := by
      have body : BEval R (.set 9 (reg 50)) e 1 (e.put 9 (e.mem 50)) :=
        .set ⟨Or.inl (by decide),e50.symm ▸ (by omega : out.length < R)⟩
      simpa only [e50] using body
    have keep (j : ℕ) (lo : 128 ≤ j) : w.mem j=d.mem j := by
      simp [w,e,NatState.put,Function.update_of_ne (by omega : j≠8),Function.update_of_ne (by omega : j≠9)]
    have coreRun : BEval R (NativeErrataTailSpan.program back) s (15+(1+cost)) d := .seq start (.seq zero run)
    have room := core.layout.low
    have allSpan : BEval R (program back) s ((15+(1+cost))+2) w := .seq coreRun (.seq first (.seq next (.skip _)))
    refine ⟨_,w,by omega,allSpan,by simp [w,e,NatState.put],by simp [w,NatState.put],
      by simpa [w,e,NatState.put] using frame,fun j jb=>(keep _ (by have := room.2.1;omega)).trans (refs j jb),
      ?_,meaning,di.trans ui,doo.trans uo,?_⟩
    · intro i x f onRow
      have row := records i x f onRow
      obtain ⟨link,desc,vec⟩:=row
      refine ⟨(keep _ (by have := room.2.1;omega)).trans link,?_,?_⟩
      · intro j jb
        have limit : 128 ≤ NativeErrataDivergenceEntries.rowAt rows i+j := by
          unfold NativeErrataDivergenceEntries.rowAt
          have := room.1
          omega
        exact (keep _ limit).trans (desc j jb)
      · intro j jb
        have limit : 128 ≤ NativeErrataDivergenceEntries.vectorAt vectors h.stride i+j := by
          unfold NativeErrataDivergenceEntries.vectorAt
          have := room.2.2.1
          omega
        exact (keep _ limit).trans (vec j jb)
    · intro j low safe
      exact (keep j low).trans ((done j (highOutside low) safe.1 safe.2.1 safe.2.2.1 safe.2.2.2).trans
        ((held j (by omega)).trans (preserve j low)))
  · intro back
    have one : (Cmd.set 34 0).room := by dsimp [Cmd.room,Expr.need];decide
    have last : publish.room := by dsimp [publish,cmds,Cmd.room,Expr.need];decide
    exact ⟨⟨native_prepare_errata_payload_call.2,one,native_emit_packed_errata_tail_group.2 back⟩,last⟩
