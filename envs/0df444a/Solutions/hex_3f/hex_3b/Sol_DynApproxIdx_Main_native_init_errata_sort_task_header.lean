-- Prove2me | solution 1 for DynApproxIdx.Main.native_init_errata_sort_task_header
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:41:52.260267+00:00
-- url     : https://prove2.me/submissions/a39b4a2a-1726-4a66-875d-c438cfc23442

import Definitions.hex_33.hex_ec.Def_DynApproxIdx_Main_NativeErrataSortTaskHeader
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSortTaskHeader DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeSortAndInstallTerminal (Parameters)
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

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2
private theorem switching {R frame g : ℕ} (u : NatState) (pr : u.mem 63=frame) (gov : u.mem 6=g)
    (frameFit : frame < R) (gFit : g < R) : ∃ d,BEval R switch u 2 d ∧ d.mem 63=g ∧ d.mem 62=frame ∧
      d.input=u.input ∧ d.output=u.output ∧ ∀ j,j≠62 → j≠63 → d.mem j=u.mem j := by
  let a:=u.put 62 frame
  let d:=a.put 63 g
  have one : BEval R (.set 62 (reg 63)) u 1 a := putValue (regVal u 63 _ (by decide) pr frameFit)
  have two : BEval R (.set 63 (reg 6)) a 1 d :=
    putValue (regVal a 6 _ (by decide) (by simpa [a,NatState.put] using gov) gFit)
  exact ⟨d,.seq one (.seq two (.skip _)),by simp [d,NatState.put],by simp [d,a,NatState.put],rfl,rfl,
    fun j aNe dNe=>by simp [d,a,NatState.put,Function.update_of_ne aNe,Function.update_of_ne dNe]⟩

private theorem returning {R frame : ℕ} (u : NatState) (ptr : u.mem 62=frame) (fit : frame < R) :
    ∃ d,BEval R recover u 1 d ∧ d.mem 63=frame ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠63 → d.mem j=u.mem j := by
  let d:=u.put 63 frame
  have run : BEval R recover u 1 d := putValue (regVal u 62 _ (by decide) ptr fit)
  exact ⟨d,run,by simp [d,NatState.put],rfl,rfl,fun _ no=>by simp [d,NatState.put,Function.update_of_ne no]⟩

private theorem smallParams (r : ℕ) (h : r∈parameters) : r < 63 := by simp [parameters] at h;omega
private theorem smallArenas (r : ℕ) (h : r∈arenas) : r < 63 := by simp [arenas] at h;omega
private theorem smallSort (r : ℕ) (h : r∈sorting) : r < 63 := by simp [sorting] at h;omega
private theorem smallTerm (r : ℕ) (h : r∈terminal) : r < 63 := by simp [terminal] at h;omega

theorem solution : NativeErrataSortTaskHeader.Spec := by
  constructor
  · intro R frame g src dst n args s frameLo frameHi gLo gHi base source count srcFit dstFit nFit argsFit argsAt arenasAt
    obtain ⟨u,restoreA,fieldsU,u63,ui,uo,heapU⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=25) (rs:=parameters) (xs:=NativeErrataLeafTask.header args) frameLo
      (by change frame+25+5 < R;omega) base rfl (by decide) smallParams argsFit argsAt
    have gData : wordsAt u.mem (frame+32) [g,dst] := by
      intro j jb
      exact (heapU _ (fun h=>by have := smallParams _ h;omega)).trans (arenasAt j jb)
    have arenaWords (r : ℕ) (h : r∈([g,dst] : List ℕ)) : r < R := by simp at h;omega
    obtain ⟨v,restoreG,fieldsV,v63,vi,vo,heapV⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=32) (rs:=arenas) (xs:=[g,dst]) frameLo
      (by exact frameHi) u63 rfl (by decide) smallArenas arenaWords gData
    have gV : v.mem 6=g ∧ v.mem 53=dst := by simpa [arenas] using fieldsV
    obtain ⟨w,move,w63,w62,wi,wo,heapW⟩:=switching (R:=R) v v63 gV.1 (by omega) (by omega)
    have wr (j : ℕ) (l : j≠62) (r : j≠63) (na : j∉arenas) (np : j∉parameters) : w.mem j=s.mem j :=
      (heapW j l r).trans ((heapV j na).trans (heapU j np))
    have order : sorting.map w.mem=[src,dst,n] := by
      have srcW := (wr 51 (by decide) (by decide) (by decide) (by decide)).trans source
      have dstW := (heapW 53 (by decide) (by decide)).trans gV.2
      have nW := (wr 52 (by decide) (by decide) (by decide) (by decide)).trans count
      simp [sorting,srcW,dstW,nW]
    have prms : parameters.map w.mem=NativeErrataLeafTask.header args := by
      rw [←fieldsU]
      apply List.map_congr_left
      intro j hj
      have z := smallParams j hj
      apply (heapW j (by simp [parameters] at hj;omega) (by omega)).trans
      apply heapV
      simp [parameters,arenas] at hj ⊢
      omega
    have t : terminal.map w.mem=args.header n++[frame] := by
      obtain p : w.mem 55=args.arena ∧ w.mem 56=args.bank ∧ w.mem 57=args.origin ∧ w.mem 58=args.side ∧ w.mem 54=args.destination := by
        simpa [parameters,NativeErrataLeafTask.header] using prms
      have size := (wr 52 (by decide) (by decide) (by decide) (by decide)).trans count
      simp [terminal,Parameters.header,p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2,w62,size]
    have enoughSort (r : ℕ) (h : r∈sorting) : r < 63 ∧ w.mem r < R := by
      refine ⟨smallSort r h,?_⟩
      have hit : w.mem r∈([src,dst,n] : List ℕ) := order ▸ List.mem_map.mpr ⟨r,h,rfl⟩
      simp at hit
      omega
    obtain ⟨x,writeSort,sortAt,x63,xi,xo,heapX⟩:=native_save_and_restore_errata_call_frame.1 R g 13 sorting w gLo
      (by change g+13+3 < R;omega) w63 enoughSort
    rw [order] at sortAt
    have tX : terminal.map x.mem=args.header n++[frame] := by
      rw [←t]
      exact List.map_congr_left (fun j hj=>heapX j (Or.inl (by have := smallTerm j hj;omega)))
    have valArgs (j : ℕ) (h : j∈args.header n++[frame]) : j < R := by
      simp [Parameters.header] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | omega | exact argsFit _ (by simp [NativeErrataLeafTask.header])
    have enoughTerm (j : ℕ) (h : j∈terminal) : j < 63 ∧ x.mem j < R := by
      refine ⟨smallTerm j h,valArgs _ ?_⟩
      rw [←tX]
      exact List.mem_map.mpr ⟨j,h,rfl⟩
    obtain ⟨y,writeTerm,termAt,_,yi,yo,heapY⟩:=native_save_and_restore_errata_call_frame.1 R g 18 terminal x gLo
      (by exact gHi) x63 enoughTerm
    rw [tX] at termAt
    have frameY : y.mem 62=frame := (heapY 62 (Or.inl (by omega))).trans
      ((heapX 62 (Or.inl (by omega))).trans w62)
    obtain ⟨d,restoreF,d63,di,doo,heapD⟩:=returning y frameY (by omega : frame < R)
    have d6 := (heapD 6 (by decide)).trans ((heapY 6 (Or.inl (by omega))).trans ((heapX 6 (Or.inl (by omega))).trans
      ((heapW 6 (by decide) (by decide)).trans gV.1)))
    refine ⟨d,.seq restoreA (.seq restoreG (.seq move (.seq writeSort (.seq writeTerm restoreF)))),d63,d6,?_,?_,
      di.trans (yi.trans (xi.trans (wi.trans (vi.trans ui)))),doo.trans (yo.trans (xo.trans (wo.trans (vo.trans uo)))),?_⟩
    · intro p pb
      change p < 3 at pb
      exact (heapD _ (by omega)).trans ((heapY _ (Or.inl (by omega))).trans (sortAt p pb))
    · intro p pb
      exact (heapD _ (by omega)).trans (termAt p pb)
    · intro j low one two
      exact (heapD _ (by omega)).trans ((heapY j two).trans ((heapX j one).trans
        (wr j (by omega) (by omega) (fun h=>by have := smallArenas j h;omega) (fun h=>by have := smallParams j h;omega))))
  · have a:=native_save_and_restore_errata_call_frame.2.2 25 parameters smallParams
    have b:=native_save_and_restore_errata_call_frame.2.2 32 arenas smallArenas
    have c:=native_save_and_restore_errata_call_frame.2.2 13 sorting smallSort
    have d:=native_save_and_restore_errata_call_frame.2.2 18 terminal smallTerm
    have changeFrame : switch.room := by dsimp [switch,cmds,Cmd.room,Expr.need];decide
    have goBack : recover.room := by dsimp [recover,Cmd.room,Expr.need];decide
    exact ⟨a.2,b.2,changeFrame,c.1,d.1,goBack⟩
