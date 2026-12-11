-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_errata_all_depth_suffixes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:52:31.272832+00:00
-- url     : https://prove2.me/submissions/22ee92d2-d891-49c5-baef-307604b78a7b

import Definitions.hex_d0.hex_7f.Def_DynApproxIdx_Main_NativeErrataDepthSuffixPass
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_9d.hex_97.Thm_DynApproxIdx_Main_native_process_errata_depth_suffix

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataDepthSuffixPass DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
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


open DynApproxIdx.Main.NativeErrataBucketPassStep (Cursor)

private theorem regSmall (r : ℕ) (mem : r∈registers) : r<63 := by simp [registers] at mem;omega

theorem solution : NativeErrataDepthSuffixPass.Spec := by
  constructor
  · intro back edit x stage bs ids costs V s ready
    let R:=cap x.σ
    obtain ⟨floor,fit,tFit,oFit,bFit,nFit⟩:=ready.bounds
    have parts (i : ℕ) (small : i < bs.length) (j : ℕ)
        (hit : j∈parked x.table i x.original x.bank bs.length) : j<R := by
      simp [parked] at hit
      omega
    have one (i : ℕ) (iFit : i < bs.length) (s : NatState)
        (cursor : Cursor x.frame x.table i x.original x.bank bs.length s) (inv : V i s) :
      ∃ (cost : ℕ) (d : NatState),cost ≤ costs[i]!+11 ∧ BEval R (iteration back edit x stage) s cost d ∧
        Cursor x.frame x.table (i+1) x.original x.bank bs.length d ∧ V (i+1) d ∧ d.input=s.input ∧ d.output=s.output := by
      obtain ⟨s63,p40,p41,p42,p43,p44⟩:=cursor
      have args : registers.map s.mem=parked x.table i x.original x.bank bs.length := by simp [registers,parked,p40,p41,p42,p43,p44]
      have regs (j : ℕ) (mem : j∈registers) : j<63 ∧ s.mem j<R := by
        refine ⟨regSmall j mem,parts i iFit _ ?_⟩
        rw [←args]
        exact List.mem_map_of_mem mem
      obtain ⟨u,save,saveAt,u63,ui,uo,heapU⟩:=native_save_and_restore_errata_call_frame.1 R x.frame 54 registers s
        floor fit s63 regs
      have stored : wordsAt u.mem (x.frame+54) (parked x.table i x.original x.bank bs.length) := by rwa [args] at saveAt
      have plan := ready.body i iFit s u ⟨s63,p40,p41,p42,p43,p44⟩ inv u63 stored heapU
      obtain ⟨cursorWord,h,majority,db,p,prior,K,A,B,C,D,next,cap,after⟩:=plan.plan
      obtain ⟨a,v,w,im,ab,process,posted,wi,wo⟩:=native_process_errata_depth_suffix.1 back edit (current x i cursorWord)
        stage bs ids h majority db p prior K u A B C D next
      obtain ⟨w63,backAt,wValid⟩:=after v w im posted
      have bound := ab.trans (cap v im)
      obtain ⟨y,restore,controls,y63,yi,yo,heapY⟩:=restoreControls
        (R:=R) (frame:=x.frame) (k:=54) (rs:=registers) (xs:=parked x.table i x.original x.bank bs.length)
        floor fit w63 rfl (by decide) regSmall (parts i iFit) backAt
      have vals : y.mem 40=x.table ∧ y.mem 41=i ∧ y.mem 42=x.original ∧ y.mem 43=x.bank ∧ y.mem 44=bs.length := by
        simpa [registers,parked] using controls
      let d:=y.put 41 (i+1)
      have incr : BEval R (incr 41) y 1 d := by
        have rw : (reg 41+1).eval y.mem=i+1 := by change y.mem 41+1=_;rw [vals.2.1]
        change BEval R (.set 41 (reg 41+1)) y 1 (y.put 41 (i+1))
        rw [←rw]
        exact .set ⟨⟨Or.inl (by decide),vals.2.1.symm ▸ (iFit.trans nFit)⟩,by change 1<R;omega⟩
      have unchanged (j : ℕ) (no : j≠41) : d.mem j=y.mem j := by simp [d,NatState.put,Function.update_of_ne no]
      have d63 := (unchanged 63 (by decide)).trans y63
      have done := ready.stable (i+1) w d wValid d63 (fun j lo=>(unchanged j (by omega)).trans (heapY j (fun mem=>by have := regSmall j mem;omega)))
      refine ⟨5+(a+(5+1)),d,by omega,.seq save (.seq process (.seq restore incr)),?_,done,
        yi.trans (wi.trans ui),yo.trans (wo.trans uo)⟩
      exact ⟨d63,(unchanged 40 (by decide)).trans vals.1,by simp [d,NatState.put],
        (unchanged 42 (by decide)).trans vals.2.2.1,(unchanged 43 (by decide)).trans vals.2.2.2.1,
        (unchanged 44 (by decide)).trans vals.2.2.2.2⟩
    have loop (fuel i : ℕ) (u : NatState) (eq : bs.length-i=fuel) (range : i≤bs.length)
        (cursor : Cursor x.frame x.table i x.original x.bank bs.length u) (inv : V i u) :
      ∃ (cost : ℕ) (d : NatState),cost ≤ (costs.drop i).sum+12*(bs.length-i)+1 ∧
        BEval R (program back edit x stage) u cost d ∧
        Cursor x.frame x.table bs.length x.original x.bank bs.length d ∧ V bs.length d ∧
        d.input=u.input ∧ d.output=u.output := by
      induction fuel generalizing i u with
      | zero =>
        obtain rfl : i=bs.length := by omega
        have iAt:=cursor.2.2.1
        have lastAt:=cursor.2.2.2.2.2
        have checked : (reg 41).small R u.mem ∧ (reg 44).small R u.mem :=
          ⟨⟨Or.inl (by decide),iAt.symm ▸ nFit⟩,Or.inl (by decide),lastAt.symm ▸ nFit⟩
        have stop : (reg 44).eval u.mem ≤ (reg 41).eval u.mem := by change u.mem 44≤u.mem 41;rw [iAt,lastAt]
        exact ⟨1,u,by omega,.stop checked stop,cursor,inv,rfl,rfl⟩
      | succ fuel ih =>
        have inside : i < bs.length := by omega
        have iAt:=cursor.2.2.1
        have lastAt:=cursor.2.2.2.2.2
        have checked : (reg 41).small R u.mem ∧ (reg 44).small R u.mem :=
          ⟨⟨Or.inl (by decide),iAt.symm ▸ (inside.trans nFit)⟩,Or.inl (by decide),lastAt.symm ▸ nFit⟩
        have test : (reg 41).eval u.mem < (reg 44).eval u.mem := by change u.mem 41<u.mem 44;rwa [iAt,lastAt]
        obtain ⟨a,v,ab,next,active,valid,vi,vo⟩:=one i inside u cursor inv
        obtain ⟨b,d,bb,run,final,last,di,doo⟩:=ih (i+1) v (by omega) (by omega) active valid
        refine ⟨1+a+b,d,?_,.more checked test next run,final,last,di.trans vi,doo.trans vo⟩
        have here : i < costs.length := by rw [ready.count];exact inside
        rw [List.drop_eq_getElem_cons here,List.sum_cons]
        have value : costs[i]! = costs[i] := List.getElem!_of_getElem? (List.getElem?_eq_getElem here)
        rw [value] at ab
        omega
    obtain ⟨cost,d,ab,run,final,valid,di,doo⟩:=loop bs.length 0 s (by simp) (Nat.zero_le _) ready.cursor ready.initial
    exact ⟨cost,d,by simpa using ab,run,final,valid,di,doo⟩
  · intro back edit x stage
    have frame := native_save_and_restore_errata_call_frame.2.2 54 registers regSmall
    refine ⟨by decide,frame.1,native_process_errata_depth_suffix.2.2 back edit x stage,frame.2,?_⟩
    dsimp [incr,Cmd.room,Expr.need]
    decide
