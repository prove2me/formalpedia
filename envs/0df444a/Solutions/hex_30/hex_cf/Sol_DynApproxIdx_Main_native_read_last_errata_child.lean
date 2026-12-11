-- Prove2me | solution 1 for DynApproxIdx.Main.native_read_last_errata_child
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:41:54.996057+00:00
-- url     : https://prove2.me/submissions/d0903aaf-6b2d-4fc6-9bc9-11a4b1b5f36d

import Definitions.hex_9a.hex_d6.Def_DynApproxIdx_Main_NativeErrataLastChild
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataLastChild DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataTaskStackIO (slot fields Job)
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
private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]
private theorem mulVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e*f) (a*b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem*f.eval s.mem=_
  rw [u.1,v.1]

private theorem enterSlot {R base n frame : ℕ} (u : NatState) (regs : u.mem 58=base ∧ u.mem 60=n ∧ u.mem 63=frame)
    (low : 128 ≤ base) (room : slot base (n+1) < R) (frameFit : frame < R) :
    ∃ d,BEval R (cmds [.set 62 (reg 63),.set 63 (reg 58+6*reg 60)]) u 2 d ∧ d.mem 63=slot base n ∧ d.mem 62=frame ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠62 → j≠63 → d.mem j=u.mem j := by
  have range : base+6*(n+1)<R := room
  let a:=u.put 62 frame
  let d:=a.put 63 (slot base n)
  have first : BEval R (.set 62 (reg 63)) u 1 a := putValue (regVal u 63 _ (by decide) regs.2.2 frameFit)
  have second : BEval R (.set 63 (reg 58+6*reg 60)) a 1 d :=
    putValue (addVal (regVal a 58 _ (by decide) (by simpa [a,NatState.put] using regs.1) (by omega))
      (mulVal (⟨rfl,by change 6 < R;omega⟩ : val R a 6 6)
        (regVal a 60 _ (by decide) (by simpa [a,NatState.put] using regs.2.1) (by omega))))
  refine ⟨d,.seq first (.seq second (.skip _)),by simp [d,NatState.put],by simp [d,a,NatState.put],rfl,rfl,?_⟩
  intro j u v
  simp [d,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v]

private theorem leaveSlot {R frame : ℕ} (u : NatState) (hold : u.mem 62=frame) (fit : frame < R) :
    ∃ d,BEval R recover u 1 d ∧ d.mem 63=frame ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠63 → d.mem j=u.mem j := by
  let d:=u.put 63 frame
  have run : BEval R recover u 1 d := putValue (regVal u 62 _ (by decide) hold fit)
  exact ⟨d,run,by simp [d,NatState.put],rfl,rfl,fun _ not=>by simp [d,NatState.put,Function.update_of_ne not]⟩

private theorem decTop {R n : ℕ} (s : NatState) (old : s.mem 60=n+1) (fit : n+1 < R) :
    ∃ d,BEval R (.set 60 (reg 60-1)) s 1 d ∧ d.mem 60=n ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠60 → d.mem j=s.mem j := by
  let d:=s.put 60 n
  have expr : val R s (reg 60-1) n := by
    refine ⟨?_,(regVal s 60 _ (by decide) old fit).2,?_⟩
    · change s.mem 60-1=n
      omega
    · change 1 < R
      omega
  exact ⟨d,putValue expr,by simp [d,NatState.put],rfl,rfl,fun _ no=>by simp [d,NatState.put,Function.update_of_ne no]⟩

private theorem fits (r : ℕ) (h : r∈fields) : r < 63 := by simp [fields] at h;omega

theorem solution : NativeErrataLastChild.Spec := by
  constructor
  · intro R queue n frame x s low room frameFit source count base row values
    have nums : queue+6*(n+1) < R := room
    obtain ⟨a,step,topA,ai,ao,ha⟩:=decTop (R:=R) s count (by omega)
    have baseA : a.mem 58=queue ∧ a.mem 60=n ∧ a.mem 63=frame :=
      ⟨(ha _ (by decide)).trans source,topA,(ha _ (by decide)).trans base⟩
    obtain ⟨b,sw,b63,b62,bi,bo,hb⟩:=enterSlot a baseA low room frameFit
    have atSlot : wordsAt b.mem (slot queue n) x.words := by
      intro j jb
      have far : 128 ≤ slot queue n+j := by unfold slot;omega
      exact (hb _ (by omega) (by omega)).trans ((ha _ (by omega)).trans (row j jb))
    obtain ⟨c,body,read,_,ci,co,hc⟩:=restoreControls
      (R:=R) (frame:=slot queue n) (k:=0) (rs:=fields) (xs:=x.words)
      (by unfold slot;omega) (by change queue+6*n+0+6 < R;omega) b63 rfl (by decide) fits values (by simpa using atSlot)
    obtain ⟨d,close,baseD,di,doo,hd⟩:=leaveSlot c ((hc 62 (by decide)).trans b62) frameFit
    have pt : d.mem 60=n := (hd _ (by decide)).trans ((hc _ (by decide)).trans ((hb _ (by decide) (by decide)).trans topA))
    have finalFields : fields.map d.mem=x.words := by
      rw [←read]
      exact List.map_congr_left (fun j hj=>hd j (by have := fits j hj;omega))
    have prep : BEval R select s 3 b := .seq step sw
    refine ⟨d,.seq prep (.seq body close),pt,baseD,finalFields,di.trans (ci.trans (bi.trans ai)),
      doo.trans (co.trans (bo.trans ao)),?_⟩
    intro j allowed
    by_cases last : j=63
    · subst j
      exact baseD.trans base.symm
    · have h : j∉fields ∧ j≠60 ∧ j≠62 := by simp [fields,scratch] at allowed ⊢;tauto
      exact (hd j last).trans ((hc j h.1).trans ((hb j h.2.2 last).trans (ha j h.2.1)))
  · have entry : select.room := by dsimp [select,cmds,Cmd.room,Expr.need];decide
    have exitSlot : recover.room := by dsimp [recover,Cmd.room,Expr.need];decide
    exact ⟨entry,(native_save_and_restore_errata_call_frame.2.2 0 fields fits).2,exitSlot⟩
