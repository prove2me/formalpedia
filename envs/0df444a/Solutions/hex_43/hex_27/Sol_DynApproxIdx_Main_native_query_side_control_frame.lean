-- Prove2me | solution 1 for DynApproxIdx.Main.native_query_side_control_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:05:20.941545+00:00
-- url     : https://prove2.me/submissions/668e993d-1a8d-4361-965e-dccab9084525

import Definitions.hex_96.hex_a0.Def_DynApproxIdx_Main_NativeQuerySideControl
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeQuerySideControl DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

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


private theorem keep (u : NatState) (p v j : ℕ) (off : j≠p) : (u.put p v).mem j=u.mem j := by
  simp [NatState.put,Function.update_of_ne off]
private theorem assign {R r v : ℕ} {u : NatState} {e : Expr} (fit : e.small R u.mem) (eq : e.eval u.mem=v) :
    BEval R (.set r e) u 1 (u.put r v) := by subst v;exact .set fit
private theorem small {R r v : ℕ} {u : NatState} (idx : r<64) (fit : v<R) (atR : u.mem r=v) :
    (reg r).small R u.mem := ⟨Or.inl idx,atR.symm ▸ fit⟩
private theorem savedFit (j : ℕ) (h : j∈saved) : j<63 := by simp [saved] at h;omega
private theorem requestFit (j : ℕ) (h : j∈request) : j<63 := by simp [request] at h;omega

theorem solution : NativeQuerySideControl.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R frame controls values s low fit ptr available lengths vals stored
    let x:=s.mem 61
    let y:=s.mem 59
    have readX : controls[0]! = x := by rw [←available];rfl
    have readY : controls[1]! = y := by rw [←available];rfl
    have controlFit (j : ℕ) (h : j∈saved) : j<63 ∧ s.mem j<R := by
      exact ⟨savedFit j h,vals _ (List.mem_append_left _ (available ▸ List.mem_map.mpr ⟨j,h,rfl⟩))⟩
    obtain ⟨u,spill,savedWords,u63,ui,uo,heapU⟩:=native_save_and_restore_errata_call_frame.1 R frame 6 saved s low
      (by change frame+10<R;omega) ptr controlFit
    have xAt : u.mem 61=x := heapU _ (Or.inl (by omega))
    have yAt : u.mem 59=y := heapU _ (Or.inl (by omega))
    let a:=u.put 30 x
    let b:=a.put 29 y
    have setX : BEval R (.set 30 (reg 61)) u 1 a := assign (small (by decide)
      (controlFit 61 (by decide)).2 xAt) xAt
    have ay : a.mem 59=y := (keep _ _ _ _ (by decide)).trans yAt
    have setY : BEval R (.set 29 (reg 59)) a 1 b := assign (small (by decide)
      (controlFit 59 (by decide)).2 ay) ay
    have keepB (j : ℕ) (h₁ : j≠30) (h₂ : j≠29) : b.mem j=u.mem j :=
      (keep _ _ _ _ h₂).trans (keep _ _ _ _ h₁)
    have b63 : b.mem 63=frame := (keepB _ (by decide) (by decide)).trans u63
    have valuesFit : ∀j∈values,j<R := fun j h=>vals _ (List.mem_append_right _ h)
    have boot : wordsAt b.mem (frame+10) values := by
      intro j jb
      rw [keepB _ (by omega) (by omega),heapU _ (.inr (by change frame+10≤frame+10+j;omega))]
      exact stored j jb
    obtain ⟨v,args,fields,v63,vi,vo,heapV⟩:=restoreControls (R:=R) (frame:=frame) (k:=10) (rs:=request)
      (xs:=values) low (by change frame+17<R;exact fit) b63 lengths (by decide) requestFit valuesFit boot
    have y35 : v.mem 35=values[4]! := by rw [←fields];rfl
    have fit35 : values[4]!<R := by
      have index : 4<values.length := by omega
      exact valuesFit _ (by rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem index];exact List.getElem_mem ..)
    let d:=v.put 57 (values[4]!)
    have cursor : BEval R (.set 57 (reg 35)) v 1 d := assign (small (by decide) fit35 y35) y35
    have actual : BEval R prepare s 14 d := .seq spill (.seq setX (.seq setY (.seq args cursor)))
    have eq (j : ℕ) (lo : 128≤j) : d.mem j=u.mem j :=
      (keep _ _ _ _ (by omega)).trans ((heapV _ (by simp [request];omega)).trans (keepB _ (by omega) (by omega)))
    refine ⟨d,actual,(keep _ _ _ _ (by decide)).trans v63,?_,?_,?_,?_,by simp [d,NatState.put],vi.trans ui,
      vo.trans uo,fun j lo off=>(eq j lo).trans (heapU j off)⟩
    · intro j jb
      rw [eq _ (by omega)]
      simpa only [available] using savedWords j (by rw [available];exact jb)
    · rw [←fields]
      simp [d,request,NatState.put,Function.update_of_ne]
    · rw [readX,keep _ _ _ _ (by decide),heapV _ (by decide)]
      simp [b,a,NatState.put]
    · rw [readY,keep _ _ _ _ (by decide),heapV _ (by decide)]
      simp [b,NatState.put]
  · intro R frame journal controls s low fit ptr jAt jFit length controlFit controlsAt
    obtain ⟨u,write,stored,u63,ui,uo,heapU⟩:=native_save_and_restore_errata_call_frame.1 R frame 16 [60] s
      low (by change frame+17<R;exact fit) ptr (by intro j h;simp at h;subst j;exact ⟨by decide,jAt.symm ▸ jFit⟩)
    have prior : wordsAt u.mem (frame+6) controls := by
      intro j jb
      have j4 : j<4 := by omega
      rw [heapU _ (.inl (by omega))]
      exact controlsAt j jb
    have savedJournal : u.mem (frame+16)=journal := by simpa [jAt] using stored 0 (by change 0<1;decide)
    obtain ⟨d,restore,bound,d63,di,doo,heapD⟩:=restoreControls (R:=R) (frame:=frame) (k:=6) (rs:=saved)
      (xs:=controls) low (by change frame+10<R;omega) u63 length (by decide) savedFit controlFit prior
    refine ⟨d,.seq write restore,d63,(heapD _ (by simp [saved];omega)).trans savedJournal,bound,
      di.trans ui,doo.trans uo,?_⟩
    intro j high no
    exact (heapD _ (by simp [saved];omega)).trans (heapU _ (by simp;omega))
  · exact ⟨(native_save_and_restore_errata_call_frame.2.2 6 saved savedFit).1,
      by dsimp [Cmd.room,Expr.need];decide,by dsimp [Cmd.room,Expr.need];decide,
      (native_save_and_restore_errata_call_frame.2.2 10 request requestFit).2,by dsimp [Cmd.room,Expr.need];decide⟩
  · exact ⟨(native_save_and_restore_errata_call_frame.2.2 16 [60] (by intro j h;simp at h;omega)).1,
      (native_save_and_restore_errata_call_frame.2.2 6 saved savedFit).2⟩
