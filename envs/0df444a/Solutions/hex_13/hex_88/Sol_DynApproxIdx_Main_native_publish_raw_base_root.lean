-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_raw_base_root
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:55:37.227261+00:00
-- url     : https://prove2.me/submissions/86cc7047-826e-4797-b462-d1e6e2098e91

import Definitions.hex_f3.hex_eb.Def_DynApproxIdx_Main_NativeRawBasePublish

open DynApproxIdx.Main DynApproxIdx.Main.NativeRawBasePublish DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (header directory)
set_option maxHeartbeats 1500000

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

private theorem readVal {R s e addr word} (loc : val R s e addr) (high : 128 ≤ addr)
    (atAddr : s.mem addr=word) (fit : word < R) : val R s (.load e) word := by
  refine ⟨(congrArg s.mem loc.1).trans atAddr,loc.2,?_,?_⟩
  · rw [loc.1]
    exact Or.inr high
  · rwa [loc.1,atAddr]



private theorem population {R root n : ℕ} (u : NatState) (big : directory<R) (rootFit : root<R) (nFit : n<R)
    (ptr : u.mem 54=root) (count : (root=0 ∧ n=0) ∨ (128 ≤ root ∧ u.mem (root+12)=n)) :
    BEval R measure u 2 (u.put 5 n) := by
  have guard : (0 : Expr).small R u.mem ∧ (reg 54).small R u.mem :=
    ⟨by change 0<R;unfold directory at big;omega,Or.inl (by decide),ptr.symm ▸ rootFit⟩
  rcases count with ⟨rfl,rfl⟩ | ⟨low,stored⟩
  · have no : (reg 54).eval u.mem ≤ (0 : Expr).eval u.mem := by change u.mem 54 ≤ 0;rw [ptr]
    exact .no guard no (.set (by change 0<R;unfold directory at big;omega))
  · have yes : (0 : Expr).eval u.mem < (reg 54).eval u.mem := by change 0 < u.mem 54;omega
    have address : val R u (reg 54+12) (root+12) := addVal (regVal u 54 _ (by decide) ptr rootFit)
      ⟨rfl,by change 12<R;unfold directory at big;omega⟩
    exact .yes guard yes (putValue (readVal address (by omega) stored nFit))

private theorem write {R addr r v : ℕ} (s : NatState) (big : 128 ≤ addr) (addrFit : addr<R) (rg : r<64)
    (fit : v<R) (atWord : s.mem r=v) :
    BEval R (Cmd.store (.lit addr) (reg r)) s 1 (s.put addr v) := by
  have e : (reg r).eval s.mem=v := atWord
  rw [←e]
  exact .store addrFit (Or.inr big) ⟨Or.inl rg,atWord.symm ▸ fit⟩

theorem solution : NativeRawBasePublish.Spec := by
  constructor
  · intro R top root n s ready
    obtain ⟨big,topFit,rootFit,nFit⟩:=ready.limits
    obtain ⟨six,ptr⟩:=ready.layout
    let u:=s.put 5 n
    have pop := population (R:=R) s big rootFit nFit ptr ready.count
    let a:=u.put (header+8) top
    let b:=a.put directory root
    let d:=b.put (header+3) n
    have t : header+8<R := by unfold header directory at *;omega
    have last : header+3<R := by unfold header directory at *;omega
    have first : BEval R (.store (.lit (header+8)) (reg 6)) u 1 a :=
      write u (by decide) t (by decide) topFit (by simpa [u,NatState.put] using six)
    have second : BEval R (.store (.lit directory) (reg 54)) a 1 b :=
      write a (by decide) big (by decide) rootFit (by simpa [a,u,NatState.put,header] using ptr)
    have third : BEval R (.store (.lit (header+3)) (reg 5)) b 1 d :=
      write b (by decide) last (by decide) nFit (by simp [b,a,u,NatState.put,header,directory])
    refine ⟨d,.seq pop (.seq first (.seq second (.seq third (.skip _)))),
      by simp [d,b,a,u,NatState.put,header,directory],by simp [d,b,NatState.put,header,directory],
      by simp [d,NatState.put],rfl,rfl,?_⟩
    intro j not5 apart
    simp only [changed,List.mem_cons,List.mem_nil_iff,or_false,not_or] at apart
    simp [d,b,a,u,NatState.put,Function.update_of_ne not5,Function.update_of_ne apart.1,
      Function.update_of_ne apart.2.1,Function.update_of_ne apart.2.2]
  · dsimp [program,NativeRawBasePublish.measure,publish,SignatureArena.cell,SignatureArena.pointer,cmds,Cmd.room,Expr.need]
    decide
