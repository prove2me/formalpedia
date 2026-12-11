-- Prove2me | solution 1 for DynApproxIdx.Main.native_copy_catalog_references
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:35:35.092844+00:00
-- url     : https://prove2.me/submissions/717bd0ee-5992-48b4-875b-50e0304e4e2b

import Definitions.hex_fa.hex_75.Def_DynApproxIdx_Main_NativeCopyCatalogReferences

open DynApproxIdx.Main DynApproxIdx.Main.NativeCopyCatalogReferences DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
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
private theorem loadVal {R s e p x} (address : val R s e p) (lo : 128 ≤ p) (word : s.mem p=x) (fit : x < R) :
    val R s (Expr.load e) x := by
  refine ⟨(congrArg s.mem address.1).trans word,address.2,?_,?_⟩
  · rw [address.1]
    exact Or.inr lo
  · rw [address.1,word]
    exact fit
private theorem storeValue {R addr arg s index value} (a : val R s addr index) (b : val R s arg value)
    (low : 128 ≤ index) : BEval R (.store addr arg) s 1 (s.put index value) := by
  rw [←a.1,←b.1]
  exact .store a.2 (Or.inr (a.1 ▸ low)) b.2

theorem solution : NativeCopyCatalogReferences.Spec := by
  constructor
  · intro R src dst refs s lowS lowD hiS hiD separate srcReg sizeReg destReg words values
    let n:=refs.length
    have bound : n < R := by change src+n < R at hiS;omega
    have traverse (fuel i : ℕ) (u : NatState) (remaining : i+fuel=n)
        (config : u.mem 8=src ∧ u.mem 9=n ∧ u.mem 60=dst ∧ u.mem 62=i)
        (data : wordsAt u.mem src refs) (copied : ∀j,i ≤ n → j < i → u.mem (dst+j)=refs[j]!) :
        ∃ d,BEval R NativeCopyCatalogReferences.loop u (3*fuel+1) d ∧ wordsAt d.mem dst refs ∧ wordsAt d.mem src refs ∧
          d.mem 62=n ∧ d.input=u.input ∧ d.output=u.output ∧
          ∀ j,j≠62 → (j < dst ∨ dst+n ≤ j) → d.mem j=u.mem j := by
      induction fuel generalizing i u with
      | zero =>
        have endAt : i=n := by omega
        subst i
        have test : (reg 9).eval u.mem ≤ (reg 62).eval u.mem := by
          change u.mem 9 ≤ u.mem 62
          rw [config.2.1,config.2.2.2]
        exact ⟨u,.stop ⟨(regVal u 62 _ (by decide) config.2.2.2 bound).2,(regVal u 9 _ (by decide) config.2.1 bound).2⟩ test,
          fun j h=>copied j le_rfl h,data,config.2.2.2,rfl,rfl,fun _ _ _=>rfl⟩
      | succ fuel ih =>
        have ii : i < n := by omega
        have readIndex := regVal u 62 _ (by decide) config.2.2.2 (ii.trans bound)
        obtain ⟨u8,u9,u60,u62⟩:=config
        let p:=refs[i]!
        have pFit : p < R := by
          have inRefs : i < refs.length := ii
          rw [show p=refs[i] from List.getElem!_of_getElem? (List.getElem?_eq_getElem inRefs)]
          exact values _ (List.getElem_mem inRefs)
        let v:=u.put (dst+i) p
        let w:=v.put 62 (i+1)
        have writeRow : BEval R copy u 1 v :=
          storeValue (addVal (regVal u 60 _ (by decide) u60 (by omega)) readIndex)
            (loadVal (addVal (regVal u 8 _ (by decide) u8 (by omega)) readIndex) (by omega) (data i ii) pFit) (by omega)
        have noWrite (j : ℕ) (h : j≠dst+i) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne h]
        have inc : BEval R (incr 62) v 1 w :=
          putValue (addVal (regVal v 62 _ (by decide) ((noWrite 62 (by omega)).trans u62) (ii.trans bound))
            (⟨rfl,by change 1 < R;omega⟩ : val R v 1 1))
        have ignore (j : ℕ) (a : j≠62) (b : j≠dst+i) : w.mem j=u.mem j := by
          simp [w,NatState.put,Function.update_of_ne a,noWrite j b]
        have args : w.mem 8=src ∧ w.mem 9=n ∧ w.mem 60=dst ∧ w.mem 62=i+1 :=
          ⟨(ignore _ (by decide) (by omega)).trans u8,(ignore _ (by decide) (by omega)).trans u9,
            (ignore _ (by decide) (by omega)).trans u60,by simp [w,NatState.put]⟩
        have fromSrc : wordsAt w.mem src refs := by
          intro j jb
          change j < n at jb
          change src+n ≤ dst ∨ dst+n ≤ src at separate
          exact (ignore _ (by omega) (by omega)).trans (data j jb)
        have toDst (j : ℕ) (_ : i+1 ≤ n) (lt : j < i+1) : w.mem (dst+j)=refs[j]! := by
          by_cases equal : j=i
          · subst j
            simp [w,v,NatState.put,Function.update_of_ne (by omega : dst+i≠62),p]
          · exact (ignore _ (by omega) (by omega)).trans (copied j (by omega) (by omega))
        obtain ⟨d,more,correct,source,done,di,doo,frame⟩:=ih (i+1) w (by omega) args fromSrc toDst
        have test : (reg 62).eval u.mem < (reg 9).eval u.mem := by change u.mem 62 < u.mem 9;rwa [u62,u9]
        have ex : BEval R NativeCopyCatalogReferences.loop u (1+(1+1)+(3*fuel+1)) d :=
          .more ⟨readIndex.2,(regVal u 9 _ (by decide) u9 bound).2⟩ test (.seq writeRow inc) more
        refine ⟨d,by simpa only [show 1+(1+1)+(3*fuel+1)=3*(fuel+1)+1 by omega] using ex,correct,source,done,di,doo,?_⟩
        intro j ne off
        exact (frame j ne off).trans (ignore j ne (by omega))
    let t:=s.put 62 0
    have init : BEval R (.set 62 0) s 1 t := .set (by change 0 < R;omega)
    have lowFrame (j : ℕ) (ne : j≠62) : t.mem j=s.mem j := by simp [t,NatState.put,Function.update_of_ne ne]
    have inputData : wordsAt t.mem src refs := fun j jb=>(lowFrame _ (by omega)).trans (words j jb)
    have core : t.mem 8=src ∧ t.mem 9=n ∧ t.mem 60=dst ∧ t.mem 62=0 :=
      ⟨(lowFrame 8 (by decide)).trans srcReg,(lowFrame 9 (by decide)).trans sizeReg,(lowFrame 60 (by decide)).trans destReg,by simp [t,NatState.put]⟩
    obtain ⟨d,run,final,source,done,di,doo,frame⟩:=traverse n 0 t (by omega) core inputData (by intro j _ lower;omega)
    have full : BEval R program s (1+(3*n+1)) d := .seq init run
    exact ⟨d,by simpa only [show 1+(3*n+1)=3*n+2 by omega] using full,final,source,done,di,doo,
      fun j ne out=>(frame j ne out).trans (lowFrame j ne)⟩
  · dsimp [program,NativeCopyCatalogReferences.loop,copy,incr,Cmd.room,Expr.need]
    decide
