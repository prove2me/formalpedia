-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_catalog_slice_pair
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T22:02:05.400107+00:00
-- url     : https://prove2.me/submissions/5ddff487-a8a9-47f8-97f6-387f5a5614e4

import Definitions.hex_5e.hex_ab.Def_DynApproxIdx_Main_NativeCatalogSlice
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeCatalogSlice DynApproxIdx.Main.NativeAnchorKeyCompare
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
private abbrev Value (R:ℕ) (s:NatState) (e:Expr) (x:ℕ):=e.eval s.mem=x ∧ e.small R s.mem
private theorem vreg {R:ℕ} (s:NatState) (r v:ℕ) (small:r<64) (eq:s.mem r=v) (fit:v<R):Value R s (reg r) v:=⟨eq,Or.inl small,eq ▸ fit⟩
private theorem vlit {R:ℕ} (s:NatState) (v:ℕ) (fit:v<R):Value R s (.lit v) v:=⟨rfl,fit⟩
private theorem vbin {R:ℕ} {s:NatState} (op:RangeTree.RAM.Op) {e f:Expr} {x y:ℕ} (h:Value R s e x) (g:Value R s f y):Value R s (.bin op e f) (op.nat x y):=by
  exact ⟨by change op.nat (e.eval s.mem) (f.eval s.mem)=_;rw [h.1,g.1],h.2,g.2⟩
private theorem vcoord {R:ℕ} {s:NatState} (back:Bool) {e f:Expr} {x y:ℕ} (h:Value R s e x) (g:Value R s f y):Value R s (coord back e f) (position back x y):=by
  cases back <;>first|exact vbin .add h g|exact vbin .sub h g
private theorem indirect {R r p j v:ℕ} {s:NatState} (pr:Value R s (reg r) p) (index:j<R) (lo:128 ≤ p) (fit:v<R) (word:s.mem (p+j)=v):Value R s (atWord r j) v:=by
  have eq:(NativeCatalogSlice.addr r j).eval s.mem=p+j:=by exact congrArg (·+j) pr.1
  have val:s.mem ((NativeCatalogSlice.addr r j).eval s.mem)=v:=by rw [eq];exact word
  exact ⟨val,⟨pr.2,index⟩,Or.inr (eq ▸ (by omega)),val ▸ fit⟩
private theorem setVal {R r n:ℕ} {s:NatState} {e:Expr} (v:Value R s e n):BEval R (.set r e) s 1 (s.put r n):=by rw [←v.1];exact .set v.2
private theorem storeVal {R r p j n:ℕ} {s:NatState} {e:Expr} (v:Value R s e n) (pr:Value R s (reg r) p) (index:j<R) (lo:128 ≤ p):
    BEval R (.store (NativeCatalogSlice.addr r j) e) s 1 (s.put (p+j) n):=by
  have ep:(NativeCatalogSlice.addr r j).eval s.mem=p+j:=by exact congrArg (·+j) pr.1
  rw [←ep,←v.1];exact .store ⟨pr.2,index⟩ (Or.inr (ep ▸ (by omega))) v.2
private def Frame (p:ℕ) (s t:NatState):Prop:=
  ∀j,j∉NativeCatalogSlice.scratch → (j<p ∨ p+6 ≤ j) → t.mem j=s.mem j
private theorem Frame.set {p:ℕ} {s t:NatState} (f:Frame p s t) (r v:ℕ) (ok:r∈NativeCatalogSlice.scratch):
    Frame p s (t.put r v):=by
  intro j no h
  have ne:j≠r:=fun eq=>no (eq ▸ ok)
  simpa [NatState.put,Function.update_of_ne ne] using f j no h
private theorem Frame.store {p:ℕ} {s t:NatState} (f:Frame p s t) (k v:ℕ) (ok:k<6):
    Frame p s (t.put (p+k) v):=by
  intro j no h;simpa [NatState.put,Function.update_of_ne (by omega : j≠p+k)] using f j no h
private theorem Frame.reg {p:ℕ} {s t:NatState} (f:Frame p s t) (ph:128 ≤ p) (j:ℕ) (small:j<64) (other:j∉NativeCatalogSlice.scratch):
    t.mem j=s.mem j:=f j other (Or.inl (by omega))
private theorem Frame.descriptor {p a:ℕ} {s t:NatState} (f:Frame p s t) (pa:128 ≤ a) (sep:a+5<p ∨ p+5<a)
    (j:ℕ) (small:j<6):t.mem (a+j)=s.mem (a+j):=by
  apply f
  · simp [NativeCatalogSlice.scratch];omega
  · omega
private theorem savedValue {R p:ℕ} {s t:NatState} (f:Frame p s t) (ph:128 ≤ p) (j w:ℕ)
    (small:j<64) (un:j∉NativeCatalogSlice.scratch) (hw:s.mem j=w) (fit:w<R):Value R t (reg j) w:=
  vreg t _ _ small ((f.reg ph _ small un).trans hw) fit
theorem solution (back:Bool) (x y:Slice) (a b p u v σ:ℕ) (s:NatState)
    (pa:128 ≤ a) (pb:128 ≤ b) (ph:128 ≤ p) (af:a+5<cap σ) (bf:b+5<cap σ) (hf:p+5<cap σ)
    (ad:a+5<p ∨ p+5<a) (bd:b+5<p ∨ p+5<b)
    (aR:s.mem 26=a) (bR:s.mem 30=b) (hR:s.mem 31=p) (uR:s.mem 24=u) (vR:s.mem 25=v)
    (ar:atSlice s.mem a x) (br:atSlice s.mem b y) (ax:∀i∈words x,i<cap σ) (by_:∀i∈words y,i<cap σ)
    (hu:u ≤ x.size) (hv:v ≤ y.size) :
    ∃t,BEval (cap σ) (loadPair back) s 15 t ∧ t.mem 16=x.directory ∧ t.mem 17=y.directory ∧
      t.mem 42=x.tag ∧ t.mem 59=y.tag ∧ t.mem 19=position back x.start u ∧ t.mem 20=position back y.start v ∧
      t.mem 21=min (x.size-u) (y.size-v) ∧ Header p (x.size-u) (y.size-v) x.doc y.doc t.mem ∧
      t.input=s.input ∧ t.output=s.output ∧ (∀j,j∉NativeCatalogSlice.scratch → (j<p ∨ p+6 ≤ j) → t.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*((loadPair back).degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc ((loadPair back).emit.code pc) → Matches s (view st) →
        ∃ j,j ≤ 15*((loadPair back).emit.size+2) ∧ (run P ω st j).pc=pc+(loadPair back).emit.size ∧ Matches t (view (run P ω st j)) ∧
          (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  let R:=cap σ
  have big:128<R:=by dsimp [R,cap];have le:=Nat.pow_le_pow_left (by omega : 3 ≤ σ+3) 8;omega
  have ux:u<R:=by have z:=ax x.size (by simp [words]);change x.size< R at z;omega
  have vy:v<R:=by have z:=by_ y.size (by simp [words]);change y.size< R at z;omega
  let s0:=s
  have aSmall:a<R:=by change a<cap σ;omega
  have bSmall:b<R:=by change b<cap σ;omega
  have pSmall:p<R:=by change p<cap σ;omega
  have f0:Frame p s s0:=fun _ _ _=>rfl
  have getX {t:NatState} (f:Frame p s t) (j:ℕ) (hj:j<6):
      Value R t (atWord 26 j) ((words x)[j]'(by simpa [words] using hj)):=
    indirect (savedValue f ph 26 a (by decide) (by decide) aR aSmall) (by omega) pa
      (ax _ (List.getElem_mem _)) ((f.descriptor pa ad j hj).trans (ar j hj))
  have getY {t:NatState} (f:Frame p s t) (j:ℕ) (hj:j<6):
      Value R t (atWord 30 j) ((words y)[j]'(by simpa [words] using hj)):=
    indirect (savedValue f ph 30 b (by decide) (by decide) bR bSmall) (by omega) pb
      (by_ _ (List.getElem_mem _)) ((f.descriptor pb bd j hj).trans (br j hj))
  have xSize:=ax x.size (by simp [words])
  have ySize:=by_ y.size (by simp [words])
  have leftFit:x.size-u<R:=(Nat.sub_le ..).trans_lt xSize
  have rightFit:y.size-v<R:=(Nat.sub_le ..).trans_lt ySize
  let s1:=s0.put 16 (x.directory)
  have e0:=setVal (r:=16) (getX f0 0 (by decide))
  have f1:Frame p s s1:=f0.set 16 _ (by decide)
  let s2:=s1.put 17 (y.directory)
  have e1:=setVal (r:=17) (getY f1 0 (by decide))
  have f2:Frame p s s2:=f1.set 17 _ (by decide)
  let s3:=s2.put 42 (x.tag)
  have e2:=setVal (r:=42) (getX f2 1 (by decide))
  have f3:Frame p s s3:=f2.set 42 _ (by decide)
  let s4:=s3.put 59 (y.tag)
  have e3:=setVal (r:=59) (getY f3 1 (by decide))
  have f4:Frame p s s4:=f3.set 59 _ (by decide)
  let s5:=s4.put 19 (position back x.start u)
  have e4:=setVal (r:=19) (vcoord back (getX f4 4 (by decide))
    (savedValue f4 ph 24 u (by decide) (by decide) uR ux))
  have f5:Frame p s s5:=f4.set 19 _ (by decide)
  let s6:=s5.put 20 (position back y.start v)
  have e5:=setVal (r:=20) (vcoord back (getY f5 4 (by decide))
    (savedValue f5 ph 25 v (by decide) (by decide) vR vy))
  have f6:Frame p s s6:=f5.set 20 _ (by decide)
  let s7:=s6.put 4 (x.size-u)
  have e6:=setVal (r:=4) (vbin .sub (getX f6 5 (by decide))
    (savedValue f6 ph 24 u (by decide) (by decide) uR ux))
  have f7:Frame p s s7:=f6.set 4 _ (by decide)
  let s8:=s7.put 5 (y.size-v)
  have e7:=setVal (r:=5) (vbin .sub (getY f7 5 (by decide))
    (savedValue f7 ph 25 v (by decide) (by decide) vR vy))
  have f8:Frame p s s8:=f7.set 5 _ (by decide)
  let s9:=s8.put 21 (min (x.size-u) (y.size-v))
  have e8:=setVal (r:=21) (vbin .min (vreg s8 4 (x.size-u) (by decide) (by simp [s8,s7,NatState.put]) leftFit)
    (vreg s8 5 (y.size-v) (by decide) (by simp [s8,NatState.put]) rightFit))
  have f9:Frame p s s9:=f8.set 21 _ (by decide)
  let s10:=s9.put (p+0) (x.size-u)
  have e9:=storeVal (j:=0) ((vreg s9 4 (x.size-u) (by decide) (by simp [s9,s8,s7,NatState.put]) leftFit))
    (savedValue f9 ph 31 p (by decide) (by decide) hR pSmall) (by omega) ph
  have f10:Frame p s s10:=f9.store 0 _ (by decide)
  let s11:=s10.put (p+1) (y.size-v)
  have e10:=storeVal (j:=1) ((vreg s10 5 (y.size-v) (by decide) (by simp [s10,s9,s8,NatState.put,Function.update_of_ne (by omega : 5≠p),Function.update_of_ne (by omega : 5≠p+0)]) rightFit))
    (savedValue f10 ph 31 p (by decide) (by decide) hR pSmall) (by omega) ph
  have f11:Frame p s s11:=f10.store 1 _ (by decide)
  let s12:=s11.put (p+2) (x.doc.root)
  have e11:=storeVal (j:=2) (getX f11 2 (by decide))
    (savedValue f11 ph 31 p (by decide) (by decide) hR pSmall) (by omega) ph
  have f12:Frame p s s12:=f11.store 2 _ (by decide)
  let s13:=s12.put (p+3) (x.doc.inverseBase)
  have e12:=storeVal (j:=3) (getX f12 3 (by decide))
    (savedValue f12 ph 31 p (by decide) (by decide) hR pSmall) (by omega) ph
  have f13:Frame p s s13:=f12.store 3 _ (by decide)
  let s14:=s13.put (p+4) (y.doc.root)
  have e13:=storeVal (j:=4) (getY f13 2 (by decide))
    (savedValue f13 ph 31 p (by decide) (by decide) hR pSmall) (by omega) ph
  have f14:Frame p s s14:=f13.store 4 _ (by decide)
  let s15:=s14.put (p+5) (y.doc.inverseBase)
  have e14:=storeVal (j:=5) (getY f14 3 (by decide))
    (savedValue f14 ph 31 p (by decide) (by decide) hR pSmall) (by omega) ph
  have f15:Frame p s s15:=f14.store 5 _ (by decide)
  have path:BEval R (loadPair back) s 15 s15:=
    .seq e0 (.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (
      .seq e7 (.seq e8 (.seq e9 (.seq e10 (.seq e11 (.seq e12 (.seq e13 (.seq e14 (.skip _)))))))))))))))
  have regs (j:ℕ) (hj:j<64):s15.mem j=s9.mem j:=by
    simp only [s15,s14,s13,s12,s11,s10,NatState.put,
      Function.update_of_ne (by omega : j≠p+0),
      Function.update_of_ne (by omega : j≠p+1),
      Function.update_of_ne (by omega : j≠p+2),
      Function.update_of_ne (by omega : j≠p+3),
      Function.update_of_ne (by omega : j≠p+4),
      Function.update_of_ne (by omega : j≠p+5)]
  refine ⟨s15,path,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,rfl,rfl,f15,?_⟩
  · rw [regs _ (by decide)];simp [s9,s8,s7,s6,s5,s4,s3,s2,s1,NatState.put]
  · rw [regs _ (by decide)];simp [s9,s8,s7,s6,s5,s4,s3,s2,NatState.put]
  · rw [regs _ (by decide)];simp [s9,s8,s7,s6,s5,s4,s3,NatState.put]
  · rw [regs _ (by decide)];simp [s9,s8,s7,s6,s5,s4,NatState.put]
  · rw [regs _ (by decide)];simp [s9,s8,s7,s6,s5,NatState.put]
  · rw [regs _ (by decide)];simp [s9,s8,s7,s6,NatState.put]
  · rw [regs _ (by decide)];simp [s9,NatState.put]
  · simp only [s15,s14,s13,s12,s11,s10,NatState.put,Function.update_self,
      Function.update_of_ne (by omega : p+0≠p+1),
      Function.update_of_ne (by omega : p+0≠p+2),
      Function.update_of_ne (by omega : p+0≠p+3),
      Function.update_of_ne (by omega : p+0≠p+4),
      Function.update_of_ne (by omega : p+0≠p+5)]
  · simp only [s15,s14,s13,s12,s11,NatState.put,Function.update_self,
      Function.update_of_ne (by omega : p+1≠p+2),
      Function.update_of_ne (by omega : p+1≠p+3),
      Function.update_of_ne (by omega : p+1≠p+4),
      Function.update_of_ne (by omega : p+1≠p+5)]
  · simp only [s15,s14,s13,s12,NatState.put,Function.update_self,
      Function.update_of_ne (by omega : p+2≠p+3),
      Function.update_of_ne (by omega : p+2≠p+4),
      Function.update_of_ne (by omega : p+2≠p+5)]
  · simp only [s15,s14,s13,NatState.put,Function.update_self,
      Function.update_of_ne (by omega : p+3≠p+4),
      Function.update_of_ne (by omega : p+3≠p+5)]
  · simp only [s15,s14,NatState.put,Function.update_self,
      Function.update_of_ne (by omega : p+4≠p+5)]
  · simp only [s15,NatState.put,Function.update_self]
  · intro w pc st P ω wide entry code start
    have room:(loadPair back).room:=by cases back <;>repeat' first | apply And.intro | exact True.intro | decide
    obtain ⟨j,time,pc',state,inside,peak⟩:=native_command_link _ room σ w wide s s15 15 path P ω pc st entry code start
    exact ⟨j,by simpa [Nat.mul_comm] using time,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
