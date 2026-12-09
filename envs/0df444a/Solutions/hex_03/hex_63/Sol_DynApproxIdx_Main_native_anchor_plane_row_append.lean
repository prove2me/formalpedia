-- Prove2me | solution 1 for DynApproxIdx.Main.native_anchor_plane_row_append
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:17:14.264912+00:00
-- url     : https://prove2.me/submissions/a2989003-8895-49c3-893a-11c9be336864

import Definitions.hex_75.hex_ab.Def_DynApproxIdx_Main_AnchorPlaneRows
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.AnchorPlaneRows
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
private theorem highCol (b k f i:ℕ) : 128 ≤ column b k f i:=by unfold column cell;omega
private theorem highId (b k i:ℕ) : 128 ≤ identifier b k i:=by unfold identifier cell;omega
@[simp] private theorem colEq {b k f g i j:ℕ}:column b k f i=column b k g j ↔ f=g ∧ i=j:=by simp [column,cell,addr,Nat.pair_eq_pair]
@[simp] private theorem idEq {b k i j:ℕ}:identifier b k i=identifier b k j ↔ i=j:=by simp [identifier,cell,Nat.pair_eq_pair]
@[simp] private theorem idCol {b k i f j:ℕ}:identifier b k i≠column b k f j:=by simp [identifier,column,cell,Nat.pair_eq_pair]
@[simp] private theorem colId {b k i f j:ℕ}:column b k f j≠identifier b k i:=Ne.symm idCol
private theorem store (R:ℕ) {s:NatState} (p e:Expr) (i x:ℕ) (ps:p.small R s.mem) (ext:128 ≤ i)
    (vs:e.small R s.mem) (ep:p.eval s.mem=i) (ex:e.eval s.mem=x):
    BEval R (.store p e) s 1 (s.put i x):=by
  rw [←ep,←ex];exact .store ps (Or.inr (ep ▸ ext)) vs
private def Args (s:NatState) (b bank i x y id:ℕ) := s.mem 59=b ∧ s.mem 58=bank ∧ s.mem 4=i ∧
  s.mem 51=x ∧ s.mem 52=y ∧ s.mem 53=id
private theorem putArgs (s:NatState) {b bank i x y id p:ℕ} (a:Args s b bank i x y id) (v:ℕ) (high:128 ≤ p):
    Args (s.put p v) b bank i x y id:=by
  have ne {j:ℕ} (h:j<64):j≠p:=by omega
  simpa only [Args,NatState.put,Function.update_of_ne (ne (by decide : 59<64)),Function.update_of_ne (ne (by decide : 58<64)),
    Function.update_of_ne (ne (by decide : 4<64)),Function.update_of_ne (ne (by decide : 51<64)),
    Function.update_of_ne (ne (by decide : 52<64)),Function.update_of_ne (ne (by decide : 53<64))] using a
private theorem rowRun {R b bank i x y id:ℕ} {s:NatState} (h:Args s b bank i x y id)
    (rb:b<R) (rk:bank<R) (ri:i<R) (rx:x<R) (ry:y<R) (rd:id<R) (hr:128<R):
    BEval R writeRow s 5 (install s b bank i x y id):=by
  let c0:=column b bank 0 i;let c1:=column b bank 1 i;let c7:=column b bank 7 i
  let p:=identifier b bank i
  let a:=s.put c0 x;let u:=a.put c1 y;let v:=u.put c7 i;let z:=v.put p id
  have aa:Args a b bank i x y id:=putArgs s h x (highCol b bank 0 i)
  have au:Args u b bank i x y id:=putArgs a aa y (highCol b bank 1 i)
  have av:Args v b bank i x y id:=putArgs u au i (highCol b bank 7 i)
  have az:Args z b bank i x y id:=putArgs v av id (highId b bank i)
  have col (q:NatState) (args:Args q b bank i x y id) (f:ℕ) (hf:f<R) :
      let E:=target false (address (.lit f) 0 0 (reg 4))
      E.small R q.mem ∧ E.eval q.mem=column b bank f i:=by
    obtain ⟨hb,hk,hi,hx,hy,hd⟩:=args
    simp [target,index,address,column,cell,addr,Expr.small,Expr.eval,Op.nat,Outside,hb,hk,hi,rb,rk,ri,hr,hf]
    all_goals omega
  have ptr:
      (target true (128+reg 4)).small R v.mem ∧ (target true (128+reg 4)).eval v.mem=p:=by
    obtain ⟨hb,hk,hi,_,_,_⟩:=av
    simp [target,index,p,identifier,cell,Expr.small,Expr.eval,Op.nat,Outside,hb,hk,hi,rb,rk,ri,hr];omega
  have setreg : BEval R (incr 4) z 1 (z.put 4 (i+1)):=by
    change BEval _ (.set 4 (reg 4+1)) _ _ _;rw [←az.2.2.1]
    exact .set ⟨⟨Or.inl (by decide),az.2.2.1 ▸ ri⟩,by change 1<R; omega⟩
  have A:=col s h 0 (by omega);have B:=col a aa 1 (by omega);have C:=col u au 7 (by omega)
  let E (f:ℕ):=target false (address (.lit f) 0 0 (reg 4))
  have s0:BEval R (.store (E 0) (reg 51)) s 1 a:=
    store R (E 0) (reg 51) c0 x A.1 (highCol b bank 0 i) ⟨Or.inl (by decide),h.2.2.2.1 ▸ rx⟩ A.2 h.2.2.2.1
  have s1:BEval R (.store (E 1) (reg 52)) a 1 u:=
    store R (E 1) (reg 52) c1 y B.1 (highCol b bank 1 i) ⟨Or.inl (by decide),aa.2.2.2.2.1 ▸ ry⟩ B.2 aa.2.2.2.2.1
  have s7:BEval R (.store (E 7) (reg 4)) u 1 v:=
    store R (E 7) (reg 4) c7 i C.1 (highCol b bank 7 i) ⟨Or.inl (by decide),au.2.2.1 ▸ ri⟩ C.2 au.2.2.1
  have sid:BEval R (.store (target true (128+reg 4)) (reg 53)) v 1 z:=
    store R _ (reg 53) p id ptr.1 (highId b bank i) ⟨Or.inl (by decide),av.2.2.2.2.2 ▸ rd⟩ ptr.2 av.2.2.2.2.2
  exact .seq s0 (.seq s1 (.seq s7 (.seq sid (.seq setreg (.skip _)))))
private theorem rowAppended {b k x y id:ℕ} {s:NatState} {pts:Points} (h:Rows b k s.mem pts):
    Rows b k (install s b k pts.length x y id).mem (pts++[(x,y,id)]) :=by
  let n:=pts.length
  have ne (f j:ℕ) : column b k f j≠4:=by have:=highCol b k f j;omega
  have val (j:ℕ) : identifier b k j≠4:=by have:=highId b k j;omega
  constructor
  · simp [install,NatState.put]
  · intro j hj
    by_cases before:j<pts.length
    · have eq:point (pts++[(x,y,id)]) j=point pts j:=by simp [point,List.getElem?_append_left before]
      obtain ⟨u,v,z,a⟩:=h.2 j before
      simp [install,NatState.put,Function.update_of_ne,ne,val,eq,show j≠pts.length by omega,u,v,z,a]
    · have eq:j=pts.length:=by simp at hj;omega
      subst j
      simp [install,NatState.put,Function.update_of_ne,ne,val,point]

theorem solution (pts:Points) (base bank x y id σ w pc:ℕ) (s:NatState) (P:Program)
    (ω:ℕ→BitVec w) (st:Config w) (rows:Rows base bank s.mem pts)
    (rbase:s.mem 59=base) (rbank:s.mem 58=bank) (xx:s.mem 51=x) (yy:s.mem 52=y) (ii:s.mem 53=id)
    (baseFit:base<cap σ) (bankFit:bank<cap σ) (countFit:pts.length<cap σ)
    (xFit:x<cap σ) (yFit:y<cap σ) (idFit:id<cap σ)
    (wide:(8*(writeRow.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (entry:st.pc=pc) (code:At P pc (writeRow.emit.code pc)) (start:Matches s (view st)) :
    let t:=install s base bank pts.length x y id
    ∃ j,j≤5*(writeRow.emit.size+2) ∧ (run P ω st j).pc=pc+writeRow.emit.size ∧ Matches t (view (run P ω st j)) ∧
      Rows base bank t.mem (pts++[(x,y,id)]) ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos := by
  intro t
  have large:128<cap σ:=by
    unfold cap;have le:=Nat.pow_le_pow_left (by omega : 3≤σ+3) 8;omega
  have path:=rowRun (s:=s) ⟨rbase,rbank,rows.1,xx,yy,ii⟩ baseFit bankFit countFit xFit yFit idFit large
  have room:writeRow.room:=by repeat' first | apply And.intro | exact True.intro | decide
  obtain ⟨j,time,pc',state,inside,frame⟩:=native_command_link writeRow room σ w wide s t 5 path P ω pc st entry code start
  exact ⟨j,by simpa [Nat.mul_comm] using time,pc',state,rowAppended rows,rfl,rfl,fun i hi=>(inside i hi).2.2,fun i hi=>(frame i hi).1⟩
