-- Prove2me | solution 1 for DynApproxIdx.Main.native_slice_persistent_anchor_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T13:44:46.323747+00:00
-- url     : https://prove2.me/submissions/ed58607d-9c4d-4fe1-ac3e-01e3ea5ec82c

import Definitions.hex_4c.hex_b3.Def_DynApproxIdx_Main_NativeAnchorRowSplit
import Theorems.hex_ee.hex_4b.Thm_DynApproxIdx_Main_native_measured_anchor_allocation
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredAnchorArena
open DynApproxIdx.Main.NativeAnchorRowSplit
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
private theorem joinFlat (a b : Part) : flat (join a b)=flat a++flat b := by cases a <;> cases b <;>simp [join,flat,contents]
private theorem joinTall (axis : Axis) (a b : Part) : tally axis (join a b)=tally axis a+tally axis b := by cases a <;> cases b <;> simp [join,tally,weight]
private theorem joinDepth (a b : Part) : depth (join a b) ≤ 1+max (depth a) (depth b) := by cases a <;>cases b <;>simp [join,depth,height] <;>omega
private theorem rowsSize (t : Tree) : weight .rows t=(contents t).length := by induction t <;>simp_all [weight,contents]
private theorem flatSome (t : Tree) : flat (some t)=contents t := rfl
private theorem routeFlat (t : Tree) (a b : Part) (q : ℕ) :
    flat (separate a b q t).1=flat a++(contents t).take q ∧ flat (separate a b q t).2=(contents t).drop q++flat b := by
  induction t generalizing a b q with
  | leaf x=>cases q <;>simp [separate,joinFlat,flatSome,contents]
  | fork l r il ir=>
    simp only [separate];split
    next less=>
      have hit:q<(contents l).length:=by rwa [←rowsSize]
      obtain ⟨le,ri⟩:=il a (join (some r) b) q
      simp only [contents,List.take_append_of_le_length hit.le,List.drop_append,List.length_append,Nat.sub_eq_zero_of_le hit.le,List.drop_zero,joinFlat,flatSome] at le ri ⊢
      exact ⟨le,by simpa [List.append_assoc] using ri⟩
    next ge=>
      have past:(contents l).length ≤ q:=by rw [←rowsSize];omega
      obtain ⟨le,ri⟩:=ir (join a (some l)) b (q-weight .rows l)
      simp only [contents,List.take_append,List.drop_append,List.take_of_length_le past,List.drop_of_length_le past,List.nil_append,joinFlat,flatSome,rowsSize] at le ri ⊢
      exact ⟨by simpa [List.append_assoc] using le,ri⟩
private theorem routeDepth (t : Tree) (a b : Part) (q : ℕ) :
    let z:=separate a b q t
    depth z.1 ≤ max (max (depth a) (depth b)) (height t)+height t+1 ∧
    depth z.2 ≤ max (max (depth a) (depth b)) (height t)+height t+1 := by
  induction t generalizing a b q with
  | leaf x=>simp only [separate,height];split
            · have :=joinDepth (some (.leaf x)) b;change depth _ ≤ 1+max 0 (depth b) at this;simp only [Prod.fst,Prod.snd];constructor <;>omega
            · have :=joinDepth a (some (.leaf x));change depth _ ≤ 1+max (depth a) 0 at this;simp only [Prod.fst,Prod.snd];constructor <;>omega
  | fork l r il ir=>
    simp only [separate,height];split
    next h=>
      obtain ⟨l1,l2⟩:=il a (join (some r) b) q;have x:=joinDepth (some r) b;change depth _ ≤ 1+max (height r) (depth b) at x;constructor <;>omega
    next h=>
      obtain ⟨r1,r2⟩:=ir (join a (some l)) b (q-weight .rows l);have x:=joinDepth a (some l);change depth _ ≤ 1+max (depth a) (height l) at x;constructor <;>omega
private theorem shape : ShapeSpec := by
  intro q t z;cases t with
  | none=>simp [z,NativeAnchorRowSplit.split,flat,depth]
  | some t=>
    obtain ⟨l,r⟩:=routeFlat t none none q;obtain ⟨a,b⟩:=routeDepth t none none q
    simp only [depth,Option.map_none,Option.getD_none,Nat.max_self,Nat.zero_max] at a b
    simpa [z,NativeAnchorRowSplit.split,flat,depth,two_mul] using And.intro l (And.intro r (And.intro a b))
private def V (R : ℕ) (s : NatState) (x : Expr) (n : ℕ) := x.small R s.mem ∧ x.eval s.mem=n
private theorem regVal {R : ℕ} (s : NatState) (r v : ℕ) (lo:r<64) (bound:v<R) (eq:s.mem r=v) : V R s (reg r) v :=
  ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem litVal {R : ℕ} (s : NatState) (n : ℕ) (lt:n<R) : V R s (.lit n) n := ⟨lt,rfl⟩
private theorem setVal {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by
  obtain ⟨_,rfl⟩:=v;exact .set ‹_›
private theorem keeps {s : NatState} {j v a : ℕ} (h:a≠j) : (s.put j v).mem a=s.mem a := by simp [NatState.put,Function.update_of_ne h]
private def Update (regs : Finset ℕ) (top n : ℕ) (s d : NatState) := (∀j,j∉regs → (j<top ∨ top+n ≤ j) → d.mem j=s.mem j) ∧ d.input=s.input ∧ d.output=s.output
private theorem idle (r : Finset ℕ) (top : ℕ) (s : NatState) : Update r top 0 s s := ⟨fun _ _ _=>rfl,rfl,rfl⟩
private theorem assign (r : Finset ℕ) (top : ℕ) (s : NatState) (j v : ℕ) (mem:j∈r) : Update r top 0 s (s.put j v) :=
  ⟨fun a clear _=>keeps (show a≠j from fun e=>clear (e.symm ▸ mem)),rfl,rfl⟩
private theorem unionUpdate {r top n k s u d} (a : Update r top n s u) (b : Update r (top+n) k u d) :
    Update r top (n+k) s d :=
  ⟨fun j clear far=>(b.1 _ clear (by omega)).trans (a.1 _ clear (by omega)),b.2.1.trans a.2.1,b.2.2.trans a.2.2⟩
private theorem weaker {r r' : Finset ℕ} {top n s d} (h:Update r top n s d) (sub:r⊆r') : Update r' top n s d :=
  ⟨fun j nr far=>h.1 _ (fun h=>nr (sub h)) far,h.2⟩
private theorem movePlaced {R top n p : ℕ} {s d : NatState} {r : Finset ℕ} (sm:∀j∈r,j<64) {t : Tree}
    (heap:placed R top s.mem p t) (f:Update r top n s d) : placed R (top+n) d.mem p t :=
  (native_measured_anchor_allocation R top s).2.1 _ _ _ _ heap (by omega) (fun j hj far=>f.1 _ (fun h=>by have :=sm _ h;omega) (.inl far))
private theorem movePart {R top n p : ℕ} {s d : NatState} {r : Finset ℕ} (sm:∀j∈r,j<64) {t : Part}
    (heap:placedPart R top s.mem p t) (f:Update r top n s d) : placedPart R (top+n) d.mem p t := by
  cases t with
  | none=>exact heap
  | some t=>exact movePlaced sm heap f
private def mergeRegs (right : Bool) : Finset ℕ := {6,7,8,acc right}
private theorem mergeSmall (right : Bool) : ∀j∈mergeRegs right,j<64 := by cases right <;>decide
private theorem placedBounds {R top p : ℕ} {m : ℕ→ℕ} (t : Tree) (h:placed R top m p t) : 128 ≤ p ∧ p+9 ≤ top := by
  cases t <;>exact ⟨h.1,h.2.1⟩
private theorem boundPtr {R top p : ℕ} {m : ℕ→ℕ} (t : Part) (heap:placedPart R top m p t) (room:0<top) : p<top := by
  cases t with
  | none=>change p=0 at heap;omega
  | some t=>have :=(placedBounds t heap).2;omega
private def stick (right : Bool) (t : Tree) (a : Part) := if right then join (some t) a else join a (some t)
private theorem mergeRun (right : Bool) {R top p a : ℕ} {s : NatState} {other : Part} {t : Tree} {x : Expr}
    (low:128 ≤ top) (hi:top+9<R) (xt:V R s x p) (orig:s.mem (acc right)=a) (cur:s.mem 6=top)
    (heap:placed R top s.mem p t) (old:placedPart R top s.mem a other) (size:∀axis,weight axis t+tally axis other<R) :
    ∃ k n d,k ≤ 14 ∧ n ≤ 9 ∧ BEval R (merge right x) s k d ∧ d.mem 6=top+n ∧
      placedPart R (top+n) d.mem (d.mem (acc right)) (stick right t other) ∧ Update (mergeRegs right) top n s d := by
  have asmall:=boundPtr other old (by omega);have asize:a<R:=by omega
  have lit : V R s 0 0:=litVal _ 0 (by omega)
  have va:=regVal (R:=R) s (acc right) a (by cases right <;> decide) asize orig
  cases other with
  | none=>
    change a=0 at old;subst a
    let d:=s.put (acc right) p
    have f:Update (mergeRegs right) top 0 s d:=assign _ _ _ _ _ (by cases right <;>decide)
    have h:=movePlaced (mergeSmall right) heap f
    refine ⟨2,0,d,by decide,by decide,.no ⟨lit.1,va.1⟩ (by rw [va.2,lit.2];omega) (setVal xt),?_,?_,f⟩
    · exact (keeps (by cases right <;>decide : 6≠acc right)).trans cur
    · have eq:d.mem (acc right)=p:=by simp [d,NatState.put]
      rw [eq];cases right <;>exact h
  | some tree=>
    have pos:=(placedBounds tree old).1
    let lhs:=if right then t else tree
    let rhs:=if right then tree else t
    let lp:=if right then p else a
    let rp:=if right then a else p
    let u:=if right then (s.put 7 p).put 8 a else (s.put 8 p).put 7 a
    have args:BEval R (pairArgs right x) s 2 u := by
      cases right
      · exact .seq (setVal xt) (setVal (regVal _ _ _ (by decide) asize ((keeps (by decide : 53≠8)).trans orig)))
      · exact .seq (setVal xt) (setVal (regVal _ _ _ (by decide) asize ((keeps (by decide : 54≠7)).trans orig)))
    have g:Update (mergeRegs right) top 0 s u := by
      cases right <;> exact unionUpdate (assign _ _ _ _ _ (by decide)) (assign _ _ _ _ _ (by decide))
    have unchanged (j : ℕ) (n7:j≠7) (n8:j≠8) : u.mem j=s.mem j:=by
      cases right <;> simp [u,NatState.put,Function.update_of_ne n7,Function.update_of_ne n8]
    have held1:=movePlaced (mergeSmall right) heap g
    have held2:=movePlaced (mergeSmall right) (show placed R top s.mem a tree from old) g
    have h1:placed R top u.mem lp lhs:=by cases right <;>first | exact held1 | exact held2
    have h2:placed R top u.mem rp rhs:=by cases right <;>first | exact held1 | exact held2
    have counts (axis : Axis) : weight axis lhs+weight axis rhs<R := by cases right <;>simpa [lhs,rhs,tally,Nat.add_comm] using size axis
    obtain ⟨v,fork,iv,ov,created,preserve⟩:=(native_measured_anchor_allocation R top u).2.2.2.1 lhs rhs lp rp hi ((unchanged _ (by decide) (by decide)).trans cur)
      (by cases right <;> simp [u,lp,NatState.put]) (by cases right <;>simp [u,rp,NatState.put]) h1 h2 counts
    let w:=v.put (acc right) top
    let d:=w.put 6 (top+9)
    have vt:v.mem 6=top:=(preserve 6 (.inl (by omega))).trans ((unchanged _ (by decide) (by decide)).trans cur)
    have wt:w.mem 6=top:=(keeps (by cases right <;>decide : 6≠acc right)).trans vt
    have loc:=setVal (r:=acc right) (regVal (R:=R) v 6 top (by decide) (by omega) vt)
    have reg6:=regVal (R:=R) w 6 top (by decide) (by omega) wt
    have advance:BEval R (.set 6 (reg 6+9)) w 1 d:=setVal ⟨⟨reg6.1,(litVal _ 9 (by omega : 9<R)).1⟩,by change w.mem 6+9=top+9;rw [wt]⟩
    have fv:Update (mergeRegs right) top 9 u v:=⟨fun i _ far=>preserve i far,iv,ov⟩
    have fw:Update (mergeRegs right) (top+9) 0 v w:=assign _ _ _ _ _ (by cases right <;>decide)
    have fd:Update (mergeRegs right) (top+9) 0 w d:=assign _ _ _ _ _ (by cases right <;>decide)
    have writes:=unionUpdate fw fd
    have done:=movePlaced (mergeSmall right) created writes
    have out:d.mem (acc right)=top:=by rw [keeps (by cases right <;>decide : acc right≠6)];simp [w,NatState.put]
    refine ⟨14,9,d,by decide,by decide,.yes ⟨lit.1,va.1⟩ (by rw [lit.2,va.2];omega) (.seq args (.seq fork (.seq loc (.seq advance (.skip _))))),by simp [d,NatState.put],?_,unionUpdate (unionUpdate g fv) writes⟩
    rw [out];cases right <;> exact done
private theorem regSmall : ∀j∈NativeAnchorRowSplit.regs,j<64 := by decide
private theorem crossReg {r top n s d} (f:Update r top n s d) (low:128 ≤ top) (j : ℕ) (sm:j<64) (clear:j∉r) :
    d.mem j=s.mem j:=f.1 _ clear (.inl (by omega))
private theorem transferPart {R top n s d r j t} (sm:∀i∈r,i<64) (f:Update r top n s d) (low:128 ≤ top) (jr:j<64) (clear:j∉r)
    (heap:placedPart R top s.mem (s.mem j) t) : placedPart R (top+n) d.mem (d.mem j) t := by
  rw [crossReg f low _ jr clear];exact movePart sm heap f
private theorem fieldVal {R p top d v} {s : NatState} {t : Tree} (p0:s.mem 50=p) (heap:placed R top s.mem p t) (inside:top<R) (df:d<R)
    (value:s.mem (p+d)=v) (small:v<R) : V R s (field d) v := by
  have limits:=placedBounds t heap
  simp [V,field,Expr.small,Expr.eval,Op.nat,Outside,p0,value];omega
private structure State (R top q : ℕ) (s : NatState) (t : Tree) (a b : Part) : Prop where
  arena : s.mem 6=top
  key : s.mem 51=q
  current : placed R top s.mem (s.mem 50) t
  left : placedPart R top s.mem (s.mem 53) a
  right : placedPart R top s.mem (s.mem 54) b
private def Fits (R : ℕ) (a b : Part) (t : Tree) := ∀x,tally x a+weight x t+tally x b<R
private def forward (l : Bool) (x y : Tree) := if l then x else y
private def deferred (l : Bool) (x y : Tree) := if l then y else x
private def nextL (l : Bool) (a : Part) (x : Tree) := if l then a else join a (some x)
private def nextR (l : Bool) (b : Part) (y : Tree) := if l then join (some y) b else b
private def nextRank (l : Bool) (q : ℕ) (x : Tree) := q-(if l then 0 else weight .rows x)
private theorem motion (left : Bool) {R top q : ℕ} {s : NatState} {a b : Part} {x y : Tree}
    (st:State R top q s (.fork x y) a b) (low:128 ≤ top) (hi:top+9<R) (fit:q<R) (capacity:Fits R a b (.fork x y)) :
    ∃ k n d,k ≤ 16 ∧ n ≤ 9 ∧ BEval R (travel left) s k d ∧ Update NativeAnchorRowSplit.regs top n s d ∧
       State R (top+n) (nextRank left q x) d (forward left x y) (nextL left a x) (nextR left b y) := by
  let p:=s.mem 50
  let childD:=if left then 5 else 4
  let childF:=if left then 4 else 5
  let count:=if left then 0 else weight .rows x
  let other:=if left then b else a
  have root:=st.current
  have lower:=placedBounds (.fork x y) root
  have raw:=(native_measured_anchor_allocation R top s).1 _ _ root (by omega)
  have lx:placed R top s.mem (s.mem (p+4)) x:=root.2.2.2.2.1
  have ry:placed R top s.mem (s.mem (p+5)) y:=root.2.2.2.2.2
  have hd:placed R top s.mem (s.mem (p+childD)) (deferred left x y):=by cases left <;>first | exact lx | exact ry
  have hf:placed R top s.mem (s.mem (p+childF)) (forward left x y):=by cases left <;>first | exact lx | exact ry
  have db:=placedBounds _ hd;have fb:=placedBounds _ hf
  have deduction:V R s (if left then 0 else field 1) count:=by
    cases left
    · exact fieldVal (d:=1) rfl root (by omega) (by omega) (raw.2.2.1 .rows) (by change weight .rows x<R;have h:=capacity .rows;change tally _ a+(weight _ x+weight _ y)+tally _ b<R at h;omega)
    · exact litVal _ 0 (by omega)
  have qv:=regVal (R:=R) s 51 q (by decide) fit st.key
  let u:=s.put 51 (q-count)
  have start:BEval R (.set 51 (reg 51-(if left then 0 else field 1))) s 1 u:=setVal ⟨⟨qv.1,deduction.1⟩,congrArg₂ Nat.sub qv.2 deduction.2⟩
  let r51:Finset ℕ:={51}
  have su:Update r51 top 0 s u:=assign _ _ _ _ _ (by decide)
  have sm51:∀i∈r51,i<64:=by decide
  have ur:u.mem 50=p:=keeps (by decide)
  have uh:=movePlaced sm51 root su
  have loc:V R u (field childD) (s.mem (p+childD)) := fieldVal ur uh (by omega) (by cases left <;>dsimp [childD] <;>omega) (keeps (by omega)) (by omega)
  have otherHeap:placedPart R top u.mem (u.mem (acc left)) other:=by
    cases left
    · exact transferPart sm51 su low (by decide) (by decide) st.left
    · exact transferPart sm51 su low (by decide) (by decide) st.right
  have weights (ax : Axis):weight ax (deferred left x y)+tally ax other<R:=by
    have z:=capacity ax;change tally ax a+(weight ax x+weight ax y)+tally ax b<R at z
    cases left <;>dsimp [deferred,other] <;>omega
  obtain ⟨m,n,z,mb,nb,merged,cursor,new_,uz⟩:=mergeRun left low hi loc rfl ((keeps (by decide : 6≠51)).trans st.arena) (movePlaced sm51 hd su) otherHeap weights
  have sz:Update NativeAnchorRowSplit.regs top n s z:=by simpa only [Nat.zero_add] using unionUpdate (weaker (r':=NativeAnchorRowSplit.regs) su (by decide)) (weaker (r':=NativeAnchorRowSplit.regs) uz (by cases left <;>decide))
  have stay50:z.mem 50=p:=(crossReg uz low 50 (by decide) (by cases left <;>decide)).trans ur
  have zroot:=movePlaced regSmall root sz
  have target:z.mem (p+childF)=s.mem (p+childF):=(sz.1 _ (fun h=>by have :=regSmall _ h;omega) (.inl (by dsimp [childF];split <;>omega)))
  have where_:V R z (field childF) (s.mem (p+childF)):=fieldVal stay50 zroot (by omega) (by cases left <;>dsimp [childF] <;>omega) target (by omega)
  let d:=z.put 50 (s.mem (p+childF))
  let r50:Finset ℕ:={50}
  have zd:Update r50 (top+n) 0 z d:=assign _ _ _ _ _ (by decide)
  have sm50:∀i∈r50,i<64:=by decide
  have final_:Update NativeAnchorRowSplit.regs top n s d:=unionUpdate sz (weaker (r':=NativeAnchorRowSplit.regs) zd (by decide))
  refine ⟨_,n,d,by omega,nb,.seq start (.seq merged (setVal where_)),final_,(keeps (by decide : 6≠50)).trans cursor,?_,?_,?_,?_⟩
  · have key:u.mem 51=q-count:=by simp [u,NatState.put]
    exact (keeps (by decide : 51≠50)).trans ((crossReg uz low 51 (by decide) (by cases left <;>decide)).trans key)
  · have pOut:d.mem 50=s.mem (p+childF):=by simp [d,NatState.put]
    rw [pOut];exact movePlaced regSmall hf final_
  · cases left
    · exact transferPart (top:=top+n) (n:=0) sm50 zd (by omega) (by decide) (by decide) new_
    · exact transferPart (top:=top+n) (n:=0) sm50 zd (by omega) (by decide) (by decide) (transferPart (mergeSmall true) uz low (by decide) (by decide) (transferPart sm51 su low (by decide) (by decide) st.left))
  · cases left
    · exact transferPart (top:=top+n) (n:=0) sm50 zd (by omega) (by decide) (by decide) (transferPart (mergeSmall false) uz low (by decide) (by decide) (transferPart sm51 su low (by decide) (by decide) st.right))
    · exact transferPart (top:=top+n) (n:=0) sm50 zd (by omega) (by decide) (by decide) new_
private theorem balanceStep (left : Bool) {R : ℕ} (a b : Part) (x y : Tree) (h:Fits R a b (.fork x y)) :
    Fits R (nextL left a x) (nextR left b y) (forward left x y) := by
  intro ax;have z:=h ax;change tally ax a+(weight ax x+weight ax y)+tally ax b<R at z
  cases left <;>simp only [nextL,nextR,forward,Bool.false_eq_true,if_false,if_true,joinTall] <;>change _<R <;>simpa [tally,Nat.add_assoc] using z
private def Result (R top q : ℕ) (s : NatState) (t : Tree) (a b : Part) :=
  ∃ (nw nl n : ℕ) (u d : NatState),nw+nl ≤ 19*(height t+1) ∧ n ≤ 9*(height t+1) ∧
    BEval R runBranch s nw u ∧ BEval R leafStep u nl d ∧ d.mem 6=top+n ∧
    placedPart R (top+n) d.mem (d.mem 53) (separate a b q t).1 ∧ placedPart R (top+n) d.mem (d.mem 54) (separate a b q t).2 ∧
    Update NativeAnchorRowSplit.regs top n s d
private theorem finalLeaf {R top q : ℕ} {s : NatState} {item : Payload} {a b : Part}
    (st:State R top q s (.leaf item) a b) (low:128 ≤ top) (hi:top+9<R) (fit:q<R) (cap_:Fits R a b (.leaf item)) : Result R top q s (.leaf item) a b := by
  have raw:=(native_measured_anchor_allocation R top s).1 _ _ st.current (by omega)
  have bd:=placedBounds _ st.current
  have tag:=fieldVal (d:=0) rfl st.current (by omega) (by omega) (by simpa using raw.2.1 : s.mem (s.mem 50+0)=0) (by omega)
  have finish:BEval R runBranch s 1 s:=.stop ⟨by change 0<R;omega,tag.1⟩ (by rw [tag.2];rfl)
  let zero:V R s 1 1:=litVal _ 1 (by omega)
  have vq:=regVal (R:=R) s 51 q (by decide) fit st.key
  have vp:=regVal (R:=R) s 50 _ (by decide) (by omega) rfl
  by_cases bit:q<1
  · have fits (ax : Axis):weight ax (.leaf item)+tally ax b<R:=by have :=cap_ ax;omega
    obtain ⟨k,n,d,kb,nb,run,cursor,new_,f⟩:=mergeRun true low hi vp rfl st.arena st.current st.right fits
    have old:=transferPart (j:=53) (mergeSmall true) f low (by decide) (by decide) st.left
    refine ⟨1,_,n,s,d,by simp [height];omega,by simpa [height] using nb,finish,.yes ⟨vq.1,zero.1⟩ (by rw [vq.2,zero.2];exact bit) run,cursor,?_,?_,weaker f (by decide)⟩
    · simpa only [separate,if_pos bit] using old
    · simpa [separate,bit,acc,stick] using new_
  · have fits (ax : Axis):weight ax (.leaf item)+tally ax a<R:=by have :=cap_ ax;omega
    obtain ⟨k,n,d,kb,nb,run,cursor,new_,f⟩:=mergeRun false low hi vp rfl st.arena st.current st.left fits
    have old:=transferPart (j:=54) (mergeSmall false) f low (by decide) (by decide) st.right
    refine ⟨1,_,n,s,d,by simp [height];omega,by simpa [height] using nb,finish,.no ⟨vq.1,zero.1⟩ (by rw [vq.2,zero.2];omega) run,cursor,?_,?_,weaker f (by decide)⟩
    · simpa [separate,bit,acc,stick] using new_
    · simpa only [separate,if_neg bit] using old
private theorem pathResult {R : ℕ} (t : Tree) (top q : ℕ) (s : NatState) (a b : Part) (st:State R top q s t a b)
    (low:128 ≤ top) (hi:top+9*(height t+1)<R) (fit:q<R) (cap_:Fits R a b t) : Result R top q s t a b := by
  induction t generalizing top q s a b with
  | leaf i=>exact finalLeaf st low (by simpa [height] using hi) fit cap_
  | fork x y ix iy=>
    have full:top+9*(1+max (height x) (height y)+1)<R:=hi
    have raw:=(native_measured_anchor_allocation R top s).1 _ _ st.current (by omega)
    have tag:=fieldVal (d:=0) rfl st.current (by omega) (by omega) (by simpa using raw.2.1 : s.mem (s.mem 50+0)=1) (by omega)
    have wt:=fieldVal (d:=1) rfl st.current (by omega) (by omega) (raw.2.2.1 .rows) (by have z:=cap_ .rows;change tally _ a+(weight _ x+weight _ y)+tally _ b<R at z;omega)
    have vq:=regVal (R:=R) s 51 q (by decide) fit st.key
    have guard : (0:Expr).small R s.mem ∧ (field 0).small R s.mem:=⟨by change 0<R;omega,tag.1⟩
    have active : (0:Expr).eval s.mem<(field 0).eval s.mem:=by rw [tag.2];change 0<1;decide
    by_cases hit:q<weight .rows x
    · obtain ⟨k,n,z,kb,nb,ev,sz,ready⟩:=motion true st low (by omega) fit cap_
      have branch:BEval R descend s (1+k) z:=.yes ⟨vq.1,wt.1⟩ (by rw [vq.2,wt.2];exact hit) ev
      obtain ⟨nw,nl,nd,u,d,tb,wb,rest,leaf_,cursor,le,ri,zd⟩:=ix (top+n) q z _ _ ready (by omega) (by omega) (by omega) (balanceStep true a b x y cap_)
      have walked : BEval R runBranch s (1+(1+k)+nw) u:=.more guard active branch rest
      refine ⟨_,nl,n+nd,u,d,by change _ ≤ 19*(1+max (height x) (height y)+1);omega,by change _ ≤ 9*(1+max (height x) (height y)+1);omega,walked,leaf_,by simpa [Nat.add_assoc] using cursor,?_,?_,unionUpdate sz zd⟩
      · simpa [separate,hit,nextL,nextR,←Nat.add_assoc] using le
      · simpa [separate,hit,nextL,nextR,←Nat.add_assoc] using ri
    · obtain ⟨k,n,z,kb,nb,ev,sz,ready⟩:=motion false st low (by omega) fit cap_
      have branch:BEval R descend s (1+k) z:=.no ⟨vq.1,wt.1⟩ (by rw [vq.2,wt.2];omega) ev
      obtain ⟨nw,nl,nd,u,d,tb,wb,rest,leaf_,cursor,le,ri,zd⟩:=iy (top+n) (q-weight .rows x) z _ _ ready (by omega) (by omega) (by omega) (balanceStep false a b x y cap_)
      have walked : BEval R runBranch s (1+(1+k)+nw) u:=.more guard active branch rest
      refine ⟨_,nl,n+nd,u,d,by change _ ≤ 19*(1+max (height x) (height y)+1);omega,by change _ ≤ 9*(1+max (height x) (height y)+1);omega,walked,leaf_,by simpa [Nat.add_assoc] using cursor,?_,?_,unionUpdate sz zd⟩
      · simpa [separate,hit,nextL,nextR,←Nat.add_assoc] using le
      · simpa [separate,hit,nextL,nextR,←Nat.add_assoc] using ri
private theorem natural : Natural := by
  intro R top p q t s low hi fit heap cursor root key z
  have max:0<top:=by omega
  have bound:=boundPtr t heap max
  let u:=s.put 53 0
  let v:=u.put 54 0
  have su:Update NativeAnchorRowSplit.regs top 0 s u:=assign _ _ _ _ _ (by decide)
  have uv:Update NativeAnchorRowSplit.regs top 0 u v:=assign _ _ _ _ _ (by decide)
  have sv:=unionUpdate su uv
  have vr:v.mem 50=p:=(keeps (by decide : 50≠54)).trans ((keeps (by decide : 50≠53)).trans root)
  have vk:v.mem 51=q:=(keeps (by decide : 51≠54)).trans ((keeps (by decide : 51≠53)).trans key)
  have vt:v.mem 6=top:=(keeps (by decide : 6≠54)).trans ((keeps (by decide : 6≠53)).trans cursor)
  have pfit:p<R:=by omega
  have vp:=regVal (R:=R) v 50 p (by decide) pfit vr
  have zero : V R v 0 0:=litVal _ 0 (by omega)
  have e1:=setVal (r:=53) (litVal (R:=R) s 0 (by omega))
  have e2:=setVal (r:=54) (litVal (R:=R) u 0 (by omega))
  cases t with
  | none=>
    change p=0 at heap
    refine ⟨3,0,v,by simp [NativeAnchorRowSplit.time,depth],by simp,.seq e1 (.seq e2 (.seq (.no ⟨zero.1,vp.1⟩ (by rw [vp.2,zero.2];omega) (.skip _)) (.skip _))),vt,?_,?_,sv.2.1,sv.2.2,sv.1⟩
    · change v.mem 53=0;simp [v,u,NatState.put]
    · change v.mem 54=0;simp [v,NatState.put]
  | some t=>
    have limit:top+9*(height t+1)<R:=hi
    have old:placed R top v.mem p t:=movePlaced regSmall (show placed R top s.mem p t from heap) sv
    have state:State R top q v t none none:=⟨vt,vk,vr ▸ old,by change v.mem 53=0;simp [v,u,NatState.put],by change v.mem 54=0;simp [v,NatState.put]⟩
    have cap_:Fits R none none t:=by
      intro axis;cases t <;>simp only [tally,Option.map_none,Option.getD_none,Nat.zero_add,Nat.add_zero] <;>exact heap.2.2.2.1 axis
    obtain ⟨nw,nl,n,x,d,time_,words_,walk,leaf_,end_,a,b,f⟩:=pathResult t top q v none none state low limit fit cap_
    have large:=(placedBounds t old).1
    have all:Update NativeAnchorRowSplit.regs top n s d:=by simpa using unionUpdate sv f
    exact ⟨_,n,d,by change _ ≤ 20*(height t+1)+4;omega,words_,.seq e1 (.seq e2 (.seq (.yes ⟨zero.1,vp.1⟩ (by rw [zero.2,vp.2];omega) (.seq walk leaf_)) (.skip _))),
      end_,a,b,all.2.1,all.2.2,all.1⟩
private theorem hasRoom : NativeAnchorRowSplit.program.room := by
  have fork:forkCmd.room:=(native_measured_anchor_allocation 256 128 (⟨fun _=>0,[],[]⟩ : NatState)).2.2.2.2.2
  dsimp only [NativeAnchorRowSplit.program,runBranch,descend,travel,leafStep,merge,pairArgs,acc,field,cmds,Cmd.room,Expr.need]
  repeat' first | exact fork | apply And.intro | trivial | decide
private theorem extractRange : SectionSpec := by
  intro R top p lo len t s low hi lfit lenfit heap cursor root rank width z
  have room:top+27*(depth t+1)<R:=hi
  obtain ⟨k,n,u,costN,spaceN,one,topU,_,suffix,iu,ou,fu⟩:=natural R top p lo t s low (by unfold words;omega) lfit heap cursor root rank
  let rest:=(NativeAnchorRowSplit.split lo t).2
  have dep:depth rest ≤ 2*depth t+1:=(shape lo t).2.2.2
  change n ≤ 9*(depth t+1) at spaceN
  let v:=u.put 50 (u.mem 54)
  let d:=v.put 51 len
  have pu:Update NativeAnchorRowSplit.regs top n s u:=⟨fu,iu,ou⟩
  have uv:Update NativeAnchorRowSplit.regs (top+n) 0 u v:=assign _ _ _ _ _ (by decide)
  have vd:Update NativeAnchorRowSplit.regs (top+n) 0 v d:=assign _ _ _ _ _ (by decide)
  have ud:=unionUpdate uv vd
  have restHeap:placedPart R (top+n) d.mem (u.mem 54) rest:=movePart (top:=top+n) (n:=0) regSmall suffix ud
  have pb:=boundPtr rest suffix (by omega)
  have p1:=setVal (r:=50) (regVal (R:=R) u 54 _ (by decide) (by omega) rfl)
  have p2:=setVal (r:=51) (regVal (R:=R) v 55 len (by decide) lenfit ((keeps (by decide : 55≠50)).trans ((fu 55 (by decide) (.inl (by omega))).trans width)))
  obtain ⟨j,m,e,kFit,mFit,two,topE,out,_,ie,oe,fe⟩:=natural R (top+n) (u.mem 54) len rest d (by omega)
    (by unfold words;omega) lenfit restHeap ((keeps (by decide : 6≠51)).trans ((keeps (by decide : 6≠50)).trans topU))
    (by simp [d,v,NatState.put]) (by simp [d,NatState.put])
  have de:Update NativeAnchorRowSplit.regs (top+n) m d e:=⟨fe,ie,oe⟩
  have all:Update NativeAnchorRowSplit.regs top (n+m) s e:=by simpa using unionUpdate pu (unionUpdate ud de)
  refine ⟨_,n+m,e,?_,?_,.seq one (.seq p1 (.seq p2 (.seq two (.skip _)))),by simpa [Nat.add_assoc] using topE,?_,all.2.1,all.2.2,all.1⟩
  · unfold NativeAnchorRowSplit.time at kFit costN;unfold sectionTime;omega
  · unfold words at mFit;unfold sectionWords;omega
  · rw [←Nat.add_assoc];exact out
private theorem sectionShape (t : Part) (lo len : ℕ) :
    flat (sectionTree lo len t)=((flat t).drop lo).take len ∧ depth (sectionTree lo len t) ≤ 4*depth t+3 := by
  let r:=(NativeAnchorRowSplit.split lo t).2
  have a:=shape lo t;have b:=shape len r
  exact ⟨b.1.trans (congrArg (List.take len) a.2.1),by have x:depth r ≤ 2*depth t+1:=a.2.2.2;have y:depth (sectionTree lo len t) ≤ 2*depth r+1:=b.2.2.1;omega⟩
private theorem sectionRoom : sectionCmd.room:=by
  dsimp only [sectionCmd,cmds,Cmd.room,Expr.need]
  repeat' first | exact hasRoom | apply And.intro | trivial | decide
private theorem physical : LinkSpec := by
  intro σ w top p lo len t s R low hi lfit nfit heap next root lower size wide P ω pc c entry code start
  obtain ⟨k,n,u,tc,sc,ev,ptr,out,ii,oo,hold⟩:=extractRange R top p lo len t s low hi lfit nfit heap next root lower size
  obtain ⟨ticks,pay,last,fin,inside,resources⟩:=native_command_link _ sectionRoom σ w wide s u k ev P ω pc c entry code start
  refine ⟨ticks,n,pay.trans (Nat.mul_le_mul_left _ tc),sc,last,(fin.mem 6 (.inl (by decide))).trans ptr,?_,fin.input.trans (ii.trans start.input.symm),fin.output.trans (oo.trans start.output.symm),?_,fun i h=>(inside i h).2.2,resources⟩
  · have eq:((DynBrooks.run P ω c ticks).mem 53).toNat=u.mem 53:=fin.mem _ (.inl (by decide))
    rw [eq];cases e:sectionTree lo len t with
    | none=>rwa [e] at out
    | some tree=>
      rw [e] at out;exact (native_measured_anchor_allocation R (top+n) u).2.1 tree _ _ _ out le_rfl (fun j hj _=>fin.mem _ (.inr hj))
  · intro j ext nr far;exact BitVec.eq_of_toNat_eq ((fin.mem j ext).trans ((hold j nr far).trans (start.mem j ext).symm))
theorem solution : ShapeSpec ∧ Natural ∧ SectionSpec ∧ LinkSpec ∧
    (∀ t lo len,flat (sectionTree lo len t)=((flat t).drop lo).take len ∧ depth (sectionTree lo len t) ≤ 4*depth t+3) ∧ sectionCmd.room ∧ MergeSpec := by
  refine ⟨shape,natural,extractRange,physical,sectionShape,sectionRoom,?_⟩
  intro side R top p a s other t x low hi small value orig cur hp ho size
  exact mergeRun side low hi ⟨small,value⟩ orig cur hp ho size
