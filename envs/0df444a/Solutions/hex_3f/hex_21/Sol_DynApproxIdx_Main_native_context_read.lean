-- Prove2me | solution 1 for DynApproxIdx.Main.native_context_read
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:44:53.259696+00:00
-- url     : https://prove2.me/submissions/e1bfb0a6-5386-439a-a086-508b9c599148

import Theorems.hex_21.hex_ee.Thm_DynApproxIdx_Main_native_parse_info
import Definitions.hex_73.hex_7c.Def_DynApproxIdx_Main_NativeContextRead
open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeContextRead
open DynApproxIdx.Main.NativeParseInfo (Summary stored NativeParseInfoSpec parentCmd)
open DynApproxIdx.Main.NativeNumericFormation (Pass)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureArena (Bin cell)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
private def Frame (q : ℕ) (s t : NatState) :=
  t.input=s.input ∧ t.output=s.output ∧
    ∀ j, j ∉ scratch → (j<q+10 ∨ q+19≤j) → t.mem j=s.mem j

private theorem Frame.trans {q : ℕ} {s t u : NatState} (h : Frame q s t) (g : Frame q t u) :
    Frame q s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,fun j a b => (g.2.2 j a b).trans (h.2.2 j a b)⟩

private theorem Frame.heap {q : ℕ} {s t : NatState} (h : Frame q s t) {i : ℕ}
    (a : 128 ≤ i) (b : i < q) : t.mem i = s.mem i := by
  apply h.2.2 i _ (.inl (by omega))
  simp [scratch,
    NativeContextRead.scratch]
  omega

private theorem tree_frame {R C q : ℕ} {s t : NatState} {f : Bin → NativeParseInfo.Summary}
    {p : ℕ} {a : Bin} (frame : Frame q s t) (old : treeAt R C q f s.mem p a) :
    treeAt R C q f t.mem p a := by
  induction a generalizing p with
  | tip =>
    rw [treeAt] at old ⊢
    obtain ⟨lo,hi,blo,bhi,st,rest⟩ := old
    refine ⟨lo,hi,blo,bhi,?_,rest⟩
    intro i bound
    have le : i < 9 := bound
    rw [frame.heap (by omega) (by omega)]
    exact st i bound
  | fork _ a b l r =>
    rw [treeAt] at old ⊢
    obtain ⟨lo,hi,blo,bhi,st,ct,sz,al,ar⟩ := old
    refine ⟨lo,hi,blo,bhi,?_,ct,sz,?_,?_⟩
    · intro i bound
      have le : i < 9 := bound
      rw [frame.heap (by omega) (by omega)]
      exact st i bound
    · rw [frame.heap (by omega) (by omega)]
      exact l al
    · rw [frame.heap (by omega) (by omega)]
      exact r ar

private theorem Frame.put {q : ℕ} {s : NatState} {i : ℕ} (v : ℕ) (hi : i ∈ scratch) :
    Frame q s (s.put i v) := by
  refine ⟨rfl,rfl,?_⟩
  intro j hj _
  exact Function.update_of_ne (show j ≠ i from fun h => hj (h.symm ▸ hi)) _ _

private theorem context_room : ∀ mode rev, (NativeContextRead.program mode rev).room := by
  intro mode rev
  cases mode <;> cases rev <;>
    simp only [NativeContextRead.program, NativeContextRead.step, NativeContextRead.absorb,
      NativeParseInfo.parentCmd,NativeParseInfo.parentFields,NativeParseInfo.loadRegisters,
      NativeParseInfo.credit,NativeParseInfo.discount,NativeParseInfo.extendLeading,
      NativeParseInfo.extendTrailing,NativeParseInfo.whenEq,NativeParseInfo.install,
      NativeParseInfo.outputFields,SignatureArena.emitFields,Cmd.room] <;> repeat' first | apply And.intro | decide


private theorem keepStored {s : NatState} {i x p : ℕ} {a : Summary} (hi : i<128)
    (hp : 128≤p) (h : stored s.mem p a) : stored (s.put i x).mem p a := by
  intro j hj
  simp only [NatState.put,Function.update_of_ne (show p+10+j ≠ i by omega)]
  exact h j hj

private theorem keepAcc {R q p : ℕ} {s : NatState} {a : Option Summary}
    {i x : ℕ} (hi : i<128) (h : accumulator R q s.mem p a) :
    accumulator R q (s.put i x).mem p a := by
  cases a with
  | none => exact h
  | some a =>
    rw [accumulator] at h ⊢
    exact ⟨h.1,h.2.1,keepStored hi h.1 h.2.2.1,h.2.2.2⟩

private def Kept (q : ℕ) (s t : NatState) := Frame q s t ∧
  t.mem 38=s.mem 38 ∧ t.mem 39=s.mem 39 ∧ t.mem 41=s.mem 41

private theorem absorb_run (spec : NativeParseInfoSpec) (mode : Pass) (rev : Bool)
    {R q : ℕ} {s : NatState} {a : Option Summary} {x : Summary}
    (hq : 128≤q) (hr : q+19<R) (sq : s.mem 37=q)
    (hp : 128 ≤ s.mem 41) (hl : s.mem 41+19≤q) (st : stored s.mem (s.mem 41) x)
    (ha : accumulator R q s.mem (s.mem 40) a) (ok : safe mode rev R a x) :
    ∃ m t, m≤37 ∧ BEval R (absorb mode rev) s m t ∧ Kept q s t ∧
      accumulator R q t.mem (t.mem 40) (add mode rev a x) := by
  cases a with
  | none =>
    rw [accumulator] at ha
    have e : BEval R (.set 40 (reg 41)) s 1 (s.put 40 (s.mem 41)) :=
      .set ⟨Or.inl (by decide),by omega⟩
    refine ⟨_,_,by decide,.no ⟨by change 0<R;omega,Or.inl (by decide),by omega⟩
      (by change s.mem 40 ≤ 0;omega) e,⟨Frame.put _ (by decide),?_,?_,?_⟩,?_⟩
    all_goals try simp [NatState.put]
    change accumulator R q (s.put 40 (s.mem 41)).mem (s.mem 41) (some x)
    exact keepAcc (by decide) (by rw [accumulator];exact ⟨hp,by omega,st,.inr hl⟩)
  | some y =>
    rw [accumulator] at ha
    obtain ⟨hy,hyr,sty,_⟩ := ha
    let l := first rev 40 41
    let r := first rev 41 40
    have left : 128 ≤ s.mem l ∧ s.mem l+19<R ∧ stored s.mem (s.mem l) (first rev y x) ∧ l<64 ∧ l≠25 := by
      cases rev <;> simp [l,first] <;> exact ⟨by omega,by omega,by assumption⟩
    have right : 128 ≤ s.mem r ∧ s.mem r+19<R ∧ stored s.mem (s.mem r) (first rev x y) ∧ r<64 ∧ r≠25 := by
      cases rev <;> simp [r,first] <;> exact ⟨by omega,by omega,by assumption⟩
    obtain ⟨ll,lr,ls,li,_⟩ := left
    obtain ⟨rl,rr,rs,ri,rne⟩ := right
    let u := s.put 25 (s.mem l)
    let v := u.put 26 (s.mem r)
    let w := v.put 24 q
    have e1 : BEval R (.set 25 (reg l)) s 1 u := .set ⟨.inl li,by omega⟩
    have e2 : BEval R (.set 26 (reg r)) u 1 v := by
      have h : u.mem r = s.mem r := Function.update_of_ne rne _ _
      unfold v; rw [←h];exact .set ⟨.inl ri,by omega⟩
    have e3 : BEval R (.set 24 (reg 37)) v 1 w := by
      have h : v.mem 37 = q := by simp [v,u,NatState.put,sq]
      unfold w;rw [←h];exact .set ⟨.inl (by decide),by omega⟩
    obtain ⟨m,t,cost,ep,ti,to',ts,tf⟩ := spec.2.1 mode R _ _ q _ _ w ll lr rl rr hq hr ok
      (by simp [w,v,u,NatState.put]) (by simp [w,v,u,NatState.put]) (by simp [w,NatState.put])
      (keepStored (by decide) ll (keepStored (by decide) ll (keepStored (by decide) ll ls)))
      (keepStored (by decide) rl (keepStored (by decide) rl (keepStored (by decide) rl rs)))
    have tq : t.mem 37=q := by rw [tf _ (by omega) (by omega)];simp [w,v,u,NatState.put,sq]
    have e4 : BEval R (.set 40 (reg 37)) t 1 (t.put 40 q) := by
      rw [←tq];exact .set ⟨.inl (by decide),by omega⟩
    have fr : Frame q w t := by
      refine ⟨ti,to',fun j hj h => tf j ?_ h⟩
      simp [scratch] at hj;omega
    have fw : Frame q s w := (Frame.put _ (by decide)).trans ((Frame.put _ (by decide)).trans (Frame.put _ (by decide)))
    refine ⟨_,_,?_,.yes ⟨by change 0<R;omega,Or.inl (by decide),by omega⟩
      (by change 0 < s.mem 40;omega) (.seq e1 (.seq e2 (.seq e3 (.seq ep e4)))),
      ⟨(fw.trans fr).trans (Frame.put _ (by decide)),?_,?_,?_⟩,?_⟩
    · omega
    · simpa [w,v,u,NatState.put] using tf 38 (by omega) (by omega)
    · simpa [w,v,u,NatState.put] using tf 39 (by omega) (by omega)
    · simpa [w,v,u,NatState.put] using tf 41 (by omega) (by omega)
    have eq : (t.put 40 q).mem 40=q := by simp [NatState.put]
    rw [eq,add,accumulator]
    exact ⟨hq,hr,keepStored (by decide) hq ts,.inl rfl⟩

private theorem tree_bounds {R C q p : ℕ} {s : NatState} {f : Bin → Summary} {t : Bin}
    (h : treeAt R C q f s.mem p t) :
    128≤p ∧ p+7≤q ∧ 128≤base C p ∧ base C p+19≤q ∧ stored s.mem (base C p) (f t) ∧
    (f t).count=size t ∧ size t<R := by
  cases t <;> rw [treeAt] at h <;> exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩

private theorem cell_bound {R i j : ℕ} {s : NatState} (hi : i<64)
    (hp : 128 ≤ s.mem i) (hr : s.mem i+j<R) (v : s.mem (s.mem i+j)<R) :
    (cell i j).small R s.mem := by
  change ((Outside 64 i ∧ s.mem i<R) ∧ j<R) ∧ Outside 64 (s.mem i+j) ∧ _
  exact ⟨⟨⟨.inl hi,by omega⟩,by omega⟩,.inr (by omega),v⟩

private theorem count_at {s : NatState} {a : Summary} {n : ℕ}
    (h : stored s.mem (s.mem 41) a) (hc : a.count=n) : s.mem (s.mem 41+10)=n := by
  exact (h 0 (by change 0<9;decide)).trans hc

private theorem setup_addr {R C q p i : ℕ} {s : NatState} (hi : i<64)
    (hr : q+19<R) (hp : 128≤p) (hl : base C p+19≤q) (sc : s.mem 36=C) (sp : s.mem i=p) :
    BEval R (.set 41 (address i)) s 1 (s.put 41 (base C p)) := by
  have he : (address i).eval s.mem = base C p := by
    change s.mem 36+32*s.mem i=C+32*p;rw [sc,sp]
  rw [←he]
  unfold base at hl
  exact .set ⟨⟨.inl (by decide),by omega⟩,by change 32<R;omega,.inl hi,by omega⟩

private def Walk (mode : Pass) (rev : Bool) (R C q : ℕ) (f : Bin → Summary) (t : Bin) :=
  ∀ (s : NatState) (p n : ℕ) (a : Option Summary), n<R → s.mem 36=C → s.mem 37=q → s.mem 38=p → s.mem 39=n →
    treeAt R C q f s.mem p t → accumulator R q s.mem (s.mem 40) a → enough mode rev R (groups rev f t n) a →
    ∃ m d, m≤48*(height t+1)+1 ∧ BEval R (program mode rev) s m d ∧ Frame q s d ∧
      d.mem 39=0 ∧ accumulator R q d.mem (d.mem 40) (result mode rev (groups rev f t n) a)

private theorem fixed_regs {q : ℕ} {s t : NatState} (hq : 128≤q) (h : Frame q s t) :
    t.mem 36=s.mem 36 ∧ t.mem 37=s.mem 37 :=
  ⟨h.2.2 36 (by decide) (.inl (by omega)),h.2.2 37 (by decide) (.inl (by omega))⟩

private theorem acc_put {R q i v : ℕ} {s : NatState} {a : Option Summary} (hi : i<128) (hne : i≠40)
    (h : accumulator R q s.mem (s.mem 40) a) :
    accumulator R q (s.put i v).mem ((s.put i v).mem 40) a := by
  rw [show (s.put i v).mem 40 = s.mem 40 from Function.update_of_ne hne.symm _ _]
  exact keepAcc hi h


private def partialCmd (mode : Pass) (rev : Bool) :=
  Cmd.seq (.set 43 (cell 38 (first rev 5 6))) (.seq (.set 41 (address 43)) (.ifLt (cell 41 10) (reg 39)
    (.seq (absorb mode rev) (.seq (.set 39 (reg 39-cell 41 10)) (.set 38 (cell 38 (first rev 6 5)))))
    (.set 38 (reg 43))))

private theorem descend (spec : NativeParseInfoSpec) (mode : Pass) (rev : Bool)
    {R C q p n : ℕ} {s : NatState} {a : Option Summary} {f : Bin → Summary} {x y : Bin}
    (hq : 128≤q) (hr : q+19<R) (hn : n<R) (sc : s.mem 36=C) (sq : s.mem 37=q)
    (sp : s.mem 38=p) (sn : s.mem 39=n) (lp : 128≤p) (up : p+7≤q)
    (hx : treeAt R C q f s.mem (s.mem (p+first rev 5 6)) x)
    (hy : treeAt R C q f s.mem (s.mem (p+first rev 6 5)) y)
    (ax : Walk mode rev R C q f x) (ay : Walk mode rev R C q f y)
    (ha : accumulator R q s.mem (s.mem 40) a)
    (he : enough mode rev R (if n ≤ size x then groups rev f x n else f x::groups rev f y (n-size x)) a) :
    ∃ m k u d, m+k≤45+(48*(max (height x) (height y)+1)+1) ∧
      BEval R (partialCmd mode rev) s m u ∧ BEval R (program mode rev) u k d ∧ Frame q s d ∧ d.mem 39=0 ∧
      accumulator R q d.mem (d.mem 40) (result mode rev (if n ≤ size x then groups rev f x n else f x::groups rev f y (n-size x)) a) := by
  let i := first rev 5 6
  let j := first rev 6 5
  have ii : i≤6 := by cases rev <;> decide
  have jj : j≤6 := by cases rev <;> decide
  let b := s.mem (p+i)
  let c := s.mem (p+j)
  change treeAt R C q f s.mem b x at hx
  change treeAt R C q f s.mem c y at hy
  obtain ⟨bl,bu,al,au,_,ct,sr⟩ := tree_bounds hx
  obtain ⟨cl,cu,_⟩ := tree_bounds hy
  let v := s.put 43 b
  let w := v.put 41 (base C b)
  have ev : BEval R (.set 43 (cell 38 i)) s 1 v := by
    have e : (cell 38 i).eval s.mem=b := by change s.mem (s.mem 38+i)=b;rw [sp]
    unfold v;rw [←e]
    exact .set (cell_bound (by decide) (by omega) (by omega) (by rw [sp];change b<R;omega))
  have ew : BEval R (.set 41 (address 43)) v 1 w :=
    setup_addr (by decide) hr bl au (by simpa [v,NatState.put] using sc) (by simp [v,NatState.put])
  have fr : Frame q s w := (Frame.put _ (by decide)).trans (Frame.put _ (by decide))
  have wa : accumulator R q w.mem (w.mem 40) a := acc_put (by decide) (by decide) (acc_put (by decide) (by decide) ha)
  have w41 : w.mem 41=base C b := by simp [w,NatState.put]
  have w39 : w.mem 39=n := by simp [w,v,NatState.put,sn]
  have w38 : w.mem 38=p := by simp [w,v,NatState.put,sp]
  have w43 : w.mem 43=b := by simp [w,v,NatState.put]
  have wst : stored w.mem (w.mem 41) (f x) := by rw [w41]; exact (tree_bounds (tree_frame fr hx)).2.2.2.2.1
  have wc := count_at wst ct
  have test : (cell 41 10).small R w.mem ∧ (reg 39).small R w.mem :=
    ⟨cell_bound (by decide) (by omega) (by omega) (by omega),.inl (by decide),by omega⟩
  by_cases h : n ≤ size x
  · rw [if_pos h] at he ⊢
    let u := w.put 38 (w.mem 43)
    have eu : BEval R (.set 38 (reg 43)) w 1 u := .set ⟨.inl (by decide),by omega⟩
    have fu : Frame q s u := fr.trans (Frame.put _ (by decide))
    obtain ⟨m,d,bound,run,fd,d39,da⟩ := ax u b n a hn ((fixed_regs hq fu).1.trans sc)
      ((fixed_regs hq fu).2.trans sq) (by simp [u,NatState.put,w43]) (by simp [u,NatState.put,w39])
      (tree_frame fu hx) (acc_put (by decide) (by decide) wa) he
    exact ⟨_,_,_,_,by omega,.seq ev (.seq ew (.no test (by change w.mem 39≤w.mem (w.mem 41+10);omega) eu)),run,fu.trans fd,d39,da⟩
  · rw [if_neg h] at he ⊢
    rw [enough] at he
    obtain ⟨m,t,bound,ab,⟨ft,t38,t39,t41⟩,ta⟩ := absorb_run spec mode rev hq hr
      ((fixed_regs hq fr).2.trans sq) (by omega) (by omega) wst wa he.1
    have fst' := fr.trans ft
    have tc : t.mem (t.mem 41+10)=size x := by rw [t41,ft.heap (by omega) (by omega),wc]
    let z := t.put 39 (n-size x)
    let u := z.put 38 c
    have ez : BEval R (.set 39 (reg 39-cell 41 10)) t 1 z := by
      have e : (reg 39-cell 41 10 : Expr).eval t.mem=n-size x := by
        change t.mem 39-t.mem (t.mem 41+10)=_;rw [t39,w39,tc]
      unfold z;rw [←e]
      exact .set ⟨⟨.inl (by decide),by omega⟩,cell_bound (by decide) (by omega) (by omega) (by omega)⟩
    have fz : Frame q s z := fst'.trans (Frame.put _ (by decide))
    have z38 : z.mem 38=p := by simp [z,NatState.put,t38,w38]
    have zc : z.mem (z.mem 38+j)=c := by rw [z38,fz.heap (by omega) (by omega)]
    have eu : BEval R (.set 38 (cell 38 j)) z 1 u := by
      have e : (cell 38 j).eval z.mem=c := zc
      unfold u;rw [←e]
      exact .set (cell_bound (by decide) (by omega) (by omega) (by omega))
    have fu : Frame q s u := fz.trans (Frame.put _ (by decide))
    obtain ⟨k,d,kb,run,fd,d39,da⟩ := ay u c (n-size x) _ (by omega) ((fixed_regs hq fu).1.trans sc)
      ((fixed_regs hq fu).2.trans sq) (by simp [u,NatState.put]) (by simp [u,z,NatState.put])
      (tree_frame fu hy) (acc_put (by decide) (by decide) (acc_put (by decide) (by decide) ta)) he.2
    refine ⟨_,_,_,_,?_,.seq ev (.seq ew (.yes test (by change w.mem (w.mem 41+10)<w.mem 39;omega)
      (.seq ab (.seq ez eu)))),run,fu.trans fd,d39,da⟩
    omega

private theorem walk_tree (spec : NativeParseInfoSpec) (mode : Pass) (rev : Bool)
    {R C q : ℕ} (hq : 128≤q) (hr : q+19<R) (f : Bin → Summary) (t : Bin) :
    Walk mode rev R C q f t := by
  induction t using WellFounded.induction (measure (fun t : Bin => height t)).wf with
  | h t ih =>
    intro s p n a hn sc sq sp sn old ha he
    have chk : (0 : Expr).small R s.mem ∧ (reg 39).small R s.mem :=
      ⟨by change 0<R;omega,.inl (by decide),by omega⟩
    by_cases zero : n=0
    · have emp : groups rev f t n=[] := by cases t <;> simp [groups,zero]
      rw [emp]
      exact ⟨1,s,by omega,.stop chk (by change s.mem 39 ≤ 0;omega),⟨rfl,rfl,fun _ _ _ => rfl⟩,sn.trans zero,ha⟩
    have pos : (0 : Expr).eval s.mem < (reg 39).eval s.mem := by change 0 < s.mem 39;omega
    obtain ⟨lp,up,al,au,st,ct,sr⟩ := tree_bounds old
    let v := s.put 41 (base C p)
    have ev : BEval R (.set 41 (address 38)) s 1 v := setup_addr (by decide) hr lp au sc sp
    have fv : Frame q s v := Frame.put _ (by decide)
    have va : accumulator R q v.mem (v.mem 40) a := acc_put (by decide) (by decide) ha
    have v41 : v.mem 41=base C p := by simp [v,NatState.put]
    have v38 : v.mem 38=p := by simp [v,NatState.put,sp]
    have v39 : v.mem 39=n := by simp [v,NatState.put,sn]
    have v37 := (fixed_regs hq fv).2.trans sq
    have v36 := (fixed_regs hq fv).1.trans sc
    have vs : stored v.mem (v.mem 41) (f t) := by rw [v41];exact keepStored (by decide) al st
    have vc := count_at vs ct
    have test : (reg 39).small R v.mem ∧ (cell 41 10).small R v.mem :=
      ⟨⟨.inl (by decide),by omega⟩,cell_bound (by decide) (by omega) (by omega) (by omega)⟩
    by_cases done : size t≤n
    · have full : groups rev f t n=[f t] := by cases t <;> simp only [groups,if_neg zero,if_pos done]
      rw [full] at he ⊢
      rw [enough] at he
      obtain ⟨m,u,bnd,eu,ku,ua⟩ := absorb_run spec mode rev hq hr v37 (by omega) (by omega) vs va he.1
      let d := u.put 39 0
      have ed : BEval R (.set 39 0) u 1 d := .set (by change 0<R;omega)
      have dz : d.mem 39=0 := by simp [d,NatState.put]
      have end' : BEval R (program mode rev) d 1 d :=
        .stop ⟨by change 0<R;omega,.inl (by decide),by omega⟩ (by change d.mem 39≤0;omega)
      refine ⟨_,_,?_,.more chk pos (.seq ev (.no test (by change v.mem (v.mem 41+10)≤v.mem 39;omega)
        (.seq eu ed))) end',(fv.trans ku.1).trans (Frame.put _ (by decide)),dz,acc_put (by decide) (by decide) ua⟩
      omega
    cases t with
    | tip => rw [size] at done;omega
    | fork id l r =>
      have vo := tree_frame fv old
      rw [treeAt] at vo
      obtain ⟨_,_,_,_,_,_,_,vl,vr⟩ := vo
      have il : Walk mode rev R C q f l := ih l (by change height l < height (.fork id l r);rw [height];omega)
      have ir : Walk mode rev R C q f r := ih r (by change height r < height (.fork id l r);rw [height];omega)
      rw [groups,if_neg zero,if_neg done] at he ⊢
      rw [height]
      cases rev
      · obtain ⟨m,k,u,d,bnd,body,rest,fr,dz,da⟩ := descend spec mode false hq hr hn v36 v37 v38 v39 lp up vl vr il ir va he
        refine ⟨_,_,?_,.more chk pos (.seq ev (.yes test (by change v.mem 39<v.mem (v.mem 41+10);omega) body)) rest,fv.trans fr,dz,da⟩
        omega
      · obtain ⟨m,k,u,d,bnd,body,rest,fr,dz,da⟩ := descend spec mode true hq hr hn v36 v37 v38 v39 lp up vr vl ir il va he
        refine ⟨_,_,?_,.more chk pos (.seq ev (.yes test (by change v.mem 39<v.mem (v.mem 41+10);omega) body)) rest,fv.trans fr,dz,da⟩
        omega

theorem solution : NativeContextReadSpec := by
  have spec := native_parse_info
  refine ⟨?_,context_room⟩
  intro mode rev R C q p n f t s a hq hr hn sc sq sp sn old ha he
  obtain ⟨m,d,bnd,run,fr,dz,da⟩ := walk_tree spec mode rev hq hr f t s p n a hn sc sq sp sn old ha he
  exact ⟨m,d,bnd,run,fr.1,fr.2.1,dz,da,fr.2.2⟩
