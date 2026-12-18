-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_info
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:41:09.695032+00:00
-- url     : https://prove2.me/submissions/badc844f-d0be-46e7-b39c-8c1b9880b26f

import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo
open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.NativeNumericFormation (Pass wordsAt)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureArena (cell pointer)
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
private theorem emit_one {R dst r j x : ℕ} {s : NatState} (lo : 128≤dst) (hi : dst+19<R)
    (hd : s.mem 24=dst) (hr : r<64) (hj : j≤18) (hv : s.mem r=x) (hx : x<R) :
    BEval R (.store (pointer 24 j) (reg r)) s 1 (s.put (dst+j) x) := by
  have h : (pointer 24 j).eval s.mem=dst+j := by change s.mem 24+j=_;rw [hd]
  rw [←h,←hv]
  exact .store ⟨⟨.inl (by decide),by omega⟩,by change j<R;omega⟩ (.inr (by rw [h];omega)) ⟨.inl hr,by omega⟩

private theorem install_exec {R dst : ℕ} {s : NatState} {a : Summary} (lo : 128 ≤ dst)
    (hi : dst+19<R) (hd : s.mem 24=dst) (h : wordsAt s.mem 7 a.words) (hb : Bounds R a) :
    ∃ t, BEval R install s 9 t ∧ t.input=s.input ∧ t.output=s.output ∧ stored t.mem dst a ∧
      ∀ j, (j<dst+10 ∨ dst+19≤j) → t.mem j=s.mem j := by
  let s0 := s
  have h0 (j : ℕ) (_ : j<128) : s0.mem j=s.mem j := rfl
  let s1 := s0.put (dst+10) (a.words[0]!)
  have e0 : BEval R (.store (pointer 24 10) (reg 7)) s0 1 s1 :=
    emit_one lo hi ((h0 _ (by decide)).trans hd) (by decide) (by decide)
      ((h0 _ (by decide)).trans (h 0 (by change 0<9;decide))) (hb _ (by simp [Summary.words]))
  have h1 (j : ℕ) (hj : j<128) : s1.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠dst+10) _ _).trans (h0 j hj)
  let s2 := s1.put (dst+11) (a.words[1]!)
  have e1 : BEval R (.store (pointer 24 11) (reg 8)) s1 1 s2 :=
    emit_one lo hi ((h1 _ (by decide)).trans hd) (by decide) (by decide)
      ((h1 _ (by decide)).trans (h 1 (by change 1<9;decide))) (hb _ (by simp [Summary.words]))
  have h2 (j : ℕ) (hj : j<128) : s2.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠dst+11) _ _).trans (h1 j hj)
  let s3 := s2.put (dst+12) (a.words[2]!)
  have e2 : BEval R (.store (pointer 24 12) (reg 9)) s2 1 s3 :=
    emit_one lo hi ((h2 _ (by decide)).trans hd) (by decide) (by decide)
      ((h2 _ (by decide)).trans (h 2 (by change 2<9;decide))) (hb _ (by simp [Summary.words]))
  have h3 (j : ℕ) (hj : j<128) : s3.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠dst+12) _ _).trans (h2 j hj)
  let s4 := s3.put (dst+13) (a.words[3]!)
  have e3 : BEval R (.store (pointer 24 13) (reg 10)) s3 1 s4 :=
    emit_one lo hi ((h3 _ (by decide)).trans hd) (by decide) (by decide)
      ((h3 _ (by decide)).trans (h 3 (by change 3<9;decide))) (hb _ (by simp [Summary.words]))
  have h4 (j : ℕ) (hj : j<128) : s4.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠dst+13) _ _).trans (h3 j hj)
  let s5 := s4.put (dst+14) (a.words[4]!)
  have e4 : BEval R (.store (pointer 24 14) (reg 11)) s4 1 s5 :=
    emit_one lo hi ((h4 _ (by decide)).trans hd) (by decide) (by decide)
      ((h4 _ (by decide)).trans (h 4 (by change 4<9;decide))) (hb _ (by simp [Summary.words]))
  have h5 (j : ℕ) (hj : j<128) : s5.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠dst+14) _ _).trans (h4 j hj)
  let s6 := s5.put (dst+15) (a.words[5]!)
  have e5 : BEval R (.store (pointer 24 15) (reg 12)) s5 1 s6 :=
    emit_one lo hi ((h5 _ (by decide)).trans hd) (by decide) (by decide)
      ((h5 _ (by decide)).trans (h 5 (by change 5<9;decide))) (hb _ (by simp [Summary.words]))
  have h6 (j : ℕ) (hj : j<128) : s6.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠dst+15) _ _).trans (h5 j hj)
  let s7 := s6.put (dst+16) (a.words[6]!)
  have e6 : BEval R (.store (pointer 24 16) (reg 13)) s6 1 s7 :=
    emit_one lo hi ((h6 _ (by decide)).trans hd) (by decide) (by decide)
      ((h6 _ (by decide)).trans (h 6 (by change 6<9;decide))) (hb _ (by simp [Summary.words]))
  have h7 (j : ℕ) (hj : j<128) : s7.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠dst+16) _ _).trans (h6 j hj)
  let s8 := s7.put (dst+17) (a.words[7]!)
  have e7 : BEval R (.store (pointer 24 17) (reg 14)) s7 1 s8 :=
    emit_one lo hi ((h7 _ (by decide)).trans hd) (by decide) (by decide)
      ((h7 _ (by decide)).trans (h 7 (by change 7<9;decide))) (hb _ (by simp [Summary.words]))
  have h8 (j : ℕ) (hj : j<128) : s8.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠dst+17) _ _).trans (h7 j hj)
  let s9 := s8.put (dst+18) (a.words[8]!)
  have e8 : BEval R (.store (pointer 24 18) (reg 15)) s8 1 s9 :=
    emit_one lo hi ((h8 _ (by decide)).trans hd) (by decide) (by decide)
      ((h8 _ (by decide)).trans (h 8 (by change 8<9;decide))) (hb _ (by simp [Summary.words]))
  have h9 (j : ℕ) (hj : j<128) : s9.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠dst+18) _ _).trans (h8 j hj)
  refine ⟨s9,(.seq e0 (.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.seq e8 (.skip _)))))))))),rfl,rfl,?_,?_⟩
  · intro i b
    change i < 9 at b
    interval_cases i <;> simp [s9,s8,s7,s6,s5,s4,s3,s2,s1,NatState.put,Function.update_apply,Nat.add_assoc] <;> split_ifs <;> first | rfl | omega
  · intro i hi'
    simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,s0,NatState.put,Function.update_apply]
    split_ifs <;> first | rfl | omega

private def Val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) :=
  e.small R s.mem ∧ e.eval s.mem = x

private theorem Val.plus {R x y : ℕ} {s : NatState} {a b : Expr}
    (u : Val R s a x) (v : Val R s b y) : Val R s (a+b) (x+y) :=
  ⟨⟨u.1,v.1⟩,congrArg₂ Nat.add u.2 v.2⟩

private theorem Val.set {R x : ℕ} {s : NatState} {a : Expr}
    (u : Val R s a x) (r : ℕ) : BEval R (.set r a) s 1 (s.put r x) := by
  rw [←u.2]
  exact .set u.1

private theorem val_cell {R p r j x : ℕ} {s : NatState}
    (lo : 128 ≤ p) (hi : p+19<R) (hr : r<64) (hj : j≤18)
    (ptr : s.mem r=p) (word : s.mem (p+j)=x) (bound : x<R) :
    Val R s (cell r j) x := by
  have h : (pointer r j).eval s.mem=p+j := by change s.mem r+j=_;rw [ptr]
  refine ⟨⟨⟨⟨.inl hr,by omega⟩,by change j<R; omega⟩,.inr (by rw [h];omega),?_⟩,?_⟩
  · rw [h,word]; exact bound
  · change s.mem ((pointer r j).eval s.mem)=_
    rw [h,word]

private structure Saved (s t : NatState) : Prop where
  inp : t.input = s.input
  out : t.output = s.output
  mem : ∀ i, i < 7 ∨ 15 < i → t.mem i = s.mem i

private theorem Saved.trans {s t u : NatState} (a : Saved s t) (b : Saved t u) :
    Saved s u := ⟨b.inp.trans a.inp,b.out.trans a.out,fun i hi => (b.mem i hi).trans (a.mem i hi)⟩

private theorem Saved.id (s : NatState) : Saved s s := ⟨rfl,rfl,fun _ _ => rfl⟩

private theorem Saved.put {s t : NatState} (a : Saved s t) {r : ℕ} (l : 7 ≤ r) (h : r ≤ 15) (x : ℕ) :
    Saved s (t.put r x) := ⟨a.inp,a.out,fun i hi =>
      (Function.update_of_ne (by omega : i ≠ r) _ _).trans (a.mem i hi)⟩

private structure Source (R : ℕ) (s : NatState) (r : ℕ) (a : Summary) : Prop where
  read : ∀ j, j<9 → Val R s (cell r (10+j)) (a.words[j]!)

private theorem source_of {R p r : ℕ} {s t : NatState} {a : Summary}
    (lo : 128 ≤ p) (hi : p+19<R) (lr : 15 < r) (hr : r<64)
    (ptr : s.mem r=p) (st : stored s.mem p a) (bounds : Bounds R a) (keep : Saved s t) :
    Source R t r a := by
  constructor
  intro j hj
  apply val_cell lo hi hr (by omega) ((keep.mem r (.inr lr)).trans ptr)
  · rw [keep.mem _ (.inr (by omega)), ←Nat.add_assoc]
    exact st j (by exact hj)
  · apply bounds
    interval_cases j <;> simp [Summary.words]

private def rawSummary (a b : Summary) : Summary :=
  ⟨a.count+b.count,a.raw+b.raw,a.parents+b.parents,a.first,b.last,a.leading,b.trailing,a.firstSide,b.lastSide⟩

private theorem load_exec {R : ℕ} {a b : Summary} {s : NatState}
    (L : ∀ t, Saved s t → Source R t 25 a) (B : ∀ t, Saved s t → Source R t 26 b) :
    ∃ t, BEval R (loadRegisters 7 parentFields) s 9 t ∧ Saved s t ∧ wordsAt t.mem 7 (rawSummary a b).words := by
  let s0 := s
  have h0 : Saved s s0 := Saved.id s
  let s1 := s0.put 7 ((rawSummary a b).count)
  have e0 : BEval R (.set 7 (cell 25 10 + cell 26 10)) s0 1 s1 :=
    (((L _ h0).read 0 (by decide)).plus ((B _ h0).read 0 (by decide))).set _
  have h1 : Saved s s1 := h0.put (by decide) (by decide) _
  let s2 := s1.put 8 ((rawSummary a b).raw)
  have e1 : BEval R (.set 8 (cell 25 11 + cell 26 11)) s1 1 s2 :=
    (((L _ h1).read 1 (by decide)).plus ((B _ h1).read 1 (by decide))).set _
  have h2 : Saved s s2 := h1.put (by decide) (by decide) _
  let s3 := s2.put 9 ((rawSummary a b).parents)
  have e2 : BEval R (.set 9 (cell 25 12 + cell 26 12)) s2 1 s3 :=
    (((L _ h2).read 2 (by decide)).plus ((B _ h2).read 2 (by decide))).set _
  have h3 : Saved s s3 := h2.put (by decide) (by decide) _
  let s4 := s3.put 10 ((rawSummary a b).first)
  have e3 : BEval R (.set 10 (cell 25 13)) s3 1 s4 :=
    (((L _ h3).read 3 (by decide))).set _
  have h4 : Saved s s4 := h3.put (by decide) (by decide) _
  let s5 := s4.put 11 ((rawSummary a b).last)
  have e4 : BEval R (.set 11 (cell 26 14)) s4 1 s5 :=
    (((B _ h4).read 4 (by decide))).set _
  have h5 : Saved s s5 := h4.put (by decide) (by decide) _
  let s6 := s5.put 12 ((rawSummary a b).leading)
  have e5 : BEval R (.set 12 (cell 25 15)) s5 1 s6 :=
    (((L _ h5).read 5 (by decide))).set _
  have h6 : Saved s s6 := h5.put (by decide) (by decide) _
  let s7 := s6.put 13 ((rawSummary a b).trailing)
  have e6 : BEval R (.set 13 (cell 26 16)) s6 1 s7 :=
    (((B _ h6).read 6 (by decide))).set _
  have h7 : Saved s s7 := h6.put (by decide) (by decide) _
  let s8 := s7.put 14 ((rawSummary a b).firstSide)
  have e7 : BEval R (.set 14 (cell 25 17)) s7 1 s8 :=
    (((L _ h7).read 7 (by decide))).set _
  have h8 : Saved s s8 := h7.put (by decide) (by decide) _
  let s9 := s8.put 15 ((rawSummary a b).lastSide)
  have e8 : BEval R (.set 15 (cell 26 18)) s8 1 s9 :=
    (((B _ h8).read 8 (by decide))).set _
  have h9 : Saved s s9 := h8.put (by decide) (by decide) _
  refine ⟨s9,(.seq e0 (.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.seq e8 (.skip _)))))))))),h9,?_⟩
  intro i hi
  change i < 9 at hi
  interval_cases i <;> simp [s9,s8,s7,s6,s5,s4,s3,s2,s1,NatState.put,Summary.words]

private def Change (R : ℕ) (s : NatState) (c : Cmd) (r x d : ℕ) :=
  ∃ n ≤ d, ∃ t, BEval R c s n t ∧ t.mem r = x ∧ t.input = s.input ∧ t.output = s.output ∧
    ∀ j, j ≠ r → t.mem j = s.mem j

private theorem Change.set {R x : ℕ} {s : NatState} {e : Expr} (r : ℕ)
    (v : Val R s e x) : Change R s (.set r e) r x 1 :=
  ⟨1,le_rfl,_,v.set r,Function.update_self _ _ _,rfl,rfl,fun _ h => Function.update_of_ne h _ _⟩

private theorem Change.skip {R : ℕ} {s : NatState} (r d : ℕ) :
    Change R s .skip r (s.mem r) d :=
  ⟨0,Nat.zero_le _,s,.skip _,rfl,rfl,rfl,fun _ _ => rfl⟩

private theorem Change.ite {R r x y d m n : ℕ} {s : NatState} {a b : Expr} {c e : Cmd}
    (ha : Val R s a m) (hb : Val R s b n)
    (yes : Change R s c r x d) (no : Change R s e r y d) :
    Change R s (.ifLt a b c e) r (if m < n then x else y) (1+d) := by
  by_cases h : m < n
  · rw [if_pos h]
    obtain ⟨i,hi,t,ev,rest⟩ := yes
    exact ⟨1+i,by omega,t,.yes ⟨ha.1,hb.1⟩ (by rw [ha.2,hb.2]; exact h) ev,rest⟩
  · rw [if_neg h]
    obtain ⟨i,hi,t,ev,rest⟩ := no
    exact ⟨1+i,by omega,t,.no ⟨ha.1,hb.1⟩ (by rw [ha.2,hb.2]; omega) ev,rest⟩

private theorem Change.eq {R r x d m n : ℕ} {s : NatState} {a b : Expr} {c : Cmd}
    (ha : Val R s a m) (hb : Val R s b n) (yes : Change R s c r x d) :
    Change R s (whenEq a b c) r (if m = n then x else s.mem r) (1+(1+d)) := by
  have h := Change.ite ha hb (.skip r _) (Change.ite hb ha (.skip r _) yes)
  rw [show (if m = n then x else s.mem r) =
      (if m < n then s.mem r else if n < m then s.mem r else x) by split_ifs <;> omega]
  exact h

private theorem Change.keep {r : ℕ} {s t : NatState}
    (hi : t.input=s.input) (ho : t.output=s.output)
    (hm : ∀ j, j ≠ r → t.mem j = s.mem j) (lo : 7 ≤ r) (up : r ≤ 15) :
    Saved s t := ⟨hi,ho,fun i h => hm i (by omega)⟩

private theorem eq2_change {R r x y a b c d : ℕ} {s : NatState} {p q u v : Expr} {e : Expr}
    (hp : Val R s p a) (hq : Val R s q b) (hu : Val R s u c) (hv : Val R s v d)
    (vset : Val R s e x) (old : s.mem r = y) :
    Change R s (whenEq p q (whenEq u v (.set r e))) r (if a=b ∧ c=d then x else y) 5 := by
  have h := Change.eq hp hq (Change.eq hu hv (Change.set r vset))
  rw [old,←ite_and] at h
  exact h

private theorem credit_exec {R : ℕ} {s : NatState} {a b : Summary} (mode : Pass)
    (L : Source R s 25 a) (B : Source R s 26 b) (fit : fits R a b)
    (hr : 1 < R) (old : s.mem 9 = a.parents+b.parents) :
    Change R s (credit mode) 9 (a.parents+b.parents-rebate mode a b) 3 := by
  have disc : Change R s discount 9 (a.parents+b.parents-1) 1 := by
    apply Change.set
    have bound := fit.2.2.2.2.1
    refine ⟨⟨⟨.inl (by decide),by omega⟩,hr⟩,?_⟩
    change s.mem 9-1 = _
    rw [old]
  cases mode with
  | runs =>
    have p : Val R s (cell 25 14) a.last := L.read 4 (by decide)
    have q : Val R s (cell 26 13) b.first := B.read 3 (by decide)
    have h := Change.eq p q disc
    rw [old] at h
    rw [rebate,show a.parents+b.parents-(if a.last=b.first then 1 else 0) =
      (if a.last=b.first then a.parents+b.parents-1 else a.parents+b.parents) by split <;> omega]
    exact h
  | pairs =>
    have p : Val R s (cell 25 18) a.lastSide := L.read 8 (by decide)
    have q : Val R s (cell 26 17) b.firstSide := B.read 7 (by decide)
    have z : Val R s 0 0 := ⟨show 0 < R by omega,rfl⟩
    have h := Change.ite z p (Change.ite z q (.skip 9 _) disc) (.skip 9 _)
    rw [old] at h
    rw [rebate,show a.parents+b.parents-(if 0<a.lastSide ∧ b.firstSide=0 then 1 else 0) =
      (if 0<a.lastSide then (if 0<b.firstSide then a.parents+b.parents else a.parents+b.parents-1)
        else a.parents+b.parents) by split_ifs <;> omega]
    exact h
private theorem combined_bounds {R : ℕ} {a b : Summary} (mode : Pass) (hf : fits R a b) :
    Bounds R (combine mode a b) := by
  obtain ⟨ha,hb,h1,h2,h3,h4,h5⟩ := hf
  have af := ha a.first (by simp [Summary.words])
  have bl := hb b.last (by simp [Summary.words])
  have al := ha a.leading (by simp [Summary.words])
  have bt := hb b.trailing (by simp [Summary.words])
  have asd := ha a.firstSide (by simp [Summary.words])
  have bsd := hb b.lastSide (by simp [Summary.words])
  intro n hn
  simp [combine,Summary.words] at hn
  split_ifs at hn <;> omega

private theorem parent_exec (mode : Pass) (R l r dst : ℕ) (a b : Summary) (s : NatState)
    (ll : 128 ≤ l) (lh : l+19<R) (rl : 128 ≤ r) (rh : r+19<R)
    (dl : 128 ≤ dst) (dh : dst+19<R) (hf : fits R a b)
    (h25 : s.mem 25=l) (h26 : s.mem 26=r) (hd : s.mem 24=dst)
    (sl : stored s.mem l a) (sr : stored s.mem r b) :
    Builds R dst (parentCmd mode) s (combine mode a b) := by
  have L (t : NatState) (keep : Saved s t) : Source R t 25 a :=
    source_of ll lh (by decide) (by decide) h25 sl hf.1 keep
  have B (t : NatState) (keep : Saved s t) : Source R t 26 b :=
    source_of rl rh (by decide) (by decide) h26 sr hf.2.1 keep
  obtain ⟨u,e0,f0,words⟩ := load_exec L B
  have old9 : u.mem 9 = a.parents+b.parents := words 2 (by change 2 < 9; decide)
  obtain ⟨n,hn,v,e1,h9,i1,o1,m1⟩ := credit_exec mode (L u f0) (B u f0) hf (by omega) old9
  have f1 := f0.trans (Change.keep i1 o1 m1 (by decide) (by decide))
  have old12 : v.mem 12 = a.leading := (m1 12 (by decide)).trans (words 5 (by change 5 < 9; decide))
  have ld : Change R v extendLeading 12
      (if a.leading=a.count ∧ a.first=b.first then a.count+b.leading else a.leading) 5 :=
    eq2_change ((L v f1).read 5 (by decide)) ((L v f1).read 0 (by decide))
      ((L v f1).read 3 (by decide)) ((B v f1).read 3 (by decide))
      (((L v f1).read 0 (by decide)).plus ((B v f1).read 5 (by decide))) old12
  obtain ⟨m,hm,w,e2,h12,i2,o2,m2⟩ := ld
  have f2 := f1.trans (Change.keep i2 o2 m2 (by decide) (by decide))
  have old13 : w.mem 13 = b.trailing :=
    (m2 13 (by decide)).trans ((m1 13 (by decide)).trans (words 6 (by change 6 < 9; decide)))
  have tr : Change R w extendTrailing 13
      (if b.trailing=b.count ∧ b.last=a.last then b.count+a.trailing else b.trailing) 5 :=
    eq2_change ((B w f2).read 6 (by decide)) ((B w f2).read 0 (by decide))
      ((B w f2).read 4 (by decide)) ((L w f2).read 4 (by decide))
      (((B w f2).read 0 (by decide)).plus ((L w f2).read 6 (by decide))) old13
  obtain ⟨j,hj,z,e3,h13,i3,o3,m3⟩ := tr
  have f3 := f2.trans (Change.keep i3 o3 m3 (by decide) (by decide))
  have regs : wordsAt z.mem 7 (combine mode a b).words := by
    intro i hi
    change i < 9 at hi
    interval_cases i
    · exact (m3 7 (by decide)).trans ((m2 7 (by decide)).trans ((m1 7 (by decide)).trans (words 0 (by change 0 < 9; decide))))
    · exact (m3 8 (by decide)).trans ((m2 8 (by decide)).trans ((m1 8 (by decide)).trans (words 1 (by change 1 < 9; decide))))
    · exact (m3 9 (by decide)).trans ((m2 9 (by decide)).trans (h9))
    · exact (m3 10 (by decide)).trans ((m2 10 (by decide)).trans ((m1 10 (by decide)).trans (words 3 (by change 3 < 9; decide))))
    · exact (m3 11 (by decide)).trans ((m2 11 (by decide)).trans ((m1 11 (by decide)).trans (words 4 (by change 4 < 9; decide))))
    · exact (m3 12 (by decide)).trans (h12)
    · exact h13
    · exact (m3 14 (by decide)).trans ((m2 14 (by decide)).trans ((m1 14 (by decide)).trans (words 7 (by change 7 < 9; decide))))
    · exact (m3 15 (by decide)).trans ((m2 15 (by decide)).trans ((m1 15 (by decide)).trans (words 8 (by change 8 < 9; decide))))
  obtain ⟨t,e4,i4,o4,st,m4⟩ := install_exec dl dh ((f3.mem 24 (by decide)).trans hd) regs (combined_bounds mode hf)
  exact ⟨9+(n+(m+(j+9))),t,by omega,.seq e0 (.seq e1 (.seq e2 (.seq e3 e4))),
    i4.trans f3.inp,o4.trans f3.out,st,fun x hx h => (m4 x h).trans (f3.mem x hx)⟩

private theorem parent_room (mode : Pass) : (parentCmd mode).room := by
  cases mode <;> simp only [parentCmd,credit,discount,extendLeading,extendTrailing,whenEq,loadRegisters,
    parentFields,install,SignatureArena.emitFields,outputFields,Cmd.room] <;>
    repeat' first | apply And.intro | decide

private theorem leaf_room : leafCmd.room := by
  simp only [leafCmd, loadRegisters, leafFields, install, outputFields,
    SignatureArena.emitFields,Cmd.room] <;> repeat' first | apply And.intro | decide

private theorem leaf_set {R r v : ℕ} {s : NatState} {e : Expr} (ok : e.small R s.mem)
    (eq : e.eval s.mem=v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [← eq]
  exact Executes.set ok

private theorem leaf_sub (a b : Expr) (m : ℕ → ℕ) : (a-b).eval m = a.eval m - b.eval m := rfl
private theorem leaf_small_sub (R : ℕ) (a b : Expr) (m : ℕ → ℕ) : (a-b).small R m ↔ a.small R m ∧ b.small R m := Iff.rfl
private theorem leaf_exec (R p dst id arity width side : ℕ) (s : NatState)
    (lp : 128 ≤ p) (hp : p+13<R) (ld : 128 ≤ dst) (hd : dst+19<R)
    (hi : id+1<R) (ha : arity<R) (hw : width<R) (hm : arity*width<R) (hs : side≤1)
    (sp : s.mem 23=p) (sd : s.mem 24=dst) (si : s.mem (p+1)=id)
    (sf : s.mem (p+2)=side+1) (sa : s.mem (p+3)=arity) (sw : s.mem (p+4)=width) :
    Builds R dst leafCmd s (leaf id (arity*width) side) := by
  let t := ((((((((s.put 7 1).put 8 (arity*width)).put 9 1).put 10 (id+1)).put 11 (id+1)).put 12 1).put 13 1).put 14 side).put 15 side
  have run : BEval R (loadRegisters 7 leafFields) s 9 t := by
    unfold t
    simp only [leafFields,loadRegisters]
    refine .seq (leaf_set (v:=1) ?_ rfl) (.seq (leaf_set (v:=arity*width) ?_ ?_)
      (.seq (leaf_set (v:=1) ?_ rfl) (.seq (leaf_set (v:=id+1) ?_ ?_)
      (.seq (leaf_set (v:=id+1) ?_ ?_) (.seq (leaf_set (v:=1) ?_ rfl)
      (.seq (leaf_set (v:=1) ?_ rfl) (.seq (leaf_set (v:=side) ?_ ?_)
      (.seq (leaf_set (v:=side) ?_ ?_) (.skip _)))))))))
    all_goals simp (disch := omega) [NatState.put,Function.update_of_ne,leaf_sub,leaf_small_sub,Expr.small,Expr.eval,Op.nat,
      Outside,cell,pointer,sp,si,sf,sa,sw] <;> omega
  have words : wordsAt t.mem 7 (leaf id (arity*width) side).words := by
    intro i h
    change i < 9 at h
    interval_cases i <;> simp [t,NatState.put,leaf,Summary.words]
  have bounds : Bounds R (leaf id (arity*width) side) := by
    intro n hn
    simp [leaf,Summary.words] at hn
    omega
  obtain ⟨z,ev,x,y,a,b⟩ := install_exec ld hd (show t.mem 24=dst by simp [t,NatState.put,sd]) words bounds
  refine ⟨18,z,by decide,.seq run ev,x,y,a,?_⟩
  intro j lo hi'
  rw [b j hi']
  simp (disch := omega) [t,NatState.put,Function.update_of_ne]

theorem solution : NativeParseInfoSpec := ⟨leaf_exec,parent_exec,leaf_room,parent_room⟩
