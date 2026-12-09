-- Prove2me | solution 1 for DynApproxIdx.Main.native_balanced_node_construction
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:40:50.729063+00:00
-- url     : https://prove2.me/submissions/81320e83-0b79-4792-8eec-0eaebb72e5b1

import Definitions.hex_cc.hex_86.Def_DynApproxIdx_Main_NativeBalancedNodes
import Theorems.hex_35.hex_3b.Thm_DynApproxIdx_Main_native_signature_record_build

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM
open RangeTree.RAM.Expr (reg)

private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
private theorem encoding (t : Node) : (encode t).raw=layout t := by
  induction t with
  | leaf e _ => cases e; rfl
  | two h n m a b ia ib => simp only [encode,Bin.raw,layout,ia,ib]
  | three h n m a b c ia ib ic => simp only [encode,Bin.raw,layout,ia,ib,ic]

private theorem labels {h t} (ok : Good orderOps h t) : (encode t).height=h ∧ (encode t).raw.entries=t.contents ∧
    (encode t).raw.entries.length=t.count := by
  induction ok with
  | leaf e => cases e; exact ⟨rfl,rfl,rfl⟩
  | @two _ a b ha hb ia ib =>
    refine ⟨congrArg Nat.succ ia.1,?_,?_⟩
    · change (encode a).raw.entries++(encode b).raw.entries=a.contents++b.contents
      rw [ia.2.1,ib.2.1]
    · change ((encode a).raw.entries++(encode b).raw.entries).length=a.count+b.count
      rw [List.length_append,ia.2.2,ib.2.2]
  | @three _ a b c ha hb hc ia ib ic =>
    refine ⟨congrArg Nat.succ ia.1,?_,?_⟩
    · change (encode a).raw.entries++((encode b).raw.entries++(encode c).raw.entries)=(a.contents++b.contents)++c.contents
      rw [ia.2.1,ib.2.1,ic.2.1,List.append_assoc]
    · change ((encode a).raw.entries++((encode b).raw.entries++(encode c).raw.entries)).length=a.count+b.count+c.count
      rw [List.length_append,List.length_append,ia.2.2,ib.2.2,ic.2.2,Nat.add_assoc]

private theorem construct (B R top left right ar : ℕ) (s : NatState) (a b : Bin)
    (_lo : 11≤left) (li : left<64) (ro : 11≤right) (ri : right<64) (bf : B<R) (df : ar<R) (free : top+13<R)
    (ah : a.height<R) (width : a.raw.entries.length+b.raw.entries.length<R) (base : s.mem 6=top)
    (l : placed B R top s.mem (s.mem left) a) (r : placed B R top s.mem (s.mem right) b) :
    ∃d, Constructed B R top 1 18 (combineCall left right ar) s d (.fork ar a b) := by
  obtain ⟨lp,ls⟩ := before a l
  obtain ⟨rp,rs⟩ := before b r
  let s1 := s.put 7 (s.mem left)
  let s2 := s1.put 8 (s1.mem right)
  let s3 := s2.put 9 ar
  have right1 : s1.mem right=s.mem right := by simp [s1,NatState.put,Function.update_of_ne (by omega : right≠7)]
  have prepFrame (j : ℕ) (n7 : j≠7) (n8 : j≠8) (n9 : j≠9) : s3.mem j=s.mem j := by
    simp [s3,s2,s1,NatState.put,Function.update_of_ne,n7,n8,n9]
  have heap (j : ℕ) (g : 128≤j) (_ : j<top) : s3.mem j=s.mem j := prepFrame j (by omega) (by omega) (by omega)
  have pl := monotonePlaced a l le_rfl heap
  have pr := monotonePlaced b r le_rfl heap
  have c := (native_signature_record_build R B top s3).2.1 a b (s.mem left) (s.mem right) ar bf df free ah width pl pr
    ((prepFrame 6 (by decide) (by decide) (by decide)).trans base)
    (by simp [s3,s2,s1,NatState.put]) (by simp [s3,s2,NatState.put,right1]) (by simp [s3,NatState.put])
  obtain ⟨u,actual,ins,outs,record,old⟩ := c
  have cursor : u.mem 6=top := (old 6 (Or.inl (by omega))).trans ((prepFrame 6 (by decide) (by decide) (by decide)).trans base)
  let u1 := u.put 14 (u.mem 6)
  let d := u1.put 6 (u1.mem 6+13)
  have u6 : u1.mem 6=top := by simp [u1,NatState.put,cursor]
  have endCursor : d.mem 6=top+13 := by simp [d,NatState.put,u6]
  have outRoot : d.mem 14=top := by simp [d,u1,NatState.put,cursor]
  have tailFrame (j : ℕ) (n6 : j≠6) (n14 : j≠14) : d.mem j=u.mem j := by
    simp [d,u1,NatState.put,Function.update_of_ne,n6,n14]
  have placement : placed B R (top+13) d.mem top (.fork ar a b) :=
    monotonePlaced _ record le_rfl (fun j hj _ => tailFrame j (by omega) (by omega))
  have do1 : BEval R (.set 7 (reg left)) s 1 s1 := .set ⟨Or.inl li,by omega⟩
  have do2 : BEval R (.set 8 (reg right)) s1 1 s2 := .set ⟨Or.inl ri,by rw [right1]; omega⟩
  have do3 : BEval R (.set 9 (.lit ar)) s2 1 s3 := .set df
  have do4 : BEval R (.set 14 (reg 6)) u 1 u1 := .set ⟨Or.inl (by decide),by rw [cursor]; omega⟩
  have do5 : BEval R (.set 6 (reg 6+13)) u1 1 d :=
    .set ⟨⟨Or.inl (by decide),by rw [u6]; omega⟩,by change 13<R; omega⟩
  have exec : BEval R (combineCall left right ar) s 18 d := .seq do1 (.seq do2 (.seq do3 (.seq actual (.seq do4 do5))))
  refine ⟨d,exec,ins,outs,by simpa using endCursor,by simpa using outRoot,?_,?_⟩
  · simpa only [Nat.mul_one,outRoot] using placement
  · intro j no fr
    simp only [joinRegisters,Finset.mem_insert,Finset.mem_singleton] at no
    rw [tailFrame j (by omega) (by omega),(old j (by simpa using fr))]
    exact prepFrame j (by omega) (by omega) (by omega)

private theorem constructThree (B R top : ℕ) (s : NatState) (a b c : Bin) (bf : B<R) (degree : 3<R)
    (free : top+26<R) (ah : a.height<R) (bh : b.height<R) (length : a.raw.entries.length+b.raw.entries.length+c.raw.entries.length<R)
    (base : s.mem 6=top) (la : placed B R top s.mem (s.mem 11) a) (lb : placed B R top s.mem (s.mem 12) b)
    (lc : placed B R top s.mem (s.mem 13) c) : ∃d,Constructed B R top 2 36 tripleCall s d (.fork 3 a (.fork 2 b c)) := by
  obtain ⟨u,first⟩ := construct B R top 12 13 2 s b c (by decide) (by decide) (by decide) (by decide)
    bf (by omega) (by omega) bh (by omega) base lb lc
  have raw : (.fork 2 b c : Bin).raw.entries.length=b.raw.entries.length+c.raw.entries.length := by simp [Bin.raw,Shape.entries]
  have large := before a la
  have was (j : ℕ) (g : 128≤j) (sm : j<top) : u.mem j=s.mem j := first.frame j
    (by simp only [joinRegisters,Finset.mem_insert,Finset.mem_singleton]; omega) (Or.inl sm)
  have left : u.mem 11=s.mem 11 := first.frame 11 (by decide) (Or.inl (by omega))
  have a2 : placed B R (top+13) u.mem (u.mem 11) a := by
    rw [left]; exact monotonePlaced a la (by omega) was
  have bc : placed B R (top+13) u.mem (u.mem 14) (.fork 2 b c) := by simpa using first.layout
  obtain ⟨d,second⟩ := construct B R (top+13) 11 14 3 u a (.fork 2 b c) (by decide) (by decide) (by decide) (by decide)
    bf degree (by omega) ah (by rw [raw]; omega) (by simpa using first.cursor) a2 bc
  refine ⟨d,.seq first.trace second.trace,second.input.trans first.input,second.output.trans first.output,?_,?_,?_,?_⟩
  · have x := second.cursor; omega
  · have x := second.root; omega
  · have eq : top+13+13*1=top+13*2 := by omega
    simpa only [eq] using second.layout
  · intro j no outside
    exact (second.frame j no (by omega)).trans (first.frame j no (by omega))

theorem solution : NativeBalancedNodesSpec := by
  refine ⟨encoding,fun _ _ g => labels g,construct,constructThree,?_,?_⟩ <;>
    dsimp [pairCall,tripleCall,combineCall,parentCmd,parentFields,emitFields,cell,pointer,Cmd.room,Expr.need] <;>
    repeat' apply And.intro
  all_goals decide
