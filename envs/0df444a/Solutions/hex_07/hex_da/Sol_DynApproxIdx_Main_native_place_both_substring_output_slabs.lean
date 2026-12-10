-- Prove2me | solution 1 for DynApproxIdx.Main.native_place_both_substring_output_slabs
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:47:02.901721+00:00
-- url     : https://prove2.me/submissions/d31aaf7f-c445-4cfe-bb71-1ac54f41a09d

import Definitions.hex_14.hex_72.Def_DynApproxIdx_Main_NativeFringeSlabPlacement
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning
import Theorems.hex_5a.hex_c1.Thm_DynApproxIdx_Main_native_execute_both_substring_fringes
import Theorems.hex_bc.hex_82.Thm_DynApproxIdx_Main_native_execute_substring_compression_job
import Theorems.hex_d2.hex_e8.Thm_DynApproxIdx_Main_native_split_substring_compression_jobs
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

namespace LayerControllerArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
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
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end LayerControllerArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact LayerControllerArena.monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (LayerControllerArena.before _ p).2;omega
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


open NativeSubstringPassInput NativeSubstringCompression NativeSubstringLayerSplit NativeSubstringArmExecution NativeFragmentEndpoint NativeFragmentSplit

open NativeSubstringJobPair NativeWeightedRunFormation
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R x : ℕ} (s : NatState) (fit : x<R) : V R s (.lit x) x := ⟨fit,rfl⟩
private theorem regVal {R i v : ℕ} (s : NatState) (tiny : i<64) (eq : s.mem i=v) (fit : v<R) : V R s (reg i) v :=
  ⟨⟨Or.inl tiny,eq.trans_lt fit⟩,eq⟩
private theorem storeVal {R ptr off x v : ℕ} (s : NatState) {e : Expr} (whereAt : s.mem 63=ptr) (low : 128 ≤ ptr) (cap : ptr+off<R)
    (value : V R s e v) (addr : x=ptr+off) : BEval R (.store (pointer 63 off) e) s 1 (s.put x v) := by
  have act : BEval R (.store (pointer 63 off) e) s 1 _ :=
    .store ⟨⟨Or.inl (by decide),by omega⟩,by change off<R;omega⟩ (Or.inr (by change 128 ≤ s.mem 63+off;omega)) value.1
  have eq : (pointer 63 off).eval s.mem=x := by simp [pointer,Expr.eval,Op.nat,whereAt,addr]
  rw [←eq,←value.2];exact act
private theorem rows_repeat (x n : ℕ) (xs : List ℕ) :
    rows (List.replicate (n+1) x ++ xs) =
      match rows xs with
      | [] => [(x,n+1)]
      | (y,k)::ys => if x=y then (x,k+(n+1))::ys else (x,n+1)::(y,k)::ys := by
  induction n with
  | zero =>
    simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,rows];rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,rows,ih]
    cases prev : rows xs with
    | nil => simp
    | cons h tail =>
      obtain ⟨y,k⟩:=h
      by_cases eq : x=y <;> simp [eq,Nat.add_assoc]

private theorem diffLen (x : NativeWeightedRunFormation.Block) (bs : List NativeWeightedRunFormation.Block) (positive : 0<x.2) :
    (runItems (expand bs)).length≤(runItems (expand (x::bs))).length ∧
    (runItems (expand (x::bs))).length≤(runItems (expand bs)).length+1 := by
  obtain ⟨id,m⟩ := x
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by exact Nat.ne_of_gt positive)
  simp only [runItems,List.length_map]
  change (rows (expand bs)).length ≤ (rows (List.replicate (n+1) id ++ expand bs)).length ∧ (rows (List.replicate (n+1) id ++ expand bs)).length ≤ (rows (expand bs)).length+1
  rw [rows_repeat]
  cases prev : rows (expand bs) with
  | nil => simp
  | cons h more =>
    obtain ⟨y,k⟩:=h
    by_cases eq : id=y <;> simp [eq]


private theorem lengthBound (bs : List NativeWeightedRunFormation.Block) (pos : ∀ b∈bs,0<b.2) : (runItems (expand bs)).length≤bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have le := (diffLen b bs (pos b (by simp))).2
    have := ih (fun z hz => pos z (by simp [hz]))
    simp only [List.length_cons];omega

private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
private theorem rowCount (j : Job) (positive : ∀p∈j.plan.items,0<p.2) : j.rows.length≤j.n := by
  obtain ⟨g,mode,B,top,last,w,side,t⟩:=j
  cases mode with
  | runs => exact lengthBound g.items positive
  | pairs => simpa only [Job.rows,Job.n,Job.ids,items,NativeSubstringCompression.text,List.length_map] using half_length side (g.items.map Prod.fst)

private theorem handlesSame (xs : List ℕ) {s d : NatState} {p} (lo : 128 ≤ p) (old : Handles s.mem p xs)
    (keep : ∀j,128 ≤ j → d.mem j=s.mem j) : Handles d.mem p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨(keep _ (by omega)).trans old.1,ih (by omega) old.2⟩
private theorem namedLen (w : ℕ→ℕ) (t : Table) (rs : List Item) : (named w t rs).length=6*rs.length := by
  induction rs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    let p:=NumericParsePass.put t x
    change (filled w x p.1++named w p.2 xs).length=6*(xs.length+1)
    have len : (filled w x p.1).length=6 := by cases x with | keep=>rfl | make k=>cases k <;>rfl
    rw [List.length_append,len,ih];omega

private theorem keepGet {L L' : List ParseSymbol} (pre : L <+: L') (i : ℕ) (h : i<L.length) : L'[i]?=L[i]? := by
  obtain ⟨suffix,rfl⟩:=pre
  exact List.getElem?_append_left h
private theorem preserveSpells {L L' : List ParseSymbol} (pre : L <+: L') {ids ws} (h : spells L ids ws) : spells L' ids ws := by
  apply h.imp
  intro i x eq
  rw [keepGet pre i (List.getElem?_eq_some_iff.mp eq).1,eq]
private theorem cellReg {R header off v : ℕ} (s : NatState) (r63 : s.mem 63=header) (low : 128 ≤ header)
    (cap : header+off<R) (eq : s.mem (header+off)=v) (small : v<R) : V R s (cell 63 off) v := by
  have raw : (cell 63 off).eval s.mem=v := by simpa [cell,pointer,Expr.eval,Op.nat,r63] using eq
  refine ⟨?_,raw⟩
  exact ⟨⟨⟨Or.inl (by decide),by omega⟩,by change off<R;omega⟩,Or.inr (by change 128 ≤ s.mem 63+off;omega),raw.trans_lt small⟩

open NativeFringeLayerController NativeFragmentSplit NativeFragmentEndpoint NativeParseInfo NativeContextRead IndexedFragmentKeys SubstringFringeView
open NativeFringeSlabPlacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
private theorem buildReady (R : ℕ) (a : Invocation) (s d : NatState) (data : DataReady a R s)
    (low : ∀i,128 ≤ i → i<a.job.last → d.mem i=s.mem i)
    (headers : ∀i,a.header ≤ i → i<a.header+7 → d.mem i=s.mem i)
    (ptr : d.mem 63=a.header) (ins : d.mem 62=a.instruction) (rec : wordsAt d.mem a.instruction (a.arm.words a.name)) : a.ready R d := by
  obtain ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,heap,scratch,cap,_,⟨root,hw,tree⟩,
    lp,rp,la,rb,lr,rr,le,re,lh,rh,plane,model,widths,bits,fit⟩:=data
  have dt:=optTransport _ (s.put 50 root) (d.put 50 root) 50 50 tree le_rfl (by simp [NatState.put])
    (fun i near far=>by rw [putEq _ _ _ _ (by omega),putEq _ _ _ _ (by omega),low i near (by omega)])
  have hword:=arrChange hw (m':=d.mem) (fun i near far=>headers i near far)
  obtain ⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩:=good
  have mov (xs : List ℕ) (p : ℕ) (h : Handles s.mem p xs) (pb : 128 ≤ p) (pc : p+6*xs.length≤a.job.plan.dst) : Handles d.mem p xs := by
    induction xs generalizing p with
    | nil=>trivial
    | cons x xs ih=>simp only [List.length_cons] at pc;exact ⟨(low _ (by omega) (by omega)).trans h.1,ih _ h.2 (by omega) (by omega)⟩
  have tables (p : Packet) (hit:p∈a.job.plan.items) := And.intro
    ((low (a.job.plan.widthBase+p.1) (by omega) (by have := (valid p hit).1;omega)).trans (plane p hit).1)
    ((low (a.job.plan.sideBase+p.1) (by omega) (by have := (valid p hit).1;omega)).trans (plane p hit).2)
  exact ⟨⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩,safe,bf,big,cnt,small,raw,ncap,topLow,hl,(by omega),il,ic,(by omega),heap,scratch,cap,
    ins,ptr,rec,⟨root,hword,dt⟩,lp,rp,la,rb,lr,rr,le,re,mov _ _ lh leftLow leftHigh,mov _ _ rh rightLow rightHigh,tables,model,widths,bits,fit⟩

private theorem closeSingle {R header pos rows} (s : NatState) (lo : 128 ≤ header) (hc : header+11<R) (pc : pos<R) (rc : rows<R)
    (r63 : s.mem 63=header) (seven : s.mem (header+7)=pos) (eight : s.mem (header+8)=rows) :
    ∃ d : NatState,BEval R onlyLeft s 3 d ∧ d.mem (header+9)=pos ∧ d.mem (header+10)=rows ∧ d.mem (header+8)=0 ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀i,i≠header+9 → i≠header+10 → i≠header+8 → d.mem i=s.mem i := by
  let a:=s.put (header+9) pos
  let b:=a.put (header+10) rows
  let d:=b.put (header+8) 0
  have f {i} (h : i≠header+9) : a.mem i=s.mem i := putEq _ _ _ _ h
  have g {i} (h : i≠header+10) : b.mem i=a.mem i := putEq _ _ _ _ h
  have k {i} (h : i≠header+8) : d.mem i=b.mem i := putEq _ _ _ _ h
  have a63 := (f (by omega : 63≠header+9)).trans r63
  have b63 := (g (by omega : 63≠header+10)).trans a63
  have p7:=cellReg s r63 lo (by omega) seven pc
  have p8:=cellReg a a63 lo (by omega) ((f (by omega)).trans eight) rc
  refine ⟨d,.seq (storeVal (off:=9) s r63 lo (by omega) p7 rfl) (.seq (storeVal (off:=10) a a63 lo (by omega) p8 rfl) (storeVal (off:=8) b b63 lo (by omega) (litV b (by omega : 0<R)) rfl)),
    ?_,?_,by simp [d,NatState.put],rfl,rfl,fun i h g' k'=>(k k').trans ((g g').trans (f h))⟩
  · rw [k (by omega),g (by omega)];simp [a,NatState.put]
  · rw [k (by omega)];simp [b,NatState.put]

private theorem packLength (t : Table) (rs : List Item) : (pack t rs).1.length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp [pack,ih]
private theorem spelledLength {t : Table} {rs : List Item} {L ss : List ParseSymbol} (rel : spells L (pack t rs).1 ss) : rs.length=ss.length := (packLength ..).symm.trans rel.length_eq

private def DispatchResult (work : Work) (v : View) (R : ℕ) (s d : NatState) (words : ℕ) :=
  let f:=work.first
  (∃(L : List ParseSymbol) (t : Table) (left right : Slab),Outputs f f.job.top words R v d L t left right ∧ Within f left ∧ Within f right ∧ L.length ≤ f.vocab.length + newNames work) ∧
  d.input=s.input ∧ d.output=s.output ∧
  ∀i,i∉insert 62 changed → (i<f.job.top ∨ f.job.top+words ≤ i) → (i<f.job.plan.dst ∨ f.job.last ≤ i) → (i<f.header+3 ∨ f.header+11 ≤ i) → d.mem i=s.mem i
private theorem newId (t : Table) (x : Item) (good : valid t) :
    let out:=NumericParsePass.put t x
    valid out.2 ∧ ∀ i,count t ≤ i → i<count out.2 → i=out.1 := by
  cases x with
  | keep id=>exact ⟨good,fun i lo hi=>by change i<count t at hi;omega⟩
  | make k=>
    obtain ⟨ok,_,_,_,cap,_⟩:=ordered_signature_name_interning t k good
    refine ⟨ok,?_⟩
    intro i lo bound
    change i<count (intern t k).2 at bound
    change i=(intern t k).1
    cases hit : (lookup k t).found with
    | none=>rw [show (intern t k).1=count t by simp [intern,hit]];omega
    | some id=>rw [show (intern t k).2=t by simp [intern,hit]] at bound;omega
private theorem coverage (t : Table) (xs : List Item) (good : valid t) (i : ℕ) (lo : count t ≤ i) (hi : i<count (pack t xs).2) : i∈(pack t xs).1 := by
  induction xs generalizing t with
  | nil=>change i<count t at hi;omega
  | cons x xs ih=>
    let out:=NumericParsePass.put t x
    obtain ⟨ok,new⟩:=newId t x good
    change i<count (pack out.2 xs).2 at hi
    change i∈out.1::(pack out.2 xs).1
    by_cases lower : i<count out.2
    · exact List.mem_cons.mpr (Or.inl (new i lo lower))
    · exact List.mem_cons_of_mem _ (ih out.2 ok (by omega) hi)
private theorem readyModel {R : ℕ} (a : Invocation) (s : NatState) (h : a.ready R s) : models a.job.t a.vocab := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,m,_⟩:=h
  exact m
private theorem singleRun {R : ℕ} (a : Invocation) (s : NatState) (ready : a.ready R s) (hc : a.header+11<R) (x y : ℕ) :
    ∃ (k w : ℕ) (d : NatState), k+2≤(Work.one a).ticks ∧ w≤(Work.one a).space ∧
    BEval R (.seq (NativeSubstringArmExecution.program a.job.mode) onlyLeft) s k d ∧ DispatchResult (.one a) ⟨a.target,x,y,[]⟩ R s d w := by
  obtain ⟨k,w,z,L,kt,wt,act,out,zi,zo,fr⟩:=native_execute_substring_compression_job.1 R a s ready
  have orig:=readyModel a s ready
  obtain ⟨_,_,_,_,_,positive,_,_,top,hl,_,_,_,_,heap,space,cap,_,r63,_⟩:=ready
  obtain ⟨pre,model,spelled,lim,spans',top3,root4,start7,rows8,sz,buf,tree⟩:=out
  have count:=rowCount a.job (fun p hp=>(positive p hp).1)
  have st : a.job.plan.dst ≤ z.mem 61 := by omega
  have lo : 128 ≤ a.header := by omega
  have ptr := (fr 63 (by decide) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (by omega) (by omega) (by omega) (by omega)).trans r63
  obtain ⟨d,close,p9,p10,p8,di,doo,frame⟩:=closeSingle z lo hc (by omega) (by omega) ptr start7 rows8
  have p4: d.mem (a.header+4)=z.mem 50 := (frame _ (by omega) (by omega) (by omega)).trans root4
  have dt:=optTransport _ z (d.put 50 (d.mem (a.header+4))) 50 50 tree le_rfl (by simpa [NatState.put] using p4)
    (fun i near far=>(putEq _ _ _ _ (by omega)).trans (frame i (by omega) (by omega) (by omega)))
  have left:=arrChange buf (m':=d.mem) (fun i near far=>by rw [namedLen] at far;exact frame _ (by omega) (by omega) (by omega))
  have blankOK : (blank (z.mem 61)).stored d.mem L [] := by
    refine ⟨?_,List.Forall₂.nil,?_⟩
    · intro i hi;change i < 0 at hi;omega
    · exact List.Forall₂.nil
  have after3: d.mem (a.header+3)=a.job.top+w := (frame _ (by omega) (by omega) (by omega)).trans top3
  have after7: d.mem (a.header+7)=z.mem 61 := (frame _ (by omega) (by omega) (by omega)).trans start7
  refine ⟨k+3,w,d,by change k+3+2≤budget a.job.N a.job.n+26;omega,wt,.seq act close,
    ⟨L,_,slab a (z.mem 61),blank (z.mem 61),⟨pre,model,dt,after3,
      ⟨left,spelled,spans'⟩,blankOK,p9,p10.trans (spelledLength spelled),
      after7,p8,fun i lo hi=>Or.inl (coverage _ _ orig.1 i (orig.2.2.1 ▸ lo) (model.2.2.1 ▸ hi))⟩,⟨st,sz.le⟩,⟨st,by change z.mem 61+6*0≤a.job.last;omega⟩,lim⟩,di.trans zi,doo.trans zo,?_⟩
  intro i clear ar work hdr
  dsimp only [Work.first] at ar work hdr
  have nr : i∉changed:=fun h=>clear (Finset.mem_insert_of_mem h)
  exact (frame i (by omega) (by omega) (by omega)).trans (fr i nr ar (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

private theorem doubleRun {R : ℕ} (b : Batch) (s : NatState) (ready : b.ready R s) (x y : ℕ) :
    ∃ (k w : ℕ) (d : NatState), k+2≤(Work.two b).ticks ∧ w≤(Work.two b).space ∧
    BEval R (runBoth b.left.job.mode) s k d ∧ DispatchResult (.two b) ⟨b.left.target,x,y,b.right.target⟩ R s d w := by
  obtain ⟨k,wl,wr,start,u,d,L,L',kt,wt,act,out1,pos,out2,p9,p10,buf,di,doo,frame⟩:=native_execute_both_substring_fringes.1 R b s ready
  let next:=NativeSubstringJobPair.advance b.right (pack b.left.job.t b.left.job.rows).2 L (b.left.job.top+wl) start
  change next.output R wr L' d at out2
  obtain ⟨pre,midModel,spelled,lcap,span1,_,_,_,_,out1Tail,_,_⟩:=out1
  obtain ⟨pre2,model,sp2,rcap,span2,top3,root4,start7,rows8,sz,buf2,tree⟩:=out2
  have heq:=ready.1.1
  have base:=ready.1.2.2.2.1
  have hh : next.header=b.left.header := heq.symm
  have bb : next.job.base=b.left.job.base := base
  have tt : next.job.top+wr=b.left.job.top+(wl+wr) := Nat.add_assoc .. 
  have dt:=optTransport _ d (d.put 50 (d.mem (b.left.header+4))) 50 50 tree le_rfl (by rw [←hh];simpa [NatState.put] using root4)
    (fun i near far=>putEq _ _ _ _ (by omega))
  rw [bb,tt] at dt
  have dims := ready.1
  obtain ⟨_,_,_,_,_,_,sameLast,_,sameDst,_,_,_,_,joint,_⟩:=dims
  have nLeft : b.left.job.rows.length ≤ b.left.job.n := rowCount _ (fun p h=>(ready.2.1.2.2.2.2.2.1 p h).1)
  have rr:=ready.2.2
  obtain ⟨_,_,_,_,_,positive,_⟩:=rr
  have nRight : next.job.rows.length ≤ b.right.job.n := rowCount _ (fun p h=>(positive p h).1)
  have szL:=out1Tail
  change u.mem 61+6*b.left.job.rows.length=b.left.job.last at szL
  change d.mem 61+6*next.job.rows.length=start at sz
  change b.right.job.plan.dst+9*(b.left.job.n+b.right.job.n)≤b.left.job.last at joint
  have common : b.right.job.plan.dst=b.left.job.plan.dst := sameDst
  rw [common] at joint
  have leftWithin : Within b.left (slab b.left start) := by
    change b.left.job.plan.dst ≤ start ∧ start+6*b.left.job.rows.length≤b.left.job.last;omega
  have rightWithin : Within b.left (slab next (d.mem 61)) := by
    change b.left.job.plan.dst ≤ d.mem 61 ∧ d.mem 61+6*next.job.rows.length≤b.left.job.last;omega
  change L'.length≤L.length+b.right.job.n at rcap
  have limit : L'.length≤b.left.vocab.length+(b.left.job.n+b.right.job.n) := by omega
  refine ⟨k,wl+wr,d,by change k+2≤budget b.N b.left.job.n+budget b.N b.right.job.n+48;omega,wt,act,
    ⟨L',_,slab b.left start,slab next (d.mem 61),⟨pre.trans pre2,model,dt,?_,
    ⟨buf,preserveSpells pre2 spelled,span1⟩,⟨buf2,sp2,span2⟩,p9,p10.trans (spelledLength spelled),?_,?_,?_⟩,leftWithin,rightWithin,limit⟩,di,doo,frame⟩
  · dsimp only [Work.first];rw [←hh];exact top3.trans tt
  · dsimp only [Work.first];rw [←hh];exact start7
  · dsimp only [Work.first];rw [←hh];exact rows8.trans (spelledLength sp2)
  · intro i lo hi
    have old:=readyModel b.left s ready.2.1
    by_cases earlier : i<L.length
    · exact Or.inl (coverage _ _ old.1 i (old.2.2.1 ▸ lo) (midModel.2.2.1 ▸ earlier))
    · exact Or.inr (coverage next.job.t next.job.rows midModel.1 i (midModel.2.2.1 ▸ (Nat.le_of_not_gt earlier)) (model.2.2.1 ▸ hi))
private theorem arrCat {m : ℕ → ℕ} {p a b} : wordsAt m p (a++b) ↔ wordsAt m p a ∧ wordsAt m (p+a.length) b := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hl : i<(a++b).length := by simp;omega
      rw [h i hl,getElem!_pos (a++b) i hl,getElem!_pos a i hi,List.getElem_append_left hi]
    · intro i hi
      have hl : a.length+i<(a++b).length := by simp;omega
      rw [Nat.add_assoc,h (a.length+i) hl,getElem!_pos (a++b) (a.length+i) hl,getElem!_pos b i hi,List.getElem_append_right (by omega : a.length≤a.length+i)]
      simp
  · rintro ⟨hl,hr⟩ i hi
    rw [List.length_append] at hi
    by_cases small : i<a.length
    · rw [hl _ small,getElem!_pos a i small,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_left small]
    · have good : i-a.length<b.length := by omega
      rw [show p+i=p+a.length+(i-a.length) by omega,hr _ good,getElem!_pos b (i-a.length) good,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_right (by omega)]

private theorem splitScratch {i : ℕ} (ge : 128 ≤ i) : i∉NativeFragmentSplit.scratch := by
  unfold NativeFragmentSplit.scratch NativeFragmentEndpoint.scratch NativeContextRead.scratch
  simp;omega

private def Armed (R : ℕ) (u : NatState) (a : Invocation) (name : ParseSymbol→ℕ) (op : FragmentPass) :=
  a.name=name ∧ a.job.mode=kind op ∧ NativeSubstringCompression.op a.job.mode a.partition=op ∧ a.header+11<R ∧
  ∀d : NatState,d.mem 62=a.instruction → (∀i,i≠62 → d.mem i=u.mem i) →
    wordsAt u.mem a.instruction (a.arm.words name) → a.ready R d

private theorem tagRead {R out n : ℕ} (s : NatState) (ptr:s.mem 20=out) (low:128 ≤ out) (cap:out<R) (val:s.mem out=n) (fit:n<R) :
    V R s (cell 20 0) n := by
  have eq:(cell 20 0).eval s.mem=n := by simpa [cell,pointer,Expr.eval,Op.nat,ptr] using val
  exact ⟨⟨⟨⟨Or.inl (by decide),ptr.trans_lt cap⟩,by change 0<R;omega⟩,Or.inr (by change 128 ≤ s.mem 20+0;omega),eq.trans_lt fit⟩,eq⟩

private theorem dispatchRun {R out : ℕ} (s : NatState) (w : Work) (jobs : Tasks) (op : FragmentPass) (name : ParseSymbol→ℕ)
    (lo : 128 ≤ out) (cap : out+19<R) (ptr : s.mem 20=out) (ins : w.first.instruction=out+3)
    (match' : w.matches jobs) (room : w.room R) (all : w.all (fun a=>Armed R s a name op)) (arr : wordsAt s.mem out (jobs.words name)) :
    ∃ (cost words : ℕ) (d : NatState),cost≤w.ticks ∧ words≤w.space ∧ BEval R (dispatch (kind op)) s cost d ∧ DispatchResult w (jobs.view op) R s d words := by
  let v:=s.put 62 (out+3)
  have st : BEval R (.set 62 (reg 20+3)) s 1 v := by
    change BEval _ _ _ _ (s.put 62 (out+3));rw [←ptr];exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 3<R;omega⟩
  have keep (i : ℕ) (h:i≠62) : v.mem i=s.mem i := putEq _ _ _ _ h
  have v62 : v.mem 62=out+3 := by simp [v,NatState.put]
  have v20: v.mem 20=out := (keep 20 (by decide)).trans ptr
  have lift (ww : Work) (view : View) (d : NatState) (words : ℕ) (res : DispatchResult ww view R v d words) : DispatchResult ww view R s d words := by
    obtain ⟨out',di,doo,frame⟩:=res
    exact ⟨out',di,doo,fun i h a b c=>(frame i h a b c).trans (keep i (fun eq=>h (eq ▸ Finset.mem_insert_self ..)))⟩
  cases w with
  | one a =>
    cases jobs with
    | two => contradiction
    | one u =>
      change a.arm=u at match';subst u
      change a.instruction=out+3 at ins
      obtain ⟨an,md,eq,hc,arm⟩:=all
      have ⟨head,rec⟩:=arrCat.mp arr
      have record : wordsAt s.mem a.instruction (a.arm.words name) := ins ▸ rec
      have ready:=arm v (v62.trans ins.symm) keep record
      obtain ⟨k,words,d,kt,wt,act,res⟩:=singleRun a v ready hc 0 0
      have eqView : (Tasks.one a.arm).view op=⟨a.target,0,0,[]⟩ := by simp [Tasks.view,Invocation.target,eq]
      have tag : v.mem out=1 := (keep _ (by omega)).trans (head 0 (by decide))
      have gv:=tagRead (R:=R) v v20 lo (by omega) tag (by omega)
      rw [md] at act
      refine ⟨_,words,d,?_,wt,.seq st (Executes.no ⟨by change 1<R;omega,gv.1⟩ (by change (cell 20 0).eval v.mem ≤ 1;exact gv.2.le) act),eqView ▸ lift _ _ _ _ res⟩
      omega
  | two b =>
    cases jobs with
    | one => contradiction
    | two x y a c =>
      obtain ⟨la,ra⟩:=match';subst a;subst c
      change b.left.instruction=out+3 at ins
      obtain ⟨⟨ln,lm,le,lc,larm⟩,⟨rn,rm,re,rc,rarm⟩⟩:=all
      have ⟨first,rrec⟩:=arrCat.mp arr
      have ⟨head,lrec⟩:=arrCat.mp first
      have rightIns:=room.2.1
      have leftReady:=larm v (v62.trans ins.symm) keep (ins ▸ lrec)
      let v':=v.put 62 b.right.instruction
      have rightRec : wordsAt s.mem b.right.instruction (b.right.arm.words name) := by
        rw [rightIns,ins];exact rrec
      have rightReady:=rarm v' (by simp [v',NatState.put]) (fun i h=>(putEq _ _ _ _ h).trans (keep _ h)) rightRec
      obtain ⟨k,words,d,kt,wt,act,res⟩:=doubleRun b v ⟨room,leftReady,rightReady⟩ x y
      have eqView : (Tasks.two x y b.left.arm b.right.arm).view op=⟨b.left.target,x,y,b.right.target⟩ := by simp [Tasks.view,Invocation.target,le,re]
      have tag : v.mem out=2 := (keep _ (by omega)).trans (head 0 (by change 0<3;decide))
      have gv:=tagRead (R:=R) v v20 lo (by omega) tag (by omega)
      rw [lm] at act
      refine ⟨_,words,d,?_,wt,.seq st (Executes.yes ⟨by change 1<R;omega,gv.1⟩ (by change 1 < (cell 20 0).eval v.mem;rw [gv.2];decide) act),eqView ▸ lift _ _ _ _ res⟩
      omega
private theorem firstAll {P : Invocation→Prop} (w : Work) (h : w.all P) : P w.first := by
  cases w with | one => exact h | two => exact h.1
private theorem tasksFields (p : Tasks) (op : FragmentPass) (name : ParseSymbol→ℕ) (s : NatState) (out : ℕ) (arr : wordsAt s.mem out (p.words name)) :
    s.mem (out+1)=(p.view op).first ∧ s.mem (out+2)=(p.view op).stop := by
  cases p <;> exact ⟨arr 1 (by simp [Tasks.words,Arm.words]),arr 2 (by simp [Tasks.words,Arm.words])⟩
private theorem tasksSize (p : Tasks) (name : ParseSymbol→ℕ) : (p.words name).length≤19 := by cases p <;> simp [Tasks.words,Arm.words]
private theorem heapSpace (w : Work) {R : ℕ} (s : NatState) (h : w.all (fun a=>DataReady a R s)) (room : w.room R) :
    w.first.job.top+w.space < w.first.job.plan.dst := by
  cases w with
  | one a=>exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  | two b=>
    have hdst:=room.2.2.2.2.2.2.2.2.1
    have hc:=room.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hdst] at hc;exact hc
private theorem mapAll {P Q : Invocation→Prop} (w : Work) (h:w.all P) (f:∀a,P a→Q a) : w.all Q := by
  cases w with | one a=>exact f _ h | two b=>exact ⟨f _ h.1,f _ h.2⟩
private theorem execLayer {R : ℕ} (j : Layer) (s : NatState) (ready : j.ready R s) : NativeFringeSlabPlacement.Result j R s := by
  obtain ⟨lo,sep,cap,lp,rp,nl,nr,order,bound,r16,r17,r18,r19,r20,r36,r37,r44,r45,r50,r46,front,hm,room,ins,al⟩:=ready
  obtain ⟨ks,u,ksb,split,arr,eq,sz,tok,ord,stop,ui,uo,fr⟩:=native_split_substring_compression_jobs.1 j.step R j.C j.q j.root j.out j.lp j.rp j.decode j.name j.tree s j.view lo sep cap lp rp nl nr order bound r16 r17 r18 r19 r20 r36 r37 r44 r45 r50 r46 front
  change wordsAt u.mem j.out (j.jobs.words j.name) at arr
  change j.jobs.view j.step=j.next at eq
  have limits:=tasksSize j.jobs j.name
  change ∀i,i∉NativeFragmentSplit.scratch → (i<j.q+10 ∨ j.q+19 ≤ i) → (i<j.out ∨ j.out+(j.jobs.words j.name).length ≤ i) → u.mem i=s.mem i at fr
  have armed : j.work.all (fun a=>Armed R u a j.name j.step) := by
    apply mapAll _ al
    rintro a ⟨data,last,header,nm,md,eqOp⟩
    have saved:=data
    obtain ⟨_,_,_,_,_,_,_,_,top,hl,hc,il,ic,_,heap,space,_,r63,_⟩:=saved
    refine ⟨nm,md,eqOp,hc,?_⟩
    intro d ptr df rec
    have low (i : ℕ) (near : 128 ≤ i) (far:i<a.job.last) := (df i (by omega)).trans (fr _ (splitScratch near) (.inl (by omega)) (.inl (by omega)))
    have hd (i : ℕ) (near:a.header ≤ i) (far:i<a.header+7) := (df i (by omega)).trans (fr _ (splitScratch (by omega)) (by omega) (by omega))
    have keep63: d.mem 63=a.header := (df 63 (by decide)).trans ((fr _ (by decide) (.inl (by omega)) (.inl (by omega))).trans r63)
    apply buildReady R a s d data low hd keep63 ptr
    rw [nm];exact arrChange rec (fun i near far=>df i (by omega))
  have p20: u.mem 20=j.out := (fr _ (by decide) (.inl (by omega)) (.inl (by omega))).trans r20
  obtain ⟨kc,w,d,kcb,wb,act,res⟩:=dispatchRun u j.work j.jobs j.step j.name (by omega) cap p20 ins hm room armed arr
  obtain ⟨⟨L,t,left,right,outs,lspan,rspan,lg⟩,di,doo,frame⟩:=res
  have first:=firstAll _ al
  obtain ⟨fdata,last,hdr,_⟩:=first
  have fspace:=fdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heap:=heapSpace j.work s (mapAll _ al (fun _ h=>h.1)) room
  have keepCoord (i : ℕ) (near:j.out ≤ i) (far:i<j.out+3) : d.mem i=u.mem i := by
    have nonReg : i∉insert 62 changed := by
      have h : i∉changed := by unfold changed used registers fillRegs internRegs spliceRegisters splitRegisters joinWorkRegs;simp [loaderPairs];omega
      simp only [Finset.mem_insert,not_or];exact ⟨by omega,h⟩
    exact frame i nonReg (.inr (by omega)) (.inr (by omega)) (by omega)
  obtain ⟨a,b⟩:=tasksFields j.jobs j.step j.name u j.out arr
  unfold NativeFringeSlabPlacement.Result;dsimp only;rw [←eq]
  refine ⟨ks+kc,w,d,L,t,left,right,by omega,wb,.seq split act,outs,lspan,rspan,lg,(keepCoord _ (by omega) (by omega)).trans a,(keepCoord _ (by omega) (by omega)).trans b,tok,sz,ord,stop,di.trans ui,doo.trans uo,?_⟩
  intro i clear low out h k n
  have nr : i∉insert 62 changed := fun h=>clear (by simpa only [touched,Finset.mem_insert,Finset.mem_union] using (show i=62 ∨ i∈NativeFragmentSplit.scratch ∨ i∈changed from (Finset.mem_insert.mp h).imp_right Or.inr))
  have nf : i∉NativeFragmentSplit.scratch := fun h=>clear (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  exact (frame i nr h k n).trans (fr i nf low (by omega))

theorem solution : NativeFringeSlabPlacement.Spec := by
  intro R
  exact execLayer
