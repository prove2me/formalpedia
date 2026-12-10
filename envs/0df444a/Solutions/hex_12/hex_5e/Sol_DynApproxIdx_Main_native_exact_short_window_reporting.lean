-- Prove2me | solution 1 for DynApproxIdx.Main.native_exact_short_window_reporting
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T10:36:24.302138+00:00
-- url     : https://prove2.me/submissions/324c8474-7371-4767-98a5-b22c3b53f14a

import Theorems.hex_a7.hex_1c.Thm_DynApproxIdx_Main_native_all_script_start_match
import Definitions.hex_65.hex_ba.Def_DynApproxIdx_Main_NativeApproximateWindow
import Theorems.hex_b9.hex_16.Thm_DynApproxIdx_Main_native_bounded_approximate_match_path
import Theorems.hex_05.hex_b5.Thm_DynApproxIdx_Main_indexed_short_window_occurrences
import Theorems.hex_e2.hex_06.Thm_DynApproxIdx_Main_indexed_named_fragment_lce
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeApproximateWindow DynApproxIdx.Main.NativeApproximateStart DynApproxIdx.Main.NativeApproximatePath
open DynApproxIdx.Main.NativePersistentLCE DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeFragmentSplit
open DynApproxIdx.Main.NativeFragmentEndpoint DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.ErrataDivergence (lcp)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAt rowAddress)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private abbrev W:=List ParseSymbol
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev Plan := List (ℕ×Expr×ℕ)
private def committed : Plan → NatState → NatState
  | [],s=>s
  | (r,_,v)::ps,s=>committed ps (s.put r v)
private def accepted (R:ℕ) : Plan → NatState → Prop
  | [],_=>True
  | (r,e,v)::ps,s=>e.eval s.mem=v ∧ e.small R s.mem ∧ accepted R ps (s.put r v)
private def cmdPlan (a:Plan) := assigns (a.map (fun v=>(v.1,v.2.1)))
private theorem planEval {R} (a:Plan) (s:NatState) (ok:accepted R a s) :
    BEval R (cmdPlan a) s a.length (committed a s) := by
  induction a generalizing s with
  | nil=>exact .skip _
  | cons h t ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨eq,b,next⟩:=ok
    have fst:BEval R (.set r e) s 1 (s.put r x):=by rw [←eq];exact .set b
    change BEval R (.seq (.set r e) (cmdPlan t)) s (t.length+1) (committed t (s.put r x))
    rw [Nat.add_comm];exact Executes.seq fst (ih _ next)
private theorem planFrame (a:Plan) (s:NatState) : let u:=committed a s
    u.input=s.input ∧ u.output=s.output ∧ ∀j,(∀k∈a,j≠k.1) → u.mem j=s.mem j:=by
  induction a generalizing s with
  | nil=>exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨ip,ot,keep⟩:=ih (s.put r x)
    refine ⟨ip,ot,?_⟩;intro j nj
    apply (keep j (fun k h=>nj _ (by simp [h]))).trans
    have diff:j≠r:=nj (r,e,x) (List.mem_cons_self ..)
    simp [NatState.put,Function.update_of_ne diff]


private structure Frame (K:Finset ℕ) (q:ℕ) (s d:NatState) : Prop where
  inp:d.input=s.input
  out:d.output=s.output
  mem:∀j,j∉K → (j<q+10 ∨ q+19≤j) → d.mem j=s.mem j
private theorem Frame.refl {K q} (s:NatState):Frame K q s s:=⟨rfl,rfl,fun _ _ _=>rfl⟩
private theorem Frame.trans {K q s v d} (a:Frame K q s v) (b:Frame K q v d):Frame K q s d:=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j nr rg=>(b.mem j nr rg).trans (a.mem j nr rg)⟩
private theorem Frame.widen {I K q s d} (a:Frame I q s d) (sub:I⊆K):Frame K q s d:=
  ⟨a.inp,a.out,fun j nr rg=>a.mem j (fun h=>nr (sub h)) rg⟩
private theorem Frame.reg {I q s d} (f:Frame I q s d) (ql:128≤q) (j:ℕ) (small:j<64) (nr:j∉I):d.mem j=s.mem j:=
  f.mem j nr (Or.inl (by omega))
private theorem Frame.heap {I q s d} (f:Frame I q s d) (j:ℕ) (rng:∀a∈I,a<64) (lo:128≤j) (hi:j<q):d.mem j=s.mem j:=
  f.mem j (fun h=>by have :=rng j h;omega) (Or.inl (by omega))

private theorem smallLCE (i:ℕ) (h:i∈NativePersistentLCE.scratch):i<64:=by
  simp [NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch] at h;omega
private theorem lceFrame {q s d} (f:Frame NativeLiteralSliceEqual.scratch q s d):Frame NativePersistentLCE.scratch q s d:=f.widen (Finset.subset_union_left ..)
private theorem planChanges {I q} (a:Plan) (s:NatState) (keys:∀k∈a,k.1∈I) : Frame I q s (committed a s):=by
  obtain ⟨ip,ot,keep⟩:=planFrame a s
  exact ⟨ip,ot,fun j nj _=>keep j (fun k inc eq=>nj (eq ▸ keys k inc))⟩
private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : ∀j,128≤j → j<q → d.mem j=s.mem j) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f (p+5) (by omega) (by omega)];exact ia h1
    · rw [f (p+6) (by omega) (by omega)];exact ib h2


private theorem transRow {R q adr name inv op xs a} {s d:NatState} (ok:RowSource R q adr name inv op xs a s.mem)
    (keep:∀j,128≤j → j<q → d.mem j=s.mem j):RowSource R q adr name inv op xs a d.mem:=by
  refine {ok with entry:=?_,tree:=?_}
  · intro j;have lo:=ok.low;have hi:=ok.endRow;have small:=j.2
    exact (keep _ (by simp [rowAddress];omega) (by simp [rowAddress];omega)).trans (ok.entry j)
  · obtain ⟨row,t,decode⟩:=a;cases t with
    | none=>trivial
    | some t=>exact ⟨treeFrame _ ok.tree.1 keep,ok.tree.2⟩
private theorem transDirectory {R q ta tb name inv} {s d:NatState} (da db:ℕ) (xs ys:W) (rs:List Round)
    (ok:Directory R q ta tb name inv s.mem da db xs ys rs) (keep:∀j,128≤j → j<q → d.mem j=s.mem j):
    Directory R q ta tb name inv d.mem da db xs ys rs:=by
  induction rs generalizing da db xs ys with
  | nil=>
    obtain ⟨a,b⟩:=ok
    exact ⟨{a with stored:=(keep ta a.low a.high).trans a.stored},{b with stored:=(keep tb b.low b.high).trans b.stored}⟩
  | cons h t ih=>exact ⟨transRow ok.1 keep,transRow ok.2.1 keep,ih _ _ _ _ ok.2.2⟩
private theorem rowFit {R q d name inv op xs a m} (ok:RowSource R q d name inv op xs a m) (zero:0<R):xs.length<R:=by
  rw [←ok.content]
  obtain ⟨row,t,decode⟩:=a;cases t with
  | none=>exact zero
  | some t=>exact ok.tree.2.count

@[local simp] private theorem eadd (a b:Expr) (m:ℕ→ℕ):(a+b).eval m=a.eval m+b.eval m:=rfl
@[local simp] private theorem esub (a b:Expr) (m:ℕ→ℕ):(a-b).eval m=a.eval m-b.eval m:=rfl
@[local simp] private theorem emul (a b:Expr) (m:ℕ→ℕ):(a*b).eval m=a.eval m*b.eval m:=rfl
@[local simp] private theorem sadd (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a+b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem ssub (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a-b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem smul (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a*b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem ediv (a b:Expr) (m:ℕ→ℕ):(a/b).eval m=a.eval m/b.eval m:=rfl
@[local simp] private theorem sdiv (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a/b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
private theorem populations {R q ta tb da db name inv m xs ys} (rs:List Round)
    (dir:Directory R q ta tb name inv m da db xs ys rs) (pos:1<R) : xs.length<R ∧ ys.length<R:=by
  cases rs with
  | nil=>obtain ⟨a,b⟩:=dir;exact ⟨a.single.trans_lt pos,b.single.trans_lt pos⟩
  | cons h t=>exact ⟨rowFit dir.1 (by omega),rowFit dir.2.1 (by omega)⟩
private theorem smallPath (i:ℕ) (h:i∈NativeApproximatePath.scratch):i<64:=by
  simp [NativeApproximatePath.scratch,NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch] at h;omega
private theorem pathFrame {q s d} (f:Frame NativePersistentLCE.scratch q s d):Frame NativeApproximatePath.scratch q s d:=f.widen (Finset.subset_union_left ..)
private theorem regFrame {I q} (s:NatState) (r v:ℕ) (mem:r∈I):Frame I q s (s.put r v):=by
  refine ⟨rfl,rfl,?_⟩;intro j no _
  have ne:j≠r:=fun eq=>no (eq ▸ mem)
  simp [NatState.put,Function.update_of_ne ne]
private theorem keepAnchor {tmp da db ta tb depth edit s d} (ql:128≤tmp) (f:Frame NativeApproximatePath.scratch tmp s d)
    (a:Anchor s da db tmp ta tb depth edit):Anchor d da db tmp ta tb depth edit:=
  ⟨(f.reg ql 16 (by decide) (by decide)).trans a.first,(f.reg ql 17 (by decide) (by decide)).trans a.second,
   (f.reg ql 18 (by decide) (by decide)).trans a.depth,(f.reg ql 37 (by decide) (by decide)).trans a.temp,
   (f.reg ql 42 (by decide) (by decide)).trans a.topA,(f.reg ql 59 (by decide) (by decide)).trans a.topB,
   (f.reg ql 31 (by decide) (by decide)).trans a.canEdit⟩
private def Value (R:ℕ) (s:NatState) (e:Expr) (x:ℕ):Prop:=e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s:NatState) (r:ℕ) {x:ℕ} (small:r<64) (eq:s.mem r=x) (ok:x<R):Value R s (reg r) x:=
  ⟨eq,Or.inl small,eq ▸ ok⟩
private theorem vlit {R} (s:NatState) (v:ℕ) (small:v<R):Value R s (.lit v) v:=⟨rfl,small⟩

private structure Effect (q:ℕ) (s d:NatState) : Prop where
  inp:d.input=s.input
  out:d.output=s.output
  mem:∀j,j∉NativeApproximatePath.scratch → (j<q+10 ∨ q+36≤j) → d.mem j=s.mem j
private theorem effRefl {q} (s:NatState):Effect q s s:=⟨rfl,rfl,fun _ _ _=>rfl⟩
private theorem Effect.join {q s u d} (a:Effect q s u) (b:Effect q u d):Effect q s d:=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j nj range=>(b.mem j nj range).trans (a.mem j nj range)⟩
private theorem promoted {q s d} (f:Frame NativeApproximatePath.scratch q s d):Effect q s d:=
  ⟨f.inp,f.out,fun j nj range=>f.mem j nj (by omega)⟩
private theorem Effect.heap {q s d} (f:Effect q s d) (j:ℕ) (lo:128≤j) (hi:j<q):d.mem j=s.mem j:=
  f.mem j (fun h=>by have :=smallPath j h;omega) (Or.inl (by omega))
private theorem Effect.reg {q s d} (f:Effect q s d) (low:128≤q) (j:ℕ) (small:j<64) (nr:j∉NativeApproximatePath.scratch):d.mem j=s.mem j:=
  f.mem j nr (Or.inl (by omega))
private theorem holdAnchor {tmp da db ta tb depth edit s d} (ql:128≤tmp) (f:Effect tmp s d) (a:Anchor s da db tmp ta tb depth edit):
    Anchor d da db tmp ta tb depth edit:=
  ⟨(f.reg ql 16 (by decide) (by decide)).trans a.first,(f.reg ql 17 (by decide) (by decide)).trans a.second,
   (f.reg ql 18 (by decide) (by decide)).trans a.depth,(f.reg ql 37 (by decide) (by decide)).trans a.temp,
   (f.reg ql 42 (by decide) (by decide)).trans a.topA,(f.reg ql 59 (by decide) (by decide)).trans a.topB,
   (f.reg ql 31 (by decide) (by decide)).trans a.canEdit⟩

private def hmem (q:ℕ):Plan→NatState→NatState
  | [],s=>s
  | (r,_,v)::ps,s=>hmem q ps (s.put (q+r) v)
private def hOK (R q:ℕ):Plan→NatState→Prop
  | [],_=>True
  | (r,e,v)::ps,s=>e.eval s.mem=v ∧ e.small R s.mem ∧ hOK R q ps (s.put (q+r) v)
private def hcmd (pl:Plan):=stores (pl.map (fun v=>(v.1,v.2.1)))
private theorem hRun {R q} (pl:Plan) (s:NatState) (low:128≤q) (cap:q+36<R) (tmp:s.mem 37=q) (bounds:∀v∈pl,30≤v.1 ∧ v.1<36) (ok:hOK R q pl s):
    BEval R (hcmd pl) s pl.length (hmem q pl s) ∧ Effect q s (hmem q pl s) ∧
    ∀j,(∀k∈pl,j≠q+k.1) → (hmem q pl s).mem j=s.mem j:=by
  induction pl generalizing s with
  | nil=>exact ⟨.skip _,effRefl _,fun _ _=>rfl⟩
  | cons h pl ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨lo,hi⟩:=bounds (r,e,x) (List.mem_cons_self ..)
    change 30≤r at lo;change r<36 at hi
    have ad:(addr r).eval s.mem=q+r:=by change s.mem 37+r=q+r;rw [tmp]
    have sm:(addr r).small R s.mem:=⟨(vr s 37 (by decide) tmp (by omega:q<R)).2,by change r<R;omega⟩
    obtain ⟨eq,b,rest⟩:=ok
    have putx:BEval R (NativeApproximateStart.put r e) s 1 (s.put (q+r) x):=by
      rw [←ad,←eq];exact .store sm (Or.inr (by rw [ad];omega)) b
    have first:Effect q s (s.put (q+r) x):=by
      refine ⟨rfl,rfl,?_⟩;intro j _ rg;have ne:j≠q+r:=by omega
      simp [NatState.put,Function.update_of_ne ne]
    obtain ⟨run,eff,keep⟩:=ih (s.put (q+r) x) (by simp [NatState.put,Function.update_of_ne (by omega:37≠q+r),tmp])
      (fun v hv=>bounds v (List.mem_cons_of_mem _ hv)) rest
    refine ⟨?_,first.join eff,?_⟩
    · change BEval R (.seq (NativeApproximateStart.put r e) (hcmd pl)) s (pl.length+1) _;rw [Nat.add_comm];exact .seq putx run
    · intro j nr;apply (keep j (fun k h=>nr k (List.mem_cons_of_mem _ h))).trans
      have ne:j≠q+r:=nr (r,e,x) (List.mem_cons_self ..)
      simp [NatState.put,Function.update_of_ne ne]

@[local simp] private theorem eget (k:ℕ) (m:ℕ→ℕ):(get k).eval m=m (m 37+k):=rfl
@[local simp] private theorem sget (k R:ℕ) (m:ℕ→ℕ):(get k).small R m ↔ ((Outside 64 37 ∧ m 37<R) ∧ k<R) ∧ Outside 64 (m 37+k) ∧ m (m 37+k)<R:=Iff.rfl
private theorem valWord {R q} (s:NatState) (k x:ℕ) (low:128≤q) (cap:q+36<R) (hi:k<36) (tmp:s.mem 37=q) (atX:s.mem (q+k)=x) (fit:x<R):
    Value R s (get k) x:=by rw [Value,eget,sget,tmp,atX];exact ⟨rfl,⟨⟨Or.inl (by decide),by omega⟩,by omega⟩,Or.inr (by omega),fit⟩

open IndexedFragmentKeys NamedFragmentLCE ShortWindow
private theorem chosen (xs : List ℕ) (f : ℕ→ShortWindow.Measure) :
    positions (xs.map (fun a => (a,f a)))=xs.filter (fun a => (f a).score>0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases keep : (f a).score>0 <;> simp [positions,keep] at ih ⊢ <;> exact ih
private theorem extent (P T:List ℕ) (kind:QKind) (k lo hi:ℕ) (hard:k<P.length) (bounded:hi≤T.length) (narrow:hi-lo≤P.length+3*k):
    (answers k P T kind lo hi).Nodup ∧ (answers k P T kind lo hi).toFinset=windowStarts k P T kind lo hi:=by
  let pi:=build (P.map ParseSymbol.letter) []
  let ti:=build (T.map ParseSymbol.letter) []
  let names:=symbols pi++symbols ti
  let A:=encode names pi;let B:=encode names ti
  have Pnames:∀x∈symbols pi,x∈names:=fun _ h=>List.mem_append_left _ h
  have Tnames:∀x∈symbols ti,x∈names:=fun _ h=>List.mem_append_right _ h
  have oracle:∀p q, (ShortWindow.lce A B P.length T.length p q).1=reads P T p q:=by
    intro p q
    by_cases ha:p≤P.length
    · by_cases hb:q≤T.length
      · exact (indexed_named_fragment_lce [] P T p q ha hb names Pnames Tnames).1
      · have d:T.drop q=[]:=List.drop_eq_nil_of_le (by omega)
        have z:T.length-q=0:=by omega
        have lcpnil (xs:List ℕ):lcp xs []=0:=by cases xs <;>rfl
        simp [ShortWindow.lce,NamedFragmentLCE.search,z,TerminalPrefixSearch.seek,reads,d,lcpnil]
    · have d:P.drop p=[]:=List.drop_eq_nil_of_le (by omega)
      have z:P.length-p=0:=by omega
      simp [ShortWindow.lce,NamedFragmentLCE.search,z,TerminalPrefixSearch.seek,reads,d,lcp]
  have same (i:ℕ) :
      0<(visit (canEdit kind) (ShortWindow.lce A B P.length T.length) k 0 i P.length (hi-i)).score ↔
      0<(visit (canEdit kind) (fun p q=>(reads P T p q,0)) k 0 i P.length (hi-i)).score:=by
    rw [native_bounded_approximate_match_path.2.2,native_bounded_approximate_match_path.2.2]
    simp only [oracle]
  have eq:positions (trials kind A B P.length T.length k lo hi)=answers k P T kind lo hi:=by
    unfold trials answers
    rw [Nat.min_eq_left bounded,chosen]
    apply List.filter_congr;intro i _
    simp [good,same]
  obtain ⟨nodup,exactSet,_⟩:=indexed_short_window_occurrences [] P T k lo hi kind hard narrow names Pnames Tnames
  change (positions (trials kind A B P.length T.length k lo hi)).Nodup at nodup
  change (positions (trials kind A B P.length T.length k lo hi)).toFinset=_ at exactSet
  rw [←eq];exact ⟨nodup,exactSet⟩
private structure Words (q k m hi i rest hits:ℕ) (s:NatState):Prop where
  credit:s.mem (q+30)=k
  pattern:s.mem (q+31)=m
  upper:s.mem (q+32)=hi
  index:s.mem (q+33)=i
  remaining:s.mem (q+34)=rest
  found:s.mem (q+35)=hits
private theorem preserveWords {q k m hi i rest hits:ℕ} {s t:NatState}
    (st:Words q k m hi i rest hits s) (f:∀j,30≤j → j<36 → t.mem (q+j)=s.mem (q+j)):
    Words q k m hi i rest hits t:=
  ⟨(f 30 (by decide) (by decide)).trans st.credit,(f 31 (by decide) (by decide)).trans st.pattern,(f 32 (by decide) (by decide)).trans st.upper,
   (f 33 (by decide) (by decide)).trans st.index,(f 34 (by decide) (by decide)).trans st.remaining,(f 35 (by decide) (by decide)).trans st.found⟩
private theorem preserveBuffer {q:ℕ} {xs:List ℕ} {s t:NatState} (old:buffer s.mem (q+40) xs)
    (keep:∀j, q+40≤j → j<q+40+xs.length → t.mem j=s.mem j):buffer t.mem (q+40) xs:=
  fun i=>(keep _ (by omega) (by have:=i.isLt;omega)).trans (old i)
private structure WFrame (q k:ℕ) (s t:NatState):Prop where
  inp:t.input=s.input
  out:t.output=s.output
  mem:∀j,j∉NativeApproximatePath.scratch → within q k j → t.mem j=s.mem j
private theorem WFrame.id (q k:ℕ) (s:NatState):WFrame q k s s:=⟨rfl,rfl,fun _ _ _=>rfl⟩
private theorem WFrame.join {q k} {s t u:NatState} (a:WFrame q k s t) (b:WFrame q k t u):WFrame q k s u:=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j ex rg=>(b.mem j ex rg).trans (a.mem j ex rg)⟩
private theorem widenEff {q k} {s t:NatState} (f:Effect q s t):WFrame q k s t:=⟨f.inp,f.out,fun j ex rg=>f.mem j ex (by unfold within at rg;omega)⟩
private theorem WFrame.heap {q k} {s t:NatState} (f:WFrame q k s t) (j:ℕ) (lb:128≤j) (ub:j<q):t.mem j=s.mem j:=
  f.mem j (fun h=>by have:=smallPath j h;omega) (Or.inl (by omega))
private theorem WFrame.anchor {q k da db ta tb dep:ℕ} {edit:Bool} {s t:NatState} (f:WFrame q k s t) (low:128≤q) (a:Anchor s da db q ta tb dep edit):
    Anchor t da db q ta tb dep edit:=by
  obtain ⟨f16,f17,f18,f37,f42,f59,f31⟩:=a
  constructor <;>first | exact (f.mem _ (by decide) (Or.inl (by omega))).trans f16 | exact (f.mem _ (by decide) (Or.inl (by omega))).trans f17 | exact (f.mem _ (by decide) (Or.inl (by omega))).trans f18 | exact (f.mem _ (by decide) (Or.inl (by omega))).trans f37 | exact (f.mem _ (by decide) (Or.inl (by omega))).trans f42 | exact (f.mem _ (by decide) (Or.inl (by omega))).trans f59 | exact (f.mem _ (by decide) (Or.inl (by omega))).trans f31
private def initPlan (k lo m hi:ℕ):Plan:=[(30,reg 60,k),(31,reg 62,m),(32,reg 63,hi),(33,reg 61,lo),(35,0,0)]
private theorem initWindow {R q k lo m hi} (s:NatState) (low:128≤q) (cap:q+36<R) (tmp:s.mem 37=q) (input:Args s k m lo hi)
    (kf:k<R) (lf:lo<R) (mf:m<R) (hf:hi<R):
    ∃n t,BEval R (.seq initial setLength) s n t ∧ n=7 ∧ Words q k m hi lo (last m k lo hi) 0 t ∧ Effect q s t:=by
  let pl:=initPlan k lo m hi
  let u:=hmem q pl s
  have lower (f:ℕ→ℕ) (v o j:ℕ) (h:j<64):Function.update f (q+o) v j=f j:=Function.update_of_ne (by omega:j≠q+o) v f
  obtain ⟨r60,r61,r62,r63⟩:=input
  obtain ⟨init_,fi,keep⟩:=hRun pl s low cap tmp (by intro v hv;simp [pl,initPlan] at hv;rcases hv with rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>decide)
    (by simp [pl,initPlan,hOK,NatState.put,Expr.eval,Expr.small,Outside,lower,r60,r61,r62,r63,kf,lf,mf,hf];omega)
  have cur (j:ℕ) (small:j<64):u.mem j=s.mem j:=keep _ (fun v _=>by omega)
  have length:(reg 61+(reg 62-reg 60):Expr).eval u.mem=lo+(m-k):=by change u.mem 61+(u.mem 62-u.mem 60)=_;rw [cur 61 (by decide),cur 62 (by decide),cur 60 (by decide),r60,r61,r62]
  have lengthOK:(reg 61+(reg 62-reg 60):Expr).small R u.mem:=by
    simp [Expr.small,Outside,cur 60 (by decide),cur 61 (by decide),cur 62 (by decide),r60,r61,r62,kf,lf,mf]
  have high:Value R u (reg 63) hi:=vr u 63 (by decide) ((cur 63 (by decide)).trans r63) hf
  let n:=last m k lo hi
  let t:=u.put (q+34) n
  have base:u.mem 37=q:=(cur 37 (by decide)).trans tmp
  have store_ {e:Expr} (v:Value R u e n):BEval R (NativeApproximateStart.put 34 e) u 1 t:=by
    have ad:(addr 34).eval u.mem=q+34:=by change u.mem 37+34=q+34;rw [base]
    change BEval _ _ _ _ (u.put (q+34) n);rw [←ad,←v.1]
    exact .store ⟨(vr u 37 (by decide) base (by omega)).2,by change 34<R;omega⟩ (Or.inr (by rw [ad];omega)) v.2
  have c:BEval R setLength u 2 t:=by
    by_cases h:lo+(m-k)≤hi
    · have choice:Value R u (reg 63-(reg 61+(reg 62-reg 60))+1) n:=
        ⟨by change (reg 63).eval u.mem-(reg 61+(reg 62-reg 60):Expr).eval u.mem+1=n;rw [high.1,length];simp [n,last,h],⟨high.2,lengthOK⟩,by change 1<R;omega⟩
      exact .no ⟨high.2,lengthOK⟩ (by rw [high.1,length];exact h) (store_ choice)
    · have choice:Value R u 0 n:=by change Value R u (.lit 0) n;rw [show n=0 by simp [n,last,h]];exact vlit u _ (by omega)
      exact .yes ⟨high.2,lengthOK⟩ (by rw [high.1,length];omega) (store_ choice)
  have fr:Effect q u t:=⟨rfl,rfl,fun j _ rg=>by simp [t,NatState.put,Function.update_of_ne (by omega : j≠q+34)]⟩
  refine ⟨7,t,.seq init_ c,rfl,?_,fi.join fr⟩
  constructor <;>simp [t,u,pl,initPlan,hmem,NatState.put,n]
private def argPlan (k m hi i:ℕ):Plan:=[(19,0,0),(20,get 33,i),(62,get 31,m),(63,get 32-get 33,hi-i),(60,get 30,k),(61,0,0)]
private theorem jobWindow {R q k m hi i rest hits} (s:NatState) (low:128≤q) (cap:q+36<R) (tmp:s.mem 37=q)
    (st:Words q k m hi i rest hits s) (kf:k<R) (mf:m<R) (hf:hi<R) (iv:i<R):
    let u:=committed (argPlan k m hi i) s
    BEval R loadJob s 6 u ∧ Job u 0 i m (hi-i) k 0 ∧ Frame NativeApproximatePath.scratch q s u:=by
  intro u;let pl:=argPlan k m hi i
  have large (j r:ℕ) (hr:r<64):q+j≠r:=by omega
  have big (a:ℕ):128≤q+a:=by omega
  refine ⟨planEval pl s ?_,?_,planChanges pl s ?_⟩
  · obtain ⟨a,b,c,d,_,_⟩:=st
    simp [pl,argPlan,accepted,NatState.put,Outside,tmp,Function.update_of_ne,large,big,a,b,c,d,kf,mf,hf,iv,Expr.eval,Expr.small]
    all_goals omega
  · constructor <;>simp [u,argPlan,committed,NatState.put]
  · intro l h;simp [pl,argPlan] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>decide
private def appendHit (xs:List ℕ) (i:ℕ) (hit:Bool):List ℕ:=if hit then xs++[i] else xs
private theorem recordHit {R q k m hi i rest:ℕ} (s:NatState) (seen:List ℕ) (hit:Bool)
    (low:128≤q) (cap:q+40+(4*k+1)<R) (tmp:s.mem 37=q) (old:Words q k m hi i rest seen.length s)
    (oldBuf:buffer s.mem (q+40) seen) (found:s.mem 6=(if hit then 1 else 0)) (fit:i<R) (free:seen.length<4*k+1):
    ∃n t,BEval R NativeApproximateWindow.report s n t ∧ n≤3 ∧ Words q k m hi i rest (appendHit seen i hit).length t ∧
      buffer t.mem (q+40) (appendHit seen i hit) ∧ WFrame q k s t:=by
  cases hit with
  | false=>
    simp at found
    exact ⟨1,s,.no ⟨by change 0<R;omega,(vr s 6 (by decide) found (by omega : 0<R)).2⟩ (by change s.mem 6≤0;omega) (.skip _),by decide,old,oldBuf,.id ..⟩
  | true=>
    simp at found
    let at_:=q+40+seen.length
    let u:=s.put at_ i
    let t:=u.put (q+35) (seen.length+1)
    have p:Value R s outPtr at_:=by
      have count:=valWord s 35 _ low (by omega) (by decide) tmp old.found (by omega : seen.length<R)
      exact ⟨by change s.mem 37+40+(get 35).eval s.mem=at_;rw [tmp,count.1],
        ⟨(vr s 37 (by decide) tmp (by omega:q<R)).2,by change 40<R;omega⟩,count.2⟩
    have inx:=valWord s 33 _ low (by omega) (by decide) tmp old.index fit
    have emit_:BEval R (.store outPtr (get 33)) s 1 u:=by
      change BEval _ _ _ _ (s.put at_ i);rw [←p.1,←inx.1];exact .store p.2 (Or.inr (by rw [p.1];dsimp [at_];omega)) inx.2
    have sameU (j:ℕ) (ne:j≠at_):u.mem j=s.mem j:=by simp [u,NatState.put,Function.update_of_ne ne]
    have uq:u.mem 37=q:=(sameU 37 (by dsimp [at_];omega)).trans tmp
    have u35:u.mem (q+35)=seen.length:=(sameU _ (by dsimp [at_];omega)).trans old.found
    have getN:=valWord u 35 _ low (by omega) (by decide) uq u35 (by omega : seen.length<R)
    have incr:BEval R (NativeApproximateStart.put 35 (get 35+1)) u 1 t:=by
      have adr:(addr 35).eval u.mem=q+35:=by change u.mem 37+35=q+35;rw [uq]
      have x:(get 35+1:Expr).eval u.mem=seen.length+1:=by change (get 35).eval u.mem+1=seen.length+1;rw [getN.1]
      change BEval _ _ _ _ (u.put (q+35) (seen.length+1));rw [←adr,←x]
      exact .store ⟨(vr u 37 (by decide) uq (by omega:q<R)).2,by change 35<R;omega⟩ (Or.inr (by rw [adr];omega)) ⟨getN.2,by change 1<R;omega⟩
    have keep (j:ℕ) (ne:j≠at_) (ns:j≠q+35):t.mem j=s.mem j:=by simpa [t,NatState.put,Function.update_of_ne ns] using sameU j ne
    have other (d:ℕ) (hd:d<35):t.mem (q+d)=s.mem (q+d):=keep _ (by dsimp [at_];omega) (by omega)
    have outLen:(appendHit seen i true).length=seen.length+1:=by simp [appendHit]
    refine ⟨3,t,.yes ⟨by change 0<R;omega,(vr s 6 (by decide) found (by omega : 1<R)).2⟩ (by change 0<s.mem 6;omega) (.seq emit_ incr),by decide,?_,?_,?_⟩
    · exact ⟨(other _ (by decide)).trans old.credit,(other _ (by decide)).trans old.pattern,(other _ (by decide)).trans old.upper,
        (other _ (by decide)).trans old.index,(other _ (by decide)).trans old.remaining,by simp [t,NatState.put,outLen]⟩
    · intro j
      have jb:j.val<seen.length+1:=j.isLt.trans_le outLen.le
      by_cases inside:j.val<seen.length
      · change t.mem (q+40+j.val)=(seen++[i])[j.val]'(by simpa using jb)
        rw [List.getElem_append_left inside]
        exact (keep _ (by dsimp [at_];omega) (by omega)).trans (oldBuf ⟨_,inside⟩)
      · have eq:j.val=seen.length:=by omega
        change t.mem (q+40+j.val)=(seen++[i])[j.val]'(by simpa using jb)
        simp [eq,t,u,at_,NatState.put,Function.update_of_ne (by omega : q+40+seen.length≠q+35)]
    · refine ⟨rfl,rfl,fun j _ rg=>keep _ ?_ ?_⟩ <;>unfold within at rg <;>dsimp [at_] <;>omega
private theorem incWindow {R q k m hi i rest count:ℕ} (s:NatState) (low:128≤q) (cap:q+36<R) (tmp:s.mem 37=q)
    (old:Words q k m hi i (rest+1) count s) (ifit:i<R) (rfit:rest+1<R):
    ∃t,BEval R NativeApproximateWindow.advance s 2 t ∧ Words q k m hi (i+1) rest count t ∧ Effect q s t:=by
  let pl:Plan:=[(33,get 33+1,i+1),(34,get 34-1,rest)]
  have lower (x:ℕ) (j r:ℕ) (small:j<64):Function.update s.mem (q+r) x j=s.mem j:=by apply Function.update_of_ne;omega
  obtain ⟨run_,frame,keep⟩:=hRun pl s low cap tmp (by intro v hv;simp [pl] at hv;rcases hv with rfl|rfl <;>dsimp only <;>decide)
    (by simp [pl,hOK,NatState.put,tmp,old.index,old.remaining,ifit,rfit,Outside,Expr.small,Expr.eval,Op.nat,lower];all_goals omega)
  let t:=hmem q pl s
  have other (j:ℕ) (n1:j≠33) (n2:j≠34):t.mem (q+j)=s.mem (q+j):=keep _ (fun v hv=>by simp [pl] at hv;rcases hv with rfl|rfl <;>simp [n1,n2])
  exact ⟨t,run_,⟨(other _ (by decide) (by decide)).trans old.credit,(other _ (by decide) (by decide)).trans old.pattern,
    (other _ (by decide) (by decide)).trans old.upper,by simp [t,hmem,pl,NatState.put],by simp [t,hmem,pl,NatState.put],(other _ (by decide) (by decide)).trans old.found⟩,frame⟩
private theorem matchWindowStep {R q da db ta tb k hi i rest:ℕ} (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol)
    (P T:List ℕ) (rows:List Round) (kind:QKind) (s:NatState) (seen:List ℕ) (low:128≤q) (cap:q+40+(4*k+1)<R)
    (df:da<R) (ef:db<R) (rf:rows.length<R) (fit:paths (canEdit kind) k<R) (hb:hi≤T.length) (inside:i<hi)
    (mf:P.length<R) (hf:hi<R) (room:seen.length+(rest+1)≤4*k+1)
    (data:Directory R q ta tb name inv s.mem da db (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rows)
    (a:Anchor s da db q ta tb rows.length (canEdit kind)) (st:Words q k P.length hi i (rest+1) seen.length s)
    (buf:buffer s.mem (q+40) seen):
    let out:=appendHit seen i (good k P T kind hi i)
    ∃n t,BEval R NativeApproximateWindow.step s n t ∧ n≤NativeApproximateStart.work P.length k rows (canEdit kind)+14 ∧
      Words q k P.length hi (i+1) rest out.length t ∧ buffer t.mem (q+40) out ∧ WFrame q k s t:=by
  intro out
  let u:=committed (argPlan k P.length hi i) s
  obtain ⟨load_,job,loadFrame⟩:=jobWindow (rest:=rest+1) s low (by omega) a.temp st (by omega) mf hf (by omega)
  have stU:Words q k P.length hi i (rest+1) seen.length u:=preserveWords st (fun j lj _=>loadFrame.mem _ (fun h=>by have:=smallPath _ h;omega) (Or.inr (by omega)))
  have bU:buffer u.mem (q+40) seen:=preserveBuffer buf (fun j lo _=>loadFrame.mem j (fun h=>by have:=smallPath _ h;omega) (Or.inr (by omega)))
  obtain ⟨n,v,cost,call_,flag,vin,vout,vf⟩:=native_all_script_start_match.1.1 R q da db ta tb 0 i P.length (hi-i) k 0 name inv P T rows (canEdit kind) u
    low (by omega) df ef rf (by omega) fit (by omega) (by omega) (transDirectory _ _ _ _ _ data (loadFrame.heap · smallPath))
    (keepAnchor low loadFrame a) job
  have stV:Words q k P.length hi i (rest+1) seen.length v:=preserveWords stU (fun j lj _=>vf _ (fun h=>by have:=smallPath _ h;omega) (Or.inr (by omega)))
  have bV:buffer v.mem (q+40) seen:=preserveBuffer bU (fun j lo _=>vf _ (fun h=>by have:=smallPath _ h;omega) (Or.inr (by omega)))
  have vf':Effect q u v:=⟨vin,vout,fun j ex rg=>vf j ex (by omega)⟩
  have before:WFrame q k s v:=widenEff ((promoted loadFrame).join vf')
  obtain ⟨m,y,report_,mc,stY,bY,fy⟩:=recordHit v seen (good k P T kind hi i) low cap (before.anchor low a).temp stV bV (by simpa [good] using flag) (by omega) (by omega)
  obtain ⟨t,advance_,stT,ft⟩:=incWindow (R:=R) y low (by omega) ((before.join fy).anchor low a).temp stY (by omega) (by omega)
  exact ⟨_,t,.seq load_ (.seq call_ (.seq report_ advance_)),by omega,stT,
    preserveBuffer bY (fun j lo _=>ft.mem j (fun h=>by have:=smallPath _ h;omega) (Or.inr (by omega))),(before.join fy).join (widenEff ft)⟩
private theorem appendBound (seen:List ℕ) (i:ℕ) (b:Bool):(appendHit seen i b).length ≤ seen.length+1:=by cases b <;>simp [appendHit]
private theorem matchWindowLoop {R q da db ta tb k hi:ℕ} (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol)
    (P T:List ℕ) (rows:List Round) (kind:QKind) (low:128≤q) (cap:q+40+(4*k+1)<R)
    (df:da<R) (ef:db<R) (rf:rows.length<R) (fit:paths (canEdit kind) k<R) (hb:hi≤T.length) (mf:P.length<R) (hf:hi<R)
    (rest i:ℕ) (s:NatState) (seen:List ℕ) (room:seen.length+rest≤4*k+1) (inside:rest=0 ∨ i+rest≤hi)
    (data:Directory R q ta tb name inv s.mem da db (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rows)
    (a:Anchor s da db q ta tb rows.length (canEdit kind)) (st:Words q k P.length hi i rest seen.length s) (buf:buffer s.mem (q+40) seen):
    let out:=seen++(List.range' i rest).filter (good k P T kind hi)
    ∃n t,BEval R NativeApproximateWindow.loop s n t ∧ n≤1+(NativeApproximateStart.work P.length k rows (canEdit kind)+15)*rest ∧
      t.mem (q+35)=out.length ∧ buffer t.mem (q+40) out ∧ WFrame q k s t:=by
  intro out
  have remVal:=valWord s 34 rest low (by omega) (by decide) a.temp st.remaining (by omega : rest<R)
  induction rest generalizing i s seen with
  | zero=>
    have no:BEval R NativeApproximateWindow.loop s 1 s:=.stop ⟨by change 0<R;omega,remVal.2⟩ (by rw [remVal.1];rfl)
    exact ⟨1,s,no,by simp,by simpa [out] using st.found,by simpa [out] using buf,.id ..⟩
  | succ r ih=>
    let w:=appendHit seen i (good k P T kind hi i)
    obtain ⟨n,t,step,cost,stT,bT,frame⟩:=matchWindowStep name inv P T rows kind s seen low cap df ef rf fit hb (by omega) mf hf room data a st buf
    have nextRoom:w.length+r ≤ 4*k+1:=by have:=appendBound seen i (good k P T kind hi i);dsimp only [w];omega
    have val:=valWord t 34 r low (by omega) (by decide) (frame.anchor low a).temp stT.remaining (by omega:r<R)
    obtain ⟨m,u,tail_,budget,count,output,endFrame⟩:=ih (i+1) t w nextRoom (by omega)
      (transDirectory _ _ _ _ _ data frame.heap) (frame.anchor low a) stT bT val
    have shape:out=w++(List.range' (i+1) r).filter (good k P T kind hi):=by
      cases eq:good k P T kind hi i <;>simp [out,List.range'_succ,List.filter_cons,eq,w,appendHit]
    rw [shape]
    exact ⟨_,u,.more ⟨by change 0<R;omega,remVal.2⟩ (by rw [remVal.1];change 0<r+1;omega) step tail_,
      by rw [Nat.mul_succ];omega,count,output,frame.join endFrame⟩
private theorem windowNat:NativeApproximateWindow.Natural:=by
  constructor
  · intro R q da db ta tb k lo hi name inv P T rows kind s low cap df ef rf lf fit hard high narrow data anchor input out
    have pops:=populations rows data (by omega)
    simp only [List.length_map] at pops
    have init_:=initWindow s low (by omega : q+36<R) anchor.temp input (by omega : k<R) lf pops.1 (by omega:hi<R)
    obtain ⟨clock,u,runInit,seven,st,frame⟩:=init_
    let N:=last P.length k lo hi
    have limited:N ≤ 4*k+1:=by unfold N last;split <;>omega
    have interval:N=0 ∨ lo+N≤hi:=by unfold N last;split <;>omega
    have readout:out=(List.range' lo N).filter (good k P T kind hi):=by
      unfold out answers ShortWindow.candidates N last
      split <;>simp [List.range'_eq_map_range]
    obtain ⟨n,t,loop_,cost,count,buf,e⟩:=matchWindowLoop name inv P T rows kind low cap df ef rf fit high pops.1 (by omega)
      N lo u [] (by simpa using limited) interval (transDirectory _ _ _ _ _ data frame.heap) (holdAnchor low frame anchor) st (by intro j;exact Fin.elim0 j)
    simp only [List.nil_append,←readout] at count buf
    have outLen:out.length ≤ N:=by rw [readout];exact (List.length_filter_le ..).trans (by simp)
    have before:WFrame q k s t:=(widenEff frame).join e
    have getOut:=valWord t 35 _ low (by omega) (by decide) (before.anchor low anchor).temp count (by omega:out.length<R)
    let v:=t.put 6 out.length
    have final_:BEval R (.set 6 (get 35)) t 1 v:=by change BEval _ _ _ _ (t.put 6 out.length);rw [←getOut.1];exact .set getOut.2
    have endFrame:WFrame q k s v:=before.join (widenEff (promoted (regFrame t 6 out.length (by decide))))
    have nd:=Nat.mul_le_mul_right (NativeApproximateStart.work P.length k rows (canEdit kind)+15) limited
    cases runInit with
    | seq boot choose=>
      refine ⟨_,v,?_,.seq boot (.seq choose (.seq loop_ final_)),by simp [v,NatState.put],?_,endFrame.inp,endFrame.out,endFrame.mem⟩
      · unfold NativeApproximateWindow.work;rw [Nat.mul_comm] at cost;omega
      · exact preserveBuffer buf (fun j lb _=>by simp [v,NatState.put,Function.update_of_ne (by omega:j≠6)])
  · have kernel:=native_all_script_start_match.1.2
    dsimp only [NativeApproximateWindow.program,initial,setLength,NativeApproximateWindow.loop,NativeApproximateWindow.step,loadJob,
      NativeApproximateWindow.report,outPtr,NativeApproximateWindow.advance,NativeApproximateStart.put,NativeApproximateStart.get,addr,stores,assigns,Cmd.room,Expr.need]
    (repeat' first | exact kernel | apply And.intro) <;>decide
private theorem physicalWindow (h:NativeApproximateWindow.Natural):NativeApproximateWindow.Physical:=by
  intro σ bits q da db ta tb k lo hi name inv P T rows kind s low cap df ef rf lf fit hard high narrow data anchor input wide code η pc c atPC placed start out
  obtain ⟨i,z,bound,path,ok,buf,ip,ot,keep⟩:=h.1 _ _ _ _ _ _ _ _ _ name inv P T rows kind s low cap df ef rf lf fit hard high narrow data anchor input
  obtain ⟨j,jb,endP,syn,early,charged⟩:=native_command_link NativeApproximateWindow.program h.2 σ bits wide s z i path code η pc c atPC placed start
  exact ⟨j,jb.trans (Nat.mul_le_mul_left _ bound),endP,(syn.mem 6 (by left;decide)).trans ok,
    fun idx=>(syn.mem _ (Or.inr (by omega))).trans (buf idx),
    syn.input.trans (ip.trans start.input.symm),syn.output.trans (ot.trans start.output.symm),
    fun l ext nr rg=>BitVec.eq_of_toNat_eq ((syn.mem l ext).trans ((keep l nr rg).trans (start.mem l ext).symm)),
    fun b hb=>(early b hb).2.2,charged⟩
theorem solution : NativeApproximateWindow.Natural ∧ NativeApproximateWindow.Physical ∧ MatchesWindow := by
  exact ⟨windowNat,physicalWindow windowNat,fun k P T kind lo hi hard bound narrow=>extent P T kind k lo hi hard bound narrow⟩
