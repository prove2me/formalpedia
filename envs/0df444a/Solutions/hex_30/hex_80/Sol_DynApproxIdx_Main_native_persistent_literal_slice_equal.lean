-- Prove2me | solution 1 for DynApproxIdx.Main.native_persistent_literal_slice_equal
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:39:46.827701+00:00
-- url     : https://prove2.me/submissions/53546328-d5a0-4c1e-b411-bb7b430b2c37

import Definitions.hex_e8.hex_fd.Def_DynApproxIdx_Main_NativeLiteralSliceEqual
import Theorems.hex_70.hex_bf.Thm_DynApproxIdx_Main_native_persistent_fragment_split
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeLiteralSliceEqual
open DynApproxIdx.Main.NativeFragmentSplit DynApproxIdx.Main.NativeFragmentEndpoint
open DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAt rowAddress)
private abbrev W:=List ParseSymbol
set_option maxHeartbeats 1500000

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
private theorem smallRow (i:ℕ) (h:i∈rowCells):i<64:=by
  simp [rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch] at h;omega
private theorem smallFull (i:ℕ) (h:i∈NativeLiteralSliceEqual.scratch):i<64:=by
  simp [NativeLiteralSliceEqual.scratch,rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch] at h;omega
private theorem asFull {q s d} (f:Frame rowCells q s d):Frame NativeLiteralSliceEqual.scratch q s d:=f.widen (Finset.subset_union_left ..)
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


private theorem initial_spec (x : ParseSymbol) (s : W) :
    s=List.replicate (takeInitial x s).1 x ++ (takeInitial x s).2 ∧
    ∀ y∈(takeInitial x s).2.head?, x≠y := by
  induction s with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases h : x=y
    · subst y
      simp only [takeInitial,if_true,List.replicate_succ,List.cons_append]
      exact ⟨congrArg (x::·) ih.1,ih.2⟩
    · simp [takeInitial,h]

private theorem cutFields (op:FragmentPass) (rev:Bool) (xs:W) :
    let a:=clipFragmentEnd op rev xs;xs=rowTokens a.1++a.2 ∧ ∀v∈a.1,0<v.2:=by
  cases xs with
  | nil=>simp [clipFragmentEnd,rowTokens]
  | cons u us=>
    cases op with
    | runs=>
      have h:=initial_spec u us
      change u::us=List.replicate ((takeInitial u us).1+1) u++(takeInitial u us).2 ∧ _
      rw [List.replicate_succ,List.cons_append]
      refine ⟨congrArg (u::·) h.1,?_⟩
      intro v hv;cases hv;exact Nat.zero_lt_succ _
    | half set=>cases rev <;>by_cases h:u∈set <;>simp [clipFragmentEnd,rowTokens,h]
private theorem cutTokens (op:FragmentPass) (xs:W) :
    let z:=fragmentCut op xs
    xs=rowTokens z.left++z.middle++rowTokens z.right ∧
    (∀v∈z.left,0<v.2) ∧ (∀v∈z.right,0<v.2):=by
  cases r1:clipFragmentEnd op false xs with
  | mk l a=>
    cases r2:clipFragmentEnd op true a.reverse with
    | mk r b=>
      have one:=cutFields op false xs;have two:=cutFields op true a.reverse
      simp only [r1,r2] at one two
      have sym:(rowTokens r).reverse=rowTokens r:=by cases r <;>simp [rowTokens]
      have x:a=b.reverse++rowTokens r:=by simpa only [List.reverse_reverse,List.reverse_append,sym] using congrArg List.reverse two.1
      simp only [fragmentCut,r1,r2]
      exact ⟨by simpa only [x,List.append_assoc] using one.1,one.2,two.2⟩

private abbrev arms (op:FragmentPass) (xs:W):=fragmentCut op xs
private def tag (name:ParseSymbol→ℕ) (v:Option FragmentRow):=nameWord name v
private def ArmOK (R:ℕ) (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (v:Option FragmentRow) : Prop:=
  (tag name v).1<R ∧ (tag name v).2<R ∧ ∀d∈v,inv (name d.1)=d.1

private theorem armsOK {R name inv} (op:FragmentPass) (xs:W) (small:xs.length<R) (cover:Names R name inv xs):
    ArmOK R name inv (arms op xs).left ∧ ArmOK R name inv (arms op xs).right:=by
  obtain ⟨eq,pl,pr⟩:=cutTokens op xs
  have one (v:Option FragmentRow) (pos:∀h∈v,0<h.2) (sub:(rowTokens v).Sublist xs):ArmOK R name inv v:=by
    cases v with
    | none=>exact ⟨by change 0<R;omega,by change 0<R;omega,fun _ h=>False.elim (Option.not_mem_none _ h)⟩
    | some a=>
      obtain ⟨t,k⟩:=a
      have p:0<k:=pos _ rfl
      have bound:=sub.length_le;change (List.replicate k t).length≤xs.length at bound;rw [List.length_replicate] at bound
      have m:t∈xs:=sub.subset (List.mem_replicate.mpr ⟨by omega,rfl⟩)
      exact ⟨(cover t m).1,by change k<R;omega,by intro v h;cases h;exact (cover t m).2⟩
  apply And.intro
  · apply one _ pl;conv_rhs=>rw [eq]
    exact (List.sublist_append_left ..).trans (List.sublist_append_left ..)
  · apply one _ pr;conv_rhs=>rw [eq]
    exact List.sublist_append_right ..
private theorem nameInject {R name inv} {v z:Option FragmentRow} (a:ArmOK R name inv v) (b:ArmOK R name inv z)
    (h:tag name v=tag name z):v=z:=by
  cases v with
  | none=>cases z <;>simp_all [tag,nameWord]
  | some x=>
    cases z with
    | none=>simp [tag,nameWord] at h
    | some y=>
      obtain ⟨tx,nx⟩:=x;obtain ⟨ty,ny⟩:=y
      obtain ⟨e,n⟩:name tx=name ty ∧ nx=ny:=by simpa [tag,nameWord] using h
      have eq:= (a.2.2 (tx,nx) rfl).symm.trans ((congrArg inv e).trans (b.2.2 (ty,ny) rfl))
      change tx=ty at eq; simp [eq,n]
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
private theorem sliceNames {R name inv} {xs:W} (names:Names R name inv xs) (l r:ℕ):Names R name inv (layerSlice xs l r):=
  fun _ h=>names _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
private theorem sliceLen (xs:W) (l r:ℕ): (layerSlice xs l r).length≤xs.length:=
  (List.take_sublist ..).length_le.trans (List.drop_sublist ..).length_le

@[local simp] private theorem eadd (a b:Expr) (m:ℕ→ℕ):(a+b).eval m=a.eval m+b.eval m:=rfl
@[local simp] private theorem esub (a b:Expr) (m:ℕ→ℕ):(a-b).eval m=a.eval m-b.eval m:=rfl
@[local simp] private theorem emul (a b:Expr) (m:ℕ→ℕ):(a*b).eval m=a.eval m*b.eval m:=rfl
@[local simp] private theorem sadd (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a+b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem ssub (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a-b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem smul (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a*b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem ecell (a b:ℕ) (m:ℕ→ℕ):(cell a b).eval m=m (m a+b):=rfl
@[local simp] private theorem scell (a b R:ℕ) (m:ℕ→ℕ):(cell a b).small R m ↔
    (Outside 64 a ∧ m a<R) ∧ b<R ∧ Outside 64 (m a+b) ∧ m (m a+b)<R:=by
  change (((Outside 64 a ∧ m a<R) ∧ b<R) ∧ Outside 64 (m a+b) ∧ m (m a+b)<R) ↔ _
  tauto
private theorem rowNat {R q adr name inv op xs a m} (ok:RowSource R q adr name inv op xs a m):
    m adr=a.row.source ∧ m (adr+1)=a.row.population ∧ m (adr+2)=(if half op then 1 else 0) ∧ m (adr+4)=a.row.companion:=by
  have z:=ok.entry ⟨0,by decide⟩;have n:=ok.entry ⟨1,by decide⟩;have t:=ok.entry ⟨2,by decide⟩;have c:=ok.entry ⟨4,by decide⟩
  simpa [rowAddress,PassRow.words,ok.mode] using And.intro z (And.intro n (And.intro t c))
private def pickPlan (dr lr hr d count c l r:ℕ):Plan:=[(44,cell dr 0,d),(46,cell dr 1,count),(36,cell dr 4,c),(45,reg lr,l),(50,reg hr,r)]

private theorem pickValid {R q adr name inv op xs a} {s:NatState} (ok:RowSource R q adr name inv op xs a s.mem)
    {dr lr hr l r:ℕ} (dq:dr<36) (lq:lr<36) (hq:hr<36) (range:l≤r) (stop:r≤xs.length) (cap:q+19<R)
    (dp:s.mem dr=adr) (lp:s.mem lr=l) (rp:s.mem hr=r) :
    accepted R (pickPlan dr lr hr a.row.source xs.length a.row.companion l r) s:=by
  obtain ⟨root,count,_,plane⟩:=rowNat ok
  have low:=ok.low;have hi:=ok.endRow;have bd:=rowFit ok (by omega:0<R)
  have pd:adr<R:=by omega
  have br:r<R:=by omega
  have bl:l<R:=by omega
  have pr:=ok.rootFit;have pc:=ok.planeFit
  rw [ok.population] at count
  have neq (i j:ℕ) (sm:i<36) (lg:36≤j):i≠j:=by omega
  have neq2 (i j:ℕ) (_sm:j<64):adr+i≠j:=by omega
  have h128 (i:ℕ):128≤adr+i:=by omega
  simp [pickPlan,accepted,NatState.put,Expr.eval,Expr.small,Outside,Function.update_of_ne,
    neq _ _ dq,neq _ _ lq,neq _ _ hq,neq2,h128,dp,lp,rp,root,count,plane,pr,pc,bd,pd,br,bl]
  all_goals omega

private structure Reply (op:FragmentPass) (name:ParseSymbol→ℕ) (xs raw:W) (d:NatState) : Prop where
  left:(d.mem 52,d.mem 51)=tag name (arms op raw).left
  right:(d.mem 56,d.mem 55)=tag name (arms op raw).right
  order:d.mem 57≤d.mem 58
  high:d.mem 58≤(op.apply xs).length
  text:layerSlice (op.apply xs) (d.mem 57) (d.mem 58)=retainedFragment op raw

private theorem readRow {R q adr name inv op xs a} {s:NatState} (ok:RowSource R q adr name inv op xs a s.mem)
    {dr lr hr l r:ℕ} (dq:dr<36) (lq:lr<36) (hq:hr<36) (hl:l≤r) (hr':r≤xs.length) (low:128≤q) (cap:q+19<R)
    (dp:s.mem dr=adr) (lp:s.mem lr=l) (rp:s.mem hr=r) (tmp:s.mem 37=q) :
    ∃ (n:ℕ) (d:NatState),n≤192*(depth a.tree+1)+57 ∧ BEval R (read dr lr hr) s n d ∧
      Reply op name xs (layerSlice xs l r) d ∧ Frame rowCells q s d:=by
  let aplan:=pickPlan dr lr hr a.row.source xs.length a.row.companion l r
  let u:=committed aplan s
  have p:BEval R (pick dr lr hr) s 5 u:=planEval _ _ (pickValid ok dq lq hq hl hr' cap dp lp rp)
  have uf:Frame rowCells q s u:=planChanges aplan _ (by intro k h;simp [aplan,pickPlan] at h;rcases h with rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>decide)
  have actual:=transRow ok (fun j=>uf.heap j smallRow)
  have word:=ok.content
  obtain ⟨_,_,field,_⟩:=rowNat actual
  have regD:u.mem dr=adr:=by
    simp [u,aplan,pickPlan,committed,NatState.put,Function.update_of_ne (by omega:dr≠44),
      Function.update_of_ne (by omega:dr≠36),Function.update_of_ne (by omega:dr≠46),Function.update_of_ne (by omega:dr≠45),Function.update_of_ne (by omega:dr≠50),dp]
  have lowD:=ok.low;have hiD:=ok.endRow
  have ctl:(cell dr 2).small R u.mem:=by
    rw [scell,regD,field]
    refine ⟨⟨Or.inl (by omega),by omega⟩,by omega,Or.inr (by omega),?_⟩;split <;>omega
  have test:(cell dr 2).eval u.mem=(if half op then 1 else 0):=by simp [regD,field]
  have regs:u.mem 44=a.row.source ∧ u.mem 46=xs.length ∧ u.mem 36=a.row.companion ∧ u.mem 45=l ∧ u.mem 50=r:=by
    simp [u,aplan,pickPlan,committed,NatState.put]
  have ⟨m,d,b,run,vl,vr,_,_,ord,stop,text,i,o,frame⟩:=native_persistent_fragment_split.1 op R a.row.companion q a.row.source l r a.decode name a.tree u
    low cap hl (by rwa [word]) regs.2.2.1 ((uf.reg low 37 (by decide) (by decide)).trans tmp) regs.1 regs.2.2.2.1 regs.2.2.2.2
    (regs.2.1.trans (congrArg List.length word.symm)) actual.tree
  rw [word] at vl vr stop text
  have routed:BEval R (.ifLt 0 (cell dr 2) (NativeFragmentSplit.program .pairs) (NativeFragmentSplit.program .runs)) u (1+m) d:=by
    cases op with
    | runs=>apply Executes.no ⟨by change 0<R;omega,ctl⟩ _ run;rw [test];rfl
    | half set=>apply Executes.yes ⟨by change 0<R;omega,ctl⟩ _ run;rw [test];exact Nat.zero_lt_one
  have df:Frame NativeFragmentSplit.scratch q u d:=⟨i,o,frame⟩
  exact ⟨5+(1+m),d,by omega,.seq p routed,⟨vl,vr,ord,stop,text⟩,uf.trans (df.widen (Finset.subset_union_left ..))⟩


private theorem parentsLimited (op : FragmentPass) (xs : List ParseSymbol) : (op.apply xs).length ≤ xs.length := by
  cases op with
  | runs =>
    change (runLevel xs).length ≤ xs.length
    simp only [runLevel,List.length_map]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [parseRuns];cases h : parseRuns xs with
      | nil => simp
      | cons a rest => obtain ⟨y,k⟩:=a;rw [h] at ih;by_cases eq : x=y <;> simp [eq] at * <;> omega
  | half L =>
    change (halfLevel L xs).length ≤ xs.length
    induction xs using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih => rw [halfLevel,if_pos hit];simp only [List.length_cons];omega
    | case4 x y xs miss ih => rw [halfLevel,if_neg miss];simp only [List.length_cons] at *;omega

private abbrev Key:=(ℕ×ℕ)×(ℕ×ℕ)
private def code (name:ParseSymbol→ℕ) (op:FragmentPass) (xs:W):Key:=(tag name (arms op xs).left,tag name (arms op xs).right)
private def resultKey (s:NatState):Key:=((s.mem 52,s.mem 51),(s.mem 56,s.mem 55))
private def savedKey (s:NatState):Key:=((s.mem 0,s.mem 1),(s.mem 2,s.mem 3))
private def keyFits (R:ℕ) (a:Key):Prop:=a.1.1<R ∧ a.1.2<R ∧ a.2.1<R ∧ a.2.2<R
private def bit (b:ℕ) (x y:Key):=if x=y then b else 0
private def eqN (x y:ℕ):=1-((x-y)+(y-x))
private theorem eqNat (x y:ℕ):eqN x y=(if x=y then 1 else 0):=by
  unfold eqN;split <;>omega
private theorem gateEq (s:NatState):gate.eval s.mem=bit (s.mem 30) (savedKey s) (resultKey s):=by
  let a:=s.mem 0;let b:=s.mem 1;let c:=s.mem 2;let d:=s.mem 3
  let e:=s.mem 52;let f:=s.mem 51;let g:=s.mem 56;let h:=s.mem 55
  change s.mem 30*eqN a e*eqN b f*eqN c g*eqN d h=if ((a,b),(c,d))=((e,f),(g,h)) then s.mem 30 else 0
  rw [eqNat,eqNat,eqNat,eqNat]
  by_cases ae:a=e <;> by_cases bf:b=f <;> by_cases cg:c=g <;> (by_cases dh:d=h <;> simp [ae,bf,cg,dh])
private theorem fromReply {R q adr name inv op xs a m d l r} (ok:RowSource R q adr name inv op xs a m)
    (re:Reply op name xs (layerSlice xs l r) d) (big:0<R):
    resultKey d=code name op (layerSlice xs l r) ∧ keyFits R (resultKey d) ∧ d.mem 57<R ∧ d.mem 58<R:=by
  have fit:=rowFit ok big
  obtain ⟨le,ri⟩:=armsOK op _ ((sliceLen xs l r).trans_lt fit) (sliceNames ok.names l r)
  have stops:=re.high.trans (parentsLimited op xs)
  have names: resultKey d=code name op (layerSlice xs l r):=Prod.ext re.left re.right
  refine ⟨names,?_,re.order.trans_lt (stops.trans_lt fit),stops.trans_lt fit⟩
  rw [names];exact ⟨le.1,le.2.1,ri.1,ri.2.1⟩

private def stashPlan (z:Key) (l r:ℕ):Plan:=[(0,reg 52,z.1.1),(1,reg 51,z.1.2),(2,reg 56,z.2.1),(3,reg 55,z.2.2),(32,reg 57,l),(33,reg 58,r)]
private def advancePlan (z w:Key) (bc a b da db n:ℕ):Plan:=[(30,gate,bit bc z w),(34,reg 57,a),(35,reg 58,b),(27,reg 27+5,da+5),(28,reg 28+5,db+5),(29,reg 29-1,n-1)]
private theorem rowCursor {q da db ta tb n l r u v s d} (ql:128≤q) (f:Frame rowCells q s d) (h:Cursor s da db q ta tb n l r u v):
    Cursor d da db q ta tb n l r u v:=
  ⟨(f.reg ql 27 (by decide) (by decide)).trans h.first,(f.reg ql 28 (by decide) (by decide)).trans h.second,
   (f.reg ql 29 (by decide) (by decide)).trans h.remaining,(f.reg ql 37 (by decide) (by decide)).trans h.temp,
   (f.reg ql 42 (by decide) (by decide)).trans h.topA,(f.reg ql 59 (by decide) (by decide)).trans h.topB,
   (f.reg ql 32 (by decide) (by decide)).trans h.leftA,(f.reg ql 33 (by decide) (by decide)).trans h.rightA,
   (f.reg ql 34 (by decide) (by decide)).trans h.leftB,(f.reg ql 35 (by decide) (by decide)).trans h.rightB⟩

private theorem doStash {R da db q ta tb n l r u v s}
    (c:Cursor s da db q ta tb n l r u v) (fit:keyFits R (resultKey s)) (small:s.mem 57<R) (endfit:s.mem 58<R) :
    let d:=committed (stashPlan (resultKey s) (s.mem 57) (s.mem 58)) s
    BEval R stash s 6 d ∧ Cursor d da db q ta tb n (s.mem 57) (s.mem 58) u v ∧
    savedKey d=resultKey s ∧ d.mem 30=s.mem 30 ∧ Frame NativeLiteralSliceEqual.scratch q s d:=by
  intro d
  refine ⟨planEval (stashPlan (resultKey s) (s.mem 57) (s.mem 58)) s ?_,?_,?_,?_,planChanges (stashPlan (resultKey s) (s.mem 57) (s.mem 58)) s ?_⟩
  · obtain ⟨a,b,c,e⟩:=fit;simp [stashPlan,accepted,resultKey,Expr.eval,Expr.small,Outside,NatState.put] at *;tauto
  · obtain ⟨da,db,n,q,ta,tb,_,_,u,v⟩:=c
    constructor <;>simp [d,stashPlan,committed,NatState.put, *]
  · simp [savedKey,d,stashPlan,committed,NatState.put]
  · simp [d,stashPlan,committed,NatState.put]
  · intro k h;simp [stashPlan] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>decide

private theorem doAdvance {R da db q ta tb n l r u v s}
    (c:Cursor s da db q ta tb n l r u v) (daFit:da<R) (dbFit:db<R) (nFit:n<R) (h5:5<R) (bc:s.mem 30<R)
    (a:keyFits R (savedKey s)) (b:keyFits R (resultKey s)) (small:s.mem 57<R) (stop:s.mem 58<R):
    let d:=committed (advancePlan (savedKey s) (resultKey s) (s.mem 30) (s.mem 57) (s.mem 58) da db n) s
    BEval R advance s 6 d ∧ Cursor d (da+5) (db+5) q ta tb (n-1) l r (s.mem 57) (s.mem 58) ∧
    d.mem 30=bit (s.mem 30) (savedKey s) (resultKey s) ∧ Frame NativeLiteralSliceEqual.scratch q s d:=by
  intro d
  refine ⟨planEval (advancePlan (savedKey s) (resultKey s) (s.mem 30) (s.mem 57) (s.mem 58) da db n) s ?_,?_,?_,planChanges (advancePlan (savedKey s) (resultKey s) (s.mem 30) (s.mem 57) (s.mem 58) da db n) s ?_⟩
  · obtain ⟨a0,a1,a2,a3⟩:=a;obtain ⟨b0,b1,b2,b3⟩:=b
    have hg:gate.small R s.mem:=by
      change s.mem 0<R at a0;change s.mem 1<R at a1;change s.mem 2<R at a2;change s.mem 3<R at a3
      change s.mem 52<R at b0;change s.mem 51<R at b1;change s.mem 56<R at b2;change s.mem 55<R at b3
      simp [gate,eqBit,Expr.small,Outside, *];omega
    have one:1<R:=by omega
    simp [advancePlan,accepted,NatState.put,gateEq,hg,Expr.eval,Expr.small,Op.nat,Outside,c.first,c.second,c.remaining,daFit,dbFit,nFit,h5,one,small,stop]
  · obtain ⟨_,_,_,q,ta,tb,l,r,_,_⟩:=c
    constructor <;>simp [d,advancePlan,committed,NatState.put, *]
  · simp [d,advancePlan,committed,NatState.put]
  · intro k h;simp [advancePlan] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>decide

private theorem pairStep {R q ta tb da db name inv xs ys l r u v} {h:Round} {rs:List Round} {s:NatState}
    (ql:128≤q) (cap:q+19<R) (count:(h::rs).length<R) (ao:l≤r) (ah:r≤xs.length) (bo:u≤v) (bh:v≤ys.length)
    (rep:Directory R q ta tb name inv s.mem da db xs ys (h::rs)) (orig:Cursor s da db q ta tb (h::rs).length l r u v) (bit0:s.mem 30≤1):
    ∃ (ticks:ℕ) (d:NatState) (l' r' u' v':ℕ),ticks≤192*(depth h.a.tree+1)+192*(depth h.b.tree+1)+126 ∧
    BEval R step s ticks d ∧ Cursor d (da+5) (db+5) q ta tb rs.length l' r' u' v' ∧
    d.mem 30=bit (s.mem 30) (code name h.op (layerSlice xs l r)) (code name h.op (layerSlice ys u v)) ∧
    l'≤r' ∧ r'≤(h.op.apply xs).length ∧ u'≤v' ∧ v'≤(h.op.apply ys).length ∧
    layerSlice (h.op.apply xs) l' r'=retainedFragment h.op (layerSlice xs l r) ∧
    layerSlice (h.op.apply ys) u' v'=retainedFragment h.op (layerSlice ys u v) ∧ Frame NativeLiteralSliceEqual.scratch q s d:=by
  obtain ⟨ar,br,_⟩:=rep
  obtain ⟨na,x,ba,arun,ax,xf⟩:=readRow ar (by decide:27<36) (by decide:32<36) (by decide:33<36) ao ah ql cap orig.first orig.leftA orig.rightA orig.temp
  obtain ⟨axEq,axBd,xl,xr⟩:=fromReply ar ax (by omega:0<R)
  let y:=committed (stashPlan (resultKey x) (x.mem 57) (x.mem 58)) x
  obtain ⟨sy,cy,ysv,ybit,yf⟩:=doStash (rowCursor ql xf orig) axBd xl xr
  change savedKey y=resultKey x at ysv;change y.mem 30=x.mem 30 at ybit
  have toY:Frame NativeLiteralSliceEqual.scratch q s y:=(asFull xf).trans yf
  have br':=transRow br (d:=y) (fun j=>toY.heap j smallFull)
  obtain ⟨nb,z,bb,brun,bz,zf⟩:=readRow br' (by decide:28<36) (by decide:34<36) (by decide:35<36) bo bh ql cap cy.second cy.leftB cy.rightB cy.temp
  obtain ⟨bzEq,bzBd,zl,zr⟩:=fromReply br' bz (by omega:0<R)
  have zsv:savedKey z=resultKey x:=by
    change ((z.mem 0,z.mem 1),(z.mem 2,z.mem 3))=_
    rw [zf.reg ql 0 (by decide) (by decide),zf.reg ql 1 (by decide) (by decide),zf.reg ql 2 (by decide) (by decide),zf.reg ql 3 (by decide) (by decide)]
    exact ysv
  have zbit:z.mem 30=s.mem 30:=(zf.reg ql 30 (by decide) (by decide)).trans (ybit.trans (xf.reg ql 30 (by decide) (by decide)))
  have capA:=ar.endRow;have capB:=br.endRow
  obtain ⟨sa,ca,abit,af⟩:=doAdvance (rowCursor ql zf cy) (by omega:da<R) (by omega:db<R) count (by omega:5<R)
    (by omega:z.mem 30<R) (by rwa [zsv]) bzBd zl zr
  refine ⟨na+(6+(nb+6)),_,_,_,_,_,by omega,.seq arun (.seq sy (.seq brun sa)),ca,?_,ax.order,ax.high,bz.order,bz.high,ax.text,bz.text,
    (toY.trans (asFull zf)).trans af⟩
  exact abit.trans (by rw [zbit,zsv,axEq,bzEq])

private theorem topFit {R name inv} (xs:W) (cov:Names R name inv xs) (pos:0<R):topTag name xs<R:=by
  cases xs with
  | nil=>exact pos
  | cons t ts=>exact (cov t (List.mem_cons_self ..)).1
private theorem topSlice (name:ParseSymbol→ℕ) (xs:W) (single:xs.length≤1) (l r:ℕ) (ord:l≤r) (stop:r≤xs.length) :
    (if l<r then topTag name xs else 0)=topTag name (layerSlice xs l r):=by
  cases xs with
  | nil=>simp [layerSlice,topTag]
  | cons x tail=>
    have h:tail=[]:=by simpa using single
    subst tail
    have pin:r≤1:=stop
    interval_cases r <;>interval_cases l <;>rfl
private theorem topFaithful {R name inv} (a b:W) (ha:a.length≤1) (hb:b.length≤1)
    (ca:Names R name inv a) (cb:Names R name inv b) (h:topTag name a=topTag name b):a=b:=by
  cases a with
  | nil=>cases b <;>simp_all [topTag]
  | cons x xs=>
    have hx:xs=[]:=List.length_eq_zero_iff.mp (by simpa using ha);subst xs
    cases b with
    | nil=>simp [topTag] at h
    | cons y ys=>
      have hy:ys=[]:=List.length_eq_zero_iff.mp (by simpa using hb);subst ys
      have e:name x=name y:=by simpa [topTag] using h
      have xeq:inv (name x)=x:=(ca x (by simp)).2
      have yeq:inv (name y)=y:=(cb y (by simp)).2
      rw [←xeq,←yeq,e]

private theorem terminalGet {R q tag name inv xs l r} {s:NatState} (t:Terminal R q tag name inv xs s.mem)
    (lr hr ar dst:ℕ) (a:lr<64) (b:hr<64) (c:ar<64) (cap:q+19<R) (ql:128≤q) (ord:l≤r) (bound:r≤xs.length)
    (left:s.mem lr=l) (right:s.mem hr=r) (ptr:s.mem ar=tag):
    let value:=topTag name (layerSlice xs l r)
    BEval R (terminal lr hr ar dst) s 2 (s.put dst value):=by
  intro value
  have tight:=t.single
  have st:(reg lr).small R s.mem ∧ (reg hr).small R s.mem:=⟨⟨Or.inl a,by rw [left];omega⟩,⟨Or.inl b,by rw [right];omega⟩⟩
  have eq:=topSlice name xs tight l r ord bound
  by_cases test:l<r
  · have x:value=topTag name xs:=by rw [if_pos test] at eq;exact eq.symm
    have low:=t.low;have hi:=t.high
    have loaded:(Expr.load (reg ar)).eval s.mem=value:=by change s.mem (s.mem ar)=value;rw [ptr,t.stored,x]
    have safe:(Expr.load (reg ar)).small R s.mem:=by
      change ((Outside 64 ar ∧ s.mem ar<R) ∧ Outside 64 (s.mem ar) ∧ s.mem (s.mem ar)<R)
      rw [ptr,t.stored];exact ⟨⟨Or.inl c,by omega⟩,Or.inr low,topFit xs t.names (by omega)⟩
    have go:BEval R (.set dst (.load (reg ar))) s 1 (s.put dst value):=by rw [←loaded];exact .set safe
    exact .yes st (by change s.mem lr<s.mem hr;rwa [left,right]) go
  · have x:value=0:=by rw [if_neg test] at eq;exact eq.symm
    have go:BEval R (.set dst 0) s 1 (s.put dst value):=by rw [x];exact .set (by change 0<R;omega)
    exact .no st (by change s.mem hr ≤ s.mem lr;rw [left,right];omega) go

private theorem regFrame {I q} (s:NatState) (r v:ℕ) (mem:r∈I):Frame I q s (s.put r v):=by
  refine ⟨rfl,rfl,?_⟩;intro j no _
  have ne:j≠r:=fun eq=>no (eq ▸ mem)
  simp [NatState.put,Function.update_of_ne ne]

private structure Verdict (b z:ℕ) (xs ys:W) : Prop where
  bound:z≤1
  sound:z=1 → b=1 ∧ fragmentSpelling xs=fragmentSpelling ys
  complete:b=1 → xs=ys → z=1

private theorem terminalFinish {R q ta tb da db name inv xs ys l r u v} {s:NatState}
    (ql:128≤q) (cap:q+19<R) (rep:Directory R q ta tb name inv s.mem da db xs ys []) (cur:Cursor s da db q ta tb 0 l r u v)
    (al:l≤r) (ar:r≤xs.length) (bl:u≤v) (br:v≤ys.length) (bit0:s.mem 30≤1):
    ∃ (m:ℕ) (d:NatState),m≤5 ∧ BEval R finish s m d ∧ Verdict (s.mem 30) (d.mem 30) (layerSlice xs l r) (layerSlice ys u v) ∧ Frame NativeLiteralSliceEqual.scratch q s d:=by
  obtain ⟨a,b⟩:=rep
  let A:=layerSlice xs l r;let B:=layerSlice ys u v
  let ka:=topTag name A;let kb:=topTag name B
  let x:=s.put 0 ka;let y:=x.put 1 kb;let z:=if ka=kb then s.mem 30 else 0
  have first:=terminalGet a 32 33 42 0 (by decide) (by decide) (by decide) cap ql al ar cur.leftA cur.rightA cur.topA
  have xf:Frame NativeLiteralSliceEqual.scratch q s x:=regFrame s 0 ka (by decide)
  have bt:Terminal R q tb name inv ys x.mem:={b with stored:=(xf.heap tb smallFull b.low b.high).trans b.stored}
  have second:=terminalGet bt 34 35 59 1 (by decide) (by decide) (by decide) cap ql bl br
    (by simpa [x,NatState.put] using cur.leftB) (by simpa [x,NatState.put] using cur.rightB) (by simpa [x,NatState.put] using cur.topB)
  have yf:Frame NativeLiteralSliceEqual.scratch q x y:=regFrame x 1 kb (by decide)
  have before:y.mem 30=s.mem 30 ∧ y.mem 0=ka ∧ y.mem 1=kb:=by simp [y,x,NatState.put]
  have truth:(reg 30*eqBit (reg 0) (reg 1)).eval y.mem=z:=by
    change y.mem 30*eqN (y.mem 0) (y.mem 1)=_
    rw [before.1,before.2.1,before.2.2,eqNat];by_cases h:ka=kb <;>simp [z,h]
  have fa:=topFit A (sliceNames a.names l r) (by omega:0<R)
  have fb:=topFit B (sliceNames b.names u v) (by omega:0<R)
  have safe:(reg 30*eqBit (reg 0) (reg 1)).small R y.mem:=by
    simp [eqBit,Expr.small,Outside,before.1,before.2.1,before.2.2]
    exact ⟨by omega,by omega,⟨fa,fb⟩,fb,fa⟩
  have last:BEval R (.set 30 (reg 30*eqBit (reg 0) (reg 1))) y 1 (y.put 30 z):=by rw [←truth];exact .set safe
  refine ⟨5,y.put 30 z,le_rfl,.seq first (.seq second last),?_,(xf.trans yf).trans (regFrame y 30 z (by decide))⟩
  have ha:A.length≤1:=(sliceLen xs l r).trans a.single
  have hb:B.length≤1:=(sliceLen ys u v).trans b.single
  have cA:=sliceNames a.names l r;have cB:=sliceNames b.names u v
  have out:(y.put 30 z).mem 30=z:=by simp [NatState.put]
  rw [out];by_cases good:ka=kb
  · have eq:A=B:=topFaithful A B ha hb cA cB good
    rw [show z=s.mem 30 by simp [z,good]]
    exact ⟨bit0,fun h=>⟨h,congrArg fragmentSpelling eq⟩,fun h _=>h⟩
  · rw [show z=0 by simp [z,good]]
    refine ⟨by decide,by omega,?_⟩
    intro _ same;exact False.elim (good (congrArg (topTag name) same))

private theorem armSpells (n:ℕ) (v:Option FragmentRow):
    coverSpelling (edgePiece n v)=fragmentSpelling (rowTokens v):=by
  cases v <;>simp [coverSpelling,edgePiece,rowTokens,FragmentPiece.tokens]
private theorem finalSpells (n:ℕ) (xs:W):coverSpelling (fragmentCover n xs [])=fragmentSpelling xs:=by
  induction xs with
  | nil=>rfl
  | cons h t ih=>
    change (h.spell++[])++coverSpelling (fragmentCover n t [])=h.spell++fragmentSpelling t
    rw [List.append_nil,ih]
private theorem breaking (op:FragmentPass) (xs:W):
    fragmentSpelling xs=fragmentSpelling (rowTokens (arms op xs).left)++fragmentSpelling (retainedFragment op xs)++fragmentSpelling (rowTokens (arms op xs).right):=by
  have eq:=(context_insensitive_fragment_cover 0 xs [op]).1.symm
  change fragmentSpelling xs=coverSpelling (edgePiece 0 (arms op xs).left++fragmentCover 1 (retainedFragment op xs) []++edgePiece 0 (arms op xs).right) at eq
  have append (a b:List FragmentPiece):coverSpelling (a++b)=coverSpelling a++coverSpelling b:=List.flatMap_append
  rwa [append,append,armSpells,armSpells,finalSpells] at eq
private theorem liftVerdict {R q name inv da db xs ys} {m:ℕ→ℕ} {a b k l r u v:ℕ} {h:Round}
    (ar:RowSource R q da name inv h.op xs h.a m) (br:RowSource R q db name inv h.op ys h.b m)
    (pos:0<R) (after:b=bit a (code name h.op (layerSlice xs l r)) (code name h.op (layerSlice ys u v)))
    (ver:Verdict b k (retainedFragment h.op (layerSlice xs l r)) (retainedFragment h.op (layerSlice ys u v))):
    Verdict a k (layerSlice xs l r) (layerSlice ys u v):=by
  let A:=layerSlice xs l r;let B:=layerSlice ys u v
  refine ⟨ver.bound,?_,?_⟩
  · intro yes
    obtain ⟨ab,pieces⟩:=ver.sound yes
    have same:code name h.op A=code name h.op B:=by
      by_contra ne;change b=bit a (code name h.op A) (code name h.op B) at after;simp [bit,ne] at after;omega
    have validA:=armsOK h.op A ((sliceLen xs l r).trans_lt (rowFit ar pos)) (sliceNames ar.names l r)
    have validB:=armsOK h.op B ((sliceLen ys u v).trans_lt (rowFit br pos)) (sliceNames br.names u v)
    have left: (arms h.op A).left=(arms h.op B).left:=nameInject validA.1 validB.1 (congrArg Prod.fst same)
    have right:(arms h.op A).right=(arms h.op B).right:=nameInject validA.2 validB.2 (congrArg Prod.snd same)
    change b=bit a (code name h.op A) (code name h.op B) at after
    have ba:b=a:=by simpa only [bit,if_pos same] using after
    refine ⟨ba ▸ ab,?_⟩
    change fragmentSpelling A=fragmentSpelling B
    change fragmentSpelling (retainedFragment h.op A)=fragmentSpelling (retainedFragment h.op B) at pieces
    rw [breaking h.op A,breaking h.op B,left,right,pieces]
  · intro yes eq;apply ver.complete
    · rw [after,eq,bit,if_pos rfl,yes]
    · rw [eq]

private theorem loopAndFinish {R q ta tb name inv} (rs:List Round) (xs ys:W) (da db l r u v:ℕ) (s:NatState) (ql:128≤q) (cap:q+19<R)
    (fit:rs.length<R) (al:l≤r) (ar:r≤xs.length) (bl:u≤v) (br:v≤ys.length) (rep:Directory R q ta tb name inv s.mem da db xs ys rs)
    (cur:Cursor s da db q ta tb rs.length l r u v) (bit0:s.mem 30≤1):
    ∃ (i j:ℕ) (m d:NatState),1+i+j≤work rs ∧ BEval R loop s i m ∧ BEval R finish m j d ∧
      Verdict (s.mem 30) (d.mem 30) (layerSlice xs l r) (layerSlice ys u v) ∧ Frame NativeLiteralSliceEqual.scratch q s d:=by
  induction rs generalizing xs ys da db l r u v s with
  | nil=>
    obtain ⟨j,d,b,done,ver,f⟩:=terminalFinish ql cap rep cur al ar bl br bit0
    have h:s.mem 29=0:=cur.remaining
    have stop:BEval R loop s 1 s:=Executes.stop (by exact ⟨show 0<R by omega,⟨Or.inl (by decide),h ▸ fit⟩⟩)
      (by change s.mem 29≤0;omega)
    exact ⟨1,j,s,d,by change 1+1+j≤12;omega,stop,done,ver,f⟩
  | cons h rs ih=>
    obtain ⟨k,z,l',r',u',v',t,doit,cz,newbit,al',ar',bl',br',a',b',frame⟩:=pairStep ql cap fit al ar bl br rep cur bit0
    have nextB:z.mem 30≤1:=by rw [newbit];unfold bit;split <;>omega
    have more:=transDirectory (d:=z) _ _ _ _ rs rep.2.2 (fun j=>frame.heap j smallFull)
    obtain ⟨i,j,m,d,n,remaining,done,ver,f⟩:=ih _ _ _ _ _ _ _ _ z (by simp at fit;omega) al' ar' bl' br' more cz nextB
    have go:BEval R loop s (1+k+i) m:=Executes.more (by exact ⟨show 0<R by omega,⟨Or.inl (by decide),cur.remaining ▸ fit⟩⟩)
      (by change 0<s.mem 29;rw [cur.remaining];simp) doit remaining
    rw [a',b'] at ver
    exact ⟨1+k+i,j,m,d,by simp only [work];omega,go,done,liftVerdict rep.1 rep.2.1 (by omega:0<R) newbit ver,frame.trans f⟩

private theorem letters (w:List ℕ):fragmentSpelling (w.map ParseSymbol.letter)=w:=by
  induction w <;>simp_all [fragmentSpelling,ParseSymbol.spell]
private theorem reading (w:List ℕ) (l r:ℕ): layerSlice (w.map ParseSymbol.letter) l r=((w.drop l).take (r-l)).map ParseSymbol.letter:=by
  simp [layerSlice,List.map_drop,List.map_take]

private theorem natCore : NativeLiteralSliceEqual.Natural:=by
  constructor
  · intro R q da db ta tb l r u v name inv a b rs s ql cap ncap al ar bl br rep cur
    let x:=s.put 30 1
    have seed:BEval R (.set 30 1) s 1 x:=.set (by change 1<R;omega)
    have frame:Frame NativeLiteralSliceEqual.scratch q s x:=regFrame s 30 1 (by decide)
    have entry:Cursor x da db q ta tb rs.length l r u v:=by
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=cur
      constructor <;>simp [x,NatState.put, *]
    have state:=transDirectory (d:=x) _ _ _ _ _ rep (fun j=>frame.heap j smallFull)
    have start:x.mem 30=1:=by simp [x,NatState.put]
    obtain ⟨i,j,m,d,time,body,endP,ver,ff⟩:=loopAndFinish rs _ _ _ _ _ _ _ _ x ql cap ncap al (by simpa using ar) bl (by simpa using br) state entry (by omega)
    rw [reading,reading] at ver
    have final:=frame.trans ff
    refine ⟨1+(i+j),d,by omega,.seq seed (.seq body endP),?_,final.inp,final.out,final.mem⟩
    by_cases same:(a.drop l).take (r-l)=(b.drop u).take (v-u)
    · rw [if_pos same];exact ver.complete start (congrArg (List.map ParseSymbol.letter) same)
    · rw [if_neg same]
      have ne:d.mem 30≠1:=by intro yes;have e:=(ver.sound yes).2;rw [letters,letters] at e;exact same e
      have up:=ver.bound;omega
  · have fromSplit:=native_persistent_fragment_split.2
    dsimp only [NativeLiteralSliceEqual.program,loop,NativeLiteralSliceEqual.step,NativeLiteralSliceEqual.read,pick,stash,advance,gate,eqBit,finish,terminal,assigns,cell,pointer,Cmd.room,Expr.need]
    (repeat' first | exact fromSplit _ | apply And.intro) <;>decide

private theorem machine (h:NativeLiteralSliceEqual.Natural):NativeLiteralSliceEqual.Physical:=by
  intro σ w q da db ta tb l r u v name inv a b rs s low cap fit al ar bl br rep cur wide P η pc c atPC code start
  obtain ⟨i,z,bound,run,ok,ip,ot,keep⟩:=h.1 _ _ _ _ _ _ _ _ _ _ name inv a b rs s low cap fit al ar bl br rep cur
  obtain ⟨j,jb,endP,syn,early,charged⟩:=native_command_link NativeLiteralSliceEqual.program h.2 σ w wide s z i run P η pc c atPC code start
  exact ⟨j,jb.trans (Nat.mul_le_mul_left _ bound),endP,(syn.mem 30 (by left;decide)).trans ok,
    syn.input.trans (ip.trans start.input.symm),syn.output.trans (ot.trans start.output.symm),
    fun k ext nr rg=>BitVec.eq_of_toNat_eq ((syn.mem k ext).trans ((keep k nr rg).trans (start.mem k ext).symm)),
    fun b hb=>(early b hb).2.2,charged⟩

theorem solution : NativeLiteralSliceEqual.Natural ∧ NativeLiteralSliceEqual.Physical := by
  exact ⟨natCore,machine natCore⟩
