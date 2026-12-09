-- Prove2me | solution 1 for DynApproxIdx.Main.native_probe_catalog_slice_suffixes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T22:03:40.490167+00:00
-- url     : https://prove2.me/submissions/8dd90378-c6d1-4535-bd1d-e258c5c7ebe0

import Definitions.hex_53.hex_ff.Def_DynApproxIdx_Main_NativeCatalogProbes
import Theorems.hex_08.hex_55.Thm_DynApproxIdx_Main_native_anchor_prefix_key_comparison
import Theorems.hex_2a.hex_4b.Thm_DynApproxIdx_Main_native_prepare_catalog_slice_pair
import Definitions.hex_e0.hex_b9.Def_DynApproxIdx_Main_NativeAnchorKeyCompare
import Theorems.hex_dc.hex_6c.Thm_DynApproxIdx_Main_native_persistent_bounded_lce
import Theorems.hex_db.hex_38.Thm_DynApproxIdx_Main_native_persistent_bounded_lcs
import Theorems.hex_de.hex_30.Thm_DynApproxIdx_Main_native_raw_symbol_at_ordinal
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeAnchorKeyCompare DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeOrderedLookup DynApproxIdx.Main.NumericParsePass DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.NativeLiteralSliceEqual
open RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeCatalogSlice DynApproxIdx.Main.NativeCatalogProbes DynApproxIdx.Main.NativeFragmentSplit DynApproxIdx.Main.NativeFragmentEndpoint DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo DynApproxIdx.Main.FixedScaleController
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem regFrame {R B top m m' p} (a : Bin) (ok : placed B R top m p a)
    (heap : ∀j,128≤j → j<top → m' j=m j) : placed B R top m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,cap,vals,fit⟩:=ok
    refine ⟨lo,cap,?_,fit⟩
    intro i;rw [heap _ (by omega) (by have hi:=i.isLt;omega),heap (p+5) (by omega) (by omega),heap (p+6) (by omega) (by omega)];exact vals i
  | fork ar a b ia ib =>
    obtain ⟨lo,cap,vals,ha,hb⟩:=ok
    have hl := heap (p+5) (by omega) (by omega)
    have hr := heap (p+6) (by omega) (by omega)
    refine ⟨lo,cap,?_,?_,?_⟩
    · intro i;rw [heap _ (by omega) (by have hi:=i.isLt;omega),hl,hr];exact vals i
    · rw [hl];exact ia ha
    · rw [hr];exact ib hb
private theorem transfer {R q:ℕ} {a:Document} {m m':ℕ→ℕ} (rep:Source R q a m) (frame:∀j,128 ≤ j → j<q → m' j=m j):Source R q a m':=by
  obtain ⟨rt,low,hi,tp,ln,small,inv,tree⟩:=rep
  refine ⟨rt,low,hi,tp,ln,small,?_,?_⟩
  · intro j x had
    have idx:j<a.names.length:=(List.getElem?_eq_some_iff.mp had).choose
    exact (frame _ (by omega) (by omega)).trans (inv j x had)
  · intro nonempty;obtain ⟨t,sz,spell,placed⟩:=tree nonempty
    exact ⟨t,sz,spell,regFrame t placed (fun j lo up=>frame j lo (up.trans_le tp))⟩
private abbrev W:=List ParseSymbol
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
private theorem cutView (back:Bool) (x:Slice) (u:ℕ) (valid:endpoint back x.doc.word.length x.start x.size) (le:u ≤ x.size):
    (oriented back x.doc.word (position back x.start u)).take (x.size-u)=(NativeCatalogSlice.view back x).drop u ∧
    endpoint back x.doc.word.length (position back x.start u) (x.size-u):=by
  cases back
  · simp only [position,oriented,NativeCatalogSlice.view,endpoint,Bool.false_eq_true,if_false] at *
    rw [List.drop_take,List.drop_drop]
    exact ⟨rfl,by omega⟩
  · simp only [position,oriented,NativeCatalogSlice.view,endpoint,if_true] at *
    rw [List.drop_take,List.drop_reverse,List.length_take,Nat.min_eq_left valid.2,List.take_take,Nat.min_eq_left (Nat.sub_le ..)]
    exact ⟨rfl,by omega,by omega⟩
theorem solution (back strict:Bool) (x y:Slice) (u v a b h q σ:ℕ) (rs:List Round)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (s:NatState) (pA:128 ≤ a) (pB:128 ≤ b) (pH:128 ≤ h)
    (af:a+5<cap σ) (bf:b+5<cap σ) (hf:h+5<cap σ) (ql:128 ≤ q) (headroom:q+19 ≤ h)
    (disA:a+5<h ∨ h+5<a) (disB:b+5<h ∨ h+5<b)
    (sA:s.mem 26=a) (sB:s.mem 30=b) (sH:s.mem 31=h) (su:s.mem 24=u) (sv:s.mem 25=v)
    (dep:s.mem 18=rs.length) (scratchptr:s.mem 37=q) (size:rs.length<cap σ)
    (da:atSlice s.mem a x) (db:atSlice s.mem b y) (fa:∀i∈words x,i<cap σ) (fb:∀i∈words y,i<cap σ)
    (hx:endpoint back x.doc.word.length x.start x.size) (hy:endpoint back y.doc.word.length y.start y.size) (hu:u ≤ x.size) (hv:v ≤ y.size)
    (A:Source (cap σ) q x.doc s.mem) (B:Source (cap σ) q y.doc s.mem)
    (directory:Directory (cap σ) q x.tag y.tag name inv s.mem x.directory y.directory (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs):
    let pa:=(NativeCatalogSlice.view back x).drop u
    let kb:=(NativeCatalogSlice.view back y).drop v
    ∃n t,BEval (cap σ) (probe back strict) s n t ∧ n ≤ NativeCatalogProbes.work x y u v rs ∧
      t.mem 23=lcp pa kb ∧ t.mem 22=(if testKey strict pa kb then 1 else 0) ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀j,j∉NativeCatalogProbes.scratch → (j<h ∨ h+6 ≤ j) → (j<q+10 ∨ q+19 ≤ j) → t.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*((probe back strict).degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc ((probe back strict).emit.code pc) → Matches s (view st) →
        ∃ j,j ≤ ((probe back strict).emit.size+2)*n ∧ (run P ω st j).pc=pc+(probe back strict).emit.size ∧ Matches t (view (run P ω st j)) ∧
          (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  intro pa kb
  obtain ⟨z,setup_,d1,d2,t1,t2,left,right,lens,header,zin,zout,frame,_⟩:=native_prepare_catalog_slice_pair back x y a b h u v σ s pA pB pH af bf hf disA disB sA sB sH su sv da db fa fb hu hv
  have large (j:ℕ) (ge:128 ≤ j) (low:j<q):z.mem j=s.mem j:=by
    apply frame _ _ (Or.inl (by omega))
    simp [NativeCatalogSlice.scratch];omega
  have keep (j:ℕ) (lo:j=18 ∨ j=31 ∨ j=37):z.mem j=s.mem j:=by
    apply frame _ _ (Or.inl (by omega));rcases lo with rfl|rfl|rfl <;>decide
  have args:NativePersistentLCE.Inputs z x.directory y.directory q x.tag y.tag rs.length (position back x.start u) (position back y.start v) (min (x.size-u) (y.size-v)):=
    ⟨d1,d2,(keep _ (by decide)).trans dep,(keep _ (by decide)).trans scratchptr,t1,t2,left,right,lens⟩
  obtain ⟨vx,ex⟩:=cutView back x u hx hu
  obtain ⟨vy,ey⟩:=cutView back y v hy hv
  have dir:=transDirectory (d:=z) _ _ _ _ _ directory large
  obtain ⟨k,t,run_,kt,t22,t23,tin,tout,away,_⟩:=native_anchor_prefix_key_comparison back strict x.doc y.doc σ q h _ _ x.directory y.directory x.tag y.tag _ _ name inv rs z ql (by omega) pH hf
    (fun j hj=>Or.inr (by omega)) (fa _ (by simp [NativeCatalogSlice.words])) (fb _ (by simp [NativeCatalogSlice.words])) size args ((keep _ (by decide)).trans sH) header
    (transfer A large) (transfer B large) ex ey dir
  rw [vx,vy] at t22 t23
  have path:BEval (cap σ) (probe back strict) s (15+k) t:=.seq setup_ run_
  refine ⟨15+k,t,path,by unfold NativeCatalogProbes.work;omega,t23,t22,tin.trans zin,tout.trans zout,?_,?_⟩
  · intro j keep_ h1 h2
    simp only [NativeCatalogProbes.scratch,Finset.mem_union,not_or,List.mem_toFinset] at keep_
    exact (away _ keep_.1.2 keep_.2 h2).trans (frame _ keep_.1.1 h1)
  · intro w pc st P ω wide entry code start
    have raw:=native_raw_symbol_at_ordinal.2.2
    have fwd:=native_persistent_bounded_lce.1.2
    have rev:=native_persistent_bounded_lcs.1.2
    have room:(probe back strict).room:=by
      cases back <;>cases strict <;>
        dsimp only [probe,loadPair,prefixCmp,NativeAnchorKeyCompare.finish,decideLetters,readRaw,ix,NativeAnchorKeyCompare.field,cmds,Bool.false_eq_true,if_false,if_true,Cmd.room,Expr.need] <;>
          (repeat' first | exact raw | exact fwd | exact rev | apply And.intro | exact True.intro | decide)
    obtain ⟨j,time,pc',state,inside,peak⟩:=native_command_link _ room σ w wide s t _ path P ω pc st entry code start
    exact ⟨j,time,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
