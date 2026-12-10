-- Prove2me | solution 1 for DynApproxIdx.Main.native_load_compact_majority_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:39:54.760729+00:00
-- url     : https://prove2.me/submissions/b8424a16-f019-4ff5-aaf7-7451b1eb31fb

import Definitions.hex_43.hex_82.Def_DynApproxIdx_Main_NativeMajorityEndpoints
import Theorems.hex_b2.hex_c2.Thm_DynApproxIdx_Main_native_compare_static_catalog_keys
open DynApproxIdx.Main DynApproxIdx.Main.NativeMajorityEndpoints DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value put slot saved)
open DynApproxIdx.Main.NativeLexCatalogOrder (writes Key)
open DynApproxIdx.Main.CompactMajorityReference (Window amount)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r<R) (hit : s.mem (g+r)=v) (fit : v<R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r<R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r<64) (eq : s.mem r=v) (fit : v<R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem loadedMem {table : ℕ} {v : Window} (s : NatState) (j : ℕ) (left : j≠60) (right : j≠61) :
    (loaded table v s).mem j=s.mem j := by simp [loaded,NatState.put,Function.update_of_ne left,Function.update_of_ne right]

private theorem beginRun {R g table : ℕ} {v : Window} (s : NatState) (low : 128 ≤ g) (room : g+30<R)
    (tableFit : table+v.hi<R) (live : v.lo < v.hi)
    (base : s.mem 6=g) (atTable : s.mem (g+24)=table) (atLo : s.mem (g+20)=v.lo) (atHi : s.mem (g+21)=v.hi) :
    BEval R NativeMajorityEndpoints.first s 2 (loaded table v s) := by
  let u:=s.put 60 (table+v.lo)
  have st:=stored (R:=R) s 24 table base low (by omega) atTable (by omega)
  have sl:=stored (R:=R) s 20 v.lo base low (by omega) atLo (by omega)
  have left : val R s leftRef (table+v.lo) := by
    refine ⟨?_,st.2,sl.2⟩
    change (value 24).eval s.mem+(value 20).eval s.mem=table+v.lo
    rw [st.1,sl.1]
  have atU (j : ℕ) (h : j≠60) : u.mem j=s.mem j := Function.update_of_ne h _ _
  have gU : u.mem 6=g := (atU 6 (by decide)).trans base
  have ut:=stored (R:=R) u 24 table gU low (by omega) ((atU _ (by omega)).trans atTable) (by omega)
  have uh:=stored (R:=R) u 21 v.hi gU low (by omega) ((atU _ (by omega)).trans atHi) (by omega)
  have right : val R u rightRef (table+(v.hi-1)) := by
    refine ⟨?_,ut.2,uh.2,?_⟩
    · change (value 24).eval u.mem+((value 21).eval u.mem-1)=table+(v.hi-1)
      rw [ut.1,uh.1]
    · change 1<R;omega
  exact .seq (putValue left) (.seq (putValue right) (.skip _))

private theorem storeValue {R g} (s : NatState) (j : ℕ) (e : Expr) (x : ℕ) (high : 128 ≤ g) (fit : g+j<R)
    (r6 : s.mem 6=g) (ok : val R s e x) :
    BEval R (put j e) s 1 (s.put (g+j) x) := by
  have loc : (slot j).eval s.mem=g+j := by change s.mem 6+j=g+j;rw [r6]
  have small : (slot j).small R s.mem := ⟨(regVal s 6 g (by decide) r6 (by omega)).2,by change j<R;omega⟩
  have ext : Outside 64 ((slot j).eval s.mem) := by rw [loc];exact Or.inr (by omega)
  change BEval R (.store (slot j) e) s 1 (s.put (g+j) x)
  rw [←loc,←ok.1]
  exact .store small ext ok.2

private theorem endRun {R g table shared : ℕ} {v : Window} (s : NatState)
    (low : 128 ≤ g) (room : g+30<R) (tableFit : table+v.hi<R) (live : v.lo<v.hi)
    (base : s.mem 6=g) (atTable : s.mem (g+24)=table) (atLo : s.mem (g+20)=v.lo)
    (atHi : s.mem (g+21)=v.hi) (answer : s.mem 23=shared) (fit : shared<R) :
    ∃ d, BEval R finish s 3 d ∧ d.mem (g+26)=shared ∧ d.mem (g+16)=table+AbsoluteMajorityWindow.median v ∧
      d.mem (g+17)=table ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠g+26 → j≠g+16 → j≠g+17 → d.mem j=s.mem j := by
  let median:=AbsoluteMajorityWindow.median v
  let u:=s.put (g+26) shared
  let w:=u.put (g+16) (table+median)
  let d:=w.put (g+17) table
  have medianBound : median<v.hi := by unfold median AbsoluteMajorityWindow.median amount;omega
  have ref : val R s (reg 23) shared := regVal s 23 shared (by decide) answer fit
  have keepU (j : ℕ) (away : j≠g+26) : u.mem j=s.mem j := Function.update_of_ne away _ _
  have gU : u.mem 6=g := (keepU 6 (by omega)).trans base
  have a : BEval R (put 26 (reg 23)) s 1 u := storeValue s 26 _ shared low (by omega) base ref
  have ut:=stored (R:=R) u 24 table gU low (by omega) ((keepU _ (by omega)).trans atTable) (by omega)
  have ul:=stored (R:=R) u 20 v.lo gU low (by omega) ((keepU _ (by omega)).trans atLo) (by omega)
  have uh:=stored (R:=R) u 21 v.hi gU low (by omega) ((keepU _ (by omega)).trans atHi) (by omega)
  have mid : val R u centerRef (table+median) := by
    refine ⟨?_,ut.2,ul.2,⟨uh.2,ul.2⟩,?_⟩
    · change (value 24).eval u.mem+((value 20).eval u.mem+((value 21).eval u.mem-(value 20).eval u.mem)/2)=table+median
      rw [ut.1,ul.1,uh.1]
      rfl
    · change 2<R;omega
  have b : BEval R (put 16 centerRef) u 1 w := storeValue u 16 _ _ low (by omega) gU mid
  have keepW (j : ℕ) (away : j≠g+16) : w.mem j=u.mem j := Function.update_of_ne away _ _
  have gW : w.mem 6=g := (keepW 6 (by omega)).trans gU
  have wt:=stored (R:=R) w 24 table gW low (by omega) ((keepW _ (by omega)).trans ((keepU _ (by omega)).trans atTable)) (by omega)
  have c : BEval R (put 17 (value 24)) w 1 d := storeValue w 17 _ _ low (by omega) gW wt
  refine ⟨d,.seq a (.seq b (.seq c (.skip _))),?_,?_,?_,rfl,rfl,?_⟩
  · simp [d,w,u,NatState.put]
  · simp [d,w,NatState.put,median]
  · simp [d,NatState.put]
  · intro j a b c
    exact (Function.update_of_ne c _ _).trans ((keepW j b).trans (keepU j a))

private theorem lcpBound (a b : List ℕ) : ErrataDivergence.lcp a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [ErrataDivergence.lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [ErrataDivergence.lcp]
    | cons y b =>
      by_cases eq:x=y
      · have tail := ih b
        simp [ErrataDivergence.lcp,eq]
        omega
      · simp [ErrataDivergence.lcp,eq]

theorem solution : NativeMajorityEndpoints.Spec := by
  constructor
  · intro back σ g h q table pieces depth name inv x y window s info
    obtain ⟨gLow,room,tableFit,live,⟨gS,tS,lS,hS⟩,held,keys,layout⟩:=info
    let u:=loaded table window s
    have begin_:=beginRun s gLow room tableFit live gS tS lS hS
    obtain ⟨i,w,ib,exec,_,common,ip,ot,preserve⟩:=native_compare_static_catalog_keys.2.2.2.1
      back σ g h q (table+window.lo) (table+(window.hi-1)) pieces depth name inv x y u keys layout
    have gW : w.mem 6=g := (preserve 6 (held _ (by simp)) (by simp [writes];omega)).trans
      ((loadedMem s 6 (by decide) (by decide)).trans gS)
    have lW : w.mem (g+20)=window.lo := (preserve _ (held _ (by simp)) (by simp [writes])).trans
      ((loadedMem s _ (by omega) (by omega)).trans lS)
    have hW : w.mem (g+21)=window.hi := (preserve _ (held _ (by simp)) (by simp [writes])).trans
      ((loadedMem s _ (by omega) (by omega)).trans hS)
    have tW : w.mem (g+24)=table := (preserve _ (held _ (by simp)) (by simp [writes])).trans
      ((loadedMem s _ (by omega) (by omega)).trans tS)
    have xFit : (x.text back).length < cap σ := by
      obtain ⟨_,_,_,_,_,_,_,_,bound,_⟩:=keys
      exact bound _ (by simp [Key.words])
    obtain ⟨d,done,abs,mid,base,di,do_,keep⟩:=endRun w gLow room tableFit live gW tW lW hW common ((lcpBound ..).trans_lt xFit)
    refine ⟨2+(i+3),d,by omega,.seq begin_ (.seq exec done),abs,mid,base,di.trans ip,do_.trans ot,?_⟩
    intro j hj
    exact (keep j hj.2.2.2.2.2.2 hj.2.2.2.2.1 hj.2.2.2.2.2.1).trans
      ((preserve j hj.1 hj.2.1).trans (loadedMem s j hj.2.2.1 hj.2.2.2.1))
  · intro back
    have a : NativeMajorityEndpoints.first.room := by
      dsimp [NativeMajorityEndpoints.first,leftRef,rightRef,value,slot,Cmd.room,Expr.need,cmds]
      decide
    have b : finish.room := by
      dsimp [finish,centerRef,NativeRopePrefix.put,value,slot,Cmd.room,Expr.need,cmds]
      decide
    exact ⟨a,native_compare_static_catalog_keys.2.2.2.2 back,b⟩
