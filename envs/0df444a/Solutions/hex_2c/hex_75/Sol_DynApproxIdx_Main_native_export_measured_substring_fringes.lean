-- Prove2me | solution 1 for DynApproxIdx.Main.native_export_measured_substring_fringes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:45:31.841349+00:00
-- url     : https://prove2.me/submissions/e611daad-ef36-4adb-8e23-5fbfe42de94c

import Definitions.hex_b4.hex_1a.Def_DynApproxIdx_Main_NativeExportSubstringRows
import Theorems.hex_b2.hex_2c.Thm_DynApproxIdx_Main_recompression_boundary_join
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open RangeTree.RAM.Expr (reg)


open NativeWeightedRunFormation NativeSubstringPassInput NativeSubstringCompression NativeSubstringLayerSplit NativeSubstringArmExecution SubstringFringeView NativeExportSubstringRows
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)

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

private theorem recLen (width : ℕ → ℕ) (x : Item) : (descriptor width x).length=6 := by
  cases x with | keep => rfl | make k => cases k <;> rfl
private theorem recordLen (width : ℕ → ℕ) (xs : List Item) : (records width xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change (descriptor width x++records width xs).length=6*(xs.length+1);rw [List.length_append,recLen,ih];omega
private theorem index_inj {L : List ParseSymbol} (u : L.Nodup) {i j : ℕ} {a b : ParseSymbol}
    (hi : L[i]?=some a) (hj : L[j]?=some b) : i=j ↔ a=b := by
  constructor
  · intro eq;subst j;exact Option.some.inj (hi.symm.trans hj)
  · intro eq;subst b
    obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp hi
    exact (List.getElem?_inj len u).mp (hi.trans hj.symm)
private def rowRel (L : List ParseSymbol) (r : ℕ×ℕ) (s : FragmentRow) := L[r.1]?=some s.1 ∧ r.2=s.2
private theorem rows_ok (L : List ParseSymbol) (nd : L.Nodup) {ids : List ℕ} {ss : List ParseSymbol}
    (validIds : spells L ids ss) : List.Forall₂ (rowRel L) (rows ids) (parseRuns ss) := by
  induction validIds with
  | nil => exact .nil
  | @cons i x ids ss hi tail ih =>
    cases a : rows ids with
    | nil =>
      rw [a] at ih
      have b : parseRuns ss=[] := List.forall₂_nil_left_iff.mp ih
      simp only [rows,parseRuns,a,b];exact .cons ⟨hi,rfl⟩ .nil
    | cons rr rs =>
      obtain ⟨j,n⟩ := rr
      rw [a] at ih
      cases b : parseRuns ss with
      | nil => rw [b] at ih;cases ih
      | cons q qs =>
        obtain ⟨y,m⟩ := q
        rw [b] at ih
        cases ih with
        | cons h ht =>
          obtain ⟨h0,h1⟩ := h
          change L[j]?=some y at h0
          change n=m at h1
          have same := index_inj nd hi h0
          by_cases eq : i=j
          · have c := same.mp eq
            simp only [rows,a,parseRuns,b,eq,c,ite_true]
            exact .cons ⟨h0,by simp [h1]⟩ ht
          · have c := same.not.mp eq
            simp only [rows,a,parseRuns,b,eq,c,ite_false]
            exact .cons ⟨hi,rfl⟩ (.cons ⟨h0,h1⟩ ht)
private theorem rowKeys (xs : List ℕ) {y n} (mem : (y,n)∈rows xs) : y∈xs ∧ n≤xs.length := by
  induction xs generalizing y n with
  | nil => simp [rows] at mem
  | cons h xs ih =>
    cases prev : rows xs with
    | nil =>
      simp only [rows,prev,List.mem_singleton,Prod.mk.injEq] at mem
      obtain ⟨rfl,rfl⟩:=mem;simp
    | cons rr rs =>
      obtain ⟨z,k⟩:=rr
      have front := ih (y:=z) (n:=k) (by rw [prev];simp)
      by_cases eq : h=z
      · simp only [rows,prev,if_pos eq,List.mem_cons,Prod.mk.injEq] at mem
        rcases mem with ⟨rfl,rfl⟩|tail
        · exact ⟨by simp,by simp;omega⟩
        · have rest := ih (y:=y) (n:=n) (by rw [prev];exact List.mem_cons_of_mem _ tail)
          exact ⟨List.mem_cons_of_mem _ rest.1,by simp;omega⟩
      · simp only [rows,prev,if_neg eq,List.mem_cons,Prod.mk.injEq] at mem
        rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|tail
        · exact ⟨by simp,by simp⟩
        · exact ⟨List.mem_cons_of_mem _ front.1,by simp;omega⟩
        · have rest := ih (y:=y) (n:=n) (by rw [prev];exact List.mem_cons_of_mem _ tail)
          exact ⟨List.mem_cons_of_mem _ rest.1,by simp;omega⟩

private theorem rep_rows (x : ParseSymbol) (n : ℕ) :
    parseRuns (List.replicate (n+1) x)=[(x,n+1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n+1),parseRuns,ih]
    simp

private theorem encoded_row (L : Option FragmentRow) : compactRow L=parseRuns (rowTokens L) := by
  cases L with
  | none => rfl
  | some v =>
    obtain ⟨x,n⟩ := v
    cases n with
    | zero => rfl
    | succ n => simp [compactRow,rowTokens,rep_rows]

private def symbolEnd (mode : Pass) (e : Option FragmentRow) := match mode with
  | .runs => rowTokens e
  | .pairs => (compactRow e).map Prod.fst

private theorem targetEq (mode : Pass) (S : Finset ParseSymbol) (a b : List ParseSymbol) (l r : Option FragmentRow) :
    compress (op mode S) a l r b=symbols mode S (a++symbolEnd mode l++symbolEnd mode r++b) := by
  cases mode with
  | runs => simp only [op,compress,encoded_row,mergeRows,recompression_boundary_join.1,symbolEnd,symbols,runLevel]
  | pairs => rfl

private theorem textAppend (mode : Pass) (a b : List Packet) : NativeSubstringCompression.text mode (a++b)=NativeSubstringCompression.text mode a++NativeSubstringCompression.text mode b := by
  cases mode <;> simp [NativeSubstringCompression.text,NativeWeightedRunFormation.expand,List.flatMap_append]
private theorem textUnits (mode : Pass) (xs : List ℕ) : NativeSubstringCompression.text mode (units xs)=xs := by
  induction xs with
  | nil => cases mode <;> rfl
  | cons x xs ih =>
    change NativeSubstringCompression.text mode ([(x,1)]++units xs)=x::xs
    rw [textAppend,ih];cases mode <;> rfl
private theorem spellRepeat {L : List ParseSymbol} {i x} (ok : L[i]?=some x) (n : ℕ) : spells L (List.replicate n i) (List.replicate n x) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ,List.replicate_succ];exact .cons ok ih
private theorem spellEnd (mode : Pass) (L : List ParseSymbol) (e : EndRow) (z : Option FragmentRow) (ok : relates L e z) :
    spells L (NativeSubstringCompression.text mode e.toList) (symbolEnd mode z) := by
  cases e with
  | none => cases z with | none => cases mode <;> exact .nil | some r => exact False.elim ok
  | some p =>
    obtain ⟨i,n⟩:=p
    cases z with
    | none => exact False.elim ok
    | some row =>
      obtain ⟨x,m⟩:=row
      obtain ⟨hx,rfl,pos⟩:=ok
      cases mode with
      | runs => simpa [NativeSubstringCompression.text,NativeWeightedRunFormation.expand,symbolEnd,rowTokens] using spellRepeat hx n
      | pairs =>
        simp only [NativeSubstringCompression.text,symbolEnd,compactRow,if_neg (Nat.ne_of_gt pos),Option.toList_some,List.map_cons,List.map_nil]
        exact .cons hx .nil
private theorem transferRead {p R} {m m' : ℕ → ℕ} (same : ∀ i, i<p → m' i=m i)
    (e : Expr) (ok : SafeRead p m e) (small : e.small R m) :
    e.eval m'=e.eval m ∧ SafeRead p m' e ∧ e.small R m' := by
  induction e with
  | lit => exact ⟨rfl,trivial,small⟩
  | reg r => exact ⟨same _ ok,ok,small.1,by simpa [same _ ok] using small.2⟩
  | load a ih =>
    obtain ⟨eq,read,fit⟩ := ih ok.1 small.1
    exact ⟨by simp [Expr.eval,eq,same _ ok.2],⟨read,eq ▸ ok.2⟩,fit,eq ▸ small.2.1,by simpa [eq,same _ ok.2] using small.2.2⟩
  | bin op a b ia ib =>
    have ⟨eq,ra,sa⟩ := ia ok.1 small.1
    have ⟨eb,rb,sb⟩ := ib ok.2 small.2
    exact ⟨by simp [Expr.eval,eq,eb],⟨ra,rb⟩,sa,sb⟩
private theorem fresh_cons (m : ℕ → ℕ) (p x : ℕ) (xs : List ℕ) (i : ℕ) :
    extend (Function.update m p x) (p+1) xs i=extend m p (x::xs) i := by
  by_cases small : i<p
  · simp [extend,show ¬ (p≤ i) by omega,show ¬ (p+1≤ i) by omega,Function.update_of_ne (by omega : i≠p)]
  by_cases eq : i=p
  · subst i;simp [extend]
  obtain ⟨d,rfl⟩ : ∃ d,i=p+1+d := ⟨i-(p+1),by omega⟩
  simp [extend,show p+1+d-p= d+1 by omega,Function.update_of_ne (by omega : p+1+d≠p)];omega
private theorem emit_run (R p dst j : ℕ) (ls : List Expr) (s : NatState)
    (dstSmall : dst<64) (base : s.mem dst=p) (big : 128 ≤ p) (space : p+j+ls.length<R)
    (valid : ∀ e∈ls, SafeRead p s.mem e ∧ e.small R s.mem) :
    ∃ t, BEval R (emitFields dst j ls) s ls.length t ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀ i, t.mem i=extend s.mem (p+j) (ls.map (Expr.eval s.mem)) i := by
  induction ls generalizing s j with
  | nil => exact ⟨s,.skip _,rfl,rfl,fun i => by simp [extend]⟩
  | cons e es ih =>
    let u := s.put (p+j) (e.eval s.mem)
    have preserve (i : ℕ) (h : i<p) : u.mem i=s.mem i := by
      simp [u,NatState.put,Function.update_of_ne (by omega : i≠p+j)]
    have get (a : Expr) (ha : a∈es) := transferRead (R:=R) preserve a
      (valid a (by simp [ha])).1 (valid a (by simp [ha])).2
    have b : u.mem dst=p := (preserve _ (by omega)).trans base
    have len : p+(j+1)+es.length < R := by simpa [Nat.add_assoc,Nat.add_comm 1] using space
    obtain ⟨v,tr,vin,vout,vm⟩ := ih (j+1) u b len (fun a ha => (get a ha).2)
    have ptr : (pointer dst j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,base]
    have store : BEval R (.store (pointer dst j) e) s 1 u := by
      dsimp [u];rw [←ptr];apply Executes.store
      · exact ⟨⟨Or.inl dstSmall,by omega⟩,by change j<R;omega⟩
      · exact Or.inr (by rw [ptr];omega)
      · exact (valid _ (by simp)).2
    have run : BEval R (emitFields dst j (e::es)) s (1+es.length) v := .seq store tr
    refine ⟨v,by simpa [Nat.add_comm] using run,vin,vout,?_⟩
    intro i
    have ms : es.map (Expr.eval u.mem) = es.map (Expr.eval s.mem) :=
      List.map_congr_left (fun a ha => (get a ha).1)
    rw [vm,ms,show p+(j+1)=p+j+1 by omega]
    exact fresh_cons _ _ _ _ _
private theorem keyIn (j : Job) (z : ℕ) (h : z∈j.ids) : ∃p∈j.plan.items,z=p.1 := by
  obtain ⟨g,mode,B,top,last,w,side,t⟩:=j
  cases mode with
  | runs =>
    obtain ⟨b,hb,hx⟩:=List.mem_flatMap.mp h;exact ⟨b,hb,List.eq_of_mem_replicate hx⟩
  | pairs =>
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h;exact ⟨b,hb,rfl⟩
private theorem keepReg {s : NatState} {r j v : ℕ} (h : j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem regOK {s : NatState} {R r : ℕ} (small : r<64) (fit : s.mem r<R) : (reg r).small R s.mem := ⟨Or.inl small,fit⟩
private theorem moveSrc (xs : List IndexedAnchorRows.NumericRow) {s d : NatState} {p} (input : Source s.mem p xs)
    (same : ∀j,p≤j → j<p+6*xs.length → d.mem j=s.mem j) : Source d.mem p xs := by
  induction xs generalizing p with
  | nil=>trivial
  | cons x xs ih=>
    rcases x with ⟨n,w⟩
    simp only [List.length_cons] at same
    exact ⟨(same _ (by omega) (by omega)).trans input.1,(same _ (by omega) (by omega)).trans input.2.1,ih input.2.2 (fun j lo hi=>same _ (by omega) (by omega))⟩
private theorem copyLoop {R} (xs : List IndexedAnchorRows.NumericRow) (s : NatState) (p q : ℕ) (lo : 128 ≤ p) (sep : p+6*xs.length≤q)
    (cap : q+2*xs.length<R) (fits : ∀v∈xs,v.1<R ∧ v.2<R) (input : Source s.mem p xs)
    (r30 : s.mem 30=p) (r29 : s.mem 29=p+6*xs.length) (r35 : s.mem 35=q) : Emits R p q xs s := by
  induction xs generalizing p q s with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at *
    refine ⟨s,Executes.stop (a:=reg 30) (b:=reg 29) ⟨regOK (by decide) (by omega),regOK (by decide) (by omega)⟩ (by change s.mem 29 ≤ s.mem 30;omega),?_,?_,?_,rfl,rfl,fun _ _ _ _=>rfl⟩
    · simpa using r30
    · simpa using r35
    · intro i hi;cases hi
  | cons x xs ih =>
    obtain ⟨n,w⟩:=x
    simp only [List.length_cons] at sep cap r29
    have ⟨wordN,wordW⟩:=fits (n,w) (by simp)
    have ⟨first,second,rest⟩:=input
    have field {v i : ℕ} (lt : i<6) (eq : s.mem (p+i)=v) (small : v<R) :
        SafeRead q s.mem (cell 30 i) ∧ (cell 30 i).small R s.mem := by
      have ptr : (pointer 30 i).eval s.mem=p+i := by simp [pointer,Expr.eval,Op.nat,r30]
      refine ⟨⟨⟨by change 30<q;omega,trivial⟩,by rw [ptr];omega⟩,⟨regOK (by decide) (by omega),by change i<R;omega⟩,Or.inr (by rw [ptr];omega),?_⟩
      change s.mem ((pointer 30 i).eval s.mem)<R;rwa [ptr,eq]
    let es:List Expr := [cell 30 2,cell 30 3]
    have valid : ∀e∈es,SafeRead q s.mem e ∧ e.small R s.mem := by
      intro e h;rcases (show e=cell 30 2 ∨ e=cell 30 3 by simpa [es] using h) with rfl|rfl
      exacts [field (by decide) first wordN,field (by decide) second wordW]
    have vals : es.map (Expr.eval s.mem)=[n,w] := by simp [es,cell,pointer,Expr.eval,Op.nat,r30,first,second]
    obtain ⟨u,put,ui,uo,uf⟩:=emit_run R q 35 0 es s (by decide) r35 (by omega) (by change q+0+2<R;omega) valid
    have clean {j : ℕ} (out : j<q ∨ q+2≤j) : u.mem j=s.mem j := by
      rw [uf,Nat.add_zero,vals];rcases out with h|h
      · simp [extend,show ¬ q≤j by omega]
      · rw [extend,if_pos (by omega),List.getElem?_eq_none (show [n,w].length≤j-q by change 2≤j-q;omega)];rfl
    have un : u.mem q=n := by rw [uf,Nat.add_zero,vals];simp [extend]
    have uw : u.mem (q+1)=w := by rw [uf,Nat.add_zero,vals];simp [extend]
    let v:=u.put 30 (p+6)
    let d:=v.put 35 (q+2)
    have vf {j : ℕ} (ne : j≠30) : v.mem j=u.mem j :=keepReg ne
    have df {j : ℕ} (ne : j≠35) : d.mem j=v.mem j :=keepReg ne
    have u30 := (clean (j:=30) (.inl (by omega))).trans r30
    have v35 := (vf (by decide : 35≠30)).trans ((clean (.inl (by omega))).trans r35)
    have hi30 : BEval R (.set 30 (reg 30+6)) u 1 v := by
      change BEval _ _ _ _ (u.put 30 (p+6));rw [←u30];exact .set ⟨regOK (by decide) (by omega),by change 6<R;omega⟩
    have hi35 : BEval R (.set 35 (reg 35+2)) v 1 d := by
      change BEval _ _ _ _ (v.put 35 (q+2));rw [←v35];exact .set ⟨regOK (by decide) (by omega),by change 2<R;omega⟩
    have back (j : ℕ) (n30:j≠30) (n35:j≠35) (out:j<q ∨ q+2≤j) := (df n35).trans ((vf n30).trans (clean out))
    have dr30 : d.mem 30=p+6 := by simp [d,v,NatState.put]
    have dr35 : d.mem 35=q+2 := by simp [d,NatState.put]
    have dr29 : d.mem 29=p+6+6*xs.length := by rw [back 29 (by decide) (by decide) (Or.inl (by omega)),r29];omega
    have more:=moveSrc xs rest (d:=d) (fun j low high=>back j (by omega) (by omega) (.inl (by omega)))
    obtain ⟨z,tail_,z30,z35,table,zi,zo,frame⟩:=ih d (p+6) (q+2) (by omega) (by omega) (by omega) (fun y hy=>fits y (List.mem_cons_of_mem _ hy)) more dr30 dr29 dr35
    have loop : BEval R program s (1+(2+(1+1))+(5*xs.length+1)) z := Executes.more (a:=reg 30) (b:=reg 29) (s:=s)
      ⟨regOK (by decide) (by omega),regOK (by decide) (by omega)⟩ (by change s.mem 30<s.mem 29;omega) (.seq put (.seq hi30 hi35)) tail_
    refine ⟨z,by rwa [List.length_cons,show 5*(xs.length+1)+1=1+(2+(1+1))+(5*xs.length+1) by omega],by rw [List.length_cons];omega,by rw [List.length_cons];omega,?_,zi.trans ui,zo.trans uo,?_⟩
    · intro i hi;cases i with
      | zero=>
        have f0:=(frame q (by omega) (by omega) (.inl (by omega))).trans ((df (by omega)).trans ((vf (by omega)).trans un))
        have f1:=(frame (q+1) (by omega) (by omega) (.inl (by omega))).trans ((df (by omega)).trans ((vf (by omega)).trans uw))
        simpa using And.intro f0 f1
      | succ i=>
        have it:=table i (by simpa using hi)
        simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using it
    · intro j n30 n35 range
      rw [List.length_cons] at range
      exact (frame j n30 n35 (by omega)).trans (back j n30 n35 (by omega))
private def packedRows (w : ℕ→ℕ) (rs : List (ℕ×ℕ)) := rs.map fun p=>(p.2,w p.1)
private def powerItems (rs : List (ℕ×ℕ)) := rs.map fun p=>Item.make (.power p.1 p.2)
private theorem rawSource (w : ℕ→ℕ) (t : Table) (rs : List (ℕ×ℕ)) {s : NatState} {p}
    (raw : wordsAt s.mem p (named w t (powerItems rs))) : Source s.mem p (packedRows w rs) := by
  induction rs generalizing t p with
  | nil=>trivial
  | cons r rs ih=>
    obtain ⟨x,n⟩:=r
    let a:=NumericParsePass.put t (.make (.power x n))
    have ⟨row,tail⟩:=arrCat.mp (show wordsAt s.mem p (filled w (.make (.power x n)) a.1++named w a.2 (powerItems rs)) from raw)
    have len : (filled w (.make (.power x n)) a.1).length=6 := rfl
    rw [len] at tail
    exact ⟨row 2 (by rw [len];decide),row 3 (by rw [len];decide),ih a.2 tail⟩
private theorem packCorrespond {L : List ParseSymbol} {w : ℕ→ℕ} (width : ∀i x,L[i]?=some x → w i=x.spell.length)
    {rs ss} (rel : List.Forall₂ (rowRel L) rs ss) : packedRows w rs=NativeAnchorFringeAssembly.pack ss := by
  induction rel with
  | nil=>rfl
  | @cons a b xs ys h tail ih=>
    have ⟨idx,n⟩:=h
    change (a.2,w a.1)::packedRows w xs=(b.2,b.1.spell.length)::NativeAnchorFringeAssembly.pack ys
    rw [n,width _ _ idx,ih]

theorem solution : NativeExportSubstringRows.ExportSpec := by
  refine ⟨fun R src dst xs s a b c d e f g h=>copyLoop xs s src dst a b c d e f g h,?_,?_⟩
  · dsimp [NativeExportSubstringRows.program,copyRow,emitFields,pointer,cell,Cmd.room,Expr.need];repeat' apply And.intro;all_goals decide
  · intro R src dst a old s ready mode low bound cap raw r30 r29 r35
    obtain ⟨good,_,bf,_,len,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,la,rb,lr,rr,_,_,_,_,_,model,widths,_,_⟩:=ready
    let syms:=a.arm.left++symbolEnd a.job.mode a.arm.l++symbolEnd a.job.mode a.arm.r++a.arm.right
    have spell : spells a.vocab a.job.ids syms := by
      change spells _ (NativeSubstringCompression.text _ (units a.job.plan.leftIds++a.job.plan.leftEnd.toList++a.job.plan.rightEnd.toList++units a.job.plan.rightIds)) _
      simp only [textAppend,textUnits]
      exact List.rel_append (List.rel_append (List.rel_append la (spellEnd _ _ _ _ lr)) (spellEnd _ _ _ _ rr)) rb
    have spellRows:=rows_ok a.vocab model.2.1 spell
    have correspondence:=packCorrespond widths spellRows
    have nameForm : a.job.rows=powerItems (rows a.job.ids) := by unfold Job.rows;rw [mode];rfl
    have goalForm : resultRows a=packedRows a.job.w (rows a.job.ids) := by
      rw [correspondence]
      change NativeAnchorFringeAssembly.pack ((compress (NativeSubstringCompression.op a.job.mode a.partition) a.arm.left a.arm.l a.arm.r a.arm.right).map SubstringFringeView.decode)=_
      rw [targetEq];change NativeAnchorFringeAssembly.pack ((symbols a.job.mode a.partition syms).map SubstringFringeView.decode)=_
      rw [mode]
      simp [symbols,runLevel,List.map_map,Function.comp_def,SubstringFringeView.decode]
    have sizes : (resultRows a).length=a.job.rows.length := by simp [goalForm,nameForm,packedRows,powerItems]
    have fit : ∀v∈resultRows a,v.1<R ∧ v.2<R := by
      rw [goalForm];intro v hv
      obtain ⟨⟨x,n⟩,h,rfl⟩:=List.mem_map.mp hv
      have ⟨hx,nn⟩:=rowKeys a.job.ids h
      obtain ⟨p,hp,rfl⟩:=keyIn _ _ hx
      exact ⟨nn.trans_lt (len.trans bf),(good.2.2.2.2.2.2.2.2.2 _ hp).2.1⟩
    rw [nameForm] at raw
    have storage := rawSource a.job.w a.job.t (rows a.job.ids) raw
    exact ⟨sizes,copyLoop _ s src dst low (sizes ▸ bound) (sizes ▸ cap) fit (goalForm ▸ storage) r30 (sizes ▸ r29) r35⟩
