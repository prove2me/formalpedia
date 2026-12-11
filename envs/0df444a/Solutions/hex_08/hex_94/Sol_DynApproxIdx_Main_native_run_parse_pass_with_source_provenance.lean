-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_parse_pass_with_source_provenance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:34:08.772635+00:00
-- url     : https://prove2.me/submissions/2f04fd3e-3596-4a2d-9784-cee59f9e89ea

import Definitions.hex_fc.hex_10.Def_DynApproxIdx_Main_NativeInternedPassProvenance
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_bd.hex_3d.Thm_DynApproxIdx_Main_native_intern_numeric_batch_with_source_provenance
import Theorems.hex_c3.hex_e4.Thm_DynApproxIdx_Main_native_numeric_parse_formation
import Theorems.hex_11.hex_91.Thm_DynApproxIdx_Main_native_numeric_batch_intern
import Theorems.hex_20.hex_81.Thm_DynApproxIdx_Main_interned_numeric_recompression
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureProvenance (optional roots)
open DynApproxIdx.Main.NativeInternedPassProvenance (Origin)
set_option maxHeartbeats 3200000

namespace ProvenancePassArena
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
end ProvenancePassArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact ProvenancePassArena.monotonePlaced _ p le heap
private theorem sameRoots {B R bound : ℕ} (t : Table) (s d : NatState) (r q : ℕ)
    (heap : optionPlaced B R bound s r t) (ptr : d.mem q=s.mem r)
    (same : ∀j,128 ≤ j → j < bound → d.mem j=s.mem j) : optional d q t=optional s r t := by
  apply (native_transport_signature_reachable_records.2.2 B R bound B bound r q s d t heap le_rfl le_rfl ptr ?_).2
  intro j hj i hi
  have limits : 128 ≤ j ∧ j+13 ≤ bound := by
    cases t with
    | none=>exact (Finset.notMem_empty _ hj).elim
    | some x=>exact native_transport_signature_reachable_records.2.1 B R bound (s.mem r) s.mem (encode x) heap j hj
  exact same _ (by omega) (by omega)

private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (ProvenancePassArena.before _ p).2;omega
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
private theorem run_items (L : List ParseSymbol) (nd : L.Nodup) (ids : List ℕ) (ss : List ParseSymbol) (rel : spells L ids ss) :
    List.Forall₂ (fun a s => target L a=some s) (runItems ids) (runLevel ss) := by
  have g := rows_ok L nd rel
  unfold runItems runLevel
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply g.imp
  intro r s h
  simp [target,decode,h.1,h.2]
private theorem half_items (L : List ParseSymbol) (side : ℕ → Bool) (S : Finset ParseSymbol)
    (test : ∀ i x,L[i]?=some x → (side i=true ↔ x∈S)) (ids : List ℕ) (ss : List ParseSymbol) (g : spells L ids ss) :
    List.Forall₂ (fun a s => target L a=some s) (halfItems side ids) (halfLevel S ss) := by
  induction ids using halfItems.induct side generalizing ss with
  | case1 => cases g;exact .nil
  | case2 x =>
    cases g with
    | cons hi t => cases t;exact .cons hi .nil
  | case3 i j rest pass ih =>
    cases g with
    | cons a t => cases t with
      | cons b t =>
        have yes : side i=true ∧ side j=false := by simpa using pass
        have use := (test _ _ a).mp yes.1
        have no : _ ∉ S := fun h => by have := (test _ _ b).mpr h;rw [yes.2] at this;contradiction
        simp only [halfItems,pass,ite_true,halfLevel,use,no,not_false_eq_true,and_self]
        exact .cons (by simp [target,decode,a,b]) (ih _ t)
  | case4 i j rest fail ih =>
    cases g with
    | cons a t =>
      cases t with
      | cons b t =>
        rename_i y tailS
        rename_i x
        have no : ¬(x∈S ∧ y∉S) := by
          intro h
          have pi := (test _ _ a).mpr h.1
          have pj : side j=false := by cases e : side j <;> simp_all only [Bool.true_eq_false];exact h.2 ((test _ _ b).mp e)
          exact fail (by simp [pi,pj])
        simp only [halfItems,fail,ite_false,halfLevel,no]
        exact .cons a (ih _ (.cons b t))
private theorem rows_length (ids : List ℕ) : (rows ids).length ≤ ids.length := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    cases hr : rows xs with
    | nil => simp [rows,hr]
    | cons rr rs =>
      obtain ⟨y,n⟩ := rr
      rw [hr] at ih
      simp only [rows,hr]
      split <;> simp only [List.length_cons] at * <;> omega
private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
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

private theorem goodItems (B : ℕ) (mode : Pass) (side : ℕ→Bool) (xs : List ℕ) (big : 2<B) (len : xs.length<B)
    (small : ∀j∈xs,j<B) : (items mode side xs).length≤xs.length ∧ ∀x∈items mode side xs,ready B x := by
  cases mode with
  | runs =>
    refine ⟨by simpa [items,runItems] using rows_length xs,?_⟩
    intro x h
    obtain ⟨⟨y,n⟩,mem,rfl⟩:=List.mem_map.mp (show x∈(rows xs).map (fun r => Item.make (.power r.1 r.2)) from h)
    have ok:=rowKeys xs mem
    exact ⟨by change 1<B;omega,small y ok.1,by change n<B;omega⟩
  | pairs =>
    refine ⟨half_length side xs,?_⟩
    change ∀x∈halfItems side xs,ready B x
    clear len
    induction xs using halfItems.induct side with
    | case1 => simp [halfItems]
    | case2 x => simpa [halfItems,ready] using (small x (by simp))
    | case3 x y xs hit ih =>
      rw [halfItems,if_pos hit];intro e mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ⟨big,small x (by simp),small y (by simp)⟩
      · exact ih (fun z hz => small z (by simp [hz])) e rest
    | case4 x y xs no ih =>
      rw [halfItems,if_neg no];intro e mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact small x (by simp)
      · exact ih (fun z hz => small z (List.mem_cons_of_mem _ hz)) e rest

private theorem spanOf (L : List ParseSymbol) (width : ℕ→ℕ) (widths : ∀ i a,L[i]?=some a → width i=a.spell.length)
    (x : Item) (sym : ParseSymbol) (g : target L x=some sym) : (descriptor width x)[4]! = sym.spell.length := by
  cases x with
  | keep i => exact widths i sym g
  | make k =>
    cases k with
    | letter i =>
      change some (ParseSymbol.letter i)=some sym at g;obtain rfl:=Option.some.inj g;rfl
    | power i n =>
      cases h : L[i]? with
      | none => simp [target,decode,h] at g
      | some a =>
        simp only [target,decode,h,Option.map_some,Option.some.injEq] at g
        subst sym;change n*width i=(List.replicate n a.spell).flatten.length
        simp [widths i a h,List.length_flatten]
    | pair i j =>
      cases a : L[i]? <;> cases b : L[j]? <;> simp [target,decode,a,b] at g
      subst sym;simp [descriptor,ParseSymbol.spell,widths i _ a,widths j _ b]

private theorem charges {n m} (h : n ≤ m) : wordCharge n≤wordCharge m ∧ stepCharge n ≤ stepCharge m := by
  have lg : logBound n≤logBound m := Nat.add_le_add_right (Nat.log_mono_right (show n+2 ≤ m+2 by omega) : Nat.log 2 (n+2)≤_) 1
  have sq:=Nat.pow_le_pow_left lg 2;unfold wordCharge stepCharge;omega
private theorem regsLow {j : ℕ} (hj : 128 ≤ j) : j∉fillRegs := by
  simp [fillRegs,internRegs,spliceRegisters,splitRegisters,joinWorkRegs];omega
private theorem nativeRoom (mode : Pass) : (NativeInternedParsePass.program mode).room :=
  ⟨native_numeric_parse_formation.2 mode,⟨by decide,by decide⟩,native_numeric_batch_intern.2⟩
private theorem kernel : NativeInternedPassProvenance.Pure := by
  refine ⟨?_,nativeRoom⟩
  intro R B top src last w side mode xs t s before good
  obtain ⟨safe,bf,bigB,lenB,small,raw,ncap,lo,space,sep,cap,radix,free,b,c,d,e,old,input⟩:=before
  let rows:=items mode side xs
  let N:=count t+xs.length
  change top+wordCharge N*xs.length<src at space
  have ⟨len,keys⟩:=goodItems B mode side xs bigB lenB small
  change rows.length≤xs.length at len
  obtain ⟨m,u,mt,act,ui,uo,_,size,records,uf⟩:=native_numeric_parse_formation.1 mode R src last w side xs s (by omega) sep cap raw
    (fun x hx => (small x hx).trans bf) b c d e input
  change u.mem 59+6*rows.length=last at size
  let q:=u.mem 59
  have sq : src+3*xs.length≤q := by dsimp [q];omega
  have tSpace : top+wordCharge N*xs.length<q := by omega
  have u1 := (uf 1 (by decide) (by decide) (Or.inl (by dsimp [q] at sq;omega))).trans radix
  have u6 := (uf 6 (by decide) (by decide) (Or.inl (by dsimp [q] at sq;omega))).trans free
  have u60 := (uf 60 (by decide) (by decide) (Or.inl (by dsimp [q] at sq;omega))).trans e
  let v:=u.put 61 q
  have vf {j : ℕ} (hj : j≠61) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne hj]
  have v61 : v.mem 61=q := by simp [v,NatState.put]
  have hv : BEval R (.set 61 (reg 59)) u 1 v := .set ⟨Or.inl (by decide),by omega⟩
  have vr : optionPlaced B R top v 50 t := optTransport _ s v 50 50 old le_rfl
    ((vf (by decide)).trans (uf 50 (by decide) (by decide) (Or.inl (by dsimp [q] at sq;omega))))
    (fun j hj lt => (vf (by omega)).trans (uf j (by omega) (by omega) (Or.inl (by dsimp [q] at sq;omega))))
  have vrec := arrChange (p:=q) records (m':=v.mem) (fun j hj _ => vf (by omega))
  have ch:=charges (show count t+rows.length≤N by dsimp [N];omega)
  have ws := Nat.mul_le_mul ch.1 len
  have ts := Nat.mul_le_mul ch.2 len
  have v60 : v.mem 60=q+6*rows.length := (vf (by decide)).trans (u60.trans size.symm)
  obtain ⟨n,words,z,nt,wt,fill,zi,zo,z6,z59,zr,zg,zdata,origins,zf⟩:=native_intern_numeric_batch_with_source_provenance.1 R B top q w t rows v safe bf lo
    (by omega) (by omega) (by dsimp [N] at *;omega) good keys ((vf (by decide)).trans u1) ((vf (by decide)).trans u6) (vf (by decide)) v60 vr vrec
  have z61 : z.mem 61=q := (zf 61 (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans v61
  have rooms : work N xs.length=stepCharge N*xs.length+16*xs.length+3 := by simp [work,Nat.add_mul]
  have nbound : n ≤ stepCharge (count t+rows.length)*rows.length+1 := nt
  refine ⟨_,words,z,by change _≤work N xs.length;omega,wt.trans ws,.seq act (.seq hv fill),zi.trans ui,zo.trans uo,?_,zg,?_,?_⟩
  · exact ⟨z6,z59.trans size,by rw [z61];exact size,zr,by rwa [z61]⟩
  · intro j reach earlier
    have oldRoots : optional v 50 t=optional s 50 t := sameRoots t s v 50 50 old
      ((vf (by decide)).trans (uf 50 (by decide) (by decide) (Or.inl (by dsimp [q] at sq;omega))))
      (fun j hj lt=>(vf (by omega)).trans (uf j (by omega) (by omega) (Or.inl (by dsimp [q] at sq;omega))))
    exact oldRoots ▸ origins j reach earlier
  · intro j nr range outside;rw [z61] at outside
    have ns : j≠57 ∧ j≠61 ∧ j∉fillRegs := by simpa [registers] using nr
    have n59 : j≠59 := by intro eq;subst j;exact ns.2.2 (by decide)
    exact (zf j ns.2.2 range (by omega)).trans ((vf ns.2.1).trans (uf j ns.1 n59 outside))
private theorem meaning (t : Table) (L ss : List ParseSymbol) (model : models t L) (xs : List ℕ) (rel : spells L xs ss)
    (w : ℕ→ℕ) (widths : ∀ i a,L[i]?=some a → w i=a.spell.length) (side : ℕ→Bool) (S : Finset ParseSymbol)
    (mode : Pass) (test : mode=Pass.pairs → ∀ i a,L[i]?=some a → (side i=true ↔ a∈S)) :
    let rs:=items mode side xs
    (∃ L', L <+: L' ∧ models (pack t rs).2 L' ∧ spells L' (pack t rs).1 (symbols mode S ss) ∧ L'.length≤L.length+xs.length) ∧
    spans w rs (symbols mode S ss) := by
  have num:=interned_numeric_recompression t L model xs ss rel
  cases mode with
  | runs =>
    refine ⟨num.1,?_⟩
    exact (run_items L model.2.1 xs ss rel).imp (fun {x a} h => spanOf L w widths x a h)
  | pairs =>
    refine ⟨num.2 side S (test rfl),?_⟩
    exact (half_items L side S (test rfl) xs ss rel).imp (fun {x a} h => spanOf L w widths x a h)

open DynBrooks

theorem solution : NativeInternedPassProvenance.Pure ∧ NativeInternedPassProvenance.Spec := by
  refine ⟨kernel,?_⟩
  intro σ bits B top src last w side mode xs t L ss S P ω pc c cmd wide entry code before model rel widths test rows N
  obtain ⟨n,words,d,nt,wt,act,di,do',after,_,origins,frame⟩:=kernel.1 (cap σ) B top src last w side mode xs t (observe c) before model.1
  obtain ⟨d6,d59,d61,root,fields⟩:=after
  have start : Matches (observe c) (view c) := ⟨fun _ _ => rfl,rfl,rfl⟩
  obtain ⟨m,mt,exit,aligned,inside,coins⟩:=native_command_link cmd (kernel.2 mode) σ bits wide (observe c) d n act P ω pc c entry code start
  let out:=run P ω c m
  have rg (i : ℕ) (h : i<64) : (out.mem i).toNat=d.mem i := aligned.mem i (Or.inl h)
  obtain ⟨⟨L',pre,valid',spelled,lim⟩,rawWidths⟩:=meaning t L ss model xs rel w widths side S mode test
  obtain ⟨_,_,bigB,lenB,small,_,_,lo,room,cap,_⟩:=before
  have ⟨nl,_⟩:=goodItems B mode side xs bigB lenB small
  have low : 128 ≤ d.mem 61 := by omega
  have ptr:= rg 61 (by decide)
  refine ⟨m,words,L',mt.trans (Nat.mul_le_mul_left _ nt),wt,exit,?_,pre,valid',spelled,lim,rawWidths,?_,aligned.input.trans di,aligned.output.trans do',?_,inside,coins⟩
  · refine ⟨(rg 6 (by decide)).trans d6,(rg 59 (by decide)).trans d59,?_,
      optTransport _ d (observe out) 50 50 root le_rfl (rg 50 (by decide)) (fun j hj _ => aligned.mem j (Or.inr hj)),?_⟩
    · change (out.mem 61).toNat+6*rows.length=last;rwa [ptr]
    · change wordsAt (observe out).mem ((out.mem 61).toNat) _;rw [ptr]
      exact arrChange fields (fun j hj _ => aligned.mem j (Or.inr (by omega)))
  · have eq := sameRoots (pack t rows).2 d (observe out) 50 50 root (rg 50 (by decide))
      (fun j hj _=>aligned.mem j (.inr hj))
    intro j reach earlier
    exact origins j (eq ▸ reach) earlier
  · intro j ext nr ar fr
    apply BitVec.eq_of_toNat_eq
    exact (aligned.mem j ext).trans (frame j nr ar (by change j<(out.mem 61).toNat ∨ last≤j at fr;rwa [ptr] at fr))
