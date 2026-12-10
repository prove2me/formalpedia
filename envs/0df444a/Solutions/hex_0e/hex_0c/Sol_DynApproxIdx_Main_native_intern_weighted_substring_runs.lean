-- Prove2me | solution 1 for DynApproxIdx.Main.native_intern_weighted_substring_runs
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T15:17:42.813483+00:00
-- url     : https://prove2.me/submissions/4c5ac6e9-3301-483c-b65f-7963910e65d0

import Definitions.hex_c0.hex_ae.Def_DynApproxIdx_Main_NativeWeightedSubstringPass
import Theorems.hex_c6.hex_2a.Thm_DynApproxIdx_Main_native_weighted_substring_run_formation
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning
import Theorems.hex_c3.hex_e4.Thm_DynApproxIdx_Main_native_numeric_parse_formation
import Theorems.hex_11.hex_91.Thm_DynApproxIdx_Main_native_numeric_batch_intern
import Theorems.hex_20.hex_81.Thm_DynApproxIdx_Main_interned_numeric_recompression
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

namespace WeightedPassArena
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
end WeightedPassArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact WeightedPassArena.monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (WeightedPassArena.before _ p).2;omega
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

open NativeWeightedRunFormation NativeWeightedSubstringPass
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

private theorem idSmall (bs : List NativeWeightedRunFormation.Block) {B} (ok : ∀b∈bs,0<b.2 ∧ b.1<B) : ∀x∈expand bs,x<B := by
  intro x hx
  obtain ⟨b,hb,hx⟩:=List.mem_flatMap.mp hx
  exact List.eq_of_mem_replicate hx ▸ (ok b hb).2

private theorem packCount (rs : List Item) (t : Table) (good : valid t) : count (pack t rs).2≤count t+rs.length := by
  induction rs generalizing t with
  | nil => simp [pack]
  | cons a rs ih =>
    cases a with
    | keep i =>
      have := ih t good
      change count (pack t rs).2 ≤ _;simp only [List.length_cons];omega
    | make k =>
      obtain ⟨valid',_,_,_,pop,_⟩:=ordered_signature_name_interning t k good
      have := ih (intern t k).2 valid'
      change count (pack (intern t k).2 rs).2 ≤ _;simp only [List.length_cons];omega
private theorem regsLow {j : ℕ} (hj : 128 ≤ j) : j∉fillRegs := by
  simp [fillRegs,internRegs,spliceRegisters,splitRegisters,joinWorkRegs];omega
private theorem nativeRoom : weightedProgram.room :=
  ⟨native_weighted_substring_run_formation.2,⟨by decide,by decide⟩,native_numeric_batch_intern.2⟩
private theorem kernel : NaturalSpec := by
  refine ⟨?_,nativeRoom⟩
  intro R B top src last w bs t s before good
  obtain ⟨safe,bf,bigB,lenB,small,raw,ncap,lo,space,sep,cap,radix,free,b,c,d,e,old,input⟩:=before
  let rows:=runItems (expand bs)
  let N:=count t+bs.length
  change top+wordCharge N*bs.length<src at space
  have keys := (goodItems B .runs (fun _ => false) (expand bs) bigB lenB (idSmall bs small)).2
  have len : rows.length≤bs.length := lengthBound bs (fun z hz => (small z hz).1)
  obtain ⟨m,u,mt,act,ui,uo,_,size,records,uf⟩:=native_weighted_substring_run_formation.1 R src last w bs s (by omega) sep cap (lenB.trans bf) raw
    (fun z hz => ⟨(small z hz).1,((small z hz).2.trans bf)⟩) b c d e input
  change u.mem 59+6*rows.length=last at size
  let q:=u.mem 59
  have sq : src+3*bs.length≤q := by dsimp [q];omega
  have tSpace : top+wordCharge N*bs.length<q := by omega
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
  obtain ⟨n,words,z,nt,wt,fill,zi,zo,z6,z59,zr,zg,zdata,zf⟩:=native_numeric_batch_intern.1 R B top q w t rows v safe bf lo
    (by omega) (by omega) (by dsimp [N] at *;omega) good keys ((vf (by decide)).trans u1) ((vf (by decide)).trans u6) (vf (by decide)) v60 vr vrec
  have z61 : z.mem 61=q := (zf 61 (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans v61
  have rooms : work N bs.length=stepCharge N*bs.length+16*bs.length+3 := by simp [work,Nat.add_mul]
  have nbound : n ≤ stepCharge (count t+rows.length)*rows.length+1 := nt
  refine ⟨_,words,z,by change _≤work N bs.length;omega,wt.trans ws,.seq act (.seq hv fill),zi.trans ui,zo.trans uo,?_,zg,?_⟩
  · exact ⟨z6,z59.trans size,by rw [z61];exact size,zr,by rwa [z61]⟩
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

theorem solution : NaturalSpec ∧ PhysicalSpec := by
  refine ⟨kernel,?_⟩
  intro σ bits B top src last w bs t L ss P ω pc c cmd wide entry code before model rel widths rows N
  obtain ⟨n,words,d,nt,wt,act,di,do',after,_,frame⟩:=kernel.1 (cap σ) B top src last w bs t (observe c) before model.1
  obtain ⟨d6,d59,d61,root,fields⟩:=after
  have start : Matches (observe c) (view c) := ⟨fun _ _ => rfl,rfl,rfl⟩
  obtain ⟨m,mt,exit,aligned,inside,coins⟩:=native_command_link cmd kernel.2 σ bits wide (observe c) d n act P ω pc c entry code start
  let out:=run P ω c m
  have rg (i : ℕ) (h : i<64) : (out.mem i).toNat=d.mem i := aligned.mem i (Or.inl h)
  obtain ⟨⟨L',pre,valid',spelled,lim⟩,rawWidths⟩:=meaning t L ss model (expand bs) rel w widths (fun _ => false) ∅ .runs (by intro h;cases h)
  obtain ⟨_,_,bigB,lenB,small,_,_,lo,room,cap,_⟩:=before
  have nl : rows.length≤bs.length := lengthBound bs (fun z hz => (small z hz).1)
  have size := packCount rows t model.1
  have lengthEq : L'.length=count (pack t rows).2 := valid'.2.2.1
  have prevEq : L.length=count t := model.2.2.1
  change d.mem 61+6*rows.length=last at d61
  have low : 128 ≤ d.mem 61 := by omega
  have ptr:= rg 61 (by decide)
  refine ⟨m,words,L',mt.trans (Nat.mul_le_mul_left _ nt),wt,exit,?_,pre,valid',spelled,(by omega),rawWidths,aligned.input.trans di,aligned.output.trans do',?_,inside,coins⟩
  · refine ⟨(rg 6 (by decide)).trans d6,(rg 59 (by decide)).trans d59,?_,
      optTransport _ d (observe out) 50 50 root le_rfl (rg 50 (by decide)) (fun j hj _ => aligned.mem j (Or.inr hj)),?_⟩
    · change (out.mem 61).toNat+6*rows.length=last;rwa [ptr]
    · change wordsAt (observe out).mem ((out.mem 61).toNat) _;rw [ptr]
      exact arrChange fields (fun j hj _ => aligned.mem j (Or.inr (by omega)))
  · intro j ext nr ar fr
    apply BitVec.eq_of_toNat_eq
    exact (aligned.mem j ext).trans (frame j nr ar (by change j<(out.mem 61).toNat ∨ last≤j at fr;rwa [ptr] at fr))
