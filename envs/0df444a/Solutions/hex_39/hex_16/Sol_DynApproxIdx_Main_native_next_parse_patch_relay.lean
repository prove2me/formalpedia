-- Prove2me | solution 1 for DynApproxIdx.Main.native_next_parse_patch_relay
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:34:03.071293+00:00
-- url     : https://prove2.me/submissions/1a6b6e43-0c60-4b9e-9d4e-da35ecc2bdfc

import Definitions.hex_07.hex_bb.Def_DynApproxIdx_Main_NativePatchRelay

namespace RelaySequence
open DynApproxIdx.Main.MeasuredSequence
variable {α β : Type} {o : Ops α β}
private theorem cache {h : ℕ} {t : Tree α β} (ok : Good o h t) :
    t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count ∧ t.count ≤ 3^h := by
  induction ok with
  | leaf => simp [tip,DynApproxIdx.Main.MeasuredSequence.Tree.height,Tree.count,Tree.contents]
  | @two n a b va vb ia ib =>
    change a.height+1=n+1 ∧ a.count+b.count=(a.contents++b.contents).length ∧
      2^(n+1) ≤ a.count+b.count ∧ a.count+b.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
  | @three n a b c va vb vc ia ib ic =>
    change a.height+1=n+1 ∧ a.count+b.count+c.count=(a.contents++b.contents++c.contents).length ∧
      2^(n+1) ≤ a.count+b.count+c.count ∧ a.count+b.count+c.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
private theorem oriented_pair (o : Ops α β) (r : Bool) (a b : Tree α β) :
    oriented r (pairAt o r a b)=oriented r a++oriented r b := by cases r <;> simp [oriented,pairAt,pair,Tree.contents]
private theorem oriented_triple (o : Ops α β) (r : Bool) (a b c : Tree α β) :
    oriented r (tripleAt o r a b c)=oriented r a++oriented r b++oriented r c := by cases r <;> simp [oriented,tripleAt,triple,Tree.contents,List.append_assoc]
private theorem valid_pair (r : Bool) {h : ℕ} {a b : Tree α β} (x : Good o h a) (y : Good o h b) :
    Good o (h+1) (pairAt o r a b) := by cases r <;> first | exact .two x y | exact .two y x
private theorem valid_triple (r : Bool) {h : ℕ} {a b c : Tree α β} (x : Good o h a) (y : Good o h b) (z : Good o h c) :
    Good o (h+1) (tripleAt o r a b c) := by cases r <;> first | exact .three x y z | exact .three z y x

private theorem spine_ok (r : Bool) (gap height : ℕ) {t s : Tree α β}
    (ht : Good o (height+gap) t) (hs : Good o height s) :
    (spine o r gap t s).good o (height+gap) ∧ (spine o r gap t s).contents r=oriented r t++oriented r s := by
  induction gap generalizing t with
  | zero => exact ⟨⟨ht,hs⟩,rfl⟩
  | succ f ih =>
    cases ht with
    | two ha hb =>
      rename_i a b
      cases r
      · obtain ⟨g,e⟩ := ih hb
        cases eq : spine o false f b s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_pair false ha g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple false ha g.1 g.2,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++z) e
      · obtain ⟨g,e⟩ := ih ha
        cases eq : spine o true f a s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_pair true hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => b.contents.reverse++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple true hb g.1 g.2,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => b.contents.reverse++z) e
    | three ha hb hc =>
      rename_i a b c
      cases r
      · obtain ⟨g,e⟩ := ih hc
        cases eq : spine o false f c s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple false ha hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++b.contents++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨And.intro (valid_pair false ha hb) (valid_pair false g.1 g.2),?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++b.contents++z) e
      · obtain ⟨g,e⟩ := ih ha
        cases eq : spine o true f a s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple true hc hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => c.contents.reverse++b.contents.reverse++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨And.intro (valid_pair true hc hb) (valid_pair true g.1 g.2),?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => c.contents.reverse++b.contents.reverse++z) e
private theorem finish_ok (rev : Bool) (h : ℕ) (k : Pack α β) (g : k.good o h) :
    (∃ h', Good o h' (finish o rev k)) ∧ oriented rev (finish o rev k)=k.contents rev := by
  cases k with
  | one x => exact ⟨⟨h,g⟩,rfl⟩
  | two a b => exact ⟨⟨_,valid_pair rev g.1 g.2⟩,oriented_pair ..⟩
private theorem join_ok {a b : Tree α β} (ha : Good o a.height a) (hb : Good o b.height b) :
    Good o (join o a b).height (join o a b) ∧ (join o a b).contents=a.contents++b.contents := by
  unfold join
  split
  · rename_i h
    obtain ⟨g,e⟩ := spine_ok false (a.height-b.height) b.height (by rwa [show b.height+(a.height-b.height)=a.height by omega]) hb
    obtain ⟨⟨k,v⟩,f⟩ := finish_ok false _ _ g
    exact ⟨(cache v).1.symm ▸ v,f.trans e⟩
  · rename_i h
    obtain ⟨g,e⟩ := spine_ok true (b.height-a.height) a.height (by rwa [show a.height+(b.height-a.height)=b.height by omega]) ha
    obtain ⟨⟨k,v⟩,f⟩ := finish_ok true _ _ g
    have eq := congrArg List.reverse (f.trans e)
    exact ⟨(cache v).1.symm ▸ v,by simpa [oriented] using eq⟩
private theorem some_ok {h : ℕ} {a : Tree α β} (v : Good o h a) : Sound o (some a) := by
  intro t ht;rcases Option.mem_some_iff.mp ht with rfl;exact (cache v).1.symm ▸ v
private theorem no_tree : Sound o (none : Seq α β) := by simp [Sound]
private theorem cat_ok (a b : Seq α β) (ha : Sound o a) (hb : Sound o b) :
    Sound o (cat o a b) ∧ flatten (cat o a b)=flatten a++flatten b := by
  cases a with
  | none => exact ⟨hb,rfl⟩
  | some a =>
    cases b with
    | none => exact ⟨ha,by simp [cat,flatten]⟩
    | some b =>
      obtain ⟨g,e⟩ := join_ok (ha a rfl) (hb b rfl)
      exact ⟨some_ok g,by simp [cat,flatten,e]⟩
private theorem flat_some (x : Tree α β) : flatten (some x)=x.contents := by simp [flatten]
private theorem split_ok {h : ℕ} {t : Tree α β} (g : Good o h t) (n : ℕ) :
    let a := split o t n
    Sound o a.1 ∧ Sound o a.2 ∧ flatten a.1=t.contents.take n ∧ flatten a.2=t.contents.drop n := by
  induction g generalizing n with
  | leaf x =>
    cases n with
    | zero => exact ⟨no_tree,some_ok (.leaf x),rfl,by simp [split,flatten,tip,Tree.contents]⟩
    | succ n => exact ⟨some_ok (.leaf x),no_tree,by simp [split,flatten,tip,Tree.contents],by simp [split,flatten,tip,Tree.contents]⟩
  | @two h a b ga gb ia ib =>
    have la := (cache ga).2.1
    simp only [pair,split,Tree.contents]
    by_cases small : n ≤ a.count
    · simp only [small,ite_true]
      obtain ⟨x,y,l,r⟩ := ia n
      obtain ⟨ok,eq⟩ := cat_ok _ _ y (some_ok gb)
      have inside : n ≤ a.contents.length := by omega
      exact ⟨by simpa [small] using x,by simpa [small] using ok,
        by simpa [pair,Tree.contents,split,small,List.take_append_of_le_length inside] using l,
        by simpa [pair,Tree.contents,split,small,flat_some,List.drop_append,←la,Nat.sub_eq_zero_of_le small] using eq.trans (congrArg (·++flatten (some b)) r)⟩
    · simp only [small,ite_false]
      obtain ⟨x,y,l,r⟩ := ib (n-a.count)
      obtain ⟨ok,eq⟩ := cat_ok _ _ (some_ok ga) x
      have inside : a.contents.length ≤ n := by omega
      exact ⟨by simpa [small] using ok,by simpa [small] using y,
        by simpa [pair,Tree.contents,split,small,flat_some,List.take_append,la,List.take_of_length_le inside] using eq.trans (congrArg (flatten (some a)++·) l),
        by simpa [pair,Tree.contents,split,small,List.drop_append,la,List.drop_eq_nil_of_le inside] using r⟩
  | @three h a b c ga gb gc ia ib ic =>
    have la := (cache ga).2.1
    have lb := (cache gb).2.1
    simp only [triple,split,Tree.contents]
    by_cases left : n ≤ a.count
    · simp only [left,ite_true]
      obtain ⟨x,y,l,r⟩ := ia n
      obtain ⟨ok,eq⟩ := cat_ok _ _ y (some_ok (Good.two gb gc))
      have inside : n ≤ a.contents.length := by omega
      rw [List.append_assoc,List.take_append_of_le_length inside,List.drop_append,←la,Nat.sub_eq_zero_of_le left,List.drop_zero]
      exact ⟨x,ok,l,by simpa [flat_some,pair,Tree.contents,r] using eq⟩
    · have amax : a.contents.length ≤ n := by omega
      simp only [left,ite_false,List.append_assoc,List.take_append,List.drop_append,List.take_of_length_le amax,List.drop_eq_nil_of_le amax,List.nil_append,←la]
      by_cases mid : n ≤ a.count+b.count
      · simp only [mid,ite_true]
        obtain ⟨x,y,l,r⟩ := ib (n-a.count)
        obtain ⟨ok,eq⟩ := cat_ok _ _ (some_ok ga) x
        obtain ⟨ok',eq'⟩ := cat_ok _ _ y (some_ok gc)
        have bm : n-a.count ≤ b.contents.length := by omega
        exact ⟨ok,ok',by simpa [flat_some,l,List.take_of_length_le (le_rfl),List.take_append_of_le_length bm,List.take_of_length_le amax,←la,←lb,Nat.sub_eq_zero_of_le (by omega : n-a.count ≤ b.count)] using eq,
          by simpa [flat_some,r,←lb,Nat.sub_eq_zero_of_le (by omega : n-a.count ≤ b.count)] using eq'⟩
      · simp only [mid,ite_false]
        obtain ⟨x,y,l,r⟩ := ic (n-a.count-b.count)
        obtain ⟨ok,eq⟩ := cat_ok _ _ (some_ok (Good.two ga gb)) x
        have bm : b.contents.length ≤ n-a.count := by omega
        exact ⟨ok,y,by simpa [flat_some,pair,Tree.contents,l,List.take_of_length_le bm,List.append_assoc,←lb] using eq,
          by simpa [List.drop_eq_nil_of_le bm,←lb] using r⟩
private def Fits (z : Seq α β) (h : ℕ) := ∀ t∈z, t.height ≤ h
private theorem bounded_cat (a b : Seq α β) (h : ℕ) (av : Fits a h) (bv : Fits b h) :
    joinCost a b ≤ 1+h := by
  cases a with
  | none => simp [joinCost]
  | some a =>
    cases b with
    | none => simp [joinCost]
    | some b =>
      have aa := av a rfl
      have bb := bv b rfl
      simp only [joinCost];omega
private theorem small_tree (v : Seq α β) (h : ℕ) (ok : Sound o v) (size : (flatten v).length ≤ 3^h) :
    Fits v (2*h) := by
  intro t ht
  cases v with
  | none => contradiction
  | some node =>
    obtain rfl := Option.mem_some_iff.mp ht
    have facts := cache (ok node rfl)
    rw [flat_some] at size
    have lim : 3^h ≤ 2^(2*h) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (facts.2.2.1.trans (facts.2.1 ▸ size.trans lim))
private theorem parts_fit {n h : ℕ} {a : Tree α β} (ga : Good o h a) :
    Fits (split o a n).1 (2*h) ∧ Fits (split o a n).2 (2*h) := by
  have ⟨x,y,l,r⟩ := split_ok ga n
  have ca := cache ga
  exact ⟨small_tree _ h x (by rw [l,List.length_take];omega),small_tree _ h y (by rw [r,List.length_drop];omega)⟩
private theorem fits_single {h : ℕ} {a : Tree α β} (ga : Good o h a) : Fits (some a) (2*h+1) := by
  intro t ht;obtain rfl := Option.mem_some_iff.mp ht;have := (cache ga).1;omega
private theorem fits_pair {h : ℕ} {a b : Tree α β} (ga : Good o h a) (gb : Good o h b) : Fits (some (pair o a b)) (2*h+1) := by
  intro t ht;obtain rfl := Option.mem_some_iff.mp ht;have := (cache (Good.two ga gb)).1;omega
private theorem fits_succ {s : Seq α β} {h : ℕ} (f : Fits s h) : Fits s (h+1) :=
  fun t ht => Nat.le_succ_of_le (f t ht)
private theorem split_cost {h : ℕ} {t : Tree α β} (g : Good o h t) (n : ℕ) :
    splitCost o t n ≤ 4*(h+1)^2 := by
  induction g generalizing n with
  | leaf => simp [tip,splitCost]
  | @two h a b ga gb ia ib =>
    simp only [pair,splitCost]
    split
    · have co := bounded_cat _ _ _ (fits_succ (parts_fit (n:=n) ga).2) (fits_single gb)
      have := ia n;nlinarith
    · have co := bounded_cat _ _ _ (fits_single ga) (fits_succ (parts_fit (n:=n-a.count) gb).1)
      have := ib (n-a.count);nlinarith
  | @three h a b c ga gb gc ia ib ic =>
    simp only [triple,splitCost]
    split
    · have co := bounded_cat _ _ _ (fits_succ (parts_fit (n:=n) ga).2) (fits_pair gb gc)
      have := ia n;nlinarith
    · split
      · have ⟨x,y⟩ := parts_fit (n:=n-a.count) gb
        have co := bounded_cat _ _ _ (fits_single ga) (fits_succ x)
        have co' := bounded_cat _ _ _ (fits_succ y) (fits_single gc)
        have := ib (n-a.count);nlinarith
      · have co := bounded_cat _ _ _ (fits_pair ga gb) (fits_succ (parts_fit (n:=n-a.count-b.count) gc).1)
        have := ic (n-a.count-b.count);nlinarith
private theorem divide_ok (o : Ops α β) (xs : Seq α β) (ok : Sound o xs) (i : ℕ) :
    let a := divide o xs i
    Sound o a.1 ∧ Sound o a.2 ∧ flatten a.1=(flatten xs).take i ∧ flatten a.2=(flatten xs).drop i := by
  cases xs with
  | none => simp [divide,flatten,no_tree]
  | some x => simpa [divide,flat_some] using split_ok (ok x rfl) i
private theorem summary_ok (M : List α → β) (one : ∀ x,M [x]=o.single x)
    (add : ∀ a b,M (a++b)=o.combine (M a) (M b)) {h : ℕ} {t : Tree α β} (g : Good o h t) :
    t.measure=M t.contents := by
  induction g with
  | leaf x => exact (one x).symm
  | @two _ a b va vb ia ib => change o.combine a.measure b.measure=M (a.contents++b.contents);rw [add,ia,ib]
  | @three _ a b c va vb vc ia ib ic => change o.combine (o.combine a.measure b.measure) c.measure=M (a.contents++b.contents++c.contents);rw [add,add,ia,ib,ic]
theorem checked (α β : Type) (o : Ops α β) (M : List α → β) (one : ∀ x, M [x]=o.single x)
    (add : ∀ a b, M (a++b)=o.combine (M a) (M b)) :
    (∀ (xs repl : Seq α β) (i n : ℕ), Sound o xs → Sound o repl →
      Sound o (splice o xs i n repl) ∧
      flatten (splice o xs i n repl)=(flatten xs).take i++flatten repl++((flatten xs).drop i).drop n) ∧
    ∀ (h : ℕ) (t : Tree α β), Good o h t →
      t.measure=M t.contents ∧ t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count ∧ t.count ≤ 3^h ∧
      ∀ n, let z := split o t n
        Sound o z.1 ∧ Sound o z.2 ∧ flatten z.1=t.contents.take n ∧ flatten z.2=t.contents.drop n ∧
          splitCost o t n ≤ 4*(h+1)^2 := by
  constructor
  · intro xs repl i n ok okr
    obtain ⟨left,right,hl,hr⟩ := divide_ok o xs ok i
    obtain ⟨_,fin,_,hf⟩ := divide_ok o _ right n
    obtain ⟨joined,eq⟩ := cat_ok _ _ left okr
    obtain ⟨g,f⟩ := cat_ok _ _ joined fin
    exact ⟨g,by unfold splice;rw [f,eq,hl,hf,hr]⟩
  · intro h t g
    obtain ⟨eq,num,big,sm⟩ := cache g
    refine ⟨summary_ok M one add g,eq,num,big,sm,?_⟩
    intro n;obtain ⟨a,b,c,d⟩ := split_ok g n;exact ⟨a,b,c,d,split_cost g n⟩

end RelaySequence

namespace RelayNames
open DynApproxIdx.Main OrderedNameTable MeasuredSequence
private theorem inj : Function.Injective digits := by rintro x y e;cases x <;> cases y <;> simp_all [digits]
private theorem joins (a b : List Entry) : lastKey (a++b)=orderOps.combine (lastKey a) (lastKey b) := by
  cases h : b.getLast? <;> simp [lastKey,orderOps,List.getLast?_append,h]
private abbrev seqOK := RelaySequence.checked Entry Measure orderOps lastKey (fun _ => rfl) joins
private theorem facts {h : ℕ} {a : Node} (g : Good orderOps h a) :
    a.count=a.contents.length ∧ ∃ x∈a.contents, a.measure=some (digits x.1) ∧
      ∀ (sorted : a.contents.Pairwise (fun i j => digits i.1 < digits j.1)), ∀ z∈a.contents,digits z.1 ≤ digits x.1 := by
  obtain ⟨eq,_,num,lb,_⟩ := seqOK.2 h a g
  have pos : 0 < 2^h := by positivity
  have ne : a.contents≠[] := by intro nil;simp [nil] at num;omega
  let x := a.contents.getLast ne
  refine ⟨num,x,List.getLast_mem ne,by simp [eq,lastKey,List.getLast?_eq_getLast ne,x],?_⟩
  intro sorted z mem
  have form := List.dropLast_append_getLast ne
  change a.contents.dropLast++[x]=a.contents at form
  rw [←form] at sorted mem
  rcases List.mem_append.mp mem with l|r
  · exact le_of_lt ((List.pairwise_append.mp sorted).2.2 z l x (by simp))
  · simpa using List.mem_singleton.mp r ▸ (le_refl (digits z.1))
private def Below (k : Key) (xs : List Entry) := ∀ x∈xs,digits x.1 < digits k
private def Above (k : Key) (xs : List Entry) := ∀ x∈xs,digits k < digits x.1
private structure Location (k : Key) (xs : List Entry) (r : Result) : Prop where
  cuts : ∃ a b : List Entry, xs=a++b ∧ r.rank=a.length ∧ Below k a ∧ (∀ x∈b,digits k ≤ digits x.1)
  hits : ∀ n, r.found=some n ↔ (k,n)∈xs
private theorem small_side (k : Key) (a : Node) {h : ℕ} (g : Good orderOps h a)
    (sorted : a.contents.Pairwise (fun i j => digits i.1 < digits j.1)) (cmp : ¬digits k ≤ a.measure.getD []) :
    Below k a.contents := by
  obtain ⟨_,x,_,e,m⟩ := facts g
  rw [e] at cmp
  exact fun z hz => lt_of_le_of_lt (m sorted z hz) (lt_of_not_ge cmp)
private theorem large_side (k : Key) (a : Node) (b : List Entry) {h : ℕ} (g : Good orderOps h a)
    (cross : ∀ x∈a.contents,∀ y∈b,digits x.1 < digits y.1) (cmp : digits k ≤ a.measure.getD []) :
    Above k b := by
  obtain ⟨_,x,hx,e,_⟩ := facts g
  rw [e] at cmp
  exact fun z hz => lt_of_le_of_lt cmp (cross x hx z hz)
private theorem keep_left {k : Key} {a b : List Entry} {r : Result} (z : Location k a r) (above : Above k b) :
    Location k (a++b) (shift 0 r) := by
  obtain ⟨⟨p,s,eq,num,lo,hi⟩,hits⟩ := z
  refine ⟨⟨p,s++b,by simp [eq],by simpa [shift] using num,lo,?_⟩,?_⟩
  · intro x hx;exact (List.mem_append.mp hx).elim (hi x) (fun u => (above x u).le)
  · intro n;change r.found=some n ↔ _
    rw [hits,List.mem_append];simp [show (k,n)∉b by intro inb;exact lt_irrefl _ (above _ inb)]
private theorem keep_right {k : Key} {a b : List Entry} {r : Result} (below : Below k a) (z : Location k b r) :
    Location k (a++b) (shift a.length r) := by
  obtain ⟨⟨p,s,eq,num,lo,hi⟩,hits⟩ := z
  refine ⟨⟨a++p,s,by simp [eq],by simp [shift,num],?_,hi⟩,?_⟩
  · intro x hx;exact (List.mem_append.mp hx).elim (below x) (lo x)
  · intro n;change r.found=some n ↔ _
    rw [hits,List.mem_append];simp [show (k,n)∉a by intro ina;exact lt_irrefl _ (below _ ina)]
private theorem search_ok (k : Key) {h : ℕ} {t : Node} (g : Good orderOps h t)
    (sorted : t.contents.Pairwise (fun i j => digits i.1 < digits j.1)) :
    Location k t.contents (search k t) ∧ (search k t).visits=h+1 := by
  induction g with
  | leaf e =>
    obtain ⟨x,n⟩ := e
    by_cases sm : digits x < digits k
    · have ne : x≠k := by rintro rfl;exact lt_irrefl _ sm
      simp only [tip,Tree.contents,search,sm,ite_true]
      exact ⟨⟨⟨[(x,n)],[],by simp,rfl,by simpa [Below] using sm,by simp⟩,by simp [Ne.symm ne]⟩,trivial⟩
    · simp only [tip,Tree.contents,search,sm,ite_false]
      refine ⟨⟨⟨[],[(x,n)],rfl,rfl,by simp [Below],by simpa using le_of_not_gt sm⟩,?_⟩,trivial⟩
      by_cases e : x=k
      · subst x;simp [eq_comm]
      · simp [e,Ne.symm e]
  | @two h a b ga gb ia ib =>
    change (a.contents++b.contents).Pairwise _ at sorted
    obtain ⟨sa,sb,ab⟩ := List.pairwise_append.mp sorted
    have ⟨va,ca⟩ := ia sa
    have ⟨vb,cb⟩ := ib sb
    have size := (facts ga).1
    by_cases test : digits k ≤ a.measure.getD []
    · exact ⟨by simpa [pair,search,test,Tree.contents] using keep_left va (large_side k a _ ga ab test),
        by simp [pair,search,test,shift,ca];omega⟩
    · exact ⟨by simpa [pair,search,test,Tree.contents,size] using keep_right (small_side k a ga sa test) vb,
        by simp [pair,search,test,shift,cb];omega⟩
  | @three h a b c ga gb gc ia ib ic =>
    change ((a.contents++b.contents)++c.contents).Pairwise _ at sorted
    obtain ⟨sab,sc,bc⟩ := List.pairwise_append.mp sorted
    obtain ⟨sa,sb,ab⟩ := List.pairwise_append.mp sab
    obtain ⟨va,ca⟩ := ia sa
    obtain ⟨vb,cb⟩ := ib sb
    obtain ⟨vc,cc⟩ := ic sc
    have size := (facts ga).1
    have size' := (facts gb).1
    by_cases ta : digits k ≤ a.measure.getD []
    · have above : Above k (b.contents++c.contents) := large_side k a _ ga (fun x hx y hy =>
        (List.mem_append.mp hy).elim (ab x hx y) (bc x (List.mem_append_left _ hx) y)) ta
      exact ⟨by simpa [triple,search,ta,Tree.contents,List.append_assoc] using keep_left va above,
        by simp [triple,search,ta,shift,ca];omega⟩
    · have lower := small_side k a ga sa ta
      by_cases tb : digits k ≤ b.measure.getD []
      · have upper := large_side k b c.contents gb (fun x hx => bc x (List.mem_append_right _ hx)) tb
        have loc := keep_right lower (keep_left vb upper)
        have eq : Location k (a.contents++(b.contents++c.contents)) (shift a.contents.length (search k b)) :=
          ⟨by simpa [shift] using loc.cuts,loc.hits⟩
        exact ⟨by simpa [triple,search,ta,tb,Tree.contents,List.append_assoc,size] using eq,
          by simp [triple,search,ta,tb,shift,cb];omega⟩
      · have lowb := small_side k b gb sb tb
        have lower2 : Below k (a.contents++b.contents) := fun x hx => (List.mem_append.mp hx).elim (lower x) (lowb x)
        exact ⟨by simpa [triple,search,ta,tb,Tree.contents,size,size'] using keep_right lower2 vc,
          by simp [triple,search,ta,tb,shift,cc];omega⟩
private theorem population (t : Table) (ok : Sound orderOps t) : count t=(flatten t).length := by
  cases t with
  | none => rfl
  | some t => simpa [count,flatten] using (facts (ok t rfl)).1
private theorem known (t : Table) (k : Key) (ok : valid t) :
    Location k (flatten t) (lookup k t) ∧ (lookup k t).visits ≤ 1+Nat.log 2 (count t) := by
  cases t with
  | none => exact ⟨⟨⟨[],[],rfl,rfl,by simp [Below],by simp⟩,by simp [lookup,flatten]⟩,by simp [lookup,count]⟩
  | some t =>
    have g := ok.1 t rfl
    have sort := ok.2.1
    change (flatten (some t)).Pairwise _ at sort
    have ⟨e,c⟩ := search_ok k g (by simpa [flatten] using sort)
    have h := (seqOK.2 _ _ g).2.2.2.1
    have pos : 0 < t.count := lt_of_lt_of_le (by positivity) h
    have height : t.height ≤ Nat.log 2 t.count := (Nat.le_log_iff_pow_le (by decide) pos.ne').mpr h
    exact ⟨by simpa [flatten,lookup] using e,by simp [lookup,count,c];omega⟩
private theorem unique (xs : List Entry) (sort : xs.Pairwise (fun i j => digits i.1 < digits j.1))
    (k : Key) (a b : ℕ) (ma : (k,a) ∈ xs) (mb : (k,b) ∈ xs) : a=b := by
  induction xs with
  | nil => simp at ma
  | cons x xs ih =>
    obtain ⟨head,ss⟩ := List.pairwise_cons.mp sort
    rcases List.mem_cons.mp ma with ha|tailA
    · rcases List.mem_cons.mp mb with hb|tailB
      · exact (Prod.mk.inj (ha.trans hb.symm)).2
      · subst x;exact False.elim (lt_irrefl (digits k) (head (k,b) tailB))
    · rcases List.mem_cons.mp mb with hb|tailB
      · subst x;exact False.elim (lt_irrefl (digits k) (head (k,a) tailA))
      · exact ih ss tailA tailB
theorem checked (t : Table) (k : Key) (ok : valid t) :
    let z := intern t k
    valid z.2 ∧ (k,z.1)∈flatten z.2 ∧
    (∀ e : Entry, e∈flatten z.2 ↔ e∈flatten t ∨ e=(k,z.1)) ∧
    (∀ n, (k,n)∈flatten t → z.1=n ∧ z.2=t) ∧
    count z.2 ≤ count t+1 ∧ (lookup k t).visits ≤ 1+Nat.log 2 (count t) := by
  intro z
  obtain ⟨loc,visits⟩ := known t k ok
  have ⟨⟨a,b,eq,rank,lo,hi⟩,hits⟩ := loc
  cases e : (lookup k t).found with
  | some n =>
    have ex := (hits n).mp e
    have res : z=(n,t) := by simp [z,intern,e]
    rw [res]
    exact ⟨ok,ex,fun x => ⟨Or.inl,fun h => h.elim id (fun u => u ▸ ex)⟩,
      fun j hj => ⟨unique _ ok.2.1 k n j ex hj,rfl⟩,by simp,visits⟩
  | none =>
    let n := count t
    let x : Entry := (k,n)
    let u := splice orderOps t (lookup k t).rank 0 (some (tip orderOps x))
    have state : z=(n,u) := by simp [z,intern,e,n,u,x]
    rw [state]
    have newok : Sound orderOps (some (tip orderOps x)) := by intro p hx;obtain rfl := Option.mem_some_iff.mp hx;exact Good.leaf _
    obtain ⟨su,form⟩ := seqOK.1 t _ (lookup k t).rank 0 ok.1 newok
    have data : flatten u=a++x::b := by
      rw [eq,rank,List.take_left,List.drop_left,List.drop_zero] at form
      simpa only [u,rank,flatten,Option.toList_some,
        List.flatMap_cons,tip,Tree.contents,List.flatMap_nil,List.append_nil,List.append_assoc,List.singleton_append] using form
    have abs (j : ℕ) : (k,j)∉flatten t := by intro h;have := (hits j).mpr h;rw [e] at this;contradiction
    have strict (p : Entry) (hp : p∈b) : digits k < digits p.1 := by
      apply lt_of_le_of_ne (hi p hp)
      intro he
      have g := inj he
      apply abs p.2
      rw [eq];exact List.mem_append_right _ (by simpa [g] using hp)
    have sort := ok.2.1
    change (flatten t).Pairwise _ at sort
    rw [eq] at sort
    obtain ⟨sa,sb,ab⟩ := List.pairwise_append.mp sort
    have ordered : sorted u := by
      change (flatten u).Pairwise _;rw [data]
      apply List.pairwise_append.mpr
      refine ⟨sa,List.pairwise_cons.mpr ⟨strict,sb⟩,?_⟩
      intro q hq y hy;rcases List.mem_cons.mp hy with rfl|hb
      · exact lo q hq
      · exact ab q hq y hb
    have pop : count u=n+1 := by
      rw [population _ su,data];dsimp [n];rw [population _ ok.1,eq];simp;omega
    have names : (Names u).Perm (List.range (count u)) := by
      have old := ok.2.2
      unfold Names at old ⊢
      rw [eq,List.map_append] at old
      rw [pop,List.range_succ,data,List.map_append,List.map_cons]
      have move : (a.map Prod.snd++n::b.map Prod.snd).Perm ((a.map Prod.snd++b.map Prod.snd)++[n]) := by
        simpa [List.append_assoc] using List.Perm.append_left (a.map Prod.snd) (List.perm_append_comm (l₁:=[n]) (l₂:=b.map Prod.snd))
      exact move.trans (old.append_right [n])
    refine ⟨⟨su,ordered,names⟩,by rw [data];simp [x],?_,fun j h => False.elim (abs j h),by rw [pop],visits⟩
    intro q;rw [eq,data];simp [x,or_assoc,or_left_comm,or_comm]

end RelayNames

open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeReplacementTree NativeInternedParsePass NativePatchRelay RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence
open RangeTree.RAM.Expr (reg)
private def Value (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s : NatState) (r : ℕ) {x : ℕ} (small : r<64) (is : s.mem r=x) (ok : x<R) : Value R s (reg r) x :=
  ⟨is,Or.inl small,is ▸ ok⟩
private theorem lit {R x} (s : NatState) (small : x<R) : Value R s (.lit x) x := ⟨rfl,small⟩
private theorem minus {R s e f x y} (a : Value R s e x) (b : Value R s f y) : Value R s (e-f) (x-y) :=
  ⟨by change e.eval s.mem-f.eval s.mem=x-y;rw [a.1,b.1],a.2,b.2⟩
private theorem vc {R} (s : NatState) (r off p v : ℕ) (sr : r<64) (pr : s.mem r=p)
    (lo : 128 ≤ p) (cap : p+off<R) (val : s.mem (p+off)=v) (small : v<R) : Value R s (cell r off) v := by
  refine ⟨by change s.mem (s.mem r+off)=v;rwa [pr],⟨(vr s r sr pr (by omega)).2,by change off<R;omega⟩,Or.inr ?_,?_⟩
  · change 128 ≤ s.mem r+off;omega
  · change s.mem (s.mem r+off)<R;rw [pr,val];exact small
private theorem setV {R s e v} (r : ℕ) (ok : Value R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←ok.1];exact .set ok.2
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

private theorem putTriple {R p dst id w bit} (s : NatState) (small : dst<64) (lo : 128 ≤ p) (cap : p+3<R) (ptr : s.mem dst=p)
    (idmem : s.mem 55=id) (wm : s.mem 15=w) (bm : s.mem 16=bit) (fi : id<R) (fw : w<R) (fb : bit<R) :
    ∃ d : NatState,BEval R (tripleAt dst) s 3 d ∧ d.input=s.input ∧ d.output=s.output ∧ wordsAt d.mem p [id,w,bit] ∧
      ∀j,j<p ∨ p+3 ≤ j → d.mem j=s.mem j := by
  let es : List Expr:=[reg 55,reg 15,reg 16]
  have ok : ∀e∈es,SafeRead p s.mem e ∧ e.small R s.mem := by
    intro e h;simp only [es,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl
    · exact ⟨by change 55<p;omega,(vr s 55 (by decide) idmem fi).2⟩
    · exact ⟨by change 15<p;omega,(vr s 15 (by decide) wm fw).2⟩
    · exact ⟨by change 16<p;omega,(vr s 16 (by decide) bm fb).2⟩
  obtain ⟨d,tr,di,do',df⟩:=emit_run R p dst 0 es s small ptr lo (by change p+0+3<R;omega) ok
  have vals : es.map (Expr.eval s.mem)=[id,w,bit] := by simp [es,Expr.eval,idmem,wm,bm]
  simp only [Nat.add_zero,vals] at df
  refine ⟨d,tr,di,do',?_,?_⟩
  · intro j hj;rw [df,extend,if_pos (by omega),show p+j-p=j by omega,List.getElem?_eq_getElem hj,getElem!_pos [id,w,bit] j hj];rfl
  · intro j outside;rw [df];rcases outside with h|h
    · simp [extend,show ¬p ≤ j by omega]
    · simp [extend,show p ≤ j by omega,List.getElem?_eq_none (by change 3 ≤ j-p;omega : [id,w,bit].length ≤ j-p)]
private theorem rowLength (w : ℕ→ℕ) (r : Row) : (rowWords w r).length=6 := by
  obtain ⟨i,id⟩:=r;cases i with | keep x=>rfl | make k=>cases k <;> rfl
private theorem fields {w m p} (r : Row) (atRow : wordsAt m p (rowWords w r)) : m (p+5)=r.2 ∧ m (p+4)=span w r := by
  have atI (i : ℕ) (h : i<6) := atRow i (by rwa [rowLength])
  obtain ⟨x,id⟩:=r;cases x with
  | keep _=>exact ⟨atI 5 (by decide),atI 4 (by decide)⟩
  | make k=>cases k <;> exact ⟨atI 5 (by decide),atI 4 (by decide)⟩
private theorem sepAt {a n b k x y} (s : sep a n b k) (lo : a ≤ x) (hi : x<a+n) (low : b ≤ y) (high : y<b+k) : x≠y := by unfold sep at s;omega
private theorem sepLeft {a n b k y} (s : sep a n b k) (low : b ≤ y) (high : y<b+k) : y<a ∨ a+n ≤ y := by unfold sep at s;omega
private theorem sepRight {a n b k x} (s : sep a n b k) (lo : a ≤ x) (hi : x<a+n) : x<b ∨ b+k ≤ x := by unfold sep at s;omega
private theorem suffixLayout {R src dst wb sb n N} (s : Layout R src dst wb sb (n+1) N) : Layout R (src+6) (dst+3) wb sb n N := by
  rcases s with ⟨sl,dl,wl,bl,sh,dh,wh,bh,io,iw,ow,ob,xb⟩
  unfold sep at io iw ow ob
  exact ⟨by omega,by omega,wl,bl,by omega,by omega,wh,bh,by unfold sep;omega,by unfold sep;omega,
    by unfold sep;omega,by unfold sep;omega,xb⟩
private theorem roomReg (n : ℕ) (lo : 128 ≤ n) : n∉NativePatchRelay.regs := by simp [NativePatchRelay.regs];omega
private theorem bufLength (w : ℕ→ℕ) (rs : List Row) : (buffer w rs).length=6*rs.length := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>change (rowWords w r++buffer w rs).length=_;rw [List.length_append,rowLength,ih,List.length_cons];omega
private theorem srcLength (w : ℕ→ℕ) (side : ℕ→Bool) (rs : List ℕ) : (source w side rs).length=3*rs.length := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>change (triple w side r++source w side rs).length=_;rw [List.length_append,ih,List.length_cons];change 3+_=3*_;omega
private theorem stepRun {R src dst wb sb n N} (s : NatState) (w width : ℕ→ℕ) (side : ℕ→Bool) (r : Row)
    (layout : Layout R src dst wb sb (n+1) N) (idFit : r.2<N) (meaning : span w r=width r.2) (fit : width r.2<R)
    (bitOK : s.mem (sb+r.2)=bit side r.2) (row : wordsAt s.mem src (rowWords w r))
    (s46 : s.mem 46=sb) (s47 : s.mem 47=wb) (s57 : s.mem 57=dst) (s59 : s.mem 59=src) :
    ∃ d : NatState,BEval R NativePatchRelay.relay s 9 d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 59=src+6 ∧ d.mem 57=dst+3 ∧
      wordsAt d.mem dst (triple width side r.2) ∧ d.mem (wb+r.2)=width r.2 ∧
      ∀j,j∉NativePatchRelay.regs → (j<dst ∨ dst+3 ≤ j) → j≠wb+r.2 → d.mem j=s.mem j := by
  obtain ⟨sl,dl,wl,bl,sh,dh,wh,bh,_,_,ow,_,_⟩:=layout
  obtain ⟨id,raw⟩:=fields r row
  let t:=s.put 55 r.2
  let u:=t.put 15 (width r.2)
  let v:=u.put 16 (bit side r.2)
  let z:=v.put (wb+r.2) (width r.2)
  have t59 : t.mem 59=src := by simp [t,NatState.put,s59]
  have tRaw : t.mem (src+4)=width r.2 := by change Function.update s.mem 55 r.2 (src+4)=_;rw [Function.update_of_ne (by omega : src+4≠55),raw,meaning]
  have u46 : u.mem 46=sb := by simp [u,t,NatState.put,s46]
  have u55 : u.mem 55=r.2 := by simp [u,t,NatState.put]
  have uBit : u.mem (sb+r.2)=bit side r.2 := by simpa [u,t,NatState.put,Function.update_of_ne (by omega : sb+r.2≠55),Function.update_of_ne (by omega : sb+r.2≠15)] using bitOK
  have bitBound : bit side r.2<R := by unfold bit;split <;> omega
  have one:=setV 55 (vc (R:=R) s 59 5 src r.2 (by decide) s59 sl (by omega) id (by omega))
  have two:=setV 15 (vc (R:=R) t 59 4 src (width r.2) (by decide) t59 sl (by omega) tRaw fit)
  have readBit : Value R u (.load (slot 46)) (bit side r.2) := by
    refine ⟨by change u.mem (u.mem 46+u.mem 55)=_;rwa [u46,u55],⟨(vr u 46 (by decide) u46 (by omega : sb<R)).2,(vr u 55 (by decide) u55 (by omega : r.2<R)).2⟩,Or.inr ?_,?_⟩
    · change 128 ≤ u.mem 46+u.mem 55;omega
    · change u.mem (u.mem 46+u.mem 55)<R;rw [u46,u55,uBit];exact bitBound
  have three:=setV 16 readBit
  have v47 : v.mem 47=wb := by simp [v,u,t,NatState.put,s47]
  have v55 : v.mem 55=r.2 := by simp [v,NatState.put,u55]
  have v15 : v.mem 15=width r.2 := by simp [v,u,NatState.put]
  have location : (slot 47).eval v.mem=wb+r.2 := by change v.mem 47+v.mem 55=_;rw [v47,v55]
  have four : BEval R (.store (slot 47) (reg 15)) v 1 z := by
    change BEval _ _ _ _ (v.put (wb+r.2) (width r.2));rw [←location,←v15]
    exact .store ⟨(vr v 47 (by decide) v47 (by omega : wb<R)).2,(vr v 55 (by decide) v55 (by omega : r.2<R)).2⟩ (Or.inr (by rw [location];omega)) (vr v 15 (by decide) v15 fit).2
  have zv {j : ℕ} (away : j≠wb+r.2) : z.mem j=v.mem j := by simp [z,NatState.put,Function.update_of_ne away]
  have pre (j : ℕ) (a : j≠15) (b : j≠16) (c : j≠55) (d : j≠wb+r.2) : z.mem j=s.mem j := by rw [zv d];simp [v,u,t,NatState.put,Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c]
  obtain ⟨f,five,fi,fo,triple,frame⟩:=putTriple (id:=r.2) (w:=width r.2) (bit:=bit side r.2) z (by decide : 57<64) dl (by omega) ((pre 57 (by decide) (by decide) (by decide) (by omega)).trans s57)
    ((zv (by omega : 55≠wb+r.2)).trans v55) ((zv (by omega : 15≠wb+r.2)).trans v15) ((zv (by omega : 16≠wb+r.2)).trans (by simp [v,NatState.put])) (by omega) fit bitBound
  let g:=f.put 59 (src+6)
  let d:=g.put 57 (dst+3)
  have dr (j : ℕ) (a : j≠59) (b : j≠57) : d.mem j=f.mem j := by simp [d,g,NatState.put,Function.update_of_ne a,Function.update_of_ne b]
  have f59 : f.mem 59=src := (frame 59 (Or.inl (by omega))).trans ((pre 59 (by decide) (by decide) (by decide) (by omega)).trans s59)
  have f57 : f.mem 57=dst := (frame 57 (Or.inl (by omega))).trans ((pre 57 (by decide) (by decide) (by decide) (by omega)).trans s57)
  have g57 : g.mem 57=dst := by simp [g,NatState.put,f57]
  have six : BEval R (.set 59 (reg 59+6)) f 1 g := by apply setV;exact ⟨by change f.mem 59+6=src+6;rw [f59],(vr f 59 (by decide) f59 (by omega : src<R)).2,(lit f (by omega : 6<R)).2⟩
  have seven : BEval R (.set 57 (reg 57+3)) g 1 d := by apply setV;exact ⟨by change g.mem 57+3=dst+3;rw [g57],(vr g 57 (by decide) g57 (by omega : dst<R)).2,(lit g (by omega : 3<R)).2⟩
  have outside : wb+r.2<dst ∨ dst+3 ≤ wb+r.2 := by have:=sepLeft ow (by omega : wb ≤ wb+r.2) (by omega : wb+r.2<wb+N);omega
  refine ⟨d,.seq one (.seq two (.seq three (.seq four (.seq five (.seq six seven))))),fi,fo,by simp [d,g,NatState.put],by simp [d,NatState.put],?_,?_,?_⟩
  · exact arrChange triple (fun j lo _=>dr j (by omega) (by omega))
  · exact (dr _ (by omega) (by omega)).trans ((frame _ outside).trans (by simp [z,NatState.put]))
  · intro j nr rng addr;simp [NativePatchRelay.regs] at nr;exact (dr _ (by omega) (by omega)).trans ((frame _ rng).trans (pre _ (by omega) (by omega) (by omega) addr))
private theorem loopRun {R} (w width : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) (src dst wb sb N : ℕ) (s : NatState)
    (layout : Layout R src dst wb sb rs.length N) (ready : ∀r∈rs,r.2<N ∧ span w r=width r.2 ∧ width r.2<R)
    (bits : bitPlane sb side s.mem rs) (rows : wordsAt s.mem src (buffer w rs))
    (s46 : s.mem 46=sb) (s47 : s.mem 47=wb) (s57 : s.mem 57=dst) (s59 : s.mem 59=src) (s60 : s.mem 60=src+6*rs.length) :
    ∃ d : NatState,BEval R NativePatchRelay.loop s (10*rs.length+1) d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 57=dst+3*rs.length ∧ d.mem 59=src+6*rs.length ∧ wordsAt d.mem dst (source width side (ids rs)) ∧
      (∀id∈ids rs,d.mem (wb+id)=width id) ∧ Kept wb dst rs s d := by
  induction rs generalizing src dst s with
  | nil=>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at s60 ⊢
    have cap:=layout.sourceHi
    refine ⟨s,.stop ⟨(vr s 59 (by decide) s59 (by simpa using cap)).2,(vr s 60 (by decide) s60 (by simpa using cap)).2⟩
      (by change s.mem 60 ≤ s.mem 59;omega),rfl,rfl,s57,s59,?_,?_,fun _ _ _ _=>rfl⟩
    · intro i h;change i<0 at h;omega
    · simp [ids]
  | cons r rs ih=>
    have stepLayout : Layout R src dst wb sb (rs.length+1) N := layout
    have wl:=layout.widthLo
    have bl:=layout.bitsLo
    have dl:=layout.targetLo
    have sl:=layout.sourceLo
    have cap:=layout.sourceHi
    simp only [List.length_cons] at cap s60 ⊢
    obtain ⟨head,tailRows⟩:=arrCat.mp (show wordsAt s.mem src (rowWords w r++buffer w rs) from rows)
    rw [rowLength] at tailRows
    obtain ⟨idFit,meaning,fits⟩:=ready r (by simp)
    obtain ⟨u,act,ui,uo,u59,u57,token,widthCell,fr⟩:=stepRun s w width side r stepLayout idFit meaning fits (bits r (by simp)) head s46 s47 s57 s59
    have keepReg (j : ℕ) (small : j<64) (nr : j∉NativePatchRelay.regs) :=fr j nr (Or.inl (by omega)) (by omega)
    have readyTail (a : Row) (ha : a∈rs) := ready a (by simp [ha])
    have bitTail : bitPlane sb side u.mem rs := by
      intro a ha
      have capA:=(readyTail _ ha).1
      have range:=sepLeft stepLayout.outputBits (by omega : sb ≤ sb+a.2) (by omega : sb+a.2<sb+N)
      exact (fr _ (roomReg _ (by omega)) (by omega) ((sepAt stepLayout.widthBits (by omega : wb ≤ wb+r.2) (by omega) (by omega : sb ≤ sb+a.2) (by omega)).symm)).trans (bits a (by simp [ha]))
    have newRows : wordsAt u.mem (src+6) (buffer w rs) :=arrChange tailRows (fun j low high=>by
      rw [bufLength] at high
      have outside:=sepRight stepLayout.inputOutput (by omega : src ≤ j) (by omega)
      have ne:=sepAt stepLayout.inputWidth (by omega : src ≤ j) (by omega) (by omega : wb ≤ wb+r.2) (by omega)
      exact fr j (roomReg _ (by omega)) (by omega) ne)
    obtain ⟨d,tr,di,do',d57,d59,written,plane,frame⟩:=ih (src+6) (dst+3) u (suffixLayout stepLayout) readyTail bitTail newRows
      ((keepReg 46 (by decide) (by decide)).trans s46) ((keepReg 47 (by decide) (by decide)).trans s47) u57 u59
      ((keepReg 60 (by decide) (by decide)).trans (by omega))
    have val := vr s 59 (by decide) s59 (by omega : src<R)
    have last:=vr s 60 (by decide) s60 cap
    have sum : 10*(rs.length+1)+1=1+9+(10*rs.length+1) := by omega
    have run : BEval R NativePatchRelay.loop s (10*(rs.length+1)+1) d := by
      rw [sum];exact .more ⟨val.2,last.2⟩ (by rw [val.1,last.1];omega) act tr
    have dec (i : ℕ) (h : i∈ids rs) : i<N := by
      obtain ⟨a,ha,e⟩:=List.mem_map.mp h;rw [←e];exact (readyTail a ha).1
    have tokenD := arrChange token (fun j low high=>by
      change j<dst+[r.2,width r.2,(if side r.2 then 1 else 0)].length at high
      simp only [List.length_cons,List.length_nil] at high
      apply frame j (roomReg _ (by omega)) (Or.inl high)
      intro id hi;have found:=dec id hi;exact sepAt stepLayout.outputWidth low (by omega) (by omega) (by omega))
    refine ⟨d,run,di.trans ui,do'.trans uo,by omega,by omega,?_,?_,?_⟩
    · change wordsAt d.mem dst (triple width side r.2++source width side (ids rs))
      exact arrCat.mpr ⟨tokenD,written⟩
    · intro id mem;change id∈r.2::ids rs at mem
      rcases List.mem_cons.mp mem with eq|old
      · subst id;by_cases seen : r.2∈ids rs
        · exact plane _ seen
        · have outside:=sepLeft stepLayout.outputWidth (by omega : wb ≤ wb+r.2) (by omega : wb+r.2<wb+N)
          exact (frame (wb+r.2) (roomReg _ (by omega)) (by omega) (fun k hk eq=>seen ((by omega : k=r.2) ▸ hk))).trans widthCell
      · exact plane _ old
    · intro j nr rng outside
      simp only [List.length_cons] at rng
      have here : j≠wb+r.2 := outside _ (by simp [ids])
      have rest (i : ℕ) (hi : i∈ids rs) : j≠wb+i := outside i (List.mem_cons_of_mem _ hi)
      exact (frame j nr (by omega) rest).trans (fr _ nr (by omega) here)
private theorem machine : NativePatchRelaySpec := by
  constructor
  · intro R src dst wb sb N w width side rs s layout ready bits rows s46 s47 s58 s60 s61
    let a:=s.put 59 src
    let b:=a.put 57 dst
    have low:=layout.sourceLo
    have dl:=layout.targetLo
    have wl:=layout.widthLo
    have bl:=layout.bitsLo
    have ca:=layout.sourceHi
    have cb:=layout.targetHi
    have keep {j : ℕ} (a59 : j≠59) (a57 : j≠57) : b.mem j=s.mem j := by simp [b,a,NatState.put,Function.update_of_ne a59,Function.update_of_ne a57]
    have newBits : bitPlane sb side b.mem rs := by intro r hr;exact (keep (by omega) (by omega)).trans (bits _ hr)
    have newRows:=arrChange rows (fun j lo _=>keep (by omega) (by omega))
    have as58 : a.mem 58=dst := by simp [a,NatState.put,s58]
    obtain ⟨d,run,di,do',d57,d59,output,updated,f⟩:=loopRun w width side rs src dst wb sb N b layout ready newBits newRows
      ((keep (by decide) (by decide)).trans s46) ((keep (by decide) (by decide)).trans s47) (by simp [b,NatState.put]) (by simp [b,a,NatState.put]) ((keep (by decide) (by decide)).trans s60)
    have d58 := (f 58 (by decide) (Or.inl (by omega)) (fun _ _=>by omega)).trans ((keep (by decide) (by decide)).trans s58)
    have tr : BEval R NativePatchRelay.program s (1+(1+(10*rs.length+1))) d := .seq (setV 59 (vr s 61 (by decide) s61 (by omega))) (.seq (setV 57 (vr a 58 (by decide) as58 (by omega))) run)
    exact ⟨d,by simpa only [show 1+(1+(10*rs.length+1))=10*rs.length+3 by omega] using tr,di,do',d57,d58,d59,output,updated,
      fun j nr range addr=>(f _ nr range addr).trans (keep (by simp [NativePatchRelay.regs] at nr;omega) (by simp [NativePatchRelay.regs] at nr;omega))⟩
  · dsimp [NativePatchRelay.program,NativePatchRelay.loop,NativePatchRelay.relay,NativePatchRelay.tripleAt,slot,emitFields,cell,pointer,Cmd.room,Expr.need];(repeat' apply And.intro) <;> decide
private theorem namesOf (t : Table) (rs : List Item) : ids (namedRows t rs)=(pack t rs).1 ∧ (namedRows t rs).length=rs.length := by
  induction rs generalizing t with
  | nil=>exact ⟨rfl,rfl⟩
  | cons a rs ih=>obtain ⟨eq,len⟩:=ih (NumericParsePass.put t a).2;exact ⟨congrArg ((NumericParsePass.put t a).1 :: ·) eq,congrArg Nat.succ len⟩
private theorem bufNamed (w : ℕ→ℕ) (t : Table) (rs : List Item) : buffer w (namedRows t rs)=named w t rs := by
  induction rs generalizing t with
  | nil=>rfl
  | cons a rs ih=>exact congrArg (filled w a (NumericParsePass.put t a).1 ++ ·) (ih (NumericParsePass.put t a).2)
private theorem newId (t : Table) (x : Item) (good : valid t) :
    let out:=NumericParsePass.put t x
    valid out.2 ∧ ∀ i,count t ≤ i → i<count out.2 → i=out.1 := by
  cases x with
  | keep id=>exact ⟨good,fun i lo hi=>by change i<count t at hi;omega⟩
  | make k=>
    obtain ⟨ok,_,_,_,cap,_⟩:=RelayNames.checked t k good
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
private theorem matchRows {L : List ParseSymbol} (w : ℕ→ℕ) (t : Table) (rows : List Item) (symbols : List ParseSymbol)
    (names : spells L (pack t rows).1 symbols) (widths : spans w rows symbols) :
    ∀r∈namedRows t rows, ∃z∈symbols,L[r.2]?=some z ∧ span w r=z.spell.length := by
  induction rows generalizing t symbols with
  | nil=>intro r h;cases h
  | cons a rs ih=>
    cases widths with
    | cons hwidth more=>
      change List.Forall₂ _ ((NumericParsePass.put t a).1::(pack (NumericParsePass.put t a).2 rs).1) _ at names
      cases names with
      | cons hname next=>
        intro r hr
        change r∈(a,(NumericParsePass.put t a).1)::namedRows (NumericParsePass.put t a).2 rs at hr
        rcases List.mem_cons.mp hr with rfl|old
        · exact ⟨_,List.mem_cons_self,hname,hwidth⟩
        · obtain ⟨z,hz,ok,raw⟩:=ih _ _ next more r old;exact ⟨z,List.mem_cons_of_mem _ hz,ok,raw⟩
private theorem vocab : NativeVocabularyRelaySpec := by
  intro R src dst wb sb w side t rows L L' symbols s
  dsimp only
  intro m0 pre m1 names spans' layout fits before bits buf s46 s47 s58 s60 s61
  let rs:=namedRows t rows
  obtain ⟨namesEq,len⟩:=namesOf t rows
  have actual:=matchRows w t rows symbols names spans'
  have eligible (r : Row) (hr : r∈rs) : r.2<L'.length ∧ span w r=spelling L' r.2 ∧ spelling L' r.2<R := by
    obtain ⟨z,hz,id,raw⟩:=actual _ hr
    exact ⟨(List.getElem?_eq_some_iff.mp id).choose,by simpa [spelling,id] using raw,by simpa [spelling,id] using fits z hz⟩
  have bp : bitPlane sb side s.mem rs := by
    intro r hr;exact bits r.2 (namesEq ▸ (List.mem_map.mpr ⟨r,hr,rfl⟩ : r.2∈ids rs))
  obtain ⟨d,tr,di,do',d57,d58,d59,middle,installed,frame⟩:=machine.1 R src dst wb sb L'.length w (spelling L') side rs s (by simpa only [rs,len] using layout)
    eligible bp (by simpa only [rs,bufNamed] using buf) s46 s47 s58 (by simpa only [rs,len] using s60) s61
  have allWidths : widthPlane wb d.mem L' := by
    intro id z hit
    have bound:=(List.getElem?_eq_some_iff.mp hit).choose
    by_cases seen : id∈(pack t rows).1
    · have h:=installed id (namesEq.symm ▸ seen);simpa [spelling,hit] using h
    · have notNew : id<count t := by
        by_contra! newer
        exact seen (coverage t rows m0.1 id newer (m1.2.2.1 ▸ bound))
      have old : id<L.length := by rw [m0.2.2.1];exact notNew
      have belongs : L[id]?=some z := by obtain ⟨more,rfl⟩:=pre;exact (List.getElem?_append_left old).symm.trans hit
      have range:=sepLeft layout.outputWidth (by omega : wb ≤ wb+id) (by omega : wb+id<wb+L'.length)
      have initial:=layout.widthLo
      have unchanged:=frame (wb+id) (roomReg _ (by omega)) (by simpa only [rs,len] using range) (fun k hk eq=>seen ((by omega : k=id) ▸ (namesEq ▸ hk)))
      exact unchanged.trans (before _ _ belongs)
  exact ⟨d,by simpa only [rs,len] using tr,di,do',by simpa only [rs,len] using d57,d58,by simpa only [rs,len] using d59,by simpa only [rs,namesEq] using middle,allWidths,frame⟩

theorem solution : NativePatchRelaySpec ∧ NativeVocabularyRelaySpec := by
  exact ⟨machine,vocab⟩
