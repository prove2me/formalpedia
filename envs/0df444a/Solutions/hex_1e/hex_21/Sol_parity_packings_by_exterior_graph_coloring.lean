-- Prove2me | solution 1 for parity_packings_by_exterior_graph_coloring
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:40:28.357309+00:00
-- url     : https://prove2.me/submissions/2a2298ec-7327-420b-ad91-052d397220b9

import Definitions.hex_30.hex_e7.Def_B66P0102
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace P0102

private theorem bits (b : ZMod 2) : b=0 ∨ b=1 := by
  have val := b.val_lt
  have h : b.val=0 ∨ b.val=1 := by omega
  rcases h with h|h
  · exact Or.inl ((ZMod.val_eq_zero b).mp h)
  · exact Or.inr (by rw [←ZMod.natCast_zmod_val b,h]; rfl)

private theorem bitCancel (b : ZMod 2) : b+b=0 := by
  rcases bits b with rfl|rfl
  · exact zero_add _
  · decide

private theorem colorCancel {m : ℕ} (x : Color m) : x+x=0 := by
  funext j
  exact bitCancel (x j)

private theorem flipTwice {m : ℕ} (i : Color m) (x : Word m) : flip i (flip i x)=x := by
  funext j
  change x j+(Pi.single i 1 : Word m) j+(Pi.single i 1 : Word m) j=x j
  rw [add_assoc,bitCancel,add_zero]

private theorem flipComm {m : ℕ} (i j : Color m) (x : Word m) :
    flip i (flip j x)=flip j (flip i x) := by
  unfold flip
  abel

private theorem parityFlip {m : ℕ} (i : Color m) (x : Word m) :
    parity (flip i x)=parity x+1 := by
  simp [parity,flip,Pi.add_apply,Finset.sum_add_distrib]

private theorem syndromeFlip {m : ℕ} (i : Color m) (x : Word m) :
    syndrome (flip i x)=syndrome x+i := by
  funext j
  simp [syndrome,flip,Pi.add_apply,add_mul,Finset.sum_add_distrib,Pi.single_apply,ite_mul]

private theorem bitSum (a b : ZMod 2) : a+b=if a≠b then 1 else 0 := by
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;> decide

private theorem bitFlip (a b : ZMod 2) (h : a≠b) : a+1=b := by
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl
  all_goals first | contradiction | decide

private theorem evenHamming {m : ℕ} (x y : Word m) (h : parity x=parity y) :
    Even (hamming x y) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  have E : (hamming x y : ZMod 2)=parity x+parity y := by
    unfold hamming parity
    rw [←Finset.sum_add_distrib]
    simp_rw [bitSum]
    rw [←Finset.sum_filter]
    simp
  rw [E,h,bitCancel]

private theorem fromDiff {m : ℕ} {x y : Word m} {i j : Color m} (ij : i≠j)
    (h : (Finset.univ.filter fun k => x k≠y k)={i,j}) : flip i (flip j x)=y := by
  have diff (k : Color m) : x k≠y k ↔ k=i ∨ k=j := by
    have e := congrArg (fun s : Finset (Color m) => k∈s) h
    simpa using e
  funext k
  by_cases ki : k=i
  · subst k
    simp [flip,Pi.add_apply,Pi.single_apply,ij,bitFlip _ _ ((diff i).2 (Or.inl rfl))]
  by_cases kj : k=j
  · subst k
    simp [flip,Pi.add_apply,Pi.single_apply,ki,bitFlip _ _ ((diff j).2 (Or.inr rfl))]
  have e : x k=y k := by by_contra ne; exact ((diff k).1 ne).elim ki kj
  simp [flip,Pi.add_apply,Pi.single_apply,ki,kj,e]

private theorem doubleDiff {m : ℕ} (x : Word m) {i j : Color m} (ij : i≠j) :
    hamming x (flip i (flip j x))=2 := by
  have e : (Finset.univ.filter fun k => x k≠(flip i (flip j x)) k)={i,j} := by
    ext k
    have ne : ∀ a : ZMod 2, a≠a+1 := by
      intro a
      rcases bits a with rfl|rfl <;> decide
    by_cases ki : k=i
    · subst k
      simp [flip,Pi.add_apply,Pi.single_apply,ij,ne]
    by_cases kj : k=j
    · subst k
      simp [flip,Pi.add_apply,Pi.single_apply,ki,ne]
    simp [flip,Pi.add_apply,Pi.single_apply,ki,kj]
  unfold hamming
  rw [e,Finset.card_insert_of_notMem (by simpa using ij),Finset.card_singleton]

private theorem distanceModel {V : Type*} {m : ℕ} (edge : V→V→Prop) (e : V→ZMod 2)
    (f : V→Finset (Word m)) : packed edge e f ↔ packedByDistance edge e f := by
  constructor
  · intro F
    refine ⟨F.1,?_,F.2.2⟩
    intro v x hx y hy xy
    by_contra h
    have pos : 0<hamming x y := by
      obtain ⟨i,hi⟩ : ∃ i, x i≠y i := by
        by_contra p
        push Not at p
        exact xy (funext p)
      exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have ev := evenHamming x y ((F.1 v x hx).trans (F.1 v y hy).symm)
    obtain ⟨k,hk⟩ := ev
    have two : hamming x y=2 := by omega
    obtain ⟨i,j,ij,diff⟩ := Finset.card_eq_two.mp two
    exact F.2.1 v x hx i j ij ((fromDiff ij diff).symm ▸ hy)
  · intro F
    refine ⟨F.1,?_,F.2.2⟩
    intro v x hx i j ij hy
    have d := doubleDiff x ij
    have ne : x≠flip i (flip j x) := by
      intro ee
      rw [←ee] at d
      simp [hamming] at d
    have := F.2.1 v x hx _ hy ne
    omega

private theorem colors (m : ℕ) : Fintype.card (Color m)=2^m := by
  simp [Fintype.card_fun,ZMod.card]

private theorem words (m : ℕ) : Fintype.card (Word m)=2^(2^m) := by
  rw [Fintype.card_fun,ZMod.card,colors]

private noncomputable def half (m : ℕ) (e : ZMod 2) : Finset (Word m) :=
  Finset.univ.filter fun x => parity x=e

private theorem halfMem {m : ℕ} {e : ZMod 2} {x : Word m} :
    x∈half m e ↔ parity x=e := by simp [half]

private noncomputable def block (m : ℕ) (e : ZMod 2) (c : Color m) : Finset (Word m) :=
  (half m e).filter fun x => syndrome x=c

private theorem blockMem {m : ℕ} {e : ZMod 2} {c : Color m} {x : Word m} :
    x∈block m e c ↔ parity x=e ∧ syndrome x=c := by simp [block,halfMem]

private theorem equalHalves (m : ℕ) : (half m 0).card=(half m 1).card := by
  apply Finset.card_bij' (fun x _ => flip 0 x) (fun x _ => flip 0 x)
  · intro x hx
    rw [halfMem,parityFlip,halfMem.mp hx,zero_add]
  · intro x hx
    rw [halfMem,parityFlip,halfMem.mp hx,bitCancel]
  · intro x _; exact flipTwice _ x
  · intro x _; exact flipTwice _ x

private theorem halfCard (m : ℕ) (e : ZMod 2) : (half m e).card=2^((2^m)-1) := by
  classical
  have eq : (Finset.univ : Finset (ZMod 2))={0,1} := by
    ext b
    simpa only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff] using bits b
  have S := Finset.card_eq_sum_card_fiberwise
    (s:=(Finset.univ : Finset (Word m))) (f:=parity) (t:=(Finset.univ : Finset (ZMod 2)))
    (fun _ _ => Finset.mem_univ _)
  change (Finset.univ : Finset (Word m)).card=∑ i,(half m i).card at S
  rw [Finset.card_univ,words,eq,Finset.sum_insert (by decide),Finset.sum_singleton,←equalHalves] at S
  have q : 0<(2:ℕ)^m := pow_pos (by decide) _
  have P : (2:ℕ)^((2:ℕ)^m)=2^((2:ℕ)^m-1)*2 := by
    calc _ = (2:ℕ)^((2:ℕ)^m-1+1) := congrArg (fun z : ℕ => (2:ℕ)^z) (by omega)
         _ = _ := pow_succ _ _
  rw [P] at S
  rcases bits e with rfl|rfl
  · omega
  · rw [←equalHalves]; omega

private theorem blockEqual {m : ℕ} (e : ZMod 2) (a b : Color m) :
    (block m e a).card=(block m e b).card := by
  let T (x : Word m) := flip 0 (flip (a+b) x)
  have Tpar (x : Word m) : parity (T x)=parity x := by
    simp only [T,parityFlip,add_assoc,bitCancel,add_zero]
  have Tsyn (x : Word m) : syndrome (T x)=syndrome x+(a+b) := by simp [T,syndromeFlip]
  have Tinvol (x : Word m) : T (T x)=x := by
    unfold T
    rw [flipComm (a+b) 0,flipTwice,flipTwice]
  apply Finset.card_bij' (fun x _ => T x) (fun x _ => T x)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := blockMem.mp hx
    exact blockMem.mpr ⟨(Tpar x).trans h₁,by rw [Tsyn,h₂,←add_assoc,colorCancel,zero_add]⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := blockMem.mp hx
    exact blockMem.mpr ⟨(Tpar x).trans h₁,by rw [Tsyn,h₂,add_comm a b,←add_assoc,colorCancel,zero_add]⟩
  · intro x _; exact Tinvol x
  · intro x _; exact Tinvol x

private theorem halfCapacity (m : ℕ) (e : ZMod 2) (c : Color m) :
    (half m e).card=2^m*(block m e c).card := by
  classical
  have S := Finset.card_eq_sum_card_fiberwise
    (s:=half m e) (f:=syndrome) (t:=(Finset.univ : Finset (Color m)))
    (fun _ _ => Finset.mem_univ _)
  change (half m e).card=∑ i,(block m e i).card at S
  rw [S]
  simp only [blockEqual e _ c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,colors]
  norm_cast

private theorem blockCard (m : ℕ) (e : ZMod 2) (c : Color m) : (block m e c).card=capacity m := by
  unfold capacity
  rw [←halfCard m e,halfCapacity m e c]
  exact (Nat.mul_div_cancel_left _ (pow_pos (by decide) _)).symm

private def center {m : ℕ} (e : ZMod 2) (y : Word m) : Word m :=
  if e=1 then y else flip 0 y

private theorem centerTwice {m : ℕ} (e : ZMod 2) (y : Word m) : center e (center e y)=y := by
  by_cases h : e=1 <;> simp [center,h,flipTwice]

private theorem centerZero {m : ℕ} (e : ZMod 2) (x : Word m) (h : parity x=e) (i : Color m) :
    parity (center e (flip i x))=0 := by
  have ne : (0:ZMod 2)≠1 := by decide
  rcases bits e with rfl|rfl <;> simp [center,parityFlip,h,ne,bitCancel]

private noncomputable def chosen {V : Type*} [Fintype V] {m : ℕ} (e : V→ZMod 2)
    (f : V→Finset (Word m)) (y : Word m) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ i : Color m, flip i (center (e v) y)∈f v)

private theorem chosenMem {V : Type*} [Fintype V] {m : ℕ} (e : V→ZMod 2)
    (f : V→Finset (Word m)) (y : Word m) (v : V) :
    v∈chosen e f y ↔ ∃ i : Color m, flip i (center (e v) y)∈f v := by
  simp [chosen]

private theorem chosenColor {V : Type*} [Fintype V] {m : ℕ}
    (edge : V→V→Prop) (e : V→ZMod 2) (same : ∀ u v, edge u v → e u=e v)
    (f : V→Finset (Word m)) (hp : packed edge e f) (y : Word m) :
    colorable m edge (chosen e f y) := by
  classical
  let c (v : V) : Color m := if h : v∈chosen e f y
    then Classical.choose ((chosenMem e f y v).mp h) else 0
  have pick (v : V) (h : v∈chosen e f y) : flip (c v) (center (e v) y)∈f v := by
    simp only [c,dif_pos h]
    exact Classical.choose_spec ((chosenMem e f y v).mp h)
  refine ⟨c,?_⟩
  intro u v hu hv he eq
  apply Finset.disjoint_left.mp (hp.2.2 u v he) (pick u hu)
  rw [eq,same u v he]
  exact pick v hv

private theorem stars {V : Type*} [Fintype V] {m : ℕ}
    (edge : V→V→Prop) (e : V→ZMod 2) (f : V→Finset (Word m)) (hp : packed edge e f) (v : V) :
    (by
      classical
      exact ((half m 0).filter (fun y => v∈chosen e f y)).card=(f v).card*2^m) := by
  classical
  let F := (f v).product (Finset.univ : Finset (Color m))
  let T (a : Word m×Color m) := center (e v) (flip a.2 a.1)
  have I : Set.InjOn T (↑F : Set (Word m×Color m)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    have hx' : x∈f v := (Finset.mem_product.mp hx).1
    have hy' : y∈f v := (Finset.mem_product.mp hy).1
    have E : flip i x=flip j y := by
      simpa only [T,centerTwice] using congrArg (center (e v)) eq
    by_cases ij : i=j
    · subst j
      have xy : x=y := by simpa only [flipTwice] using congrArg (flip i) E
      exact Prod.ext xy rfl
    · have bad : flip j (flip i x)=y := by simpa only [flipTwice] using congrArg (flip j) E
      exact (hp.2.1 v x hx' j i (fun h => ij h.symm) (bad.symm ▸ hy')).elim
  have Fset : (half m 0).filter (fun y => v∈chosen e f y)=F.image T := by
    ext y
    constructor
    · intro hy
      obtain ⟨_,h⟩ := Finset.mem_filter.mp hy
      obtain ⟨i,hi⟩ := (chosenMem e f y v).mp h
      refine Finset.mem_image.mpr ⟨(flip i (center (e v) y),i),Finset.mem_product.mpr ⟨hi,Finset.mem_univ i⟩,?_⟩
      simp [T,flipTwice,centerTwice]
    · intro hy
      obtain ⟨⟨x,i⟩,hx,rfl⟩ := Finset.mem_image.mp hy
      have xF : x∈f v := (Finset.mem_product.mp hx).1
      apply Finset.mem_filter.mpr
      refine ⟨halfMem.mpr (centerZero (e v) x (hp.1 v x xF) i),(chosenMem e f _ _).mpr ⟨i,?_⟩⟩
      simpa [T,centerTwice,flipTwice] using xF
  rw [Fset,Finset.card_image_of_injOn I]
  dsimp only [F]
  exact (Finset.card_product (f v) (Finset.univ : Finset (Color m))).trans
    (congrArg ((f v).card * ·) ((Finset.card_univ).trans (colors m)))

private theorem upper {V : Type*} [Fintype V] {m A : ℕ}
    (edge : V→V→Prop) (e : V→ZMod 2) (same : ∀ u v, edge u v → e u=e v)
    (f : V→Finset (Word m)) (hp : packed edge e f)
    (maximal : ∀ s : Finset V, colorable m edge s → s.card≤A) :
    packingSize f ≤ capacity m*A := by
  classical
  have D : (∑ y∈half m 0,(chosen e f y).card)=packingSize f*2^m := by
    calc
      _ = ∑ y∈half m 0,∑ v : V,(if v∈chosen e f y then (1:ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        simp [←Finset.sum_filter]
      _ = ∑ v : V,((half m 0).filter (fun y => v∈chosen e f y)).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro _ _
        simp [←Finset.sum_filter]
      _ = _ := by simp only [stars edge e f hp,packingSize,Finset.sum_mul]
  have S : (∑ y∈half m 0,(chosen e f y).card)≤∑ _y∈half m 0,A :=
    Finset.sum_le_sum (fun y _ => maximal _ (chosenColor edge e same f hp y))
  rw [D,Finset.sum_const,nsmul_eq_mul,halfCapacity m 0 0,blockCard] at S
  have q : 0<(2:ℕ)^m := pow_pos (by decide) _
  exact Nat.le_of_mul_le_mul_right
    (show packingSize f*2^m≤(capacity m*A)*2^m by simpa [mul_assoc,mul_comm,mul_left_comm] using S) q

private theorem attainment {V : Type*} [Fintype V] {m A : ℕ}
    (edge : V→V→Prop) (e : V→ZMod 2) (s : Finset V)
    (hs : colorable m edge s) (size : s.card=A) :
    ∃ f : V→Finset (Word m), packed edge e f ∧ packingSize f=capacity m*A := by
  classical
  obtain ⟨c,hc⟩ := hs
  let f (v : V) := if v∈s then block m (e v) (c v) else ∅
  have F {v x} : x∈f v ↔ v∈s ∧ parity x=e v ∧ syndrome x=c v := by
    by_cases H : v∈s <;> simp [f,H,blockMem]
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · exact fun _ _ h => (F.mp h).2.1
  · intro v x hx i j ij hy
    have z := (F.mp hy).2.2
    rw [syndromeFlip,syndromeFlip,(F.mp hx).2.2,add_assoc] at z
    have e0 : j+i=0 := add_left_cancel (z.trans (add_zero _).symm)
    have ej : j+i+i=i := by rw [e0,zero_add]
    rw [add_assoc,colorCancel,add_zero] at ej
    exact ij ej.symm
  · intro u v he
    apply Finset.disjoint_left.mpr
    intro x hu hv
    exact hc (F.mp hu).1 (F.mp hv).1 he ((F.mp hu).2.2.symm.trans (F.mp hv).2.2)
  · unfold packingSize
    calc
      _ = ∑ v : V, if v∈s then capacity m else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : v∈s <;> simp [f,h,blockCard]
      _ = capacity m*A := by rw [←Finset.sum_filter]; simp [size,mul_comm]

end P0102

open P0102

theorem solution {V : Type*} [Fintype V] (m A : ℕ) (edge : V→V→Prop) (e : V→ZMod 2)
    (same : ∀ u v, edge u v → e u=e v)
    (maximal : ∀ s : Finset V, colorable m edge s → s.card≤A)
    (s : Finset V) (hs : colorable m edge s) (size : s.card=A) :
    IsGreatest {n : ℕ | ∃ f : V→Finset (Word m), packedByDistance edge e f ∧ packingSize f=n}
      (capacity m*A) := by
  obtain ⟨f,pf,eq⟩ := P0102.attainment edge e s hs size
  refine ⟨⟨f,(P0102.distanceModel edge e f).mp pf,eq⟩,?_⟩
  rintro n ⟨f,hf,rfl⟩
  exact P0102.upper edge e same f ((P0102.distanceModel edge e f).mpr hf) maximal
