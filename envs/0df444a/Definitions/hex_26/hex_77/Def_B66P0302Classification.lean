-- Prove2me | Definitions.hex_26.hex_77.Def_B66P0302Classification
-- name    : B66P0302Classification
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T07:27:23.966712+00:00
-- url     : https://prove2.me/theorems/2677e6d2-8ddf-58cc-ba01-aa5bd7de77c2
-- title:
--   Pruned classification predicate for exterior supports
-- statement:
--   Relates occupancy-ordered patterns, compiled row tables, and the exact five-point shape predicate.
-- source:
--   Formalized research result, inventory entry P03-02.

import Definitions.hex_b7.hex_c5.Def_B66P0302Tables
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace P0302

/-- For indexing an unordered set, put points of each layer together and
put larger layers first. This changes no four-point subsets of the set. -/

theorem pairwise_congr_mem (ls : List ℕ) {R S : ℕ→ℕ→Prop}
    (H : ∀ {a b}, a∈ls → b∈ls → (R a b ↔ S a b)) : ls.Pairwise R ↔ ls.Pairwise S :=
  ⟨fun P=>P.imp_of_mem (fun A B h=>(H A B).1 h),
   fun P=>P.imp_of_mem (fun A B h=>(H A B).2 h)⟩

theorem contig_map (ls : List ℕ) (f : ℕ→ℕ)
    (I : ∀ a∈ls,∀ b∈ls,f a=f b→a=b) : contiguousLayers (ls.map f)=contiguousLayers ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    have Fa (b : ℕ) (B : b∈ls) : f b=f a ↔ b=a :=
      ⟨I b (List.mem_cons_of_mem _ B) a (List.mem_cons_self ..),congrArg f⟩
    simp only [List.map_cons,contiguousLayers,ih (fun b B c C=>I b (List.mem_cons_of_mem _ B) c (List.mem_cons_of_mem _ C))]
    congr 1
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq,List.pairwise_map]
    exact pairwise_congr_mem ls (fun B C=>imp_congr (Fa _ C) (Fa _ B))

theorem count_map_on (ls : List ℕ) (f : ℕ→ℕ) (a : ℕ)
    (I : ∀ b∈ls, f b=f a→b=a) : (ls.map f).count (f a)=ls.count a := by
  induction ls with
  | nil => simp
  | cons b ls ih =>
    have E : (f b==f a)=(b==a) := Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact ⟨I b (List.mem_cons_self ..),congrArg f⟩)
    simp only [List.map_cons,List.count_cons,E,ih (fun b B=>I b (List.mem_cons_of_mem _ B))]

theorem layerOrder_map (ls : List ℕ) (f : ℕ→ℕ)
    (I : ∀ a∈ls,∀ b∈ls,f a=f b→a=b) : layerBlockOrder (ls.map f)=layerBlockOrder ls := by
  unfold layerBlockOrder
  rw [contig_map ls f I]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq,List.pairwise_map]
  apply pairwise_congr_mem ls
  intro b c B C
  rw [count_map_on ls f b (fun a A=>I a A b B),count_map_on ls f c (fun a A=>I a A c C)]

theorem layerOrder_normalized {r : ℕ} (F : RankFrame r) (xs : List RawPoint)
    (B : ∀ p∈xs,p.2<2^r) : layerBlockOrder ((xs.map F.decode).map Prod.snd)=layerBlockOrder (xs.map Prod.snd) := by
  have E : (xs.map F.decode).map Prod.snd=(xs.map Prod.snd).map F.layers.act := by simp only [List.map_map]; rfl
  rw [E]
  apply layerOrder_map
  intro x X y Y
  obtain ⟨u,U,rfl⟩ := List.mem_map.1 X
  obtain ⟨v,V,rfl⟩ := List.mem_map.1 Y
  exact F.injectiveOn (B u U) (B v V)

def orderedPattern (p : Pattern) : Bool := layerBlockOrder (p.2.map Prod.fst)

theorem payload_ordered (p : Pattern) (xs : List RawPoint) (H : xs∈payload p.2) :
    layerBlockOrder (xs.map Prod.snd)=orderedPattern p := by
  rw [payload_labels p.2 xs H]
  rfl

def occupancyLE (ls : List ℕ) (a b : ℕ) : Prop :=
  ls.count b<ls.count a ∨ (ls.count a=ls.count b ∧ a≤b)

instance (ls : List ℕ) (a b : ℕ) : Decidable (occupancyLE ls a b) := by
  unfold occupancyLE
  infer_instance

theorem occ_antisymm (ls : List ℕ) {a b : ℕ} (A : occupancyLE ls a b) (B : occupancyLE ls b a) : a=b := by
  unfold occupancyLE at *
  omega

theorem occ_total (ls : List ℕ) (a b : ℕ) : occupancyLE ls a b ∨ occupancyLE ls b a := by
  unfold occupancyLE
  omega

theorem occ_trans (ls : List ℕ) {a b c : ℕ} (A : occupancyLE ls a b) (B : occupancyLE ls b c) : occupancyLE ls a c := by
  unfold occupancyLE at *
  omega

theorem contig_of_order (ls : List ℕ) (r : ℕ→ℕ→Prop)
    (I : ∀ a b, r a b → r b a → a=b) (P : ls.Pairwise r) : contiguousLayers ls=true := by
  induction ls with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨A,S⟩ := List.pairwise_cons.1 P
    have H : tail.Pairwise (fun b c=>c=a→b=a) := by
      apply List.Pairwise.imp_of_mem _ S
      intro b c B _ BC E
      subst c
      exact I b a BC (A b B)
    simp [contiguousLayers,H,ih S]

/-- Every given enumeration of a set can be reordered to use the layer
indexing convention; membership in the set is not restricted. -/
theorem can_order_layers (xs : List RawPoint) :
    ∃ ys : List RawPoint, ys.Perm xs ∧ layerBlockOrder (ys.map Prod.snd)=true := by
  let tags := xs.map Prod.snd
  let le (a b : RawPoint) : Bool := decide (occupancyLE tags a.2 b.2)
  let ys := xs.mergeSort le
  refine ⟨ys,List.mergeSort_perm _ _,?_⟩
  have P : (ys.map Prod.snd).Pairwise (occupancyLE tags) := by
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (List.pairwise_mergeSort ?_ ?_ _)
    · intro a b h
      exact of_decide_eq_true h
    · intro a b c A B
      exact decide_eq_true (occ_trans tags (of_decide_eq_true A) (of_decide_eq_true B))
    · intro a b
      rw [Bool.or_eq_true]
      rcases occ_total tags a.2 b.2 with h|h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h)
  have C := contig_of_order _ _ (fun a b=>occ_antisymm tags) P
  have K (n : ℕ) : (ys.map Prod.snd).count n=tags.count n := ((List.mergeSort_perm xs le).map Prod.snd).count_eq n
  have T : (ys.map Prod.snd).Pairwise (fun a b=>(ys.map Prod.snd).count b ≤ (ys.map Prod.snd).count a) := by
    apply P.imp
    intro a b h
    rw [K,K]
    unfold occupancyLE at h
    omega
  simp [layerBlockOrder,C,T]

end P0302

namespace P0302

theorem rawAmbient_inj {q : ℕ} : Function.Injective (@rawAmbient q) := by
  intro p p' h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem shapeFromGroups_extract (n : ℕ) (d s : List (List RawPoint))
    (H : shapeFromGroups n d s=true) :
    ∃ a a' b b' c, d=[[a,a'],[b,b']] ∧ s=[[c]] ∧ n=5 ∧ a.2^^^b.2=c.2 ∧
      perfectMatch (a.1^^^a'.1) (b.1^^^b'.1)=true ∧
      legalCorners (a.1^^^a'.1) (b.1^^^b'.1) (a.1^^^b.1^^^c.1)=true := by
  unfold shapeFromGroups at H
  split at H <;> try contradiction
  split at H <;> try contradiction
  split at H <;> try contradiction
  rename_i a a'
  split at H <;> try contradiction
  rename_i b b'
  split at H <;> try contradiction
  rename_i c
  simp only [Bool.and_eq_true,beq_iff_eq] at H
  obtain ⟨⟨⟨N,L⟩,M⟩,C⟩ := H
  have E := congrArg (· ^^^ c.2) L
  exact ⟨a,a',b,b',c,rfl,rfl,N,by simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using E,M,C⟩

theorem dedupNodup (xs : List ℕ) : xs.eraseDups.Nodup := by
  suffices ∀ n (ys : List ℕ), ys.length≤n → ys.eraseDups.Nodup from this _ _ le_rfl
  intro n
  induction n with
  | zero => intro ys H; cases ys <;> simp_all
  | succ n ih =>
    intro ys H
    cases ys with
    | nil => simp
    | cons y ys =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨?_,ih _ ((List.length_filter_le ..).trans (by simpa using H))⟩
      simp [List.mem_filter]

theorem group_tag {xs : List RawPoint} {g : List RawPoint} (G : g∈layerGroups xs) :
    ∃ l, l∈(xs.map Prod.snd).eraseDups ∧ g=xs.filter (fun p=>p.2==l) := by
  obtain ⟨l,L,E⟩ := List.mem_map.1 G
  exact ⟨l,L,E.symm⟩

theorem tag_member {xs : List RawPoint} {g : List RawPoint} {l : ℕ}
    (G : g=xs.filter (fun p=>p.2==l)) (p : RawPoint) (P : p∈g) : p∈xs ∧ p.2=l := by
  rw [G,List.mem_filter,beq_iff_eq] at P
  exact P

theorem different_groups {xs : List RawPoint} {g h : List RawPoint}
    (u : ℕ) (G : g=xs.filter (fun p=>p.2==u)) (v : ℕ) (H : h=xs.filter (fun p=>p.2==v))
    (D : g≠h) : u≠v := by
  rintro rfl
  exact D (G.trans H.symm)

theorem groupsNodup (xs : List RawPoint) : (layerGroups xs).Nodup := by
  unfold layerGroups
  apply (dedupNodup _).map_on
  intro a A b _ E
  have Am := List.mem_eraseDups.1 A
  obtain ⟨p,P,rfl⟩ := List.mem_map.1 Am
  have M : p∈xs.filter (fun t=>t.2==p.2) := List.mem_filter.2 ⟨P,by simp⟩
  have R := List.mem_filter.1 (E ▸ M)
  exact beq_iff_eq.1 R.2

theorem layer_shape_extract {xs : List RawPoint} (H : goodSupportShape xs=true) (N : xs.Nodup) :
    ∃ a a' b b' c, a∈xs ∧ a'∈xs ∧ b∈xs ∧ b'∈xs ∧ c∈xs ∧
      a≠a' ∧ b≠b' ∧ a.2=a'.2 ∧ b.2=b'.2 ∧ a.2≠b.2 ∧ a.2≠c.2 ∧ b.2≠c.2 ∧
      a.2^^^b.2=c.2 ∧
      perfectMatch (a.1^^^a'.1) (b.1^^^b'.1)=true ∧
      legalCorners (a.1^^^a'.1) (b.1^^^b'.1) (a.1^^^b.1^^^c.1)=true ∧ xs.length=5 := by
  obtain ⟨a,a',b,b',c,D,S,L,Z,M,C⟩ := shapeFromGroups_extract _ _ _ H
  have DX : ([[a,a'],[b,b']] : List (List RawPoint)).Nodup := D ▸ (groupsNodup xs).filter _
  have dh : [a,a']≠[b,b'] := by simpa using DX
  have Gx : [a,a']∈layerGroups xs := (List.mem_filter.1 (D.symm ▸ (by simp : [a,a']∈[[a,a'],[b,b']]))).1
  have Gy : [b,b']∈layerGroups xs := (List.mem_filter.1 (D.symm ▸ (by simp : [b,b']∈[[a,a'],[b,b']]))).1
  have Gz : [c]∈layerGroups xs := (List.mem_filter.1 (S.symm ▸ (by simp : [c]∈[[c]]))).1
  obtain ⟨u,_,U⟩ := group_tag Gx
  obtain ⟨v,_,V⟩ := group_tag Gy
  obtain ⟨w,_,W⟩ := group_tag Gz
  obtain ⟨A,Au⟩ := tag_member U a (by simp)
  obtain ⟨A',Au'⟩ := tag_member U a' (by simp)
  obtain ⟨B,Bv⟩ := tag_member V b (by simp)
  obtain ⟨B',Bv'⟩ := tag_member V b' (by simp)
  obtain ⟨Cc,Cw⟩ := tag_member W c (by simp)
  have Ax : ([a,a'] : List RawPoint).Nodup := U.symm ▸ N.filter _
  have Bx : ([b,b'] : List RawPoint).Nodup := V.symm ▸ N.filter _
  refine ⟨a,a',b,b',c,A,A',B,B',Cc,by simpa using Ax,by simpa using Bx,
    Au.trans Au'.symm,Bv.trans Bv'.symm,?_,?_,?_,Z,M,C,L⟩
  · simpa only [Au,Bv] using different_groups u U v V dh
  · simpa only [Au,Cw] using different_groups u U w W (by simp)
  · simpa only [Bv,Cw] using different_groups v V w W (by simp)

def cornerOK (d e w : Fin 16) : Bool :=
  matchingDifferences d e && decide (w∈admissibleCorners d e)

theorem cornerOK_raw (d e w : Fin 16) :
    cornerOK d e w=(perfectMatch d.val e.val && legalCorners d.val e.val w.val) := by
  have Z : fastMatch d e=perfectMatch d.val e.val := rfl
  unfold cornerOK
  rw [←same_matching,←same_corner,Z]
  rfl

theorem cornerOK_swap (d e w : Fin 16) : cornerOK d e w=cornerOK e d w := by
  revert e w
  fin_cases d <;> decide +kernel

theorem cornerOK_flip (d e w : Fin 16) : cornerOK d e (xor16 w d)=cornerOK d e w := by
  revert e w
  fin_cases d <;> decide +kernel

theorem xorDiff_apply (a b : Fin 16) : xor16 a (xor16 a b)=b := by
  apply Fin.ext
  exact Nat.xor_assoc _ _ _ |>.symm.trans (by simp)

theorem xor16_symm (a b : Fin 16) : xor16 a b=xor16 b a := Fin.ext (Nat.xor_comm ..)

theorem pdCenter (a b c d : Fin 16) :
    xor16 (xor16 (xor16 a b) c) d = xor16 (xor16 (xor16 a d) b) c := by
  apply Fin.ext
  change ((a.val^^^b.val)^^^c.val)^^^d.val=((a.val^^^d.val)^^^b.val)^^^c.val
  ac_rfl

theorem pairFlipA (a a' b b' c : Fin 16) :
    cornerOK (xor16 a a') (xor16 b b') (singletonOffset a b c)=
    cornerOK (xor16 a' a) (xor16 b b') (singletonOffset a' b c) := by
  conv_rhs => rw [xor16_symm a' a]
  conv_lhs => rw [←cornerOK_flip (xor16 a a') (xor16 b b') (singletonOffset a b c)]
  unfold singletonOffset
  rw [pdCenter,xorDiff_apply]

theorem pdSwap (a a' b b' c : Fin 16) :
    cornerOK (xor16 a a') (xor16 b b') (singletonOffset a b c)=
    cornerOK (xor16 b b') (xor16 a a') (singletonOffset b a c) := by
  rw [cornerOK_swap (xor16 a a') (xor16 b b')]
  simp only [singletonOffset,xor16_symm a b]

theorem matchingPair (d e : Fin 16) (a b c : Fin 16)
    (A : a<xor16 a d) (B : b<xor16 b e) (M : cornerOK d e c=true) :
    (⟨(d,e),(a,b,c)⟩ : Shape)∈fixedLayerWitnesses := by
  obtain ⟨D,Z⟩ := Bool.and_eq_true_iff.1 M
  apply Finset.mem_sigma.2
  exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,D⟩,
    Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,A⟩,
      Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,B⟩,of_decide_eq_true Z⟩⟩⟩

theorem ambient_of_ordered {q : ℕ} (u v : LayerLabel q) (a a' b b' c : Fin 16)
    (U : u≠zeroLayer q) (V : v≠zeroLayer q) (uv : u<v) (A : a<a') (B : b<b')
    (M : cornerOK (xor16 a a') (xor16 b b') (singletonOffset a b c)=true) :
    ((({(a,u),(a',u)} : Finset (Ambient q)) ∪ {(b,v),(b',v)}) ∪ {(c,sumLayer u v)})∈
      (quotientCoordinates q).image externalSupport := by
  let d := xor16 a a'
  let e := xor16 b b'
  let k := singletonOffset a b c
  have E : singletonOffset a b k=c := xorDiff_apply _ _
  have aE : xor16 a d=a' := xorDiff_apply _ _
  have bE : xor16 b e=b' := xorDiff_apply _ _
  apply Finset.mem_image.2
  refine ⟨((u,v),⟨(d,e),(a,b,k)⟩),?_,?_⟩
  · apply Finset.mem_product.2
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨U,Finset.mem_univ _⟩,
      Finset.mem_erase.2 ⟨V,Finset.mem_univ _⟩⟩,uv⟩,matchingPair d e a b k (aE.symm ▸ A) (bE.symm ▸ B) M⟩
  · simp [externalSupport,aE,bE,E]

theorem ambient_any_offsets {q : ℕ} (u v : LayerLabel q) (a a' b b' c : Fin 16)
    (U : u≠zeroLayer q) (V : v≠zeroLayer q) (uv : u<v) (A : a≠a') (B : b≠b')
    (M : cornerOK (xor16 a a') (xor16 b b') (singletonOffset a b c)=true) :
    ((({(a,u),(a',u)} : Finset (Ambient q)) ∪ {(b,v),(b',v)}) ∪ {(c,sumLayer u v)})∈
      (quotientCoordinates q).image externalSupport := by
  have F (p p' q q' : Fin 16) :
      cornerOK (xor16 p p') (xor16 q q') (singletonOffset p q c)=
      cornerOK (xor16 p p') (xor16 q' q) (singletonOffset p q' c) :=
    (pdSwap p p' q q' c).trans ((pairFlipA q q' p p' c).trans (pdSwap q' q p p' c))
  rcases lt_or_gt_of_ne A with A|A <;> rcases lt_or_gt_of_ne B with B|B
  · exact ambient_of_ordered u v a a' b b' c U V uv A B M
  · rw [F a a' b b'] at M
    simpa only [Finset.pair_comm (b',v) (b,v)] using ambient_of_ordered u v a a' b' b c U V uv A B M
  · rw [pairFlipA a a' b b' c] at M
    simpa only [Finset.pair_comm (a',u) (a,u)] using ambient_of_ordered u v a' a b b' c U V uv A B M
  · rw [pairFlipA a a' b b' c,F a' a b b'] at M
    simpa only [Finset.pair_comm (a',u) (a,u),Finset.pair_comm (b',v) (b,v)] using
      ambient_of_ordered u v a' a b' b c U V uv A B M

theorem ambient_any_layers {q : ℕ} (u v : LayerLabel q) (a a' b b' c : Fin 16)
    (U : u≠zeroLayer q) (V : v≠zeroLayer q) (uv : u≠v) (A : a≠a') (B : b≠b')
    (M : cornerOK (xor16 a a') (xor16 b b') (singletonOffset a b c)=true) :
    ((({(a,u),(a',u)} : Finset (Ambient q)) ∪ {(b,v),(b',v)}) ∪ {(c,sumLayer u v)})∈
      (quotientCoordinates q).image externalSupport := by
  rcases lt_or_gt_of_ne uv with uv|vu
  · exact ambient_any_offsets u v a a' b b' c U V uv A B M
  · rw [pdSwap a a' b b' c] at M
    have E : sumLayer v u=sumLayer u v := Fin.ext (Nat.xor_comm ..)
    simpa only [E,Finset.union_comm ({(b,v),(b',v)} : Finset (Ambient q)) {(a,u),(a',u)}] using
      ambient_any_offsets v u b b' a a' c V U vu B A M

/-- The computed shape of a distinct list of exterior points determines
one canonical unordered coordinate witness. -/
theorem shape_to_counted {q : ℕ} {xs : List (Ambient q)}
    (N : xs.Nodup) (X : ∀ p∈xs, p.2≠zeroLayer q) (H : goodSupportShape (xs.map rawAmbient)=true) :
    xs.toFinset∈(quotientCoordinates q).image externalSupport := by
  obtain ⟨a,a',b,b',c,A,A',B,B',C,AA,BB,AU,BV,UV,UZ,VZ,Z,M,K,L⟩ :=
    layer_shape_extract H (N.map rawAmbient_inj)
  obtain ⟨a,Am,rfl⟩ := List.mem_map.1 A
  obtain ⟨a',Am',rfl⟩ := List.mem_map.1 A'
  obtain ⟨b,Bm,rfl⟩ := List.mem_map.1 B
  obtain ⟨b',Bm',rfl⟩ := List.mem_map.1 B'
  obtain ⟨c,Cm,rfl⟩ := List.mem_map.1 C
  have Au : a'.2=a.2 := (Fin.ext AU).symm
  have Bv : b'.2=b.2 := (Fin.ext BV).symm
  have Cz : c.2=sumLayer a.2 b.2 := (Fin.ext Z).symm
  have aa : a.1≠a'.1 := fun e=>AA (congrArg rawAmbient (Prod.ext e Au.symm))
  have bb : b.1≠b'.1 := fun e=>BB (congrArg rawAmbient (Prod.ext e Bv.symm))
  let s : Finset (Ambient q) := (({a,a'} : Finset _) ∪ {b,b'}) ∪ {c}
  have EI : s⊆xs.toFinset := by
    intro z R
    simp only [s,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at R
    rcases R with ((rfl|rfl)|(rfl|rfl))|rfl <;> simpa
  have P : Disjoint ({a,a'} : Finset _) {b,b'} := by
    apply Finset.disjoint_left.2
    intro z T R
    simp only [Finset.mem_insert,Finset.mem_singleton] at T R
    have H₁ : z.2=a.2 := by rcases T with rfl|rfl <;> simp [Au]
    have H₂ : z.2=b.2 := by rcases R with rfl|rfl <;> simp [Bv]
    exact UV (congrArg Fin.val (H₁.symm.trans H₂))
  have Q : Disjoint (({a,a'} : Finset _) ∪ {b,b'}) {c} := by
    apply Finset.disjoint_left.2
    intro z T R
    have E : z=c := Finset.mem_singleton.1 R
    subst z
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at T
    rcases T with (T|T)|(T|T)
    · exact UZ (congrArg (fun p : Ambient q=>p.2.val) T.symm)
    · exact UZ (congrArg Fin.val (Au.symm.trans (congrArg Prod.snd T.symm)))
    · exact VZ (congrArg (fun p : Ambient q=>p.2.val) T.symm)
    · exact VZ (congrArg Fin.val (Bv.symm.trans (congrArg Prod.snd T.symm)))
  have cardS : s.card=5 := by
    dsimp only [s]
    rw [Finset.card_union_of_disjoint Q,Finset.card_union_of_disjoint P,
      Finset.card_pair (fun e=>aa (congrArg Prod.fst e)),Finset.card_pair (fun e=>bb (congrArg Prod.fst e)),Finset.card_singleton]
  have E : xs.toFinset=s := (Finset.eq_of_subset_of_card_le EI (by rw [cardS,List.toFinset_card_of_nodup N]; simpa using (le_of_eq L))).symm
  rw [E]
  have Ans := ambient_any_layers a.2 b.2 a.1 a'.1 b.1 b'.1 c.1 (X a Am) (X b Bm)
    (fun e=>UV (congrArg Fin.val e)) aa bb (by rw [cornerOK_raw]; exact Bool.and_eq_true_iff.2 ⟨M,K⟩)
  rcases a with ⟨a,u⟩; rcases a' with ⟨a',u'⟩; rcases b with ⟨b,v⟩; rcases b' with ⟨b',v'⟩; rcases c with ⟨c,z⟩
  dsimp only at Au Bv Cz
  subst u'; subst v'; subst z
  exact Ans

theorem shape_of_counted {q : ℕ} (w : QuotientCoordinates q) (W : w∈quotientCoordinates q) :
    ∃ xs : List (Ambient q), xs.toFinset=externalSupport w ∧ xs.Nodup ∧ xs.length=5 ∧
      (∀ p∈xs,p.2≠zeroLayer q) ∧ layerBlockOrder ((xs.map rawAmbient).map Prod.snd)=true ∧
      goodSupportShape (xs.map rawAmbient)=true := by
  obtain ⟨⟨u,v⟩,⟨⟨d,e⟩,⟨a,b,k⟩⟩⟩ := w
  let c := singletonOffset a b k
  let z := sumLayer u v
  let xs : List (Ambient q) := [(a,u),(xor16 a d,u),(b,v),(xor16 b e,v),(c,z)]
  have E : xs.toFinset=externalSupport ((u,v),⟨(d,e),(a,b,k)⟩) := by
    ext p
    simp [xs,c,z,externalSupport,or_assoc,or_left_comm,or_comm]
  obtain ⟨UV,D⟩ := Finset.mem_product.1 W
  obtain ⟨uv,uz,vz⟩ := three_layers UV
  obtain ⟨U,V⟩ := Finset.mem_product.1 (Finset.mem_filter.1 UV).1
  have un := (Finset.mem_erase.1 U).1
  have vn := (Finset.mem_erase.1 V).1
  have zn : z≠zeroLayer q := by
    intro eq
    apply uv
    have j := congrArg (fun x=>u.val^^^x) (congrArg Fin.val eq)
    exact Fin.ext (by simpa [z,sumLayer,zeroLayer,←Nat.xor_assoc] using j.symm)
  obtain ⟨al,bl⟩ := offset_lt W
  have H : xs.Nodup := by
    simp [xs,z,Prod.ext_iff,uv,uz,vz,ne_of_lt al,ne_of_lt bl]
  have uv' : u.val≠v.val := fun h=>uv (Fin.ext h)
  have uz' : u.val≠z.val := fun h=>uz (Fin.ext h)
  have vz' : v.val≠z.val := fun h=>vz (Fin.ext h)
  refine ⟨xs,E,H,rfl,?_,?_,?_⟩
  · intro p P
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at P
    rcases P with rfl|rfl|rfl|rfl|rfl <;> assumption
  · change layerBlockOrder [u.val,u.val,v.val,v.val,z.val]=true
    simp [layerBlockOrder,contiguousLayers,List.count_cons,List.pairwise_cons,uv',uz',vz',
      Ne.symm uv',Ne.symm uz',Ne.symm vz']
  ·
    have center : singletonOffset a b c=k := xorDiff_apply _ _
    have A : xor16 a (xor16 a d)=d := xorDiff_apply _ _
    have B : xor16 b (xor16 b e)=e := xorDiff_apply _ _
    have Vx := Finset.mem_sigma.1 D
    have Dx : cornerOK d e k=true := Bool.and_eq_true_iff.2 ⟨(Finset.mem_filter.1 Vx.1).2,
      decide_eq_true (Finset.mem_product.1 (Finset.mem_product.1 Vx.2).2).2⟩
    rw [cornerOK_raw] at Dx
    obtain ⟨Dm,Dk⟩ := Bool.and_eq_true_iff.1 Dx
    have Z : u.val^^^v.val^^^z.val=0 := Nat.xor_self _
    have groups : layerGroups (xs.map rawAmbient) =
        [[(a.val,u.val),((xor16 a d).val,u.val)],[(b.val,v.val),((xor16 b e).val,v.val)],[(c.val,z.val)]] := by
      unfold layerGroups
      have tags : ((xs.map rawAmbient).map Prod.snd).eraseDups = [u.val,v.val,z.val] := by
        change [u.val,u.val,v.val,v.val,z.val].eraseDups = _
        simp [List.eraseDups_cons,Ne.symm uv',Ne.symm uz',Ne.symm vz']
      rw [tags]
      simp [xs,rawAmbient,uv',uz',vz',Ne.symm uv',Ne.symm uz',Ne.symm vz']
    rw [goodSupportShape,groups]
    simp [xs,shapeFromGroups,Z,show a.val^^^(xor16 a d).val=d.val from congrArg Fin.val A,
      show b.val^^^(xor16 b e).val=e.val from congrArg Fin.val B,
      show a.val^^^b.val^^^c.val=k.val from congrArg Fin.val center,Dm,Dk]

end P0302

namespace P0302

def enoughDoubleLayers (xs : List RawPoint) : Bool :=
  ((layerGroups xs).filter (fun g=>g.length==2)).length==2

theorem group_lengths_congr (xs ys : List RawPoint) (Z : xs.map Prod.snd=ys.map Prod.snd) :
    (layerGroups xs).map List.length=(layerGroups ys).map List.length := by
  unfold layerGroups
  simp only [List.map_map,Function.comp_def,Z]
  apply List.map_congr_left
  intro l _
  have E (p : List RawPoint) : (p.filter (fun t=>t.2==l)).length=((p.map Prod.snd).filter (·==l)).length := by
    rw [List.filter_map,List.length_map]
    rfl
  rw [E xs,E ys,Z]

theorem enoughDouble_congr (xs ys : List RawPoint) (E : xs.map Prod.snd=ys.map Prod.snd) :
    enoughDoubleLayers xs=enoughDoubleLayers ys := by
  have H (zs : List (List RawPoint)) :
      (zs.filter (fun g=>g.length==2)).length=((zs.map List.length).filter (·==2)).length := by
    rw [List.filter_map,List.length_map]
    rfl
  simp only [enoughDoubleLayers,H,group_lengths_congr xs ys E]

theorem doubleNecessary (xs : List RawPoint) (H : goodSupportShape xs=true) : enoughDoubleLayers xs=true := by
  obtain ⟨a,a',b,b',c,D,S,N,Z,M,K⟩ := shapeFromGroups_extract _ _ _ H
  unfold enoughDoubleLayers
  rw [D]
  rfl

def prunedCheck (p : Pattern) (s : TableSchedule) : Bool :=
  if s.2.contains s.1 && !enoughDoubleLayers (protoLabels p) then true else tableCheck p s

theorem prunedCheck_valid (p : Pattern) (s : TableSchedule) (E : s=tabulateSchedule (compileSchedules p))
    (C : prunedCheck p s=true) (xs : List RawPoint) (H : xs∈payload p.2) (D : xs.Nodup) :
    crossRepairs xs=goodSupportShape xs := by
  by_cases cut : (s.2.contains s.1 && !enoughDoubleLayers (protoLabels p))=true
  · obtain ⟨mem,no⟩ := Bool.and_eq_true_iff.1 cut
    have sim : xs.map Prod.snd=(protoLabels p).map Prod.snd := by
      rw [payload_labels p.2 xs H,protoLabels,List.map_map]
      rfl
    have shapeFalse : goodSupportShape xs=false := by
      cases J : goodSupportShape xs with
      | false => rfl
      | true =>
        have eq := (enoughDouble_congr xs (protoLabels p) sim).symm.trans (doubleNecessary xs J)
        rw [eq] at no
        contradiction
    have mainFalse : tableCross xs s=false := by
      unfold tableCross
      dsimp only
      cases k : tableRepairs (xs.map Prod.fst) s.1 with
      | false => rfl
      | true =>
        have t : s.2.any (tableRepairs (xs.map Prod.fst))=true :=
          List.any_eq_true.2 ⟨s.1,List.contains_iff_mem.1 mem,k⟩
        rw [t]
        rfl
    rw [←tbl_cross_eq p xs H,←E,mainFalse,shapeFalse]
  · apply tableCheck_valid p s E _ xs H D
    simpa only [prunedCheck,if_neg cut] using C

end P0302

namespace P0302

abbrev ScheduledPattern := Pattern × TableSchedule

def fillSchedule (p : Pattern) : ScheduledPattern := (p,tabulateSchedule (compileSchedules p))

end P0302


