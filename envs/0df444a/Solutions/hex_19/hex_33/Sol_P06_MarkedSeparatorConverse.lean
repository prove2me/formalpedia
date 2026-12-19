-- Prove2me | solution 1 for P06_MarkedSeparatorConverse
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:30:17.950322+00:00
-- url     : https://prove2.me/submissions/2eb13ee6-a684-4d15-86cf-9454a9d695e3

import Definitions.hex_d6.hex_2b.Def_P06_MarkedSeparatorConverseModel

namespace TreewidthEncoding.MarkedConverse
open SimpleGraph Relation Finset

private theorem joinTrees {I J : Type} [Fintype I] [Fintype J]
    {P : SimpleGraph I} {Q : SimpleGraph J} (hp : P.IsTree) (hq : Q.IsTree)
    (i : I) (j : J) : ∃ H : SimpleGraph (I ⊕ J), H.IsTree ∧
      (∀ x y, P.Adj x y → H.Adj (.inl x) (.inl y)) ∧
      (∀ x y, Q.Adj x y → H.Adj (.inr x) (.inr y)) ∧ H.Adj (.inl i) (.inr j) := by
  classical
  let l : I → I ⊕ J := Sum.inl
  let r : J → I ⊕ J := Sum.inr
  let A := P.edgeFinset.image (Sym2.map l)
  let B := Q.edgeFinset.image (Sym2.map r)
  let E := insert s(l i, r j) (A ∪ B)
  let H := fromEdgeSet (E : Set (Sym2 (I ⊕ J)))
  have hl : ∀ x y, P.Adj x y → H.Adj (l x) (l y) := by
    intro x y h
    refine (fromEdgeSet_adj _).2 ⟨mem_insert_of_mem (mem_union_left _ ?_),
      fun e => h.ne (Sum.inl.inj e)⟩
    exact mem_image.mpr ⟨s(x,y), mem_edgeFinset.mpr h, rfl⟩
  have hr : ∀ x y, Q.Adj x y → H.Adj (r x) (r y) := by
    intro x y h
    refine (fromEdgeSet_adj _).2 ⟨mem_insert_of_mem (mem_union_right _ ?_),
      fun e => h.ne (Sum.inr.inj e)⟩
    exact mem_image.mpr ⟨s(x,y), mem_edgeFinset.mpr h, rfl⟩
  have link : H.Adj (l i) (r j) := (fromEdgeSet_adj _).2 ⟨mem_insert_self .., by simp [l,r]⟩
  refine ⟨H, ?_, hl, hr, link⟩
  have reach : ∀ t, H.Reachable (l i) t := by
    rintro (x|y)
    · exact (reachable_iff_reflTransGen ..).2 (ReflTransGen.lift (p := H.Adj) l hl i x
        ((reachable_iff_reflTransGen ..).1 (hp.connected i x)))
    · exact link.reachable.trans ((reachable_iff_reflTransGen ..).2
        (ReflTransGen.lift (p := H.Adj) r hr j y
          ((reachable_iff_reflTransGen ..).1 (hq.connected j y))))
  have : Nonempty (I ⊕ J) := ⟨l i⟩
  have hc : H.Connected := ⟨fun x y => (reach x).symm.trans (reach y)⟩
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have hsub : H.edgeFinset ⊆ E := by
    intro e he
    have hm := mem_edgeFinset.mp he
    rw [show H = fromEdgeSet (E : Set _) from rfl, edgeSet_fromEdgeSet] at hm
    exact hm.1
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_sum]
  have ha : A.card ≤ P.edgeFinset.card := card_image_le
  have hb : B.card ≤ Q.edgeFinset.card := card_image_le
  have he : H.edgeFinset.card ≤ (A ∪ B).card + 1 := (card_le_card hsub).trans (card_insert_le ..)
  have := card_union_le A B
  have := hp.card_edgeFinset
  have := hq.card_edgeFinset
  omega

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {A B C D : Finset V}

private def Rooted (G : SimpleGraph V) (k : ℕ) (A B : Finset V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : SimpleGraph I) (i : I) (f : I → Finset V),
    P.IsTree ∧ B ⊆ f i ∧ (∀ t, f t ⊆ A) ∧ (∀ t, (f t).card ≤ k) ∧
    (∀ v ∈ A, ∃ t, v ∈ f t) ∧
    (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∃ t, x ∈ f t ∧ y ∈ f t) ∧
    ∀ v a b, v ∈ f a → v ∈ f b →
      ReflTransGen (fun p q => P.Adj p q ∧ v ∈ f p ∧ v ∈ f q) a b

omit [DecidableEq V] in
private theorem leaf (h : A.card ≤ k) (hb : B ⊆ A) : Rooted G k A B := by
  refine ⟨Unit, inferInstance, ⊥, (), fun _ => A, ?_, hb, fun _ => Subset.rfl,
    fun _ => h, fun _ hx => ⟨(), hx⟩, fun _ hx _ hy _ => ⟨(), hx, hy⟩, ?_⟩
  · exact ⟨⟨fun _ _ => by simp⟩, isAcyclic_bot⟩
  · rintro v ⟨⟩ ⟨⟩ _ _; exact .refl

private theorem attach (p : Rooted G k A B) (q : Rooted G k C D)
    (overlap : ∀ v ∈ A, v ∈ C → v ∈ B ∧ v ∈ D)
    (sep : ∀ x ∈ A, x ∉ C → ∀ y ∈ C, y ∉ A → ¬G.Adj x y) :
    Rooted G k (A ∪ C) B := by
  obtain ⟨I, fi, P, i, f, hp, bi, fa, fk, fv, fe, fp⟩ := p
  obtain ⟨J, fj, Q, j, g, hq, dj, gc, gk, gv, ge, gp⟩ := q
  obtain ⟨H, ht, hl, hr, link⟩ := joinTrees hp hq i j
  let F : I ⊕ J → Finset V := Sum.elim f g
  refine ⟨I ⊕ J, inferInstance, H, .inl i, F, ht, bi, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a|b)
    · exact (fa a).trans subset_union_left
    · exact (gc b).trans subset_union_right
  · rintro (a|b); exact fk a; exact gk b
  · intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨t, ht⟩ := fv v h; exact ⟨.inl t, ht⟩
    · obtain ⟨t, ht⟩ := gv v h; exact ⟨.inr t, ht⟩
  · intro x hx y hy e
    have sides : (x ∈ A ∧ y ∈ A) ∨ (x ∈ C ∧ y ∈ C) := by
      by_cases xa : x ∈ A
      · by_cases ya : y ∈ A
        · exact .inl ⟨xa, ya⟩
        have yc := (mem_union.mp hy).resolve_left ya
        exact .inr ⟨Classical.byContradiction fun xc => sep x xa xc y yc ya e, yc⟩
      have xc := (mem_union.mp hx).resolve_left xa
      refine .inr ⟨xc, ?_⟩
      by_contra yc
      exact sep y ((mem_union.mp hy).resolve_right yc) yc x xc xa e.symm
    rcases sides with h|h
    · obtain ⟨t, ht⟩ := fe x h.1 y h.2 e; exact ⟨.inl t, ht⟩
    · obtain ⟨t, ht⟩ := ge x h.1 y h.2 e; exact ⟨.inr t, ht⟩
  · intro v
    let R := fun a b => H.Adj a b ∧ v ∈ F a ∧ v ∈ F b
    have left : ∀ a b, v ∈ f a → v ∈ f b → ReflTransGen R (.inl a) (.inl b) :=
      fun a b ha hb => ReflTransGen.lift (p := R) (r := fun x y => P.Adj x y ∧ v ∈ f x ∧ v ∈ f y)
        Sum.inl (fun x y h => ⟨hl x y h.1, h.2⟩) a b (fp v a b ha hb)
    have right : ∀ a b, v ∈ g a → v ∈ g b → ReflTransGen R (.inr a) (.inr b) :=
      fun a b ha hb => ReflTransGen.lift (p := R) (r := fun x y => Q.Adj x y ∧ v ∈ g x ∧ v ∈ g y)
        Sum.inr (fun x y h => ⟨hr x y h.1, h.2⟩) a b (gp v a b ha hb)
    rintro (a|a) (b|b) ha hb
    · exact left a b ha hb
    · obtain ⟨u,w⟩ := overlap v (fa a ha) (gc b hb)
      exact (left a i ha (bi u)).trans (.head ⟨link, bi u, dj w⟩ (right j b (dj w) hb))
    · obtain ⟨u,w⟩ := overlap v (fa b hb) (gc a ha)
      exact (right a j ha (dj w)).trans (.head ⟨link.symm, dj w, bi u⟩ (left i b (bi u) hb))
    · exact right a b ha hb

private theorem smaller {s : ℕ} {U S L : Finset V}
    (hu : U ⊆ A) (hc : U.card = 3*s+1) (hs : S ⊆ A) (hk : S.card ≤ s)
    (hl : 3 * (L ∩ U).card ≤ 2 * U.card) :
    ((A ∩ L) ∪ S).card < A.card ∧ ((U ∪ S) ∩ ((A ∩ L) ∪ S)).card ≤ 3*s := by
  have sub : (U ∪ S) ∩ ((A ∩ L) ∪ S) ⊆ (L ∩ U) ∪ S := by
    intro x hx
    simp only [mem_union, mem_inter] at hx ⊢
    tauto
  have h := (card_le_card sub).trans (card_union_le _ _)
  have bound : ((U ∪ S) ∩ ((A ∩ L) ∪ S)).card ≤ 3*s := by omega
  refine ⟨card_lt_card ⟨union_subset inter_subset_left hs, ?_⟩, bound⟩
  intro he
  have := card_le_card (show U ⊆ (U ∪ S) ∩ ((A ∩ L) ∪ S) from
    subset_inter subset_union_left (hu.trans he))
  omega

private theorem build [Fintype V] (s : ℕ)
    (balanced : ∀ U : Finset V, ∃ L S R : Finset V,
      Disjoint L R ∧ L ∪ S ∪ R = univ ∧ (∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) ∧
      3 * (L ∩ U).card ≤ 2 * U.card ∧ 3 * (R ∩ U).card ≤ 2 * U.card ∧ S.card ≤ s)
    (A B : Finset V) (hb : B ⊆ A) (hk : B.card ≤ 3*s) :
    Rooted G (4*s+1) A B := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases small : A.card ≤ 3*s
    · exact leaf (by omega) hb
    obtain ⟨U, bu, ua, uc⟩ := exists_subsuperset_card_eq hb
      (show B.card ≤ 3*s+1 by omega) (by omega)
    obtain ⟨L, S, R, dis, cover, sep, hl, hr, hs⟩ := balanced U
    let Z := A ∩ S
    let K := U ∪ Z
    let X := (A ∩ L) ∪ Z
    let Y := (A ∩ R) ∪ Z
    have za : Z ⊆ A := inter_subset_left
    have zk : Z.card ≤ s := (card_le_card inter_subset_right).trans hs
    have ka : K ⊆ A := union_subset ua za
    have xa : X ⊆ A := union_subset inter_subset_left za
    have ya : Y ⊆ A := union_subset inter_subset_left za
    have xy : ∀ v ∈ A, v ∈ X ∨ v ∈ Y := by
      intro v hv
      have h : v ∈ L ∪ S ∪ R := cover.symm ▸ mem_univ v
      simp only [X, Y, Z, mem_union, mem_inter] at h ⊢
      tauto
    have noEdge : ∀ x ∈ X, x ∉ Z → ∀ y ∈ Y, y ∉ Z → ¬G.Adj x y := by
      intro x hx xz y hy yz
      exact sep x (mem_inter.mp ((mem_union.mp hx).resolve_right xz)).2
        y (mem_inter.mp ((mem_union.mp hy).resolve_right yz)).2
    obtain ⟨sx, bx⟩ := smaller ua uc za zk hl
    obtain ⟨sy, by'⟩ := smaller ua uc za zk hr
    have px := ih X ⟨xa, fun h => (not_le.mpr sx) (card_le_card h)⟩
      (K ∩ X) inter_subset_right bx
    have py := ih Y ⟨ya, fun h => (not_le.mpr sy) (card_le_card h)⟩
      (K ∩ Y) inter_subset_right by'
    have pk : Rooted G (4*s+1) K K :=
      leaf ((card_union_le U Z).trans (by omega)) Subset.rfl
    have first : Rooted G (4*s+1) (K ∪ X) K := by
      refine attach pk px (fun v h hv => ⟨h, mem_inter.mpr ⟨h,hv⟩⟩) ?_
      intro x hx nx y hy ny e
      exact noEdge y hy (fun h => ny (mem_union_right _ h))
        x ((xy x (ka hx)).resolve_left nx) (fun h => nx (mem_union_right _ h)) e.symm
    have eq : K ∪ X ∪ Y = A := by
      refine Subset.antisymm (union_subset (union_subset ka xa) ya) ?_
      intro v hv
      exact mem_union.mpr ((xy v hv).imp_left (mem_union_right K))
    have all : Rooted G (4*s+1) (K ∪ X ∪ Y) K := by
      refine attach first py ?_ ?_
      · intro v hv hy
        have vk : v ∈ K := by
          rcases mem_union.mp hv with h|h
          · exact h
          by_cases vz : v ∈ Z
          · exact mem_union_right _ vz
          have vl := (mem_inter.mp ((mem_union.mp h).resolve_right vz)).2
          have vr := (mem_inter.mp ((mem_union.mp hy).resolve_right vz)).2
          exact (disjoint_left.mp dis vl vr).elim
        exact ⟨vk, mem_inter.mpr ⟨vk,hy⟩⟩
      · intro x hx nx y hy ny
        have ax := union_subset ka xa hx
        exact noEdge x ((xy x ax).resolve_right nx) (fun h => nx (mem_union_right _ h))
          y hy (fun h => ny (mem_union_right _ (mem_union_right _ h)))
    rw [eq] at all
    obtain ⟨I, fi, P, i, f, ht, bk, rest⟩ := all
    exact ⟨I, fi, P, i, f, ht, (bu.trans subset_union_left).trans bk, rest⟩

end TreewidthEncoding.MarkedConverse

open TreewidthEncoding

theorem solution : TreewidthEncoding.MarkedConverse.Statement := by
  intro V _ _ G s balanced
  classical
  obtain ⟨I, fi, P, i, f, ht, _, _, hk, hv, he, hr⟩ :=
    MarkedConverse.build (G := G) s (fun U => by
      obtain ⟨L,S,R,_,dis,_,h⟩ := balanced U
      exact ⟨L,S,R,dis,h⟩) Finset.univ ∅ (by simp) (by simp)
  exact ⟨I, fi, inferInstance, ⟨P, ht, f, 4*s, hk, fun v => hv v (Finset.mem_univ v),
    fun {x y} => he x (Finset.mem_univ x) y (Finset.mem_univ y), hr⟩, le_rfl⟩
