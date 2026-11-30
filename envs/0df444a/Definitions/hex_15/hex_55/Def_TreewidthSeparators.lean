-- Prove2me | Definitions.hex_15.hex_55.Def_TreewidthSeparators
-- name    : TreewidthSeparators
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:16:29.706263+00:00
-- url     : https://prove2.me/theorems/1555e4fa-5d1b-4103-88e9-53ac427b08f0
-- title:
--   Balanced separators and edge bounds for graphs of tree-width at most $w$
-- statement:
--   Lemmas about graphs of bounded tree-width (in the sense of `RobertsonSeymour1986.GM5.TreewidthLE`).
--
--   1. **Balanced separation.** If $G$ has tree-width at most $w$ and $W$ is any vertex set, then $G$ has a separation $(A,B)$ with $|A\cap B|\le w+1$ such that each side contains at most $\tfrac23|W|$ of $W\setminus(A\cap B)$ (in the form used to split $W$).
--   2. **Edge bound.** A graph on $n$ vertices of tree-width at most $w$ satisfies $\sum_v \deg(v)\le 2wn$.
--
--   These are the two facts needed to build a tree decomposition of width $O(w)$ in time $2^{O(w)}\,n^2$.
--
--   **Formalization Note.** Sorry-free supporting lemmas. Namespace `TW`.
-- source:
--   Williamson & Shmoys, The Design of Approximation Algorithms (Cambridge Univ. Press, 2011), Section 10.2 (Baker's technique; dynamic programming over tree decompositions of bounded treewidth), and Robertson & Seymour, Graph Minors II (J. Algorithms 7, 1986) for balanced separators of graphs of bounded tree-width.

import Definitions.hex_52.hex_94.Def_RobertsonSeymour1986_GM5_TreewidthLE

-- ===== from Solutions/TW/Sep.lean =====
section
/-! # Balanced separations from tree decompositions -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace TW
open SimpleGraph

/-- In an acyclic graph, two paths from `c` with different second vertices only meet at `c`,
so they join to a path through `c`. -/
theorem path_join {T : Type} {t : SimpleGraph T} (ht : t.IsAcyclic) {c x y : T}
    (p : t.Walk c x) (q : t.Walk c y) (hp : p.IsPath) (hq : q.IsPath)
    (hpn : ¬ p.Nil) (hqn : ¬ q.Nil) (hsnd : p.snd ≠ q.snd) : (p.reverse.append q).IsPath := by
  classical
  rw [Walk.isPath_def, Walk.support_append, Walk.support_reverse]
  have hq' := hq.support_nodup
  rw [Walk.support_eq_cons] at hq'
  rw [List.nodup_append]
  refine ⟨List.nodup_reverse.2 hp.support_nodup, (List.nodup_cons.1 hq').2, ?_⟩
  intro z hz1 z' hz2 hzz
  subst hzz
  rw [List.mem_reverse] at hz1
  have hzc : z ≠ c := fun h => (List.nodup_cons.1 hq').1 (h ▸ hz2)
  have hz2' : z ∈ q.support := by rw [Walk.support_eq_cons]; exact List.mem_cons_of_mem _ hz2
  have heq := (ht.subsingleton_path c z).elim ⟨_, hp.takeUntil hz1⟩ ⟨_, hq.takeUntil hz2'⟩
  have h1 := congrArg (fun r : t.Path c z => r.1.snd) heq
  simp only at h1
  rw [Walk.snd_takeUntil hzc, Walk.snd_takeUntil hzc] at h1
  exact hsnd h1

/-- Packing: numbers each at most half of `N`, summing to at most `N`, split into two groups each at
most two thirds of `N`. -/
theorem pack {ι : Type} [DecidableEq ι] (I : Finset ι) (f : ι → ℕ) (N : ℕ)
    (hsum : ∑ i ∈ I, f i ≤ N) (hsmall : ∀ i ∈ I, 2 * f i ≤ N) :
    ∃ J ⊆ I, 3 * ∑ i ∈ J, f i ≤ 2 * N ∧ 3 * ∑ i ∈ I \ J, f i ≤ 2 * N := by
  set C := I.powerset.filter (fun J => 3 * ∑ i ∈ J, f i ≤ 2 * N)
  have hC : C.Nonempty := ⟨∅, by simp [C]⟩
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image C (fun J => ∑ i ∈ J, f i) hC
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hJ hmax
  refine ⟨J, hJ.1, hJ.2, ?_⟩
  by_contra hc
  have hsplit : ∑ i ∈ J, f i + ∑ i ∈ I \ J, f i = ∑ i ∈ I, f i := by
    rw [add_comm]; exact Finset.sum_sdiff hJ.1
  have hzero : ∀ i ∈ I \ J, f i = 0 := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    have h1 := hmax {i} ⟨by simpa using hi.1, by simp; have := hsmall i hi.1; omega⟩
    simp only [Finset.sum_singleton] at h1
    have h2 := hmax (insert i J) ⟨Finset.insert_subset hi.1 hJ.1, by
      rw [Finset.sum_insert hi.2]; omega⟩
    rw [Finset.sum_insert hi.2] at h2
    omega
  rw [Finset.sum_eq_zero hzero] at hc
  omega


section Dec
variable {V T : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : SimpleGraph T}
  {X : T → Finset V}

open Classical in
/-- Vertices outside the bag of `a` that live on the `b`-side of `a`. -/
noncomputable def side (X : T → Finset V) (t : SimpleGraph T) (a b : T) : Finset V :=
  Finset.univ.filter (fun v => v ∉ X a ∧ ∃ (s : T) (p : t.Walk a s), p.IsPath ∧ ¬ p.Nil ∧ p.snd = b ∧ v ∈ X s)

theorem side_unique (hD : RobertsonSeymour1986.GM5.IsTreeDecomposition G t X) {a b b' : T} {v : V}
    (h1 : v ∈ side X t a b) (h2 : v ∈ side X t a b') : b = b' := by
  classical
  simp only [side, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨hva, s, p, hp, hpn, rfl, hvs⟩ := h1
  obtain ⟨-, s', p', hp', hpn', rfl, hvs'⟩ := h2
  by_contra hne
  have hpath := path_join hD.1.IsAcyclic p p' hp hp' hpn hpn' hne
  have := hD.2.2.2 s a s' _ hpath (by simp)
  exact hva (this (Finset.mem_inter.2 ⟨hvs, hvs'⟩))

theorem mem_side (hD : RobertsonSeymour1986.GM5.IsTreeDecomposition G t X) (a : T) (v : V)
    (hv : v ∉ X a) : ∃ b, t.Adj a b ∧ v ∈ side X t a b := by
  classical
  obtain ⟨s, hs⟩ := hD.2.1 v
  have hsa : s ≠ a := fun h => hv (h ▸ hs)
  obtain ⟨p, hp, -⟩ := hD.1.existsUnique_path a s
  have hpn : ¬ p.Nil := fun h => hsa (h.eq).symm
  refine ⟨p.snd, p.adj_snd hpn, ?_⟩
  simp only [side, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hv, s, p, hp, hpn, rfl, hs⟩

theorem side_noEdge (hD : RobertsonSeymour1986.GM5.IsTreeDecomposition G t X) {a b b' : T} {u v : V}
    (hu : u ∈ side X t a b) (hv : v ∈ side X t a b') (hadj : G.Adj u v) : b = b' := by
  classical
  obtain ⟨s, hus, hvs⟩ := hD.2.2.1 u v hadj
  have hua : u ∉ X a := by simp only [side, Finset.mem_filter] at hu; exact hu.2.1
  have hva : v ∉ X a := by simp only [side, Finset.mem_filter] at hv; exact hv.2.1
  have hsa : s ≠ a := fun h => hua (h ▸ hus)
  obtain ⟨p, hp, -⟩ := hD.1.existsUnique_path a s
  have hpn : ¬ p.Nil := fun h => hsa (h.eq).symm
  have hu' : u ∈ side X t a p.snd := by
    simp only [side, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hua, s, p, hp, hpn, rfl, hus⟩
  have hv' : v ∈ side X t a p.snd := by
    simp only [side, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hva, s, p, hp, hpn, rfl, hvs⟩
  rw [side_unique hD hu hu', side_unique hD hv hv']

theorem side_disj (hD : RobertsonSeymour1986.GM5.IsTreeDecomposition G t X) {a b : T}
    (hab : t.Adj a b) {v : V} (h1 : v ∈ side X t a b) (h2 : v ∈ side X t b a) : False := by
  classical
  simp only [side, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨hva, s, p, hp, hpn, hsnd, hvs⟩ := h1
  obtain ⟨hvb, s', p', hp', hpn', hsnd', hvs'⟩ := h2
  cases p with
  | nil => exact hpn Walk.Nil.nil
  | @cons _ b0 _ h q =>
    simp only [Walk.snd_cons] at hsnd
    subst hsnd
    have hq : q.IsPath := hp.of_cons
    have haq : a ∉ q.support := (Walk.cons_isPath_iff h q).1 hp |>.2
    by_cases hqn : q.Nil
    · have := hqn.eq; subst this; exact hvb hvs
    · have hne : q.snd ≠ p'.snd := by
        rw [hsnd']; intro he
        have := Walk.snd_mem_tail_support hqn
        rw [he] at this
        exact haq (List.mem_of_mem_tail this)
      have hpath := path_join hD.1.IsAcyclic q p' hq hp' hqn hpn' hne
      have := hD.2.2.2 s b0 s' _ hpath (by simp)
      exact hvb (this (Finset.mem_inter.2 ⟨hvs, hvs'⟩))


theorem exists_light [Fintype T] (hD : RobertsonSeymour1986.GM5.IsTreeDecomposition G t X)
    (S : Finset V) : ∃ a, ∀ b, t.Adj a b → 2 * (side X t a b ∩ S).card ≤ S.card := by
  classical
  by_contra hcon
  push_neg at hcon
  choose f hf using hcon
  have hinj : Function.Injective (fun a => (⟨s(a, f a), (hf a).1⟩ : t.edgeSet)) := by
    intro a a' he
    have he' : s(a, f a) = s(a', f a') := congrArg Subtype.val he
    rcases Sym2.eq_iff.1 he' with ⟨rfl, -⟩ | ⟨h1, h2⟩
    · rfl
    · exfalso
      -- a = f a', a' = f a: heavy both ways across the edge {a, f a}
      have hdisj : Disjoint (side X t a (f a) ∩ S) (side X t (f a) a ∩ S) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact side_disj hD (hf a).1 (Finset.mem_inter.1 hv1).1 (Finset.mem_inter.1 hv2).1
      have hsub : (side X t a (f a) ∩ S) ∪ (side X t (f a) a ∩ S) ⊆ S :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hc
      have ha := (hf a).2
      have ha' := (hf a').2
      rw [← h1, ← h2] at ha'
      omega
  have hcard := Fintype.card_le_of_injective _ hinj
  have := hD.1.card_edgeFinset
  have h2 : t.edgeFinset.card = Fintype.card t.edgeSet := by
    unfold SimpleGraph.edgeFinset; exact Set.toFinset_card _
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hcard
  rw [Fintype.card_eq_nat_card] at h2 this
  have h3 : Nat.card {x // x ∈ t.edgeSet} = Nat.card t.edgeSet := rfl
  omega

end Dec

theorem balanced_sep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : ℕ)
    (h : RobertsonSeymour1986.GM5.TreewidthLE G w) (S : Finset V) :
    ∃ Xs A B : Finset V, Xs.card ≤ w + 1 ∧ (∀ v, v ∈ A ∨ v ∈ B ∨ v ∈ Xs) ∧ Disjoint A B ∧
      Disjoint A Xs ∧ Disjoint B Xs ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      3 * (A ∩ S).card ≤ 2 * S.card ∧ 3 * (B ∩ S).card ≤ 2 * S.card := by
  classical
  obtain ⟨T, hT, t, X, hD, hX⟩ := h
  obtain ⟨a, ha⟩ := exists_light hD S
  set I := Finset.univ.filter (fun b => t.Adj a b)
  set g : T → ℕ := fun b => (side X t a b ∩ S).card
  have hpd : ∀ b ∈ I, ∀ b' ∈ I, b ≠ b' → Disjoint (side X t a b ∩ S) (side X t a b' ∩ S) := by
    intro b _ b' _ hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact hne (side_unique hD (Finset.mem_inter.1 h1).1 (Finset.mem_inter.1 h2).1)
  have hsumI : ∑ b ∈ I, g b ≤ S.card := by
    rw [← Finset.card_biUnion hpd]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_right)
  obtain ⟨J, hJI, hJ1, hJ2⟩ := pack I g S.card hsumI (fun b hb => ha b (by simpa [I] using hb))
  refine ⟨X a, J.biUnion (fun b => side X t a b), (I \ J).biUnion (fun b => side X t a b),
    hX a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ X a
    · exact Or.inr (Or.inr hv)
    · obtain ⟨b, hab, hvb⟩ := mem_side hD a v hv
      by_cases hbJ : b ∈ J
      · exact Or.inl (Finset.mem_biUnion.2 ⟨b, hbJ, hvb⟩)
      · exact Or.inr (Or.inl (Finset.mem_biUnion.2 ⟨b, Finset.mem_sdiff.2 ⟨by simpa [I] using hab, hbJ⟩, hvb⟩))
  · rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨b', hb', hvb'⟩ := Finset.mem_biUnion.1 h2
    have := side_unique hD hvb hvb'
    subst this
    exact (Finset.mem_sdiff.1 hb').2 hb
  · rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨b, -, hvb⟩ := Finset.mem_biUnion.1 h1
    simp only [side, Finset.mem_filter] at hvb
    exact hvb.2.1 h2
  · rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨b, -, hvb⟩ := Finset.mem_biUnion.1 h1
    simp only [side, Finset.mem_filter] at hvb
    exact hvb.2.1 h2
  · intro u hu v hv hadj
    obtain ⟨b, hb, hub⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨b', hb', hvb'⟩ := Finset.mem_biUnion.1 hv
    have := side_noEdge hD hub hvb' hadj
    subst this
    exact (Finset.mem_sdiff.1 hb').2 hb
  · rw [Finset.biUnion_inter, Finset.card_biUnion (fun b hb b' hb' hne =>
      hpd b (hJI hb) b' (hJI hb') hne)]
    exact hJ1
  · rw [Finset.biUnion_inter, Finset.card_biUnion (fun b hb b' hb' hne =>
      hpd b (Finset.sdiff_subset hb) b' (Finset.sdiff_subset hb') hne)]
    exact hJ2


end TW
end WSL
end

-- ===== from Solutions/TW/Edge.lean =====
section
/-! # Graphs of tree-width at most `w` have at most `w n` edges -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace TW
open SimpleGraph

section Tree
variable {T : Type} {t : SimpleGraph T}

theorem path_len (ht : t.IsTree) {a b : T} (p : t.Walk a b) (hp : p.IsPath) : p.length = t.dist a b := by
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist a b
  have hqp := q.isPath_of_length_eq_dist hq
  have := (ht.IsAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hqp⟩
  have h := congrArg (fun r : t.Path a b => r.1.length) this
  simp only at h
  rw [h, hq]

theorem dist_lt_of_mem (ht : t.IsTree) {r z x : T} (q : t.Walk r z) (hq : q.IsPath)
    (hx : x ∈ q.support) (hxz : x ≠ z) : t.dist r x < t.dist r z := by
  classical
  rw [← path_len ht _ (hq.takeUntil hx), ← path_len ht q hq]
  have h := congrArg Walk.length (q.take_spec hx)
  rw [Walk.length_append] at h
  have : 0 < (q.dropUntil x hx).length := by
    by_contra h0
    exact hxz (Walk.eq_of_length_eq_zero (p := q.dropUntil x hx) (by omega))
  omega


/-- A path-closed node set: its node nearest to the root lies on the root path of each member. -/
theorem nearest_on_path (ht : t.IsTree) (Z : T → Prop)
    (hZ : ∀ (a b c : T) (p : t.Walk a c), p.IsPath → b ∈ p.support → Z a → Z c → Z b)
    (r z0 s : T) (hz0 : Z z0) (hmin : ∀ z, Z z → t.dist r z0 ≤ t.dist r z) (hs : Z s)
    (P : t.Walk r s) (hP : P.IsPath) : z0 ∈ P.support := by
  classical
  obtain ⟨q, hq, -⟩ := ht.existsUnique_path r z0
  obtain ⟨p0, hp0, -⟩ := ht.existsUnique_path z0 s
  have hpath : (q.append p0).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    have hp0' := hp0.support_nodup
    rw [← Walk.cons_tail_support] at hp0'
    refine ⟨hq.support_nodup, (List.nodup_cons.1 hp0').2, ?_⟩
    intro x hx1 x' hx2 hxx
    subst hxx
    have hxz : x ≠ z0 := fun h => (List.nodup_cons.1 hp0').1 (h ▸ hx2)
    have hx2' : x ∈ p0.support := by rw [← Walk.cons_tail_support]; exact List.mem_cons_of_mem _ hx2
    have hZx : Z x := hZ z0 x s p0 hp0 hx2' hz0 hs
    have := dist_lt_of_mem ht q hq hx1 hxz
    have := hmin x hZx
    omega
  have := (ht.IsAcyclic.subsingleton_path r s).elim ⟨P, hP⟩ ⟨_, hpath⟩
  have h := congrArg (fun r : t.Path r s => r.1.support) this
  simp only at h
  rw [h, Walk.mem_support_append_iff]
  exact Or.inl q.end_mem_support

/-- If `x` and `y` lie on a root path and `x` is not farther from the root, `y` lies on the part
of the path after `x`. -/
theorem mem_dropUntil [DecidableEq T] (ht : t.IsTree) {r s x y : T} (P : t.Walk r s) (hP : P.IsPath)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hd : t.dist r x ≤ t.dist r y) :
    y ∈ (P.dropUntil x hx).support := by
  classical
  by_cases hxy : y = x
  · subst hxy; exact (P.dropUntil y hx).start_mem_support
  have hsp := congrArg Walk.support (P.take_spec hx)
  have hy' : y ∈ ((P.takeUntil x hx).append (P.dropUntil x hx)).support := hsp ▸ hy
  rw [Walk.mem_support_append_iff] at hy'
  rcases hy' with hy | hy
  · have := dist_lt_of_mem ht (P.takeUntil x hx) (hP.takeUntil hx) hy hxy
    omega
  · exact hy

end Tree

section Dec
variable {V T : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : SimpleGraph T}
  {X : T → Finset V}

theorem degenerate [Fintype T] [DecidableRel G.Adj] (hD : RobertsonSeymour1986.GM5.IsTreeDecomposition G t X) (w : ℕ)
    (hX : ∀ s, (X s).card ≤ w + 1) (U : Finset V) (hU : U.Nonempty) :
    ∃ u ∈ U, (U.filter (G.Adj u)).card ≤ w := by
  classical
  have ht := hD.1
  obtain ⟨r⟩ := ht.connected.nonempty
  have hZ : ∀ v : V, ∀ (a b c : T) (p : t.Walk a c), p.IsPath → b ∈ p.support →
      v ∈ X a → v ∈ X c → v ∈ X b := fun v a b c p hp hb ha hc =>
    hD.2.2.2 a b c p hp hb (Finset.mem_inter.2 ⟨ha, hc⟩)
  have htop : ∀ v : V, ∃ z, v ∈ X z ∧ ∀ z', v ∈ X z' → t.dist r z ≤ t.dist r z' := by
    intro v
    obtain ⟨s0, hs0⟩ := hD.2.1 v
    obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun z => v ∈ X z))
      (fun z => t.dist r z) ⟨s0, by simp [hs0]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hmin
    exact ⟨z, hz, hmin⟩
  choose top htopX htopmin using htop
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image U (fun v => t.dist r (top v)) hU
  refine ⟨u, hu, ?_⟩
  have hsub : U.filter (G.Adj u) ⊆ (X (top u)).erase u := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨s, hus, hys⟩ := hD.2.2.1 u y hy.2
    obtain ⟨P, hP, -⟩ := ht.existsUnique_path r s
    have h1 := nearest_on_path ht (fun z => u ∈ X z) (hZ u) r (top u) s (htopX u) (htopmin u) hus P hP
    have h2 := nearest_on_path ht (fun z => y ∈ X z) (hZ y) r (top y) s (htopX y) (htopmin y) hys P hP
    have hd := hmax y hy.1
    have h3 := mem_dropUntil ht P hP h2 h1 hd
    have := hZ y (top y) (top u) s _ (hP.dropUntil h2) h3 (htopX y) hys
    exact Finset.mem_erase.2 ⟨fun h => G.loopless.irrefl u (h ▸ hy.2), this⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (htopX u)] at this
  have := hX (top u)
  omega

end Dec

/-- Sum of degrees inside `U`. -/
theorem degsum_le {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : ℕ)
    (hdeg : ∀ U : Finset V, U.Nonempty → ∃ u ∈ U, (U.filter (G.Adj u)).card ≤ w) (U : Finset V) :
    ∑ v ∈ U, (U.filter (G.Adj v)).card ≤ 2 * w * U.card := by
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with h | hne
    · subst h; simp
    obtain ⟨u, hu, hdu⟩ := hdeg U hne
    set U' := U.erase u
    have ih' := ih U' (Finset.erase_ssubset hu)
    have hsplit : ∀ v ∈ U', (U.filter (G.Adj v)).card =
        (U'.filter (G.Adj v)).card + (if G.Adj v u then 1 else 0) := by
      intro v hv
      have hU : U = insert u U' := (Finset.insert_erase hu).symm
      rw [hU, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp [U'])]
      · simp
    have hsym : ∑ v ∈ U', (if G.Adj v u then 1 else 0) = (U.filter (G.Adj u)).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp only [Finset.mem_filter, U', Finset.mem_erase]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => G.loopless.irrefl u (h ▸ h2), h1⟩, h2.symm⟩
    rw [← Finset.add_sum_erase U _ hu, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsym]
    have hc : U.card = U'.card + 1 := (Finset.card_erase_add_one hu).symm
    rw [hc]
    nlinarith

theorem edge_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : ℕ) (h : RobertsonSeymour1986.GM5.TreewidthLE G w) :
    ∑ v, (Finset.univ.filter (G.Adj v)).card ≤ 2 * w * Fintype.card V := by
  obtain ⟨T, hT, t, X, hD, hX⟩ := h
  exact degsum_le G w (fun U hU => degenerate hD w hX U hU) Finset.univ

end TW
end WSL
end


