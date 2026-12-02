-- Prove2me | solution 1 for DisjointPathsDAG.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:19:23.573241+00:00
-- url     : https://prove2.me/submissions/f5041c64-8c06-4f04-b190-9902c14e8f41

import Mathlib
import Definitions.hex_47.hex_bf.Def_DisjointPathsDAG_FirstEvent

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DisjointPathsDAG.Dev.L42

open DisjointPathsDAG

section walk

variable {α β : Type} {tl hd : α → β} {ok : α → Prop}

lemma walk_append : ∀ (p q : List α) (a b : β), IsWalkOf tl hd ok a b (p ++ q) ↔
    ∃ c, IsWalkOf tl hd ok a c p ∧ IsWalkOf tl hd ok c b q
  | [], q, a, b => by simp [IsWalkOf]
  | e :: p, q, a, b => by
    simp only [List.cons_append, IsWalkOf]
    rw [walk_append p q]
    constructor
    · rintro ⟨h1, h2, c, h3, h4⟩
      exact ⟨c, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨c, ⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, c, h3, h4⟩

/-- The endpoint of a walk started at `a`. -/
def endv (hd : α → β) : β → List α → β
  | a, [] => a
  | _, c :: q => endv hd (hd c) q

lemma walk_endv : ∀ (p : List α) (a b : β), IsWalkOf tl hd ok a b p → endv hd a p = b
  | [], a, b, h => by simpa [endv, IsWalkOf] using h
  | c :: q, a, b, h => by
    obtain ⟨_, _, h3⟩ := h
    exact walk_endv q _ b h3

lemma walk_end_mem : ∀ (p : List α) (a b : β), IsWalkOf tl hd ok a b p → b ∈ walkVerts hd a p
  | [], a, b, h => by
    have : a = b := h
    simp [walkVerts, this]
  | c :: q, a, b, h => by
    obtain ⟨_, _, h3⟩ := h
    have := walk_end_mem q _ b h3
    simp only [walkVerts, List.map_cons, List.mem_cons] at this ⊢
    tauto

lemma walkVerts_append (p q : List α) (a : β) :
    walkVerts hd a (p ++ q) = walkVerts hd a p ++ q.map hd := by
  simp [walkVerts]

variable [Preorder β]

lemma walk_bounds (hlt : ∀ c, ok c → tl c < hd c) : ∀ (p : List α) (a b : β),
    IsWalkOf tl hd ok a b p → a ≤ b ∧ ∀ c ∈ p, a < hd c ∧ hd c ≤ b
  | [], a, b, h => by
    have : a = b := h
    subst this
    simp
  | c :: q, a, b, h => by
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨ih1, ih2⟩ := walk_bounds hlt q (hd c) b h3
    have hc : a < hd c := h2 ▸ hlt c h1
    refine ⟨(hc.trans_le ih1).le, ?_⟩
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hq
    · exact ⟨hc, ih1⟩
    · obtain ⟨u, v⟩ := ih2 c' hq
      exact ⟨hc.trans u, v⟩

lemma walk_verts_ge (hlt : ∀ c, ok c → tl c < hd c) (p : List α) (a b : β)
    (h : IsWalkOf tl hd ok a b p) : ∀ x ∈ walkVerts hd a p, a ≤ x ∧ x ≤ b := by
  obtain ⟨h1, h2⟩ := walk_bounds hlt p a b h
  intro x hx
  simp only [walkVerts, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨c, hc, rfl⟩
  · exact ⟨le_refl _, h1⟩
  · exact ⟨(h2 c hc).1.le, (h2 c hc).2⟩

lemma walk_nodup (hlt : ∀ c, ok c → tl c < hd c) : ∀ (p : List α) (a b : β),
    IsWalkOf tl hd ok a b p → (walkVerts hd a p).Nodup
  | [], a, b, _ => by simp [walkVerts]
  | c :: q, a, b, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have hc : a < hd c := h2 ▸ hlt c h1
    have ih := walk_nodup hlt q (hd c) b h3
    have : walkVerts hd a (c :: q) = a :: walkVerts hd (hd c) q := by simp [walkVerts]
    rw [this, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hm
    have := (walk_verts_ge hlt q (hd c) b h3 a hm).1
    exact absurd (hc.trans_le this) (lt_irrefl _)

end walk

lemma mem_listsUpTo {α : Type} [Fintype α] (L : ℕ) (p : List α) :
    p ∈ listsUpTo α L ↔ p.length ≤ L := by
  classical
  unfold listsUpTo
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, v, rfl⟩
    simp only [List.Vector.toList_length]
    omega
  · intro h
    exact ⟨p.length, by omega, ⟨p, rfl⟩, rfl⟩


section cut

variable {α β : Type} {tl hd : α → β} {ok : α → Prop} [LinearOrder β]

lemma drop_gt (hlt : ∀ c, ok c → tl c < hd c) (W : β) : ∀ (p : List α) (a b : β),
    IsWalkOf tl hd ok a b p → ∀ c ∈ p.dropWhile (fun c => decide (hd c ≤ W)), W < hd c
  | [], a, b, _, c, hc => by simp at hc
  | c :: q, a, b, h, c', hc' => by
    obtain ⟨h1, h2, h3⟩ := h
    by_cases hW : hd c ≤ W
    · rw [List.dropWhile_cons_of_pos (by simpa using hW)] at hc'
      exact drop_gt hlt W q (hd c) b h3 c' hc'
    · rw [List.dropWhile_cons_of_neg (by simpa using hW)] at hc'
      rcases List.mem_cons.1 hc' with rfl | hq
      · exact not_le.1 hW
      · have := (walk_bounds hlt q (hd c) b h3).2 c' hq
        exact (not_le.1 hW).trans this.1

lemma cut_decomp (hlt : ∀ c, ok c → tl c < hd c) (W : β) (p : List α) (a b : β)
    (h : IsWalkOf tl hd ok a b p) (haW : a ≤ W) :
    IsWalkOf tl hd ok a (endv hd a (p.takeWhile (fun c => decide (hd c ≤ W))))
        (p.takeWhile (fun c => decide (hd c ≤ W))) ∧
      IsWalkOf tl hd ok (endv hd a (p.takeWhile (fun c => decide (hd c ≤ W)))) b
        (p.dropWhile (fun c => decide (hd c ≤ W))) ∧
      endv hd a (p.takeWhile (fun c => decide (hd c ≤ W))) ≤ W ∧
      ∀ c ∈ p.dropWhile (fun c => decide (hd c ≤ W)), W < hd c := by
  have hp := List.takeWhile_append_dropWhile (p := fun c => decide (hd c ≤ W)) (l := p)
  have hE := drop_gt hlt W p a b h
  have h' : IsWalkOf tl hd ok a b (p.takeWhile (fun c => decide (hd c ≤ W)) ++
      p.dropWhile (fun c => decide (hd c ≤ W))) := by rw [hp]; exact h
  rw [walk_append] at h'
  obtain ⟨c, h1, h2⟩ := h'
  have hc := walk_endv _ _ _ h1
  rw [hc]
  refine ⟨h1, h2, ?_, hE⟩
  have hm := walk_end_mem _ _ _ h1
  simp only [walkVerts, List.mem_cons, List.mem_map] at hm
  rcases hm with rfl | ⟨c', hc', rfl⟩
  · exact haW
  · simpa using List.mem_takeWhile_imp hc'

lemma cut_append (W : β) : ∀ (p1 p2 : List α), (∀ c ∈ p1, hd c ≤ W) → (∀ c ∈ p2, W < hd c) →
    (p1 ++ p2).takeWhile (fun c => decide (hd c ≤ W)) = p1 ∧
    (p1 ++ p2).dropWhile (fun c => decide (hd c ≤ W)) = p2
  | [], p2, _, h2 => by
    cases p2 with
    | nil => simp
    | cons c q =>
      have := h2 c (by simp)
      simp [List.takeWhile_cons, List.dropWhile_cons, not_le.2 this]
  | c :: q, p2, h1, h2 => by
    have hc := h1 c (by simp)
    have := cut_append W q p2 (fun c' hc' => h1 c' (by simp [hc'])) h2
    simp [List.takeWhile_cons, List.dropWhile_cons, hc, this.1, this.2]

end cut

variable {n m k : ℕ}

lemma x_lt (S : Setting n m k) (hS : S.G.IsTopo) (i : Fin k) (c : XArc m) (_ : xok S i c) :
    xtail S i c < xhead S i c := by
  rcases c with e | b
  · have := hS e
    simp only [xtail, xhead, real, Fin.mk_lt_mk]
    omega
  · cases b
    · simp only [xtail, xhead, src, real, Fin.mk_lt_mk]
      omega
    · simp only [xtail, xhead, snk, real, Fin.mk_lt_mk]
      omega

lemma mem_xpaths (S : Setting n m k) (hS : S.G.IsTopo) (i : Fin k) (a b : XV k n)
    (p : List (XArc m)) :
    p ∈ xpaths S i a b ↔ IsWalkOf (xtail S i) (xhead S i) (xok S i) a b p := by
  classical
  unfold xpaths pathsOf
  rw [Finset.mem_filter, mem_listsUpTo]
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  · intro h
    have hn := walk_nodup (x_lt S hS i) p a b h
    have := hn.length_le_card
    simp only [walkVerts, List.length_cons, List.length_map, Fintype.card_fin] at this
    exact ⟨by simp only [Fintype.card_fin]; omega, h, hn⟩

section tuple

variable (S : Setting n m k)

/-- The cut predicate. -/
def cutP (i : Fin k) (w : Fin n) : XArc m → Bool := fun c => decide (xhead S i c ≤ real w)

/-- The prefix of a path at the cut `w`. -/
def cutT (i : Fin k) (w : Fin n) (p : List (XArc m)) : List (XArc m) := p.takeWhile (cutP S i w)

/-- The suffix of a path at the cut `w`. -/
def cutE (i : Fin k) (w : Fin n) (p : List (XArc m)) : List (XArc m) := p.dropWhile (cutP S i w)

/-- The last vertex of the prefix. -/
def cutD (i : Fin k) (w : Fin n) (p : List (XArc m)) : XV k n :=
  endv (xhead S i) (src i) (cutT S i w p)

open Classical in
/-- Paths from `d` to `b` whose vertices after `d` all follow `w`. -/
noncomputable def Kp (i : Fin k) (w : Fin n) (d b : XV k n) : Finset (List (XArc m)) :=
  (xpaths S i d b).filter (fun p => ∀ v ∈ p.map (xhead S i), real w < v)

lemma src_le_real (i : Fin k) (w : Fin n) : (src i : XV k n) ≤ real w := by
  simp only [src, real, Fin.mk_le_mk]
  omega

variable {S}

lemma cut_mem (hS : S.G.IsTopo) (i : Fin k) (w : Fin n) (b : XV k n) (p : List (XArc m))
    (hp : p ∈ xpaths S i (src i) b) :
    cutD S i w p ≤ real w ∧ cutT S i w p ∈ xpaths S i (src i) (cutD S i w p) ∧
      cutE S i w p ∈ Kp S i w (cutD S i w p) b := by
  rw [mem_xpaths S hS] at hp
  obtain ⟨h1, h2, h3, h4⟩ := cut_decomp (x_lt S hS i) (real w) p _ _ hp (src_le_real i w)
  refine ⟨h3, (mem_xpaths S hS _ _ _ _).2 h1, ?_⟩
  unfold Kp
  rw [Finset.mem_filter, mem_xpaths S hS]
  refine ⟨h2, ?_⟩
  intro v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
  exact h4 c hc

lemma cut_inv (hS : S.G.IsTopo) (i : Fin k) (w : Fin n) (d b : XV k n) (p1 p2 : List (XArc m))
    (hd : d ≤ real w) (h1 : p1 ∈ xpaths S i (src i) d) (h2 : p2 ∈ Kp S i w d b) :
    p1 ++ p2 ∈ xpaths S i (src i) b ∧ cutT S i w (p1 ++ p2) = p1 ∧ cutE S i w (p1 ++ p2) = p2 ∧
      cutD S i w (p1 ++ p2) = d := by
  unfold Kp at h2
  rw [Finset.mem_filter, mem_xpaths S hS] at h2
  rw [mem_xpaths S hS] at h1
  have hw1 := (walk_bounds (x_lt S hS i) p1 _ _ h1).2
  have hc := cut_append (hd := xhead S i) (real w) p1 p2
    (fun c hc => (hw1 c hc).2.trans hd)
    (fun c hc => h2.2 _ (List.mem_map_of_mem hc))
  have e1 : cutT S i w (p1 ++ p2) = p1 := hc.1
  refine ⟨(mem_xpaths S hS _ _ _ _).2 ((walk_append _ _ _ _).2 ⟨d, h1, h2.1⟩), e1, hc.2, ?_⟩
  unfold cutD
  rw [e1]
  exact walk_endv _ _ _ h1

/-- The set of cut vertices. -/
def Dset (S : Setting n m k) (w : Fin n) : Finset (Fin k → XV k n) :=
  Fintype.piFinset fun _ => Finset.univ.filter (fun d : XV k n => d ≤ real w)

/-- The set of suffix tuples. -/
noncomputable def Qset (S : Setting n m k) (w : Fin n) (d e : Fin k → XV k n) :
    Finset (Fin k → List (XArc m)) :=
  Fintype.piFinset fun i => Kp S i w (d i) (e i)

lemma tuple_cut {M : Type} [AddCommMonoid M] (hS : S.G.IsTopo) (e : Fin k → XV k n) (w : Fin n)
    (G : (Fin k → List (XArc m)) → M) :
    ∑ A ∈ Omega S e, G A =
      ∑ d ∈ Dset S w, ∑ P ∈ Omega S d, ∑ Q ∈ Qset S w d e, G (fun i => P i ++ Q i) := by
  have : ∑ d ∈ Dset S w, ∑ P ∈ Omega S d, ∑ Q ∈ Qset S w d e, G (fun i => P i ++ Q i) =
      ∑ x ∈ (Dset S w).sigma (fun d => Omega S d ×ˢ Qset S w d e),
        G (fun i => x.2.1 i ++ x.2.2 i) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_product]
  rw [this]
  refine Finset.sum_nbij'
    (fun A => (⟨fun i => cutD S i w (A i), (fun i => cutT S i w (A i), fun i => cutE S i w (A i))⟩ :
      Σ _ : Fin k → XV k n, (Fin k → List (XArc m)) × (Fin k → List (XArc m))))
    (fun x => fun i => x.2.1 i ++ x.2.2 i) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Omega, Fintype.mem_piFinset] at hA
    simp only [Finset.mem_sigma, Dset, Omega, Qset, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun i => (cut_mem hS i w _ _ (hA i)).1, fun i => (cut_mem hS i w _ _ (hA i)).2.1,
      fun i => (cut_mem hS i w _ _ (hA i)).2.2⟩
  · rintro ⟨d, P, Q⟩ hx
    simp only [Finset.mem_sigma, Dset, Omega, Qset, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Omega, Fintype.mem_piFinset]
    exact fun i => (cut_inv hS i w _ _ _ _ (hx.1 i) (hx.2.1 i) (hx.2.2 i)).1
  · intro A hA
    funext i
    simp only [Omega, Fintype.mem_piFinset] at hA
    exact List.takeWhile_append_dropWhile
  · rintro ⟨d, P, Q⟩ hx
    simp only [Finset.mem_sigma, Dset, Omega, Qset, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hh := fun i => cut_inv hS i w _ _ _ _ (hx.1 i) (hx.2.1 i) (hx.2.2 i)
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq]
    exact ⟨funext fun i => (hh i).2.2.2, funext fun i => (hh i).2.1, funext fun i => (hh i).2.2.1⟩
  · intro A _
    congr 1
    funext i
    exact (List.takeWhile_append_dropWhile).symm

end tuple

section earliest

variable {S : Setting n m k}

/-- The set of labels whose cut vertex is `w`. -/
def TT (w : Fin n) (d : Fin k → XV k n) : Finset (Fin k) :=
  Finset.univ.filter (fun i => d i = real w)

/-- The intersection condition of the prefix table. -/
abbrev CondT (S : Setting n m k) (T : Finset (Fin k)) (w : Fin n) (P : Fin k → List (XArc m)) :
    Prop :=
  ∀ i j, i ≠ j → if i ∈ T ∧ j ∈ T then tupleVerts S P i ∩ tupleVerts S P j = {real w}
    else Disjoint (tupleVerts S P i) (tupleVerts S P j)

lemma mem_tv (A : Fin k → List (XArc m)) (i : Fin k) (u : XV k n) :
    u ∈ tupleVerts S A i ↔ u ∈ walkVerts (xhead S i) (src i) (A i) := by
  simp [tupleVerts]

lemma tv_append (P Q : Fin k → List (XArc m)) (i : Fin k) (u : XV k n) :
    u ∈ tupleVerts S (fun i => P i ++ Q i) i ↔
      u ∈ tupleVerts S P i ∨ u ∈ (Q i).map (xhead S i) := by
  rw [mem_tv, mem_tv, walkVerts_append, List.mem_append]

lemma tv_le (hS : S.G.IsTopo) (d : Fin k → XV k n) (P : Fin k → List (XArc m))
    (hP : P ∈ Omega S d) (i : Fin k) (u : XV k n) (hu : u ∈ tupleVerts S P i) : u ≤ d i := by
  simp only [Omega, Fintype.mem_piFinset] at hP
  exact (walk_verts_ge (x_lt S hS i) _ _ _ ((mem_xpaths S hS _ _ _ _).1 (hP i)) u ((mem_tv P i u).1 hu)).2

lemma end_mem_tv (hS : S.G.IsTopo) (d : Fin k → XV k n) (P : Fin k → List (XArc m))
    (hP : P ∈ Omega S d) (i : Fin k) : d i ∈ tupleVerts S P i := by
  simp only [Omega, Fintype.mem_piFinset] at hP
  exact (mem_tv P i _).2 (walk_end_mem _ _ _ ((mem_xpaths S hS _ _ _ _).1 (hP i)))

lemma earliest_iff (hS : S.G.IsTopo) (w : Fin n) (d : Fin k → XV k n) (hd : d ∈ Dset S w)
    (P : Fin k → List (XArc m)) (hP : P ∈ Omega S d) (Q : Fin k → List (XArc m))
    (hQ : ∀ i, ∀ v ∈ (Q i).map (xhead S i), real w < v) :
    IsEarliestCollision S (fun i => P i ++ Q i) w ↔ 2 ≤ (TT w d).card ∧ CondT S (TT w d) w P := by
  have hd' : ∀ i, d i ≤ real w := by
    intro i
    simp only [Dset, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact hd i
  have hmemT : ∀ i, i ∈ TT w d ↔ d i = real w := by
    intro i
    simp [TT]
  -- membership of `real w` in the vertex set of a label
  have hw : ∀ i, real w ∈ tupleVerts S P i ↔ i ∈ TT w d := by
    intro i
    rw [hmemT]
    constructor
    · intro h
      exact le_antisymm (hd' i) (tv_le hS d P hP i _ h)
    · intro h
      rw [← h]
      exact end_mem_tv hS d P hP i
  have hnQ : ∀ i u, u ≤ real w → u ∉ (Q i).map (xhead S i) := by
    intro i u hu hm
    exact absurd (hQ i u hm) (not_lt.2 hu)
  constructor
  · rintro ⟨⟨i, j, hij, hi, hj⟩, hmin⟩
    have hi' := (hw i).1 (((tv_append P Q i _).1 hi).resolve_right (hnQ i _ le_rfl))
    have hj' := (hw j).1 (((tv_append P Q j _).1 hj).resolve_right (hnQ j _ le_rfl))
    refine ⟨Finset.one_lt_card.2 ⟨i, hi', j, hj', hij⟩, ?_⟩
    intro i j hij
    have hcol : ∀ u, u ∈ tupleVerts S P i → u ∈ tupleVerts S P j → real w ≤ u := by
      intro u h1 h2
      exact hmin u ⟨i, j, hij, (tv_append P Q i u).2 (Or.inl h1), (tv_append P Q j u).2 (Or.inl h2)⟩
    by_cases hT : i ∈ TT w d ∧ j ∈ TT w d
    · rw [if_pos hT]
      ext u
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        refine le_antisymm ?_ (hcol u h1 h2)
        exact (tv_le hS d P hP i u h1).trans ((hmemT i).1 hT.1).le
      · rintro rfl
        exact ⟨(hw i).2 hT.1, (hw j).2 hT.2⟩
    · rw [if_neg hT]
      rw [Finset.disjoint_left]
      intro u h1 h2
      have h3 := hcol u h1 h2
      have h4 := tv_le hS d P hP i u h1
      have h5 := tv_le hS d P hP j u h2
      rcases not_and_or.1 hT with h | h
      · have : d i < real w := lt_of_le_of_ne (hd' i) (fun e => h ((hmemT i).2 e))
        exact absurd (h3.trans h4) (not_le.2 this)
      · have : d j < real w := lt_of_le_of_ne (hd' j) (fun e => h ((hmemT j).2 e))
        exact absurd (h3.trans h5) (not_le.2 this)
  · rintro ⟨hc, hcond⟩
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hc
    refine ⟨⟨i, j, hij, (tv_append P Q i _).2 (Or.inl ((hw i).2 hi)),
      (tv_append P Q j _).2 (Or.inl ((hw j).2 hj))⟩, ?_⟩
    rintro u ⟨i', j', hij', h1, h2⟩
    by_contra hlt
    rw [not_le] at hlt
    have h1' := ((tv_append P Q i' u).1 h1).resolve_right (hnQ i' u hlt.le)
    have h2' := ((tv_append P Q j' u).1 h2).resolve_right (hnQ j' u hlt.le)
    have := hcond i' j' hij'
    by_cases hT : i' ∈ TT w d ∧ j' ∈ TT w d
    · rw [if_pos hT] at this
      have : u ∈ tupleVerts S P i' ∩ tupleVerts S P j' := Finset.mem_inter.2 ⟨h1', h2'⟩
      rw [‹tupleVerts S P i' ∩ tupleVerts S P j' = {real w}›] at this
      exact absurd (Finset.mem_singleton.1 this) hlt.ne
    · rw [if_neg hT] at this
      exact Finset.disjoint_left.1 this h1' h2'

end earliest

section part1

variable {S : Setting n m k} {R : Type} [CommRing R] (x : Fin m → R)

lemma xpathWt_append (p q : List (XArc m)) : xpathWt x (p ++ q) = xpathWt x p * xpathWt x q := by
  simp [xpathWt]

lemma tupleWt_append (P Q : Fin k → List (XArc m)) :
    tupleWt x (fun i => P i ++ Q i) = tupleWt x P * tupleWt x Q := by
  simp only [tupleWt, xpathWt_append, Finset.prod_mul_distrib]

lemma kker_eq (i : Fin k) (w : Fin n) (c e : XV k n) :
    Kker S x i w c e = ∑ p ∈ Kp S i w c e, xpathWt x p := by
  classical
  unfold Kker Kp
  congr 1

lemma kker_self (hS : S.G.IsTopo) (i : Fin k) (w : Fin n) (e : XV k n) :
    Kker S x i w (real w) e = Npath S x i (real w) e := by
  classical
  rw [kker_eq, Npath]
  unfold Kp
  rw [Finset.filter_true_of_mem]
  intro p hp v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
  exact ((walk_bounds (x_lt S hS i) _ _ _ ((mem_xpaths S hS _ _ _ _).1 hp)).2 c hc).1

lemma lam_eq (T : Finset (Fin k)) (v : Fin n) (c : Fin k → XV k n) :
    Lam S x T v c = ∑ A ∈ Omega S (endpt T v c), if CondT S T v A then tupleWt x A else 0 := by
  classical
  unfold Lam
  rw [Finset.sum_filter]

lemma prodK (hS : S.G.IsTopo) (T : Finset (Fin k)) (w : Fin n) (d e : Fin k → XV k n)
    (hd : ∀ i ∈ T, d i = real w) :
    (∏ i ∈ Finset.univ.filter (· ∉ T), Kker S x i w (d i) (e i)) *
      ∏ i ∈ T, Npath S x i (real w) (e i) = ∏ i, Kker S x i w (d i) (e i) := by
  classical
  have : ∏ i ∈ T, Npath S x i (real w) (e i) = ∏ i ∈ T, Kker S x i w (d i) (e i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hd i hi, kker_self x hS]
  rw [this]
  have h2 : ∏ i ∈ T, Kker S x i w (d i) (e i) =
      ∏ i ∈ Finset.univ.filter (· ∈ T), Kker S x i w (d i) (e i) := by
    congr 1
    ext i
    simp
  rw [h2, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

end part1

section part1b

variable {S : Setting n m k} {R : Type} [CommRing R] (x : Fin m → R)

open Classical in
lemma stepA (hS : S.G.IsTopo) (e : Fin k → XV k n) (w : Fin n) :
    ∑ A ∈ (Omega S e).filter (fun A => IsEarliestCollision S A w), tupleWt x A =
      ∑ d ∈ Dset S w, ∑ P ∈ Omega S d,
        if (2 ≤ (TT w d).card ∧ CondT S (TT w d) w P) then
          tupleWt x P * ∏ i, Kker S x i w (d i) (e i) else 0 := by
  classical
  rw [Finset.sum_filter, tuple_cut hS e w]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun P hP => ?_
  have hQ : ∀ Q ∈ Qset S w d e, ∀ i, ∀ v ∈ (Q i).map (xhead S i), real w < v := by
    intro Q hQ i
    simp only [Qset, Fintype.mem_piFinset] at hQ
    have := hQ i
    unfold Kp at this
    rw [Finset.mem_filter] at this
    exact this.2
  have h1 : ∀ Q ∈ Qset S w d e,
      (if IsEarliestCollision S (fun i => P i ++ Q i) w then tupleWt x (fun i => P i ++ Q i)
        else 0) =
      if (2 ≤ (TT w d).card ∧ CondT S (TT w d) w P) then tupleWt x P * tupleWt x Q else 0 := by
    intro Q hQm
    rw [tupleWt_append]
    simp only [earliest_iff hS w d hd P hP Q (hQ Q hQm)]
  rw [Finset.sum_congr rfl h1]
  by_cases hC : 2 ≤ (TT w d).card ∧ CondT S (TT w d) w P
  · simp only [if_pos hC]
    rw [← Finset.mul_sum]
    congr 1
    simp only [tupleWt, Qset]
    rw [← Finset.prod_univ_sum (fun i => Kp S i w (d i) (e i)) (fun i p => xpathWt x p)]
    exact Finset.prod_congr rfl fun i _ => (kker_eq x i w _ _).symm
  · simp [if_neg hC]

lemma stepB (hS : S.G.IsTopo) (e : Fin k → XV k n) (w : Fin n) :
    Bw S x w e =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T => 2 ≤ T.card),
        ∑ d ∈ (Dset S w).filter (fun d => TT w d = T), ∑ P ∈ Omega S d,
          if CondT S T w P then tupleWt x P * ∏ i, Kker S x i w (d i) (e i) else 0 := by
  classical
  unfold Bw
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold Yt
  rw [Finset.sum_mul]
  refine Finset.sum_congr ?_ fun d hd => ?_
  · ext d
    rw [Finset.mem_filter]
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Dset, Finset.mem_univ, true_and, TT]
    constructor
    · intro h
      have h' : ∀ i, (i ∈ T → d i = real w) ∧ (i ∉ T → d i < real w) := by
        intro i
        have := h i
        by_cases hi : i ∈ T
        · simp only [hi, if_true, Finset.mem_singleton] at this
          simp [hi, this]
        · simp only [hi, if_false, Finset.mem_filter, Finset.mem_univ, true_and] at this
          simp [hi, this]
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i ∈ T
        · exact ((h' i).1 hi).le
        · exact ((h' i).2 hi).le
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hd
          by_contra hi
          exact absurd hd (ne_of_lt ((h' i).2 hi))
        · exact fun hi => (h' i).1 hi
    · rintro ⟨h1, h2⟩ i
      have hT : ∀ i, i ∈ T ↔ d i = real w := by
        intro i
        rw [← h2]
        simp
      by_cases hi : i ∈ T
      · simp [hi, (hT i).1 hi]
      · simp only [hi, if_false, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_ne (h1 i) (fun h => hi ((hT i).2 h))
  · have hdT : ∀ i ∈ T, d i = real w := by
      intro i hi
      have h := (Finset.mem_filter.1 hd).2
      rw [← h] at hi
      simpa [TT] using hi
    have hend : endpt T w d = d := by
      funext i
      by_cases hi : i ∈ T
      · simp [endpt, hi, hdT i hi]
      · simp [endpt, hi]
    rw [lam_eq, hend, mul_assoc, prodK x hS T w d e hdT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases hC : CondT S T w P
    · simp [if_pos hC]
    · simp [if_neg hC]

open Classical in
theorem part1 (hS : S.G.IsTopo) (e : Fin k → XV k n) (w : Fin n) :
    ∑ A ∈ (Omega S e).filter (fun A => IsEarliestCollision S A w), tupleWt x A = Bw S x w e := by
  classical
  rw [stepA x hS, stepB x hS]
  have h1 : ∑ d ∈ Dset S w, ∑ P ∈ Omega S d,
        (if (2 ≤ (TT w d).card ∧ CondT S (TT w d) w P) then
          tupleWt x P * ∏ i, Kker S x i w (d i) (e i) else 0) =
      ∑ d ∈ (Dset S w).filter (fun d => 2 ≤ (TT w d).card), ∑ P ∈ Omega S d,
        (if CondT S (TT w d) w P then
          tupleWt x P * ∏ i, Kker S x i w (d i) (e i) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases ha : 2 ≤ (TT w d).card
    · rw [if_pos ha]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp [ha]
    · rw [if_neg ha]
      simp [ha]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := TT w)
    (t := (Finset.univ : Finset (Finset (Fin k))).filter (fun T => 2 ≤ T.card))
    (fun d hd => by simpa using (Finset.mem_filter.1 hd).2)]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT2 : 2 ≤ T.card := by simpa using hT
  have hset : ((Dset S w).filter (fun d => 2 ≤ (TT w d).card)).filter (fun d => TT w d = T) =
      (Dset S w).filter (fun d => TT w d = T) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by rw [h3]; exact hT2⟩, h3⟩
  rw [hset]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := (Finset.mem_filter.1 hd).2
  rw [this]

end part1b

section part2

variable {S : Setting n m k} {R : Type} [CommRing R] (x : Fin m → R)

lemma mem_tv_cases (A : Fin k → List (XArc m)) (i : Fin k) (u : XV k n)
    (hu : u ∈ tupleVerts S A i) : u = src i ∨ (∃ v, u = real v) ∨ u = snk i := by
  rw [mem_tv] at hu
  simp only [walkVerts, List.mem_cons, List.mem_map] at hu
  rcases hu with h | ⟨c, _, h⟩
  · exact Or.inl h
  · rcases c with e | b
    · exact Or.inr (Or.inl ⟨_, h.symm⟩)
    · cases b
      · exact Or.inr (Or.inl ⟨_, h.symm⟩)
      · exact Or.inr (Or.inr h.symm)

lemma collision_real (A : Fin k → List (XArc m)) (u : XV k n) (h : IsCollision S A u) :
    ∃ w, u = real w := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  rcases mem_tv_cases A i u hi with h1 | h1 | h1
  · exfalso
    rcases mem_tv_cases A j u hj with h2 | h2 | h2
    · apply hij
      have := h1.symm.trans h2
      simpa [src, Fin.ext_iff] using this
    · obtain ⟨v, hv⟩ := h2
      have := h1.symm.trans hv
      simp only [src, real, Fin.mk.injEq] at this
      omega
    · have := h1.symm.trans h2
      simp only [src, snk, Fin.mk.injEq] at this
      omega
  · exact h1
  · exfalso
    rcases mem_tv_cases A j u hj with h2 | h2 | h2
    · have := h1.symm.trans h2
      simp only [src, snk, Fin.mk.injEq] at this
      omega
    · obtain ⟨v, hv⟩ := h2
      have := h1.symm.trans hv
      simp only [snk, real, Fin.mk.injEq] at this
      omega
    · apply hij
      have := h1.symm.trans h2
      simpa [snk, Fin.ext_iff] using this

lemma real_lt_iff (a b : Fin n) : (real a : XV k n) < real b ↔ a < b := by
  simp only [real, Fin.mk_lt_mk]
  omega

lemma real_le_iff (a b : Fin n) : (real a : XV k n) ≤ real b ↔ a ≤ b := by
  simp only [real, Fin.mk_le_mk]
  omega

lemma notCond_iff (hS : S.G.IsTopo) (T : Finset (Fin k)) (v : Fin n) (c : Fin k → XV k n)
    (hc : ∀ i, i ∉ T → c i < real v) (A : Fin k → List (XArc m)) (hA : A ∈ Omega S (endpt T v c)) :
    ¬ CondT S T v A ↔ ∃ w : Fin n, w < v ∧ IsEarliestCollision S A w := by
  classical
  have hle : ∀ i u, u ∈ tupleVerts S A i → u ≤ endpt T v c i := fun i u hu => tv_le hS _ A hA i u hu
  have hend : ∀ i, endpt T v c i ∈ tupleVerts S A i := fun i => end_mem_tv hS _ A hA i
  have hTi : ∀ i, i ∈ T → endpt T v c i = real v := fun i hi => by simp [endpt, hi]
  have hTn : ∀ i, i ∉ T → endpt T v c i < real v := fun i hi => by simpa [endpt, hi] using hc i hi
  constructor
  · intro hnc
    -- there is a collision before `v`
    have hcol : ∃ u, IsCollision S A u ∧ u < real v := by
      unfold CondT at hnc
      push Not at hnc
      obtain ⟨i, j, hij, hh⟩ := hnc
      by_cases hT : i ∈ T ∧ j ∈ T
      · rw [if_pos hT] at hh
        have : ∃ u, u ∈ tupleVerts S A i ∩ tupleVerts S A j ∧ u ≠ real v := by
          by_contra hno
          push Not at hno
          apply hh
          ext u
          simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · intro h
            exact hno u (Finset.mem_inter.2 h)
          · rintro rfl
            have h1 := hend i
            have h2 := hend j
            rw [hTi i hT.1] at h1
            rw [hTi j hT.2] at h2
            exact ⟨h1, h2⟩
        obtain ⟨u, hu, hne⟩ := this
        rw [Finset.mem_inter] at hu
        refine ⟨u, ⟨i, j, hij, hu.1, hu.2⟩, lt_of_le_of_ne ?_ hne⟩
        have := hle i u hu.1
        rwa [hTi i hT.1] at this
      · rw [if_neg hT] at hh
        obtain ⟨u, h1, h2⟩ := Finset.not_disjoint_iff.1 hh
        refine ⟨u, ⟨i, j, hij, h1, h2⟩, ?_⟩
        rcases not_and_or.1 hT with h | h
        · exact (hle i u h1).trans_lt (hTn i h)
        · exact (hle j u h2).trans_lt (hTn j h)
    obtain ⟨u, hu, huv⟩ := hcol
    classical
    let C : Finset (XV k n) := Finset.univ.filter (fun u => IsCollision S A u)
    have hCne : C.Nonempty := ⟨u, by simp [C, hu]⟩
    obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image C id hCne
    have hu0c : IsCollision S A u0 := by simpa [C] using hu0
    obtain ⟨w, rfl⟩ := collision_real A u0 hu0c
    have hmin' : ∀ u, IsCollision S A u → real w ≤ u := fun u hu =>
      hmin u (by simp [C, hu])
    refine ⟨w, ?_, hu0c, hmin'⟩
    exact (real_lt_iff _ _).1 ((hmin' u hu).trans_lt huv)
  · rintro ⟨w, hw, ⟨⟨i, j, hij, h1, h2⟩, _⟩⟩ hC
    have := hC i j hij
    by_cases hT : i ∈ T ∧ j ∈ T
    · rw [if_pos hT] at this
      have : real w ∈ tupleVerts S A i ∩ tupleVerts S A j := Finset.mem_inter.2 ⟨h1, h2⟩
      rw [‹tupleVerts S A i ∩ tupleVerts S A j = {real v}›] at this
      have h3 := Finset.mem_singleton.1 this
      have h4 : w = v := by simpa [real, Fin.ext_iff] using h3
      exact absurd h4 (ne_of_lt hw)
    · rw [if_neg hT] at this
      exact Finset.disjoint_left.1 this h1 h2

end part2

section part2b

variable {S : Setting n m k} {R : Type} [CommRing R] (x : Fin m → R)

lemma sum_omega (e : Fin k → XV k n) :
    ∑ A ∈ Omega S e, tupleWt x A = ∏ i, Lsum S x i (e i) := by
  simp only [Lsum, Npath]
  rw [Finset.prod_univ_sum (fun i => xpaths S i (src i) (e i)) (fun i p => xpathWt x p)]
  rfl

open Classical in
theorem part2 (hS : S.G.IsTopo) (T : Finset (Fin k)) (v : Fin n) (c : Fin k → XV k n)
    (hc : ∀ i, i ∉ T → c i < real v) :
    Lam S x T v c = ∏ i, Lsum S x i (endpt T v c i) -
      ∑ w ∈ Finset.univ.filter (· < v), Bw S x w (endpt T v c) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Omega S (endpt T v c))
    (fun A => CondT S T v A) (fun A => tupleWt x A)
  have h1 : Lam S x T v c = ∑ A ∈ (Omega S (endpt T v c)).filter (fun A => CondT S T v A),
      tupleWt x A := by
    rw [lam_eq, Finset.sum_filter]
  have h2 : ∑ A ∈ (Omega S (endpt T v c)).filter (fun A => ¬ CondT S T v A), tupleWt x A =
      ∑ w ∈ Finset.univ.filter (· < v), Bw S x w (endpt T v c) := by
    have hu : (Omega S (endpt T v c)).filter (fun A => ¬ CondT S T v A) =
        (Finset.univ.filter (· < v)).biUnion
          (fun w => (Omega S (endpt T v c)).filter (fun A => IsEarliestCollision S A w)) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hA, hn⟩
        obtain ⟨w, hw, he⟩ := (notCond_iff hS T v c hc A hA).1 hn
        exact ⟨w, hw, hA, he⟩
      · rintro ⟨w, hw, hA, he⟩
        exact ⟨hA, (notCond_iff hS T v c hc A hA).2 ⟨w, hw, he⟩⟩
    rw [hu, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun w _ => part1 x hS _ w
    · intro w _ w' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A h1 h2
      rw [Finset.mem_filter] at h1 h2
      apply hne
      have a1 := h1.2.2 (real w') h2.2.1
      have a2 := h2.2.2 (real w) h1.2.1
      exact (le_antisymm ((real_le_iff _ _).1 a1) ((real_le_iff _ _).1 a2))
  rw [sum_omega x] at hsplit
  rw [← h2, h1]
  exact eq_sub_of_add_eq hsplit

end part2b

section part3

variable {S : Setting n m k} {R : Type} [CommRing R] (x : Fin m → R)

/-- Wrap a path of `Hᵢ` into a path of `H⁺ᵢ`. -/
def wrap (P : List (Fin m)) : List (XArc m) := Sum.inr false :: (P.map Sum.inl ++ [Sum.inr true])

/-- Unwrap a path of `H⁺ᵢ` into the real edges. -/
def unwrap (A : List (XArc m)) : List (Fin m) := A.filterMap Sum.getLeft?

lemma unwrap_aux (P : List (Fin m)) :
    (P.map Sum.inl ++ [Sum.inr true]).filterMap Sum.getLeft? = P := by
  induction P with
  | nil => simp
  | cons a q ih => simp [ih]

lemma unwrap_wrap (P : List (Fin m)) : unwrap (wrap P) = P := by
  show ((Sum.inr false :: (P.map Sum.inl ++ [Sum.inr true])).filterMap Sum.getLeft?) = P
  rw [List.filterMap_cons_none (by rfl)]
  exact unwrap_aux P

lemma src_ne_real (i : Fin k) (v : Fin n) : (src i : XV k n) ≠ real v := by
  simp only [src, real, ne_eq, Fin.mk.injEq]
  omega

lemma src_ne_snk (i j : Fin k) : (src i : XV k n) ≠ snk j := by
  simp only [src, snk, ne_eq, Fin.mk.injEq]
  omega

lemma real_ne_snk (v : Fin n) (j : Fin k) : (real v : XV k n) ≠ snk j := by
  simp only [real, snk, ne_eq, Fin.mk.injEq]
  omega

lemma real_inj (v w : Fin n) : (real v : XV k n) = real w ↔ v = w := by
  simp only [real, Fin.mk.injEq, Fin.ext_iff]
  omega

lemma map_inl_walk (i : Fin k) : ∀ (P : List (Fin m)) (a b : Fin n),
    IsWalkOf S.G.tail S.G.head (· ∈ S.H i) a b P →
    IsWalkOf (xtail S i) (xhead S i) (xok S i) (real a) (real b) (P.map Sum.inl)
  | [], a, b, h => by
    have : a = b := h
    simp [IsWalkOf, this]
  | e :: P, a, b, h => by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, by simp [xtail, h2], ?_⟩
    exact map_inl_walk i P _ b h3

lemma wrap_walk (i : Fin k) (P : List (Fin m))
    (h : IsWalkOf S.G.tail S.G.head (· ∈ S.H i) (S.pairs i).1 (S.pairs i).2 P) :
    IsWalkOf (xtail S i) (xhead S i) (xok S i) (src i) (snk i) (wrap P) := by
  refine ⟨trivial, rfl, ?_⟩
  rw [walk_append]
  refine ⟨real (S.pairs i).2, map_inl_walk i P _ _ h, trivial, rfl, ?_⟩
  rfl

lemma inner_walk (i : Fin k) : ∀ (q : List (XArc m)) (a : Fin n),
    IsWalkOf (xtail S i) (xhead S i) (xok S i) (real a) (snk i) q →
    ∃ P, q = P.map Sum.inl ++ [Sum.inr true] ∧
      IsWalkOf S.G.tail S.G.head (· ∈ S.H i) a (S.pairs i).2 P
  | [], a, h => by
    exact absurd (show real a = snk i from h) (real_ne_snk _ _)
  | c :: q, a, h => by
    obtain ⟨h1, h2, h3⟩ := h
    rcases c with e | b
    · have ha : S.G.tail e = a := by
        simpa [xtail, real_inj] using h2
      obtain ⟨P, hP1, hP2⟩ := inner_walk i q _ h3
      exact ⟨e :: P, by simp [hP1], h1, ha, hP2⟩
    · cases b
      · exact absurd h2 (src_ne_real _ _)
      · have ha : (S.pairs i).2 = a := by
          simpa [xtail, real_inj] using h2
        have hq : q = [] := by
          cases q with
          | nil => rfl
          | cons c' q' =>
            exfalso
            obtain ⟨_, h2', _⟩ := h3
            rcases c' with e' | b'
            · exact real_ne_snk _ _ h2'
            · cases b'
              · exact src_ne_snk _ _ h2'
              · exact real_ne_snk _ _ h2'
        subst hq
        exact ⟨[], rfl, ha.symm⟩

lemma wrap_struct (i : Fin k) (A : List (XArc m))
    (h : IsWalkOf (xtail S i) (xhead S i) (xok S i) (src i) (snk i) A) :
    ∃ P, A = wrap P ∧ IsWalkOf S.G.tail S.G.head (· ∈ S.H i) (S.pairs i).1 (S.pairs i).2 P := by
  cases A with
  | nil => exact absurd (show src i = snk i from h) (src_ne_snk _ _)
  | cons c q =>
    obtain ⟨h1, h2, h3⟩ := h
    rcases c with e | b
    · exact absurd h2 (src_ne_real _ _).symm
    · cases b
      · obtain ⟨P, hP1, hP2⟩ := inner_walk i q _ h3
        exact ⟨P, by simp [wrap, hP1], hP2⟩
      · exact absurd h2 (src_ne_real _ _).symm

end part3

section part3b

variable {S : Setting n m k} {R : Type} [CommRing R] (x : Fin m → R)

lemma tv_wrap (P : Fin k → List (Fin m)) (i : Fin k) (v : Fin n) :
    real v ∈ tupleVerts S (fun i => wrap (P i)) i ↔ v ∈ S.G.vertSet (S.pairs i).1 (P i) := by
  rw [mem_tv]
  simp only [walkVerts, wrap, Digraph.vertSet, List.mem_toFinset, List.map_cons, List.map_append,
    List.map_map, List.mem_cons, List.mem_append, List.mem_map, Function.comp, xhead,
    List.map_nil, List.mem_singleton]
  constructor
  · rintro (h | h | ⟨e, he, h⟩ | h)
    · exact absurd h.symm (src_ne_real _ _)
    · exact Or.inl ((real_inj _ _).1 h)
    · exact Or.inr ⟨e, he, (real_inj _ _).1 h⟩
    · rcases h with h | h
      · exact absurd h (real_ne_snk _ _)
      · simp at h
  · rintro (h | ⟨e, he, h⟩)
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (Or.inl ⟨e, he, by rw [h]⟩))

lemma noColl_iff (P : Fin k → List (Fin m)) :
    (∀ u, ¬ IsCollision S (fun i => wrap (P i)) u) ↔
      ∀ i j, i ≠ j → Disjoint (S.G.vertSet (S.pairs i).1 (P i)) (S.G.vertSet (S.pairs j).1 (P j)) := by
  constructor
  · intro h i j hij
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact h (real v) ⟨i, j, hij, (tv_wrap P i v).2 h1, (tv_wrap P j v).2 h2⟩
  · intro h u hu
    obtain ⟨w, rfl⟩ := collision_real _ u hu
    obtain ⟨i, j, hij, h1, h2⟩ := hu
    exact Finset.disjoint_left.1 (h i j hij) ((tv_wrap P i w).1 h1) ((tv_wrap P j w).1 h2)

lemma wrap_wt (P : List (Fin m)) : xpathWt x (wrap P) = (P.map x).prod := by
  simp only [xpathWt, wrap, List.map_cons, List.map_append, List.map_map, xwt, List.prod_cons,
    List.prod_append, List.map_nil, List.prod_nil, one_mul, mul_one]
  rfl

end part3b

section part3c

variable {S : Setting n m k} {R : Type} [CommRing R] (x : Fin m → R)

lemma exists_earliest (A : Fin k → List (XArc m)) (u : XV k n) (hu : IsCollision S A u) :
    ∃ w : Fin n, IsEarliestCollision S A w := by
  classical
  let C : Finset (XV k n) := Finset.univ.filter (fun u => IsCollision S A u)
  have hCne : C.Nonempty := ⟨u, by simp [C, hu]⟩
  obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image C id hCne
  have hu0c : IsCollision S A u0 := by simpa [C] using hu0
  obtain ⟨w, rfl⟩ := collision_real A u0 hu0c
  exact ⟨w, hu0c, fun u hu => hmin u (by simp [C, hu])⟩

lemma G_path (hS : S.G.IsTopo) (i : Fin k) (P : List (Fin m))
    (h : IsWalkOf S.G.tail S.G.head (· ∈ S.H i) (S.pairs i).1 (S.pairs i).2 P) :
    (walkVerts S.G.head (S.pairs i).1 P).Nodup ∧ P.length ≤ n := by
  have hn := walk_nodup (fun c _ => hS c) P _ _ h
  have := hn.length_le_card
  simp only [walkVerts, List.length_cons, List.length_map, Fintype.card_fin] at this
  exact ⟨hn, by omega⟩

open Classical in
lemma enum_eq (hS : S.G.IsTopo) :
    MvPolynomial.eval₂ (Int.castRingHom R) x (enumPoly S.G S.H S.pairs) =
      ∑ A ∈ (Omega S (fun i => snk i)).filter (fun A => ∀ u, ¬ IsCollision S A u),
        tupleWt x A := by
  classical
  have h1 : ∀ P : Fin k → List (Fin m),
      MvPolynomial.eval₂Hom (Int.castRingHom R) x (∏ i, ((P i).map MvPolynomial.X).prod) =
        ∏ i, ((P i).map x).prod := by
    intro P
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp
  unfold enumPoly
  rw [← MvPolynomial.coe_eval₂Hom, map_sum]
  simp only [h1]
  refine Finset.sum_nbij' (fun P i => wrap (P i)) (fun A i => unwrap (A i)) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter] at hP ⊢
    obtain ⟨_, hpath, hdisj⟩ := hP
    refine ⟨?_, (noColl_iff P).2 fun i j hij => hdisj i j hij⟩
    rw [Omega, Fintype.mem_piFinset]
    exact fun i => (mem_xpaths S hS _ _ _ _).2 (wrap_walk i (P i) (hpath i).1)
  · intro A hA
    rw [Finset.mem_filter] at hA ⊢
    obtain ⟨hAO, hN⟩ := hA
    rw [Omega, Fintype.mem_piFinset] at hAO
    have hA' : ∀ i, ∃ P, A i = wrap P ∧
        IsWalkOf S.G.tail S.G.head (· ∈ S.H i) (S.pairs i).1 (S.pairs i).2 P :=
      fun i => wrap_struct i (A i) ((mem_xpaths S hS _ _ _ _).1 (hAO i))
    choose P hP1 hP2 using hA'
    have hAe : A = fun i => wrap (P i) := funext hP1
    subst hAe
    simp only [unwrap_wrap]
    refine ⟨?_, fun i => ⟨hP2 i, (G_path hS i _ (hP2 i)).1⟩, fun i j hij => (noColl_iff P).1 hN i j hij⟩
    rw [Fintype.mem_piFinset]
    exact fun i => (mem_listsUpTo _ _).2 (G_path hS i _ (hP2 i)).2
  · intro P _
    funext i
    exact unwrap_wrap (P i)
  · intro A hA
    rw [Finset.mem_filter, Omega, Fintype.mem_piFinset] at hA
    funext i
    obtain ⟨Pi, hAi, _⟩ := wrap_struct i (A i) ((mem_xpaths S hS _ _ _ _).1 (hA.1 i))
    simp only [hAi, unwrap_wrap]
  · intro P _
    simp only [tupleWt, wrap_wt]

open Classical in
theorem part3 (hS : S.G.IsTopo) :
    MvPolynomial.eval₂ (Int.castRingHom R) x (enumPoly S.G S.H S.pairs) =
      ∏ i, Lsum S x i (snk i) - ∑ w : Fin n, Bw S x w (fun i => snk i) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Omega S (fun i => snk i))
    (fun A => ∀ u, ¬ IsCollision S A u) (fun A => tupleWt x A)
  rw [sum_omega x] at hsplit
  have h2 : ∑ A ∈ (Omega S (fun i => snk i)).filter (fun A => ¬ ∀ u, ¬ IsCollision S A u),
      tupleWt x A = ∑ w : Fin n, Bw S x w (fun i => snk i) := by
    have hu : (Omega S (fun i => snk i)).filter (fun A => ¬ ∀ u, ¬ IsCollision S A u) =
        (Finset.univ : Finset (Fin n)).biUnion
          (fun w => (Omega S (fun i => snk i)).filter (fun A => IsEarliestCollision S A w)) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hA, hn⟩
        push Not at hn
        obtain ⟨u, hu⟩ := hn
        obtain ⟨w, hw⟩ := exists_earliest A u hu
        exact ⟨w, hA, hw⟩
      · rintro ⟨w, hA, hw⟩
        exact ⟨hA, fun h => h _ hw.1⟩
    rw [hu, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun w _ => part1 x hS _ w
    · intro w _ w' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A h1 h2
      rw [Finset.mem_filter] at h1 h2
      apply hne
      have a1 := h1.2.2 (real w') h2.2.1
      have a2 := h2.2.2 (real w) h1.2.1
      exact (le_antisymm ((real_le_iff _ _).1 a1) ((real_le_iff _ _).1 a2))
  rw [enum_eq x hS, ← h2]
  exact eq_sub_of_add_eq hsplit

end part3c

end DisjointPathsDAG.Dev.L42

namespace DisjointPathsDAG

open MvPolynomial

open Classical in
theorem chk_lemma_4_2 {n m k : ℕ} (hk : 3 ≤ k) (S : Setting n m k) (hS : S.G.IsTopo) (R : Type)
    [CommRing R] (x : Fin m → R) :
    (∀ (e : Fin k → XV k n) (w : Fin n),
      ∑ A ∈ (Omega S e).filter (fun A => IsEarliestCollision S A w), tupleWt x A = Bw S x w e) ∧
    (∀ (T : Finset (Fin k)) (v : Fin n) (c : Fin k → XV k n), 2 ≤ T.card →
      (∀ i, i ∉ T → c i < real v) →
      Lam S x T v c = ∏ i, Lsum S x i (endpt T v c i) -
        ∑ w ∈ Finset.univ.filter (· < v), Bw S x w (endpt T v c)) ∧
    MvPolynomial.eval₂ (Int.castRingHom R) x (enumPoly S.G S.H S.pairs) =
      ∏ i, Lsum S x i (snk i) - ∑ w : Fin n, Bw S x w (fun i => snk i) := by
  refine ⟨fun e w => Dev.L42.part1 x hS e w, fun T v c _ hc => Dev.L42.part2 x hS T v c hc, ?_⟩
  exact Dev.L42.part3 x hS

end DisjointPathsDAG
end

theorem solution : type_of% @DisjointPathsDAG.chk_lemma_4_2 := @DisjointPathsDAG.chk_lemma_4_2
