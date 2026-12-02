-- Prove2me | solution 1 for DisjointPathsDAG.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:19:23.872443+00:00
-- url     : https://prove2.me/submissions/bbb33b82-80eb-446c-bf63-712b671347e2

import Mathlib
import Definitions.hex_e9.hex_3a.Def_DisjointPathsDAG_Regional

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DisjointPathsDAG.Dev.L32

open MvPolynomial
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {M k : ℕ}

section walk

variable {α β : Type} {tl hd : α → β} {ok : α → Prop}

lemma walk_mem_verts : ∀ (p : List α) (x y : β), IsWalkOf tl hd ok x y p →
    ∀ d ∈ p, tl d ∈ walkVerts hd x p ∧ hd d ∈ walkVerts hd x p
  | [], _, _, _, d, hd' => by simp at hd'
  | c :: q, x, y, h, d, hd' => by
    obtain ⟨_, h2, h3⟩ := h
    rcases List.mem_cons.1 hd' with rfl | hq
    · subst h2; simp [walkVerts]
    · obtain ⟨u, v⟩ := walk_mem_verts q (hd c) y h3 d hq
      simp only [walkVerts, List.map_cons, List.mem_cons] at u v ⊢
      tauto

lemma walk_ok : ∀ (p : List α) (x y : β), IsWalkOf tl hd ok x y p → ∀ d ∈ p, ok d
  | [], _, _, _, d, hd' => by simp at hd'
  | c :: q, x, y, h, d, hd' => by
    obtain ⟨h1, _, h3⟩ := h
    rcases List.mem_cons.1 hd' with rfl | hq
    · exact h1
    · exact walk_ok q _ y h3 d hq

lemma walk_append : ∀ (p q : List α) (x y : β),
    IsWalkOf tl hd ok x y (p ++ q) ↔ ∃ m, IsWalkOf tl hd ok x m p ∧ IsWalkOf tl hd ok m y q
  | [], q, x, y => by simp [IsWalkOf]
  | c :: p, q, x, y => by
    simp only [List.cons_append, IsWalkOf]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨m, hm1, hm2⟩ := (walk_append p q (hd c) y).1 h3
      exact ⟨m, ⟨h1, h2, hm1⟩, hm2⟩
    · rintro ⟨m, ⟨h1, h2, hm1⟩, hm2⟩
      exact ⟨h1, h2, (walk_append p q (hd c) y).2 ⟨m, hm1, hm2⟩⟩

lemma walk_mono {ok' : α → Prop} : ∀ (p : List α) (x y : β), IsWalkOf tl hd ok x y p →
    (∀ d ∈ p, ok d → ok' d) → IsWalkOf tl hd ok' x y p
  | [], _, _, h, _ => h
  | c :: q, x, y, h, hm => by
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨hm c (by simp) h1, h2, walk_mono q _ y h3 fun d hd' => hm d (List.mem_cons_of_mem _ hd')⟩

lemma verts_append (p q : List α) (c : α) (x : β) :
    walkVerts hd x (p ++ c :: q) = walkVerts hd x p ++ walkVerts hd (hd c) q := by
  simp [walkVerts]

end walk

lemma mem_listsUpTo' {α : Type} [Fintype α] (l : List α) (L : ℕ) (h : l.length ≤ L) :
    l ∈ listsUpTo α L := by
  simp only [listsUpTo, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨l.length, Nat.lt_succ_of_le h, ⟨l, rfl⟩, rfl⟩

section solmem

variable {ends : Fin M → V × V} {H : Fin k → Set (Fin M × Bool)} {ρ : RegInst V k}

lemma path_len {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P) (i : ρ.I) :
    (P i).length + 1 ≤ Fintype.card V := by
  have h := (hS.1 i).2
  have := h.length_le_card
  simpa [walkVerts] using this

lemma mem_sols {P : ρ.I → List (Fin M × Bool)} :
    P ∈ ρ.sols ends H ↔ ρ.IsSol ends H P := by
  constructor
  · intro h
    simp only [RegInst.sols, Finset.mem_filter] at h
    exact h.2
  · intro hS
    simp only [RegInst.sols, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => mem_listsUpTo' _ _ (by have := path_len hS i; omega), hS⟩

end solmem

section arcs

variable (ends : Fin M → V × V)

lemma cut_arc_iff (S T : Finset V) (d : Fin M × Bool) :
    IsCutEdge ends S T d.1 ↔
      (arcTail ends d ∈ S ∧ arcHead ends d ∈ T) ∨ (arcTail ends d ∈ T ∧ arcHead ends d ∈ S) := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [IsCutEdge, arcTail, arcHead] <;> tauto

lemma isCut_comm (S T : Finset V) (e : Fin M) : IsCutEdge ends S T e ↔ IsCutEdge ends T S e := by
  unfold IsCutEdge; tauto

lemma arc_ends (c d : Fin M × Bool) (h : c.1 = d.1) :
    (arcTail ends c = arcTail ends d ∧ arcHead ends c = arcHead ends d) ∨
    (arcTail ends c = arcHead ends d ∧ arcHead ends c = arcTail ends d) := by
  obtain ⟨e, b⟩ := c
  obtain ⟨e', b'⟩ := d
  simp only at h
  subst h
  cases b <;> cases b' <;> simp [arcTail, arcHead]

lemma incident_not_later {ok : Fin M × Bool → Prop} (c : Fin M × Bool)
    (q : List (Fin M × Bool)) (a b : V)
    (hw : IsWalkOf (arcTail ends) (arcHead ends) ok a b (c :: q))
    (hn : (walkVerts (arcHead ends) a (c :: q)).Nodup) (d : Fin M × Bool) (hd : d ∈ q) :
    arcTail ends d ≠ a ∧ arcHead ends d ≠ a := by
  obtain ⟨_, _, h3⟩ := hw
  obtain ⟨u, v⟩ := walk_mem_verts q _ b h3 d hd
  have : a ∉ walkVerts (arcHead ends) (arcHead ends c) q := by
    have := hn
    simp only [walkVerts, List.map_cons, List.nodup_cons] at this ⊢
    exact this.1
  constructor
  · rintro rfl; exact this u
  · rintro rfl; exact this v

variable (S T R : Finset V) (hdis : Disjoint S T) (Hi : Set (Fin M × Bool))

lemma walk_end_mem {R' : Finset V} : ∀ (q : List (Fin M × Bool)) (x y : V),
    IsWalkOf (arcTail ends) (arcHead ends)
      (fun c => c ∈ Hi ∧ arcTail ends c ∈ R' ∧ arcHead ends c ∈ R') x y q → x ∈ R' → y ∈ R'
  | [], x, y, h, hx => by simp only [IsWalkOf] at h; exact h ▸ hx
  | d :: q, x, y, h, hx => walk_end_mem q _ y h.2.2 h.1.2.2

include hdis in
lemma stay (hR : ∀ v, v ∈ R → v ∈ S ∨ v ∈ T) :
    ∀ (q : List (Fin M × Bool)) (x y : V),
    IsWalkOf (arcTail ends) (arcHead ends)
      (fun c => c ∈ Hi ∧ arcTail ends c ∈ R ∧ arcHead ends c ∈ R) x y q →
    x ∈ S → (∀ d ∈ q, ¬ IsCutEdge ends S T d.1) →
    IsWalkOf (arcTail ends) (arcHead ends)
      (fun c => c ∈ Hi ∧ arcTail ends c ∈ S ∧ arcHead ends c ∈ S) x y q
  | [], x, y, h, _, _ => h
  | d :: q, x, y, h, hx, hn => by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
    have hxS : arcHead ends d ∈ S := by
      rcases hR _ h3 with h | h
      · exact h
      · exfalso
        apply hn d (by simp)
        rw [cut_arc_iff]
        left
        exact ⟨h4 ▸ hx, h⟩
    exact ⟨⟨h1, h4 ▸ hx, hxS⟩, h4,
      stay hR q _ y h5 hxS fun d' hd' => hn d' (List.mem_cons_of_mem _ hd')⟩

include hdis in
lemma split_walk (hR : ∀ v, v ∈ R ↔ v ∈ S ∨ v ∈ T) :
    ∀ (p : List (Fin M × Bool)) (x y : V),
    IsWalkOf (arcTail ends) (arcHead ends)
      (fun c => c ∈ Hi ∧ arcTail ends c ∈ R ∧ arcHead ends c ∈ R) x y p →
    (walkVerts (arcHead ends) x p).Nodup →
    (∀ c₁ ∈ p, ∀ c₂ ∈ p, IsCutEdge ends S T c₁.1 → IsCutEdge ends S T c₂.1 → c₁ = c₂) →
    x ∈ S →
    (y ∈ S → IsWalkOf (arcTail ends) (arcHead ends)
      (fun c => c ∈ Hi ∧ arcTail ends c ∈ S ∧ arcHead ends c ∈ S) x y p) ∧
    (y ∈ T → ∃ pre c post, p = pre ++ c :: post ∧ IsCutEdge ends S T c.1 ∧
      arcTail ends c ∈ S ∧ arcHead ends c ∈ T ∧
      IsWalkOf (arcTail ends) (arcHead ends)
        (fun c => c ∈ Hi ∧ arcTail ends c ∈ S ∧ arcHead ends c ∈ S) x (arcTail ends c) pre ∧
      IsWalkOf (arcTail ends) (arcHead ends)
        (fun c => c ∈ Hi ∧ arcTail ends c ∈ T ∧ arcHead ends c ∈ T) (arcHead ends c) y post ∧
      c ∈ Hi)
  | [], x, y, h, _, _, hx => by
    simp only [IsWalkOf] at h
    subst h
    exact ⟨fun _ => rfl, fun hy => absurd hx (Finset.disjoint_right.1 hdis hy)⟩
  | d :: q, x, y, h, hn, huc, hx => by
    have hR' : ∀ v, v ∈ R → v ∈ S ∨ v ∈ T := fun v hv => (hR v).1 hv
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
    have hq : (walkVerts (arcHead ends) (arcHead ends d) q).Nodup := by
      have := hn
      simp only [walkVerts, List.map_cons, List.nodup_cons] at this ⊢
      exact this.2
    by_cases hc : IsCutEdge ends S T d.1
    · have hdT : arcHead ends d ∈ T := by
        rw [cut_arc_iff] at hc
        rcases hc with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (Finset.disjoint_left.1 hdis (h4 ▸ hx) h).elim
      have hnc : ∀ d' ∈ q, ¬ IsCutEdge ends T S d'.1 := by
        intro d' hd' hcut'
        have := huc d' (List.mem_cons_of_mem _ hd') d (by simp) ((isCut_comm ends S T _).2 hcut') hc
        rw [this] at hd'
        exact (incident_not_later ends d q x y ⟨⟨h1, h2, h3⟩, h4, h5⟩ hn d hd').1 h4
      have hw := stay ends T S R hdis.symm Hi (fun v hv => (hR v).1 hv |>.symm) q _ y h5 hdT hnc
      have hyT := walk_end_mem ends Hi (R' := T) q _ y hw hdT
      refine ⟨fun hy => (Finset.disjoint_left.1 hdis hy hyT).elim, fun _ => ?_⟩
      exact ⟨[], d, q, rfl, hc, h4 ▸ hx, hdT, h4.symm, hw, h1⟩
    · have hdS : arcHead ends d ∈ S := by
        rcases hR' _ h3 with h | h
        · exact h
        · exact absurd ((cut_arc_iff ends S T d).2 (Or.inl ⟨h4 ▸ hx, h⟩)) hc
      obtain ⟨ih1, ih2⟩ := split_walk hR q _ y h5 hq
        (fun c₁ h₁ c₂ h₂ => huc c₁ (List.mem_cons_of_mem _ h₁) c₂ (List.mem_cons_of_mem _ h₂)) hdS
      refine ⟨fun hy => ⟨⟨h1, h4 ▸ hx, hdS⟩, h4, ih1 hy⟩, fun hy => ?_⟩
      obtain ⟨pre, c, post, hp, hcc, hc1, hc2, hw1, hw2, hcH⟩ := ih2 hy
      refine ⟨d :: pre, c, post, by simp [hp], hcc, hc1, hc2, ?_, hw2, hcH⟩
      exact ⟨⟨h1, h4 ▸ hx, hdS⟩, h4, hw1⟩

end arcs

section paths

variable (ends : Fin M → V × V)

lemma split_path (S T R : Finset V) (hdis : Disjoint S T) (hR : ∀ v, v ∈ R ↔ v ∈ S ∨ v ∈ T)
    (Hi : Set (Fin M × Bool)) (x y : V) (p : List (Fin M × Bool))
    (hp : IsRegPath ends Hi R x y p)
    (huc : ∀ c₁ ∈ p, ∀ c₂ ∈ p, IsCutEdge ends S T c₁.1 → IsCutEdge ends S T c₂.1 → c₁ = c₂)
    (hx : x ∈ S) :
    (y ∈ S → IsRegPath ends Hi S x y p) ∧
    (y ∈ T → ∃ pre c post, p = pre ++ c :: post ∧ IsCutEdge ends S T c.1 ∧
      arcTail ends c ∈ S ∧ arcHead ends c ∈ T ∧ c ∈ Hi ∧
      IsRegPath ends Hi S x (arcTail ends c) pre ∧ IsRegPath ends Hi T (arcHead ends c) y post) := by
  obtain ⟨hw, hn⟩ := hp
  obtain ⟨h1, h2⟩ := split_walk ends S T R hdis Hi hR p x y hw hn huc hx
  refine ⟨fun hy => And.intro (h1 hy) hn, fun hy => ?_⟩
  obtain ⟨pre, c, post, hpe, hc, hc1, hc2, hw1, hw2, hcH⟩ := h2 hy
  rw [hpe, verts_append] at hn
  exact ⟨pre, c, post, hpe, hc, hc1, hc2, hcH, And.intro hw1 (List.nodup_append.1 hn).1,
    And.intro hw2 (List.nodup_append.1 hn).2.1⟩

/-- The arcs of `p` with both ends in `S`. -/
noncomputable def sOf (S : Finset V) (p : List (Fin M × Bool)) : List (Fin M × Bool) :=
  p.filter fun d => decide (arcTail ends d ∈ S ∧ arcHead ends d ∈ S)

lemma sOf_self (S : Finset V) (p : List (Fin M × Bool))
    (h : ∀ d ∈ p, arcTail ends d ∈ S ∧ arcHead ends d ∈ S) : sOf ends S p = p :=
  List.filter_eq_self.2 fun d hd => by simpa using h d hd

lemma sOf_nil (S : Finset V) (p : List (Fin M × Bool))
    (h : ∀ d ∈ p, ¬ (arcTail ends d ∈ S ∧ arcHead ends d ∈ S)) : sOf ends S p = [] :=
  List.filter_eq_nil_iff.2 fun d hd => by simpa using h d hd

lemma regPath_arcs {Hi : Set (Fin M × Bool)} {S : Finset V} {x y : V} {p : List (Fin M × Bool)}
    (h : IsRegPath ends Hi S x y p) : ∀ d ∈ p, d ∈ Hi ∧ arcTail ends d ∈ S ∧ arcHead ends d ∈ S :=
  walk_ok p x y h.1

lemma regPath_verts {Hi : Set (Fin M × Bool)} {S : Finset V} {x y : V} {p : List (Fin M × Bool)}
    (h : IsRegPath ends Hi S x y p) (hx : x ∈ S) : ∀ v ∈ walkVerts (arcHead ends) x p, v ∈ S := by
  intro v hv
  simp only [walkVerts, List.mem_cons, List.mem_map] at hv
  rcases hv with rfl | ⟨c, hc, rfl⟩
  · exact hx
  · exact (regPath_arcs ends h c hc).2.2

lemma regPath_mono {Hi : Set (Fin M × Bool)} {S R : Finset V} (hSR : S ⊆ R) {x y : V}
    {p : List (Fin M × Bool)} (h : IsRegPath ends Hi S x y p) : IsRegPath ends Hi R x y p :=
  And.intro (walk_mono p x y h.1 fun d _ hd => ⟨hd.1, hSR hd.2.1, hSR hd.2.2⟩) h.2

lemma sOf_append (S : Finset V) (p q : List (Fin M × Bool)) :
    sOf ends S (p ++ q) = sOf ends S p ++ sOf ends S q := List.filter_append ..

lemma sOf_cons_neg (S : Finset V) (c : Fin M × Bool) (q : List (Fin M × Bool))
    (h : ¬ (arcTail ends c ∈ S ∧ arcHead ends c ∈ S)) : sOf ends S (c :: q) = sOf ends S q := by
  simp [sOf, List.filter_cons, h]

lemma sOf_piece (S T : Finset V) (hdis : Disjoint S T) (pre post : List (Fin M × Bool))
    (c : Fin M × Bool) (hpre : ∀ d ∈ pre, arcTail ends d ∈ S ∧ arcHead ends d ∈ S)
    (hpost : ∀ d ∈ post, arcTail ends d ∈ T ∧ arcHead ends d ∈ T)
    (hct : arcTail ends c ∈ S) (hch : arcHead ends c ∈ T) :
    sOf ends S (pre ++ c :: post) = pre ∧ sOf ends T (pre ++ c :: post) = post := by
  constructor
  · rw [sOf_append, sOf_self ends S pre hpre, sOf_cons_neg ends S c post
      (fun h => Finset.disjoint_right.1 hdis hch h.2),
      sOf_nil ends S post (fun d hd h => Finset.disjoint_right.1 hdis (hpost d hd).1 h.1)]
    simp
  · rw [sOf_append, sOf_nil ends T pre (fun d hd h => Finset.disjoint_left.1 hdis (hpre d hd).1 h.1),
      sOf_cons_neg ends T c post (fun h => Finset.disjoint_left.1 hdis hct h.1),
      sOf_self ends T post hpost]
    simp

/-- Active label, decomposition. -/
lemma active_dec (S T R : Finset V) (hdis : Disjoint S T) (hR : ∀ v, v ∈ R ↔ v ∈ S ∨ v ∈ T)
    (Hi : Set (Fin M × Bool)) (x y : V) (p : List (Fin M × Bool))
    (hp : IsRegPath ends Hi R x y p)
    (huc : ∀ c₁ ∈ p, ∀ c₂ ∈ p, IsCutEdge ends S T c₁.1 → IsCutEdge ends S T c₂.1 → c₁ = c₂)
    (hx : x ∈ S) (hy : y ∈ T) (c : Fin M × Bool) (hc : c ∈ p) (hcc : IsCutEdge ends S T c.1) :
    ∃ pre post, p = pre ++ c :: post ∧ arcTail ends c ∈ S ∧ arcHead ends c ∈ T ∧ c ∈ Hi ∧
      IsRegPath ends Hi S x (arcTail ends c) pre ∧ IsRegPath ends Hi T (arcHead ends c) y post ∧
      sOf ends S p = pre ∧ sOf ends T p = post := by
  obtain ⟨pre, c', post, hpe, hc1, ht, hh, hH, hw1, hw2⟩ :=
    (split_path ends S T R hdis hR Hi x y p hp huc hx).2 hy
  have : c = c' := huc c hc c' (by rw [hpe]; simp) hcc hc1
  subst this
  have hs := sOf_piece ends S T hdis pre post c (fun d hd => (regPath_arcs ends hw1 d hd).2)
    (fun d hd => (regPath_arcs ends hw2 d hd).2) ht hh
  exact ⟨pre, post, hpe, ht, hh, hH, hw1, hw2, hpe ▸ hs.1, hpe ▸ hs.2⟩

/-- Active label, composition. -/
lemma active_comb (S T R : Finset V) (hdis : Disjoint S T) (hSR : S ⊆ R) (hTR : T ⊆ R)
    (Hi : Set (Fin M × Bool)) (x y : V) (pre post : List (Fin M × Bool)) (c : Fin M × Bool)
    (hx : x ∈ S) (ht : arcTail ends c ∈ S) (hh : arcHead ends c ∈ T) (hH : c ∈ Hi)
    (h1 : IsRegPath ends Hi S x (arcTail ends c) pre)
    (h2 : IsRegPath ends Hi T (arcHead ends c) y post) :
    IsRegPath ends Hi R x y (pre ++ c :: post) ∧ sOf ends S (pre ++ c :: post) = pre ∧
      sOf ends T (pre ++ c :: post) = post := by
  have hs := sOf_piece ends S T hdis pre post c (fun d hd => (regPath_arcs ends h1 d hd).2)
    (fun d hd => (regPath_arcs ends h2 d hd).2) ht hh
  refine ⟨And.intro ?_ ?_, hs⟩
  · rw [walk_append]
    exact ⟨arcTail ends c, walk_mono pre _ _ h1.1 fun d _ hd => ⟨hd.1, hSR hd.2.1, hSR hd.2.2⟩,
      ⟨hH, hSR ht, hTR hh⟩, rfl,
      walk_mono post _ _ h2.1 fun d _ hd => ⟨hd.1, hTR hd.2.1, hTR hd.2.2⟩⟩
  · rw [verts_append]
    refine List.nodup_append.2 ⟨h1.2, h2.2, ?_⟩
    intro v hv1 w hw2 hvw
    subst hvw
    exact Finset.disjoint_left.1 hdis (regPath_verts ends h1 hx v hv1) (regPath_verts ends h2 hh v hw2)

lemma inactive_dec (S T R : Finset V) (hdis : Disjoint S T) (hR : ∀ v, v ∈ R ↔ v ∈ S ∨ v ∈ T)
    (Hi : Set (Fin M × Bool)) (x y : V) (p : List (Fin M × Bool))
    (hp : IsRegPath ends Hi R x y p)
    (huc : ∀ c₁ ∈ p, ∀ c₂ ∈ p, IsCutEdge ends S T c₁.1 → IsCutEdge ends S T c₂.1 → c₁ = c₂)
    (hx : x ∈ S) (hy : y ∈ S) :
    IsRegPath ends Hi S x y p ∧ sOf ends S p = p ∧ sOf ends T p = [] := by
  have h := (split_path ends S T R hdis hR Hi x y p hp huc hx).1 hy
  refine ⟨h, sOf_self ends S p fun d hd => (regPath_arcs ends h d hd).2, ?_⟩
  exact sOf_nil ends T p fun d hd hh =>
    Finset.disjoint_left.1 hdis (regPath_arcs ends h d hd).2.1 hh.1

lemma inactive_comb (S T R : Finset V) (hdis : Disjoint S T) (hSR : S ⊆ R)
    (Hi : Set (Fin M × Bool)) (x y : V) (p : List (Fin M × Bool))
    (h : IsRegPath ends Hi S x y p) :
    IsRegPath ends Hi R x y p ∧ sOf ends S p = p ∧ sOf ends T p = [] :=
  ⟨regPath_mono ends hSR h, sOf_self ends S p fun d hd => (regPath_arcs ends h d hd).2,
    sOf_nil ends T p fun d hd hh =>
      Finset.disjoint_left.1 hdis (regPath_arcs ends h d hd).2.1 hh.1⟩

end paths

section rho

variable {ends : Fin M → V × V} {H : Fin k → Set (Fin M × Bool)} {ρ : RegInst V k}
  {L U : Finset V} {B : Finset (Fin M)}

lemma active_mem_I {i : Fin k} (h : i ∈ activeSet ρ L) : i ∈ ρ.I := (Finset.mem_filter.1 h).1

lemma mem_active {i : Fin k} (hi : i ∈ ρ.I) :
    i ∈ activeSet ρ L ↔ ¬ (ρ.a i ∈ L ↔ ρ.b i ∈ L) := by
  simp [activeSet, hi]

lemma mem_lowI (σ : activeSet ρ L ≃ B) (i : Fin k) :
    i ∈ (lowChild ends ρ L σ).I ↔ i ∈ activeSet ρ L ∨ (i ∈ ρ.I ∧ i ∉ activeSet ρ L ∧ ρ.a i ∈ L) := by
  simp [lowChild, and_assoc]

lemma mem_highI (σ : activeSet ρ L ≃ B) (i : Fin k) :
    i ∈ (highChild ends ρ L U σ).I ↔
      i ∈ activeSet ρ L ∨ (i ∈ ρ.I ∧ i ∉ activeSet ρ L ∧ ρ.a i ∈ U) := by
  simp [highChild, and_assoc]

lemma low_a_act (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) {i : Fin k}
    (h : i ∈ activeSet ρ L) : (lowChild ends ρ L σ).a i =
      if ρ.a i ∈ L then ρ.a i else arcHead ends (orientedArc ends ρ L σ ⟨i, h⟩) := by
  simp [lowChild, h]

lemma low_b_act (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) {i : Fin k}
    (h : i ∈ activeSet ρ L) : (lowChild ends ρ L σ).b i =
      if ρ.a i ∈ L then arcTail ends (orientedArc ends ρ L σ ⟨i, h⟩) else ρ.b i := by
  simp [lowChild, h]

lemma low_a_inact (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) {i : Fin k}
    (h : i ∉ activeSet ρ L) : (lowChild ends ρ L σ).a i = ρ.a i := by
  simp [lowChild, h]

lemma low_b_inact (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) {i : Fin k}
    (h : i ∉ activeSet ρ L) : (lowChild ends ρ L σ).b i = ρ.b i := by
  simp [lowChild, h]

lemma high_a_act (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) {i : Fin k}
    (h : i ∈ activeSet ρ L) : (highChild ends ρ L U σ).a i =
      if ρ.a i ∈ U then ρ.a i else arcHead ends (orientedArc ends ρ L σ ⟨i, h⟩) := by
  simp [highChild, h]

lemma high_b_act (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) {i : Fin k}
    (h : i ∈ activeSet ρ L) : (highChild ends ρ L U σ).b i =
      if ρ.a i ∈ U then arcTail ends (orientedArc ends ρ L σ ⟨i, h⟩) else ρ.b i := by
  simp [highChild, h]

lemma high_a_inact (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) {i : Fin k}
    (h : i ∉ activeSet ρ L) : (highChild ends ρ L U σ).a i = ρ.a i := by
  simp [highChild, h]

lemma high_b_inact (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) {i : Fin k}
    (h : i ∉ activeSet ρ L) : (highChild ends ρ L U σ).b i = ρ.b i := by
  simp [highChild, h]

/-- Orientation of a cut edge from the side of `a`. -/
lemma orient_side (ends : Fin M → V × V) (hdis : Disjoint L U) (e : Fin M)
    (hc : IsCutEdge ends L U e) (a : V) :
    (a ∈ L → arcTail ends (e, decide ((ends e).1 ∈ L ↔ a ∈ L)) ∈ L ∧
       arcHead ends (e, decide ((ends e).1 ∈ L ↔ a ∈ L)) ∈ U) ∧
    (a ∉ L → arcTail ends (e, decide ((ends e).1 ∈ L ↔ a ∈ L)) ∈ U ∧
       arcHead ends (e, decide ((ends e).1 ∈ L ↔ a ∈ L)) ∈ L) := by
  have hn1 : (ends e).1 ∈ L → (ends e).1 ∉ U := fun h => Finset.disjoint_left.1 hdis h
  have hn2 : (ends e).2 ∈ L → (ends e).2 ∉ U := fun h => Finset.disjoint_left.1 hdis h
  unfold IsCutEdge at hc
  by_cases ha : a ∈ L <;> by_cases h1 : (ends e).1 ∈ L <;>
    simp [arcTail, arcHead, ha, h1] <;> tauto

lemma orient_def (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) (i : activeSet ρ L) :
    orientedArc ends ρ L σ i = ((σ i : Fin M), decide ((ends (σ i)).1 ∈ L ↔ ρ.a i ∈ L)) := by
  unfold orientedArc; rfl

end rho

lemma arc_unique (ends : Fin M → V × V) (S T : Finset V) (hdis : Disjoint S T)
    (c c' : Fin M × Bool) (h : c.1 = c'.1) (ht : arcTail ends c ∈ S) (ht' : arcTail ends c' ∈ S)
    (hh : arcHead ends c ∈ T) : c = c' := by
  have hn : ∀ v, v ∈ S → v ∉ T := fun v hv => Finset.disjoint_left.1 hdis hv
  obtain ⟨e, b⟩ := c
  obtain ⟨e', b'⟩ := c'
  simp only at h
  subst h
  cases b <;> cases b' <;> simp [arcTail, arcHead] at ht ht' hh ⊢ <;> exact hn _ ht' hh

section label

variable {ends : Fin M → V × V} {H : Fin k → Set (Fin M × Bool)} {ρ : RegInst V k}
  {L U : Finset V} {B : Finset (Fin M)}

noncomputable def combLab (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) (i : Fin k)
    (l h : List (Fin M × Bool)) : List (Fin M × Bool) :=
  if hi : i ∈ activeSet ρ L then
    (if ρ.a i ∈ L then l ++ orientedArc ends ρ L σ ⟨i, hi⟩ :: h
      else h ++ orientedArc ends ρ L σ ⟨i, hi⟩ :: l)
  else (if ρ.a i ∈ L then l else h)

lemma hR_of (hcut : IsMonotoneCut ends H ρ L U) : ∀ v, v ∈ ρ.R ↔ v ∈ L ∨ v ∈ U := by
  intro v; rw [← hcut.1]; simp

lemma hR_of' (hcut : IsMonotoneCut ends H ρ L U) : ∀ v, v ∈ ρ.R ↔ v ∈ U ∨ v ∈ L :=
  fun v => (hR_of hcut v).trans or_comm

lemma cut_of_mem (σ : activeSet ρ L ≃ B) (hB : B ⊆ cutEdges ends L U) (i : activeSet ρ L) :
    IsCutEdge ends L U (orientedArc ends ρ L σ i).1 := by
  have := hB (σ i).2
  have h2 : IsCutEdge ends L U (σ i : Fin M) := by simpa [cutEdges] using this
  exact h2

def ChildOK (ends : Fin M → V × V) (H : Fin k → Set (Fin M × Bool)) (ρ : RegInst V k)
    (L U : Finset V) (σ : activeSet ρ L ≃ B) (i : Fin k) (lp hp : List (Fin M × Bool)) : Prop :=
  (i ∈ (lowChild ends ρ L σ).I →
    IsRegPath ends (H i) L ((lowChild ends ρ L σ).a i) ((lowChild ends ρ L σ).b i) lp) ∧
  (i ∈ (highChild ends ρ L U σ).I →
    IsRegPath ends (H i) U ((highChild ends ρ L U σ).a i) ((highChild ends ρ L U σ).b i) hp) ∧
  (i ∉ (lowChild ends ρ L σ).I → lp = []) ∧ (i ∉ (highChild ends ρ L U σ).I → hp = [])

def VertIff (ends : Fin M → V × V) (ρ : RegInst V k) (L U : Finset V) (σ : activeSet ρ L ≃ B)
    (i : Fin k) (p lp hp : List (Fin M × Bool)) : Prop :=
  ∀ v, v ∈ walkVerts (arcHead ends) (ρ.a i) p ↔
    (i ∈ (lowChild ends ρ L σ).I ∧ v ∈ walkVerts (arcHead ends) ((lowChild ends ρ L σ).a i) lp) ∨
    (i ∈ (highChild ends ρ L U σ).I ∧
      v ∈ walkVerts (arcHead ends) ((highChild ends ρ L U σ).a i) hp)

lemma label_dec (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {i : Fin k} (hi : i ∈ ρ.I) (hai : ρ.a i ∈ ρ.R)
    (hbi : ρ.b i ∈ ρ.R) {p : List (Fin M × Bool)}
    (hp : IsRegPath ends (H i) ρ.R (ρ.a i) (ρ.b i) p)
    (harc : ∀ h : i ∈ activeSet ρ L, orientedArc ends ρ L σ ⟨i, h⟩ ∈ p) :
    ChildOK ends H ρ L U σ i (sOf ends L p) (sOf ends U p) ∧
    combLab ends σ i (sOf ends L p) (sOf ends U p) = p ∧
    VertIff ends ρ L U σ i p (sOf ends L p) (sOf ends U p) := by
  have hdis := hcut.2.1
  have huc := hcut.2.2 i hi _ _ p hp
  have huc' : ∀ c₁ ∈ p, ∀ c₂ ∈ p, IsCutEdge ends U L c₁.1 → IsCutEdge ends U L c₂.1 → c₁ = c₂ :=
    fun c₁ h₁ c₂ h₂ a b => huc c₁ h₁ c₂ h₂ ((isCut_comm ends L U _).2 a) ((isCut_comm ends L U _).2 b)
  by_cases hact : i ∈ activeSet ρ L
  · have hne := (mem_active hi).1 hact
    have hcL : IsCutEdge ends L U (orientedArc ends ρ L σ ⟨i, hact⟩).1 := cut_of_mem σ hB ⟨i, hact⟩
    have hcp := harc hact
    have hlow : i ∈ (lowChild ends ρ L σ).I := (mem_lowI σ i).2 (Or.inl hact)
    have hhigh : i ∈ (highChild ends ρ L U σ).I := (mem_highI σ i).2 (Or.inl hact)
    by_cases haL : ρ.a i ∈ L
    · have hbU : ρ.b i ∈ U := by
        have : ρ.b i ∉ L := fun h => hne ⟨fun _ => h, fun _ => haL⟩
        rcases (hR_of hcut _).1 hbi with h | h
        · exact absurd h this
        · exact h
      obtain ⟨pre, post, hpe, hct, hch, hcH, h1, h2, hs1, hs2⟩ :=
        active_dec ends L U ρ.R hdis (hR_of hcut) (H i) _ _ p hp huc haL hbU _ hcp hcL
      have haU : ρ.a i ∉ U := fun h => Finset.disjoint_left.1 hdis haL h
      refine ⟨⟨fun _ => ?_, fun _ => ?_, fun h => absurd hlow h, fun h => absurd hhigh h⟩, ?_, ?_⟩
      · rw [low_a_act ends σ hact, low_b_act ends σ hact, if_pos haL, if_pos haL]; rw [hs1]; exact h1
      · rw [high_a_act ends σ hact, high_b_act ends σ hact, if_neg haU, if_neg haU]; rw [hs2]; exact h2
      · unfold combLab; rw [dif_pos hact, if_pos haL, hs1, hs2]; exact hpe.symm
      · intro v
        rw [hs1, hs2, low_a_act ends σ hact, if_pos haL, high_a_act ends σ hact, if_neg haU, hpe, verts_append]
        simp [hlow, hhigh]
    · have haU : ρ.a i ∈ U := by
        rcases (hR_of hcut _).1 hai with h | h
        · exact absurd h haL
        · exact h
      have hbL : ρ.b i ∈ L := by
        by_contra hb
        exact hne ⟨fun h => absurd h haL, fun h => absurd h hb⟩
      have hcL' : IsCutEdge ends U L (orientedArc ends ρ L σ ⟨i, hact⟩).1 :=
        (isCut_comm ends L U _).1 hcL
      obtain ⟨pre, post, hpe, hct, hch, hcH, h1, h2, hs1, hs2⟩ :=
        active_dec ends U L ρ.R hdis.symm (hR_of' hcut) (H i) _ _ p hp huc' haU hbL _ hcp hcL'
      refine ⟨⟨fun _ => ?_, fun _ => ?_, fun h => absurd hlow h, fun h => absurd hhigh h⟩, ?_, ?_⟩
      · rw [low_a_act ends σ hact, low_b_act ends σ hact, if_neg haL, if_neg haL]; rw [hs2]; exact h2
      · rw [high_a_act ends σ hact, high_b_act ends σ hact, if_pos haU, if_pos haU]; rw [hs1]; exact h1
      · unfold combLab; rw [dif_pos hact, if_neg haL, hs1, hs2]; exact hpe.symm
      · intro v
        rw [hs1, hs2, low_a_act ends σ hact, if_neg haL, high_a_act ends σ hact, if_pos haU, hpe,
          verts_append]
        simp [hlow, hhigh, or_comm]
  · have hiff := (mem_active hi).not.1 hact
    push Not at hiff
    have hlowiff : i ∈ (lowChild ends ρ L σ).I ↔ ρ.a i ∈ L := by
      rw [mem_lowI]; simp [hact, hi]
    have hhighiff : i ∈ (highChild ends ρ L U σ).I ↔ ρ.a i ∈ U := by
      rw [mem_highI]; simp [hact, hi]
    by_cases haL : ρ.a i ∈ L
    · have hbL : ρ.b i ∈ L := hiff.1 haL
      have haU : ρ.a i ∉ U := fun h => Finset.disjoint_left.1 hdis haL h
      obtain ⟨h1, hs1, hs2⟩ := inactive_dec ends L U ρ.R hdis (hR_of hcut) (H i) _ _ p hp huc haL hbL
      refine ⟨⟨fun _ => ?_, fun h => absurd (hhighiff.1 h) haU, fun h => absurd (hlowiff.2 haL) h,
        fun _ => hs2⟩, ?_, ?_⟩
      · rw [low_a_inact ends σ hact, low_b_inact ends σ hact, hs1]; exact h1
      · unfold combLab; rw [dif_neg hact, if_pos haL, hs1]
      · intro v
        rw [hs1, hs2, low_a_inact ends σ hact]
        simp [hlowiff.2 haL, haU, hhighiff]
    · have haU : ρ.a i ∈ U := by
        rcases (hR_of hcut _).1 hai with h | h
        · exact absurd h haL
        · exact h
      have hbL : ρ.b i ∉ L := fun h => haL (hiff.2 h)
      have hbU : ρ.b i ∈ U := by
        rcases (hR_of hcut _).1 hbi with h | h
        · exact absurd h hbL
        · exact h
      obtain ⟨h1, hs1, hs2⟩ :=
        inactive_dec ends U L ρ.R hdis.symm (hR_of' hcut) (H i) _ _ p hp huc' haU hbU
      refine ⟨⟨fun h => absurd (hlowiff.1 h) haL, fun _ => ?_, fun _ => hs2, fun h => absurd (hhighiff.2 haU) h⟩, ?_, ?_⟩
      · rw [high_a_inact ends σ hact, high_b_inact ends σ hact, hs1]; exact h1
      · unfold combLab; rw [dif_neg hact, if_neg haL, hs1]
      · intro v
        rw [hs1, hs2, high_a_inact ends σ hact]
        simp [hhighiff.2 haU, haL, hlowiff]

lemma label_comb (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {i : Fin k} (hi : i ∈ ρ.I) (hai : ρ.a i ∈ ρ.R)
    (hbi : ρ.b i ∈ ρ.R) (hfeas : ∀ h : i ∈ activeSet ρ L, orientedArc ends ρ L σ ⟨i, h⟩ ∈ H i)
    {lp hp : List (Fin M × Bool)} (hok : ChildOK ends H ρ L U σ i lp hp) :
    IsRegPath ends (H i) ρ.R (ρ.a i) (ρ.b i) (combLab ends σ i lp hp) ∧
    (∀ h : i ∈ activeSet ρ L, orientedArc ends ρ L σ ⟨i, h⟩ ∈ combLab ends σ i lp hp) ∧
    sOf ends L (combLab ends σ i lp hp) = lp ∧ sOf ends U (combLab ends σ i lp hp) = hp ∧
    VertIff ends ρ L U σ i (combLab ends σ i lp hp) lp hp := by
  have hdis := hcut.2.1
  have hLR : L ⊆ ρ.R := by rw [← hcut.1]; exact Finset.subset_union_left
  have hUR : U ⊆ ρ.R := by rw [← hcut.1]; exact Finset.subset_union_right
  obtain ⟨ok1, ok2, ok3, ok4⟩ := hok
  by_cases hact : i ∈ activeSet ρ L
  · have hne := (mem_active hi).1 hact
    have hcL : IsCutEdge ends L U (σ ⟨i, hact⟩ : Fin M) := cut_of_mem σ hB ⟨i, hact⟩
    have hlow : i ∈ (lowChild ends ρ L σ).I := (mem_lowI σ i).2 (Or.inl hact)
    have hhigh : i ∈ (highChild ends ρ L U σ).I := (mem_highI σ i).2 (Or.inl hact)
    have ok1 := ok1 hlow
    have ok2 := ok2 hhigh
    have hH := hfeas hact
    have hor := orient_side ends hdis _ hcL (ρ.a i)
    rw [← orient_def] at hor
    by_cases haL : ρ.a i ∈ L
    · have haU : ρ.a i ∉ U := fun h => Finset.disjoint_left.1 hdis haL h
      rw [low_a_act ends σ hact, low_b_act ends σ hact, if_pos haL, if_pos haL] at ok1
      rw [high_a_act ends σ hact, high_b_act ends σ hact, if_neg haU, if_neg haU] at ok2
      have hbU : ρ.b i ∈ U := by
        have : ρ.b i ∉ L := fun h => hne ⟨fun _ => h, fun _ => haL⟩
        rcases (hR_of hcut _).1 hbi with h | h
        · exact absurd h this
        · exact h
      obtain ⟨hr, hs1, hs2⟩ := active_comb ends L U ρ.R hdis hLR hUR (H i) _ _ lp hp _ haL
        (hor.1 haL).1 (hor.1 haL).2 hH ok1 ok2
      have hcd : combLab ends σ i lp hp = lp ++ orientedArc ends ρ L σ ⟨i, hact⟩ :: hp := by
        unfold combLab; rw [dif_pos hact, if_pos haL]
      rw [hcd]
      refine ⟨hr, fun h => ?_, hs1, hs2, ?_⟩
      · exact List.mem_append_right _ (List.mem_cons_self ..)
      · intro v
        rw [verts_append, low_a_act ends σ hact, if_pos haL, high_a_act ends σ hact, if_neg haU]
        simp [hlow, hhigh]
    · have haU : ρ.a i ∈ U := by
        rcases (hR_of hcut _).1 hai with h | h
        · exact absurd h haL
        · exact h
      rw [low_a_act ends σ hact, low_b_act ends σ hact, if_neg haL, if_neg haL] at ok1
      rw [high_a_act ends σ hact, high_b_act ends σ hact, if_pos haU, if_pos haU] at ok2
      have hbL : ρ.b i ∈ L := by
        by_contra hb
        exact hne ⟨fun h => absurd h haL, fun h => absurd h hb⟩
      obtain ⟨hr, hs1, hs2⟩ := active_comb ends U L ρ.R hdis.symm hUR hLR (H i) _ _ hp lp _ haU
        (hor.2 haL).1 (hor.2 haL).2 hH ok2 ok1
      have hcd : combLab ends σ i lp hp = hp ++ orientedArc ends ρ L σ ⟨i, hact⟩ :: lp := by
        unfold combLab; rw [dif_pos hact, if_neg haL]
      rw [hcd]
      refine ⟨hr, fun h => ?_, hs2, hs1, ?_⟩
      · exact List.mem_append_right _ (List.mem_cons_self ..)
      · intro v
        rw [verts_append, low_a_act ends σ hact, if_neg haL, high_a_act ends σ hact, if_pos haU]
        simp [hlow, hhigh, or_comm]
  · have hiff := (mem_active hi).not.1 hact
    push Not at hiff
    have hlowiff : i ∈ (lowChild ends ρ L σ).I ↔ ρ.a i ∈ L := by
      rw [mem_lowI]; simp [hact, hi]
    have hhighiff : i ∈ (highChild ends ρ L U σ).I ↔ ρ.a i ∈ U := by
      rw [mem_highI]; simp [hact, hi]
    by_cases haL : ρ.a i ∈ L
    · have hbL : ρ.b i ∈ L := hiff.1 haL
      have haU : ρ.a i ∉ U := fun h => Finset.disjoint_left.1 hdis haL h
      have ok1 := ok1 (hlowiff.2 haL)
      have ok4 := ok4 (fun h => haU (hhighiff.1 h))
      rw [low_a_inact ends σ hact, low_b_inact ends σ hact] at ok1
      obtain ⟨hr, hs1, hs2⟩ := inactive_comb ends L U ρ.R hdis hLR (H i) _ _ lp ok1
      have hcd : combLab ends σ i lp hp = lp := by
        unfold combLab; rw [dif_neg hact, if_pos haL]
      rw [hcd]
      refine ⟨hr, fun h => absurd h hact, hs1, by rw [hs2, ok4], ?_⟩
      intro v
      rw [low_a_inact ends σ hact]
      simp [hlowiff.2 haL, haU, hhighiff]
    · have haU : ρ.a i ∈ U := by
        rcases (hR_of hcut _).1 hai with h | h
        · exact absurd h haL
        · exact h
      have hbL : ρ.b i ∉ L := fun h => haL (hiff.2 h)
      have ok2 := ok2 (hhighiff.2 haU)
      have ok3 := ok3 (fun h => haL (hlowiff.1 h))
      rw [high_a_inact ends σ hact, high_b_inact ends σ hact] at ok2
      obtain ⟨hr, hs1, hs2⟩ := inactive_comb ends U L ρ.R hdis.symm hUR (H i) _ _ hp ok2
      have hcd : combLab ends σ i lp hp = hp := by
        unfold combLab; rw [dif_neg hact, if_neg haL]
      rw [hcd]
      refine ⟨hr, fun h => absurd h hact, by rw [hs2, ok3], hs1, ?_⟩
      intro v
      rw [high_a_inact ends σ hact]
      simp [hhighiff.2 haU, haL, hlowiff]

end label

section sols

variable {ends : Fin M → V × V} {H : Fin k → Set (Fin M × Bool)} {ρ : RegInst V k}
  {L U : Finset V} {B : Finset (Fin M)}

lemma lowI_sub_fin {σ : activeSet ρ L ≃ B} : (lowChild ends ρ L σ).I ⊆ ρ.I :=
  fun _ h => by
    rcases (mem_lowI σ _).1 h with h | h
    · exact active_mem_I h
    · exact h.1

lemma highI_sub_fin {σ : activeSet ρ L ≃ B} : (highChild ends ρ L U σ).I ⊆ ρ.I :=
  fun _ h => by
    rcases (mem_highI σ _).1 h with h | h
    · exact active_mem_I h
    · exact h.1

lemma lowI_sub (σ : activeSet ρ L ≃ B) {i : Fin k} (h : i ∈ (lowChild ends ρ L σ).I) :
    i ∈ ρ.I := by
  rcases (mem_lowI σ i).1 h with h | h
  · exact active_mem_I h
  · exact h.1

lemma highI_sub (σ : activeSet ρ L ≃ B) {i : Fin k} (h : i ∈ (highChild ends ρ L U σ).I) :
    i ∈ ρ.I := by
  rcases (mem_highI σ i).1 h with h | h
  · exact active_mem_I h
  · exact h.1

def Matches (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B) (P : ρ.I → List (Fin M × Bool)) : Prop :=
  ∀ (i : ρ.I) (h : (i : Fin k) ∈ activeSet ρ L), orientedArc ends ρ L σ ⟨i, h⟩ ∈ P i

noncomputable def projL (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B)
    (P : ρ.I → List (Fin M × Bool)) : (lowChild ends ρ L σ).I → List (Fin M × Bool) :=
  fun i => sOf ends L (P ⟨i, lowI_sub σ i.2⟩)

noncomputable def projH (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B)
    (P : ρ.I → List (Fin M × Bool)) : (highChild ends ρ L U σ).I → List (Fin M × Bool) :=
  fun i => sOf ends U (P ⟨i, highI_sub σ i.2⟩)

noncomputable def extL (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B)
    (Pl : (lowChild ends ρ L σ).I → List (Fin M × Bool)) (i : Fin k) : List (Fin M × Bool) :=
  if h : i ∈ (lowChild ends ρ L σ).I then Pl ⟨i, h⟩ else []

noncomputable def extH (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B)
    (Ph : (highChild ends ρ L U σ).I → List (Fin M × Bool)) (i : Fin k) : List (Fin M × Bool) :=
  if h : i ∈ (highChild ends ρ L U σ).I then Ph ⟨i, h⟩ else []

noncomputable def asm (ends : Fin M → V × V) (σ : activeSet ρ L ≃ B)
    (Pl : (lowChild ends ρ L σ).I → List (Fin M × Bool))
    (Ph : (highChild ends ρ L U σ).I → List (Fin M × Bool)) : ρ.I → List (Fin M × Bool) :=
  fun i => combLab ends σ i (extL ends σ Pl i) (extH ends σ Ph i)

lemma childOK_proj (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P)
    (hm : Matches ends σ P) (i : ρ.I) :
    ChildOK ends H ρ L U σ i (sOf ends L (P i)) (sOf ends U (P i)) ∧
    combLab ends σ i (sOf ends L (P i)) (sOf ends U (P i)) = P i ∧
    VertIff ends ρ L U σ i (P i) (sOf ends L (P i)) (sOf ends U (P i)) :=
  label_dec hcut σ hB i.2 (hρ i i.2).1 (hρ i i.2).2 (hS.1 i) (fun h => hm i h)

lemma proj_sol (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P)
    (hm : Matches ends σ P) :
    (lowChild ends ρ L σ).IsSol ends H (projL ends σ P) ∧
    (highChild ends ρ L U σ).IsSol ends H (projH ends σ P) := by
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · exact (childOK_proj hρ hcut σ hB hS hm ⟨i, lowI_sub σ i.2⟩).1.1 i.2
  · refine Finset.disjoint_left.2 fun v hv1 hv2 => ?_
    have h1 := ((childOK_proj hρ hcut σ hB hS hm ⟨i, lowI_sub σ i.2⟩).2.2 v).2 (Or.inl ⟨i.2, List.mem_toFinset.1 hv1⟩)
    have h2 := ((childOK_proj hρ hcut σ hB hS hm ⟨j, lowI_sub σ j.2⟩).2.2 v).2 (Or.inl ⟨j.2, List.mem_toFinset.1 hv2⟩)
    exact Finset.disjoint_left.1 (hS.2 ⟨i, lowI_sub σ i.2⟩ ⟨j, lowI_sub σ j.2⟩
      (fun h => hij (Subtype.ext (Subtype.mk.inj h)))) (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  · exact (childOK_proj hρ hcut σ hB hS hm ⟨i, highI_sub σ i.2⟩).1.2.1 i.2
  · refine Finset.disjoint_left.2 fun v hv1 hv2 => ?_
    have h1 := ((childOK_proj hρ hcut σ hB hS hm ⟨i, highI_sub σ i.2⟩).2.2 v).2 (Or.inr ⟨i.2, List.mem_toFinset.1 hv1⟩)
    have h2 := ((childOK_proj hρ hcut σ hB hS hm ⟨j, highI_sub σ j.2⟩).2.2 v).2 (Or.inr ⟨j.2, List.mem_toFinset.1 hv2⟩)
    exact Finset.disjoint_left.1 (hS.2 ⟨i, highI_sub σ i.2⟩ ⟨j, highI_sub σ j.2⟩
      (fun h => hij (Subtype.ext (Subtype.mk.inj h)))) (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)

lemma low_a_mem (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {i : Fin k} (hl : i ∈ (lowChild ends ρ L σ).I) :
    (lowChild ends ρ L σ).a i ∈ L := by
  have hdis := hcut.2.1
  by_cases hact : i ∈ activeSet ρ L
  · rw [low_a_act ends σ hact]
    by_cases haL : ρ.a i ∈ L
    · rw [if_pos haL]; exact haL
    · rw [if_neg haL]
      have hcL : IsCutEdge ends L U (σ ⟨i, hact⟩ : Fin M) := cut_of_mem σ hB ⟨i, hact⟩
      have hor := orient_side ends hdis _ hcL (ρ.a i)
      rw [← orient_def] at hor
      exact (hor.2 haL).2
  · rw [low_a_inact ends σ hact]
    have := (mem_lowI σ i).1 hl
    rcases this with h | h
    · exact absurd h hact
    · exact h.2.2

lemma high_a_mem (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {i : Fin k} (hl : i ∈ (highChild ends ρ L U σ).I) :
    (highChild ends ρ L U σ).a i ∈ U := by
  have hdis := hcut.2.1
  by_cases hact : i ∈ activeSet ρ L
  · rw [high_a_act ends σ hact]
    by_cases haU : ρ.a i ∈ U
    · rw [if_pos haU]; exact haU
    · rw [if_neg haU]
      have haL : ρ.a i ∈ L := by
        rcases (hR_of hcut _).1 (hρ i (active_mem_I hact)).1 with h | h
        · exact h
        · exact absurd h haU
      have hcL : IsCutEdge ends L U (σ ⟨i, hact⟩ : Fin M) := cut_of_mem σ hB ⟨i, hact⟩
      have hor := orient_side ends hdis _ hcL (ρ.a i)
      rw [← orient_def] at hor
      exact (hor.1 haL).2
  · rw [high_a_inact ends σ hact]
    have := (mem_highI σ i).1 hl
    rcases this with h | h
    · exact absurd h hact
    · exact h.2.2

lemma childOK_ext (σ : activeSet ρ L ≃ B) {Pl : (lowChild ends ρ L σ).I → List (Fin M × Bool)}
    {Ph : (highChild ends ρ L U σ).I → List (Fin M × Bool)}
    (hl : (lowChild ends ρ L σ).IsSol ends H Pl) (hh : (highChild ends ρ L U σ).IsSol ends H Ph)
    (i : Fin k) : ChildOK ends H ρ L U σ i (extL ends σ Pl i) (extH ends σ Ph i) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold extL; rw [dif_pos h]; exact hl.1 ⟨i, h⟩
  · unfold extH; rw [dif_pos h]; exact hh.1 ⟨i, h⟩
  · unfold extL; rw [dif_neg h]
  · unfold extH; rw [dif_neg h]

lemma asm_sol (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) (hfeas : IsFeasibleBij ends H ρ L σ)
    {Pl : (lowChild ends ρ L σ).I → List (Fin M × Bool)}
    {Ph : (highChild ends ρ L U σ).I → List (Fin M × Bool)}
    (hl : (lowChild ends ρ L σ).IsSol ends H Pl) (hh : (highChild ends ρ L U σ).IsSol ends H Ph) :
    ρ.IsSol ends H (asm ends σ Pl Ph) ∧ Matches ends σ (asm ends σ Pl Ph) ∧
    projL ends σ (asm ends σ Pl Ph) = Pl ∧ projH ends σ (asm ends σ Pl Ph) = Ph := by
  have key : ∀ i : ρ.I, _ := fun i =>
    label_comb hcut σ hB i.2 (hρ i i.2).1 (hρ i i.2).2 (fun h => hfeas ⟨i, h⟩) (childOK_ext σ hl hh i)
  refine ⟨⟨fun i => (key i).1, fun i j hij => ?_⟩, fun i h => (key i).2.1 h, ?_, ?_⟩
  · refine Finset.disjoint_left.2 fun v hv1 hv2 => ?_
    have h1 := ((key i).2.2.2.2 v).1 (List.mem_toFinset.1 hv1)
    have h2 := ((key j).2.2.2.2 v).1 (List.mem_toFinset.1 hv2)
    have hLm : ∀ (i : ρ.I), i.1 ∈ (lowChild ends ρ L σ).I → ∀ v, v ∈ walkVerts (arcHead ends)
        ((lowChild ends ρ L σ).a i) (extL ends σ Pl i) → v ∈ L := fun i hi v hv =>
      regPath_verts ends ((childOK_ext σ hl hh i).1 hi) (low_a_mem hρ hcut σ hB hi) v hv
    have hUm : ∀ (i : ρ.I), i.1 ∈ (highChild ends ρ L U σ).I → ∀ v, v ∈ walkVerts (arcHead ends)
        ((highChild ends ρ L U σ).a i) (extH ends σ Ph i) → v ∈ U := fun i hi v hv =>
      regPath_verts ends ((childOK_ext σ hl hh i).2.1 hi) (high_a_mem hρ hcut σ hB hi) v hv
    have hne : ∀ (i j : ρ.I) (hi : i.1 ∈ (lowChild ends ρ L σ).I) (hj : j.1 ∈ (lowChild ends ρ L σ).I),
        i ≠ j → (⟨i.1, hi⟩ : (lowChild ends ρ L σ).I) ≠ ⟨j.1, hj⟩ :=
      fun i j hi hj h h' => h (Subtype.ext (Subtype.mk.inj h'))
    have hne' : ∀ (i j : ρ.I) (hi : i.1 ∈ (highChild ends ρ L U σ).I)
        (hj : j.1 ∈ (highChild ends ρ L U σ).I),
        i ≠ j → (⟨i.1, hi⟩ : (highChild ends ρ L U σ).I) ≠ ⟨j.1, hj⟩ :=
      fun i j hi hj h h' => h (Subtype.ext (Subtype.mk.inj h'))
    rcases h1 with ⟨hi1, h1⟩ | ⟨hi1, h1⟩ <;> rcases h2 with ⟨hj1, h2⟩ | ⟨hj1, h2⟩
    · simp only [extL, dif_pos hi1] at h1
      simp only [extL, dif_pos hj1] at h2
      exact Finset.disjoint_left.1 (hl.2 _ _ (hne i j hi1 hj1 hij)) (List.mem_toFinset.2 h1)
        (List.mem_toFinset.2 h2)
    · exact Finset.disjoint_left.1 hcut.2.1 (hLm i hi1 v h1) (hUm j hj1 v h2)
    · exact Finset.disjoint_left.1 hcut.2.1 (hLm j hj1 v h2) (hUm i hi1 v h1)
    · simp only [extH, dif_pos hi1] at h1
      simp only [extH, dif_pos hj1] at h2
      exact Finset.disjoint_left.1 (hh.2 _ _ (hne' i j hi1 hj1 hij)) (List.mem_toFinset.2 h1)
        (List.mem_toFinset.2 h2)
  · funext i
    show sOf ends L ((asm ends σ Pl Ph) ⟨i.1, lowI_sub σ i.2⟩) = Pl i
    have := (key ⟨i.1, lowI_sub σ i.2⟩).2.2.1
    unfold asm
    rw [this]
    unfold extL; rw [dif_pos i.2]
  · funext i
    show sOf ends U ((asm ends σ Pl Ph) ⟨i.1, highI_sub σ i.2⟩) = Ph i
    have := (key ⟨i.1, highI_sub σ i.2⟩).2.2.2.1
    unfold asm
    rw [this]
    unfold extH; rw [dif_pos i.2]

lemma extL_proj (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P)
    (hm : Matches ends σ P) (i : ρ.I) : extL ends σ (projL ends σ P) i = sOf ends L (P i) := by
  unfold extL
  by_cases h : (i : Fin k) ∈ (lowChild ends ρ L σ).I
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; exact ((childOK_proj hρ hcut σ hB hS hm i).1.2.2.1 h).symm

lemma extH_proj (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P)
    (hm : Matches ends σ P) (i : ρ.I) : extH (U := U) ends σ (projH (U := U) ends σ P) i = sOf ends U (P i) := by
  unfold extH
  by_cases h : (i : Fin k) ∈ (highChild ends ρ L U σ).I
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; exact ((childOK_proj hρ hcut σ hB hS hm i).1.2.2.2 h).symm

lemma asm_proj (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P)
    (hm : Matches ends σ P) : asm (U := U) ends σ (projL ends σ P) (projH (U := U) ends σ P) = P := by
  funext i
  unfold asm
  rw [extL_proj hρ hcut σ hB hS hm i, extH_proj hρ hcut σ hB hS hm i]
  exact (childOK_proj hρ hcut σ hB hS hm i).2.1

end sols

section weights

variable {F : Type} [CommRing F]

def wtl {M : ℕ} (ξ : Fin M → F) (l : List (Fin M × Bool)) : F := (l.map fun c => ξ c.1).prod

lemma prod_sub_coe {I' I : Finset (Fin k)} (hsub : I' ⊆ I) (f : Fin k → F)
    (hf : ∀ i ∈ I, i ∉ I' → f i = 1) : ∏ i : I, f i = ∏ i : I', f i := by
  rw [Finset.prod_coe_sort, Finset.prod_coe_sort]
  exact (Finset.prod_subset hsub hf).symm

lemma eval_reg {V : Type} [Fintype V] [DecidableEq V] {M k : ℕ} (ξ : Fin M → F)
    (ends : Fin M → V × V) (H : Fin k → Set (Fin M × Bool)) (ρ : RegInst V k) :
    eval ξ (regionalPoly F ends H ρ) = ∑ P ∈ ρ.sols ends H, ∏ i, wtl ξ (P i) := by
  unfold regionalPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_list_prod, List.map_map]
  simp [wtl, Function.comp_def]

end weights

section matched

variable {ends : Fin M → V × V} {H : Fin k → Set (Fin M × Bool)} {ρ : RegInst V k}
  {L U : Finset V} {B : Finset (Fin M)} {F : Type} [CommRing F]

lemma wsplit (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P)
    (hm : Matches ends σ P) (ξ : Fin M → F) :
    ∏ i : ρ.I, (wtl ξ (sOf ends L (P i)) * wtl ξ (sOf ends U (P i))) =
      (∏ i : (lowChild ends ρ L σ).I, wtl ξ (projL ends σ P i)) *
      ∏ i : (highChild ends ρ L U σ).I, wtl ξ (projH ends σ P i) := by
  let fP : Fin k → List (Fin M × Bool) := fun i => if h : i ∈ ρ.I then P ⟨i, h⟩ else []
  have hfP : ∀ i : ρ.I, fP i = P i := fun i => by simp [fP]
  have e1 : ∏ i : ρ.I, (wtl ξ (sOf ends L (P i)) * wtl ξ (sOf ends U (P i))) =
      ∏ i : ρ.I, (wtl ξ (sOf ends L (fP i)) * wtl ξ (sOf ends U (fP i))) :=
    Finset.prod_congr rfl fun i _ => by rw [hfP]
  rw [e1, Finset.prod_coe_sort ρ.I (fun i => wtl ξ (sOf ends L (fP i)) * wtl ξ (sOf ends U (fP i))),
    Finset.prod_mul_distrib]
  congr 1
  · have h1 := prod_sub_coe (lowI_sub_fin (σ := σ) (ends := ends)) (fun i => wtl ξ (sOf ends L (fP i)))
      (fun i hi hn => by
        have := (childOK_proj hρ hcut σ hB hS hm ⟨i, hi⟩).1.2.2.1 hn
        simp only [hfP ⟨i, hi⟩] at *
        simp [this, wtl])
    rw [← Finset.prod_coe_sort ρ.I (fun i => wtl ξ (sOf ends L (fP i)))]
    rw [h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold projL
    have : fP i.1 = P ⟨i.1, lowI_sub σ i.2⟩ := dif_pos _
    rw [this]
  · have h1 := prod_sub_coe (highI_sub_fin (σ := σ) (ends := ends) (U := U)) (fun i => wtl ξ (sOf ends U (fP i)))
      (fun i hi hn => by
        have := (childOK_proj hρ hcut σ hB hS hm ⟨i, hi⟩).1.2.2.2 hn
        simp only [hfP ⟨i, hi⟩] at *
        simp [this, wtl])
    rw [← Finset.prod_coe_sort ρ.I (fun i => wtl ξ (sOf ends U (fP i)))]
    rw [h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold projH
    have : fP i.1 = P ⟨i.1, highI_sub σ i.2⟩ := dif_pos _
    rw [this]

lemma sum_matched (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) (hfeas : IsFeasibleBij ends H ρ L σ) (ξ : Fin M → F) :
    ∑ P ∈ (ρ.sols ends H).filter (Matches ends σ),
        ∏ i : ρ.I, (wtl ξ (sOf ends L (P i)) * wtl ξ (sOf ends U (P i))) =
      eval ξ (regionalPoly F ends H (lowChild ends ρ L σ)) *
        eval ξ (regionalPoly F ends H (highChild ends ρ L U σ)) := by
  rw [eval_reg, eval_reg, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun P => (projL ends σ P, projH ends σ P))
    (fun x => asm ends σ x.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hP
    have hS := mem_sols.1 h1
    obtain ⟨a, b⟩ := proj_sol hρ hcut σ hB hS h2
    exact Finset.mem_product.2 ⟨mem_sols.2 a, mem_sols.2 b⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    obtain ⟨a, b, _⟩ := asm_sol hρ hcut σ hB hfeas (mem_sols.1 h1) (mem_sols.1 h2)
    exact Finset.mem_filter.2 ⟨mem_sols.2 a, b⟩
  · intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hP
    exact asm_proj hρ hcut σ hB (mem_sols.1 h1) h2
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    obtain ⟨_, _, c, d⟩ := asm_sol hρ hcut σ hB hfeas (mem_sols.1 h1) (mem_sols.1 h2)
    exact Prod.ext c d
  · intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hP
    exact wsplit hρ hcut σ hB (mem_sols.1 h1) h2 ξ

end matched

section mono

variable {ends : Fin M → V × V} {H : Fin k → Set (Fin M × Bool)} {ρ : RegInst V k}
  {L U : Finset V} {B : Finset (Fin M)} {F : Type} [CommRing F]

/-- The substitution used by `cutRestrict`. -/
noncomputable def gg (ends : Fin M → V × V) (L U : Finset V) (ξ : Fin M → F) (e : Fin M) :
    MvPolynomial (Fin M) F :=
  if e ∈ cutEdges ends L U then X e else C (ξ e)

lemma cutRestrict_eq (ξ : Fin M → F) (p : MvPolynomial (Fin M) F) :
    cutRestrict ends L U ξ p = aeval (gg ends L U ξ) p := rfl

lemma mem_cutEdges {e : Fin M} : e ∈ cutEdges ends L U ↔ IsCutEdge ends L U e := by
  simp [cutEdges]

lemma noncut_of (hdis : Disjoint L U) (d : Fin M × Bool)
    (h : (arcTail ends d ∈ L ∧ arcHead ends d ∈ L) ∨ (arcTail ends d ∈ U ∧ arcHead ends d ∈ U)) :
    ¬ IsCutEdge ends L U d.1 := by
  rw [cut_arc_iff]
  have := Finset.disjoint_left.1 hdis
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact this h4 h2
  · exact this h1 h3
  · exact this h3 h1
  · exact this h2 h4

lemma list_noncut (hdis : Disjoint L U) (ξ : Fin M → F) :
    ∀ l : List (Fin M × Bool),
    (∀ d ∈ l, (arcTail ends d ∈ L ∧ arcHead ends d ∈ L) ∨ (arcTail ends d ∈ U ∧ arcHead ends d ∈ U)) →
    ((l.map fun c => gg ends L U ξ c.1).prod) = C (wtl ξ l)
  | [], _ => by simp [wtl]
  | d :: q, h => by
    have h1 : gg ends L U ξ d.1 = C (ξ d.1) := by
      unfold gg
      rw [if_neg (fun hh => noncut_of hdis d (h d (by simp)) (mem_cutEdges.1 hh))]
    rw [List.map_cons, List.prod_cons, h1, list_noncut hdis ξ q (fun d' hd' => h d' (by simp [hd']))]
    simp [wtl, map_mul]

lemma childOK_arcs (hρ : ρ.WF) (σ : activeSet ρ L ≃ B) {i : Fin k} {lp hp : List (Fin M × Bool)}
    (hok : ChildOK ends H ρ L U σ i lp hp) :
    (∀ d ∈ lp, arcTail ends d ∈ L ∧ arcHead ends d ∈ L) ∧
    (∀ d ∈ hp, arcTail ends d ∈ U ∧ arcHead ends d ∈ U) := by
  constructor
  · intro d hd
    by_cases h : i ∈ (lowChild ends ρ L σ).I
    · exact (regPath_arcs ends (hok.1 h) d hd).2
    · rw [hok.2.2.1 h] at hd; simp at hd
  · intro d hd
    by_cases h : i ∈ (highChild ends ρ L U σ).I
    · exact (regPath_arcs ends (hok.2.1 h) d hd).2
    · rw [hok.2.2.2 h] at hd; simp at hd

lemma label_mono (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) (ξ : Fin M → F) {i : Fin k} (hi : i ∈ ρ.I)
    {lp hp : List (Fin M × Bool)} (hok : ChildOK ends H ρ L U σ i lp hp) :
    (((combLab ends σ i lp hp).map fun c => gg ends L U ξ c.1).prod) =
      C (wtl ξ lp * wtl ξ hp) * (if h : i ∈ activeSet ρ L then X (σ ⟨i, h⟩ : Fin M) else 1) := by
  obtain ⟨hl, hh⟩ := childOK_arcs hρ σ hok
  have hl' : ∀ d ∈ lp, (arcTail ends d ∈ L ∧ arcHead ends d ∈ L) ∨
      (arcTail ends d ∈ U ∧ arcHead ends d ∈ U) := fun d hd => Or.inl (hl d hd)
  have hh' : ∀ d ∈ hp, (arcTail ends d ∈ L ∧ arcHead ends d ∈ L) ∨
      (arcTail ends d ∈ U ∧ arcHead ends d ∈ U) := fun d hd => Or.inr (hh d hd)
  have hdis := hcut.2.1
  by_cases hact : i ∈ activeSet ρ L
  · have hg : gg ends L U ξ (orientedArc ends ρ L σ ⟨i, hact⟩).1 = X (σ ⟨i, hact⟩ : Fin M) := by
      unfold gg
      rw [if_pos (mem_cutEdges.2 (cut_of_mem σ hB ⟨i, hact⟩))]; rfl
    unfold combLab
    rw [dif_pos hact, dif_pos hact]
    by_cases haL : ρ.a i ∈ L
    · rw [if_pos haL, List.map_append, List.prod_append, List.map_cons, List.prod_cons, hg,
        list_noncut hdis ξ lp hl', list_noncut hdis ξ hp hh']
      simp only [map_mul]; ring
    · rw [if_neg haL, List.map_append, List.prod_append, List.map_cons, List.prod_cons, hg,
        list_noncut hdis ξ lp hl', list_noncut hdis ξ hp hh']
      simp only [map_mul]; ring
  · unfold combLab
    rw [dif_neg hact, dif_neg hact]
    have hlowiff : i ∈ (lowChild ends ρ L σ).I ↔ ρ.a i ∈ L := by
      rw [mem_lowI]; simp [hact, hi]
    have hhighiff : i ∈ (highChild ends ρ L U σ).I ↔ ρ.a i ∈ U := by
      rw [mem_highI]; simp [hact, hi]
    by_cases haL : ρ.a i ∈ L
    · have haU : ρ.a i ∉ U := fun h => Finset.disjoint_left.1 hdis haL h
      have : hp = [] := hok.2.2.2 (fun h => haU (hhighiff.1 h))
      rw [if_pos haL, list_noncut hdis ξ lp hl', this]; simp [wtl]
    · have : lp = [] := hok.2.2.1 (fun h => haL (hlowiff.1 h))
      rw [if_neg haL, list_noncut hdis ξ hp hh', this]; simp [wtl]

lemma prod_monomial' {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → (Fin M →₀ ℕ)) :
    ∏ i ∈ s, (monomial (f i) 1 : MvPolynomial (Fin M) F) = monomial (∑ i ∈ s, f i) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul]; simp

lemma prod_X_setExp (B : Finset (Fin M)) :
    ∏ e ∈ B, (X e : MvPolynomial (Fin M) F) = monomial (setExp B) 1 := by
  have : ∀ e : Fin M, (X e : MvPolynomial (Fin M) F) = monomial (Finsupp.single e 1) 1 := fun e => rfl
  simp only [this]
  rw [prod_monomial']
  rfl

lemma prod_phi (σ : activeSet ρ L ≃ B) :
    ∏ i : ρ.I, (if h : (i : Fin k) ∈ activeSet ρ L then (X (σ ⟨i, h⟩ : Fin M) : MvPolynomial (Fin M) F)
      else 1) = monomial (setExp B) 1 := by
  let φ : Fin k → MvPolynomial (Fin M) F := fun i =>
    if h : i ∈ activeSet ρ L then X (σ ⟨i, h⟩ : Fin M) else 1
  show ∏ i : ρ.I, φ i = _
  rw [Finset.prod_coe_sort ρ.I φ,
    ← Finset.prod_subset (fun i hi => active_mem_I hi : activeSet ρ L ⊆ ρ.I) (fun i _ hn => by
      simp only [φ]; rw [dif_neg hn]),
    ← Finset.prod_coe_sort (activeSet ρ L) φ]
  have : ∀ i : activeSet ρ L, φ i = X ((σ i : B) : Fin M) := fun i => by
    simp only [φ]; rw [dif_pos i.2]
  rw [Finset.prod_congr rfl fun i _ => this i]
  rw [Equiv.prod_comp σ (fun e : B => (X (e : Fin M) : MvPolynomial (Fin M) F)),
    Finset.prod_coe_sort B (fun e => (X e : MvPolynomial (Fin M) F)), prod_X_setExp]

lemma mono_P (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (σ : activeSet ρ L ≃ B)
    (hB : B ⊆ cutEdges ends L U) {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P)
    (hm : Matches ends σ P) (ξ : Fin M → F) :
    cutRestrict ends L U ξ (∏ i, ((P i).map fun c => (X c.1 : MvPolynomial (Fin M) F)).prod) =
      C (∏ i : ρ.I, (wtl ξ (sOf ends L (P i)) * wtl ξ (sOf ends U (P i)))) *
        monomial (setExp B) 1 := by
  rw [cutRestrict_eq, map_prod]
  have h1 : ∀ i : ρ.I, aeval (gg ends L U ξ) (((P i).map fun c => (X c.1 : MvPolynomial (Fin M) F)).prod) =
      C (wtl ξ (sOf ends L (P i)) * wtl ξ (sOf ends U (P i))) *
        (if h : (i : Fin k) ∈ activeSet ρ L then (X (σ ⟨i, h⟩ : Fin M) : MvPolynomial (Fin M) F) else 1) := by
    intro i
    rw [map_list_prod, List.map_map]
    have : ((P i).map ((aeval (gg ends L U ξ)) ∘ fun c => (X c.1 : MvPolynomial (Fin M) F))) =
        (P i).map fun c => gg ends L U ξ c.1 := by
      refine List.map_congr_left fun c _ => ?_
      simp [aeval_X]
    rw [this]
    have h2 := (childOK_proj hρ hcut σ hB hS hm i).2.1
    have h3 := label_mono hρ hcut σ hB ξ i.2 (childOK_proj hρ hcut σ hB hS hm i).1
    rw [h2] at h3
    exact h3
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, ← map_prod, prod_phi]

end mono

section exist

variable {ends : Fin M → V × V} {H : Fin k → Set (Fin M × Bool)} {ρ : RegInst V k}
  {L U : Finset V}

lemma eq_of_shared_vertex {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P) (i j : ρ.I)
    (v : V) (hi : v ∈ walkVerts (arcHead ends) (ρ.a i) (P i))
    (hj : v ∈ walkVerts (arcHead ends) (ρ.a j) (P j)) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.1 (hS.2 i j hne) (List.mem_toFinset.2 hi) (List.mem_toFinset.2 hj)

lemma eq_of_shared_edge {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P) (i j : ρ.I)
    (d d' : Fin M × Bool) (hd : d ∈ P i) (hd' : d' ∈ P j) (h : d.1 = d'.1) : i = j := by
  obtain ⟨u, _⟩ := walk_mem_verts _ _ _ (hS.1 i).1 d hd
  obtain ⟨u', v'⟩ := walk_mem_verts _ _ _ (hS.1 j).1 d' hd'
  rcases arc_ends ends d d' h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact eq_of_shared_vertex hS i j _ u (h1 ▸ u')
  · exact eq_of_shared_vertex hS i j _ u (h1 ▸ v')

lemma label_arc (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) {i : Fin k} (hi : i ∈ ρ.I)
    (hact : i ∈ activeSet ρ L) {p : List (Fin M × Bool)}
    (hp : IsRegPath ends (H i) ρ.R (ρ.a i) (ρ.b i) p) :
    ∃ c ∈ p, IsCutEdge ends L U c.1 ∧
      c = (c.1, decide ((ends c.1).1 ∈ L ↔ ρ.a i ∈ L)) := by
  have hdis := hcut.2.1
  have hne := (mem_active hi).1 hact
  have huc := hcut.2.2 i hi _ _ p hp
  have huc' : ∀ c₁ ∈ p, ∀ c₂ ∈ p, IsCutEdge ends U L c₁.1 → IsCutEdge ends U L c₂.1 → c₁ = c₂ :=
    fun c₁ h₁ c₂ h₂ a b => huc c₁ h₁ c₂ h₂ ((isCut_comm ends L U _).2 a) ((isCut_comm ends L U _).2 b)
  by_cases haL : ρ.a i ∈ L
  · have hbU : ρ.b i ∈ U := by
      have : ρ.b i ∉ L := fun h => hne ⟨fun _ => h, fun _ => haL⟩
      rcases (hR_of hcut _).1 (hρ i hi).2 with h | h
      · exact absurd h this
      · exact h
    obtain ⟨pre, c, post, hpe, hc, ht, hh, _⟩ :=
      (split_path ends L U ρ.R hdis (hR_of hcut) (H i) _ _ p hp huc haL).2 hbU
    refine ⟨c, by rw [hpe]; simp, hc, ?_⟩
    have ho := (orient_side ends hdis c.1 hc (ρ.a i)).1 haL
    exact arc_unique ends L U hdis c _ rfl ht ho.1 hh
  · have haU : ρ.a i ∈ U := by
      rcases (hR_of hcut _).1 (hρ i hi).1 with h | h
      · exact absurd h haL
      · exact h
    have hbL : ρ.b i ∈ L := by
      by_contra hb
      exact hne ⟨fun h => absurd h haL, fun h => absurd h hb⟩
    obtain ⟨pre, c, post, hpe, hc, ht, hh, _⟩ :=
      (split_path ends U L ρ.R hdis.symm (hR_of' hcut) (H i) _ _ p hp huc' haU).2 hbL
    have hc' : IsCutEdge ends L U c.1 := (isCut_comm ends L U _).2 hc
    refine ⟨c, by rw [hpe]; simp, hc', ?_⟩
    have ho := (orient_side ends hdis c.1 hc' (ρ.a i)).2 haL
    exact arc_unique ends U L hdis.symm c _ rfl ht ho.1 hh

lemma exist_matching (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U)
    {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P) :
    ∃ (B' : Finset (Fin M)) (σ' : activeSet ρ L ≃ B'), B' ⊆ cutEdges ends L U ∧
      Matches ends σ' P := by
  have key : ∀ i : activeSet ρ L, ∃ c ∈ P ⟨i, active_mem_I i.2⟩, IsCutEdge ends L U c.1 ∧
      c = (c.1, decide ((ends c.1).1 ∈ L ↔ ρ.a i ∈ L)) := fun i =>
    label_arc hρ hcut (active_mem_I i.2) i.2 (hS.1 ⟨i, active_mem_I i.2⟩)
  choose c hcP hcc hcd using key
  have inj : Function.Injective fun i => (c i).1 := by
    intro i j hij
    have := eq_of_shared_edge hS ⟨i, active_mem_I i.2⟩ ⟨j, active_mem_I j.2⟩ (c i) (c j)
      (hcP i) (hcP j) hij
    exact Subtype.ext (Subtype.mk.inj this)
  let σ' : activeSet ρ L ≃ (Finset.univ.image fun i => (c i).1) :=
    Equiv.ofBijective (fun i => ⟨(c i).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      ⟨fun i j h => inj (congrArg Subtype.val h), fun b => by
        obtain ⟨b, hb⟩ := b
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hb
        exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨_, σ', ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    exact mem_cutEdges.2 (hcc i)
  · intro i h
    have : orientedArc ends ρ L σ' ⟨i, h⟩ = c ⟨i, h⟩ := by
      rw [orient_def]
      exact (hcd ⟨i, h⟩).symm
    rw [this]
    exact hcP ⟨i, h⟩

lemma matching_unique (hcut : IsMonotoneCut ends H ρ L U) {B B' : Finset (Fin M)}
    {σ : activeSet ρ L ≃ B} {σ' : activeSet ρ L ≃ B'}
    (hB : B ⊆ cutEdges ends L U) (hB' : B' ⊆ cutEdges ends L U)
    {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P)
    (hm : Matches ends σ P) (hm' : Matches ends σ' P) (i : activeSet ρ L) :
    (σ i : Fin M) = σ' i := by
  have h1 := hm ⟨i, active_mem_I i.2⟩ i.2
  have h2 := hm' ⟨i, active_mem_I i.2⟩ i.2
  have := hcut.2.2 i (active_mem_I i.2) _ _ _ (hS.1 ⟨i, active_mem_I i.2⟩) _ h1 _ h2
    (cut_of_mem σ hB i) (cut_of_mem σ' hB' i)
  exact congrArg Prod.fst this

end exist

section final

variable {ends : Fin M → V × V} {H : Fin k → Set (Fin M × Bool)} {ρ : RegInst V k}
  {L U : Finset V} {F : Type} [CommRing F]

lemma setExp_apply (B : Finset (Fin M)) (e : Fin M) : setExp B e = if e ∈ B then 1 else 0 := by
  simp [setExp, Finsupp.finset_sum_apply, Finsupp.single_apply]

lemma setExp_inj {B B' : Finset (Fin M)} (h : setExp B = setExp B') : B = B' := by
  ext e
  have := congrArg (fun f => f e) h
  simp only [setExp_apply] at this
  by_cases h1 : e ∈ B <;> by_cases h2 : e ∈ B' <;> simp_all

lemma setExp_degree (B : Finset (Fin M)) : (setExp B).degree = B.card := by
  simp [setExp, map_sum]

lemma key_form (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) {P : ρ.I → List (Fin M × Bool)}
    (hS : ρ.IsSol ends H P) (ξ : Fin M → F) :
    ∃ (B' : Finset (Fin M)) (σ' : activeSet ρ L ≃ B'), B' ⊆ cutEdges ends L U ∧
      Matches ends σ' P ∧
      cutRestrict ends L U ξ (∏ i, ((P i).map fun c => (X c.1 : MvPolynomial (Fin M) F)).prod) =
        C (∏ i : ρ.I, (wtl ξ (sOf ends L (P i)) * wtl ξ (sOf ends U (P i)))) *
          monomial (setExp B') 1 := by
  obtain ⟨B', σ', hB', hm⟩ := exist_matching hρ hcut hS
  exact ⟨B', σ', hB', hm, mono_P hρ hcut σ' hB' hS hm ξ⟩

lemma Q_eq (ξ : Fin M → F) :
    cutRestrict ends L U ξ (regionalPoly F ends H ρ) =
      ∑ P ∈ ρ.sols ends H, cutRestrict ends L U ξ
        (∏ i, ((P i).map fun c => (X c.1 : MvPolynomial (Fin M) F)).prod) := by
  unfold regionalPoly
  rw [cutRestrict_eq, map_sum]
  rfl

lemma coeff_term (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) {P : ρ.I → List (Fin M × Bool)}
    (hS : ρ.IsSol ends H P) (ξ : Fin M → F) (B : Finset (Fin M)) (hB : B ⊆ cutEdges ends L U) :
    (cutRestrict ends L U ξ
      (∏ i, ((P i).map fun c => (X c.1 : MvPolynomial (Fin M) F)).prod)).coeff (setExp B) =
      if ∃ σ : activeSet ρ L ≃ B, Matches ends σ P then
        ∏ i : ρ.I, (wtl ξ (sOf ends L (P i)) * wtl ξ (sOf ends U (P i))) else 0 := by
  obtain ⟨B', σ', hB', hm', hform⟩ := key_form hρ hcut hS ξ
  rw [hform, coeff_C_mul, coeff_monomial]
  by_cases hex : ∃ σ : activeSet ρ L ≃ B, Matches ends σ P
  · obtain ⟨σ, hσ⟩ := hex
    have hBB : B' = B := by
      ext e
      constructor
      · intro he
        obtain ⟨i, hi⟩ : ∃ i, σ' i = ⟨e, he⟩ := σ'.surjective ⟨e, he⟩
        have := matching_unique hcut hB hB' hS hσ hm' i
        have h2 : ((σ i : B) : Fin M) = e := by rw [this]; exact congrArg Subtype.val hi
        rw [← h2]; exact (σ i).2
      · intro he
        obtain ⟨i, hi⟩ : ∃ i, σ i = ⟨e, he⟩ := σ.surjective ⟨e, he⟩
        have := matching_unique hcut hB hB' hS hσ hm' i
        have h2 : ((σ' i : B') : Fin M) = e := by rw [← this]; exact congrArg Subtype.val hi
        rw [← h2]; exact (σ' i).2
    subst hBB
    rw [if_pos rfl, mul_one, if_pos ⟨σ, hσ⟩]
  · have hne : B' ≠ B := by
      rintro rfl
      exact hex ⟨σ', hm'⟩
    rw [if_neg (fun h => hne (setExp_inj h)), mul_zero, if_neg hex]

lemma matches_feasible {B : Finset (Fin M)} {σ : activeSet ρ L ≃ B} {P : ρ.I → List (Fin M × Bool)}
    (hS : ρ.IsSol ends H P) (hm : Matches ends σ P) : IsFeasibleBij ends H ρ L σ := by
  intro i
  exact (walk_ok _ _ _ (hS.1 ⟨i, active_mem_I i.2⟩).1 _ (hm ⟨i, active_mem_I i.2⟩ i.2)).1

lemma coeff_formula (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (ξ : Fin M → F)
    (B : Finset (Fin M)) (hB : B ⊆ cutEdges ends L U) :
    (cutRestrict ends L U ξ (regionalPoly F ends H ρ)).coeff (setExp B) =
      ∑ σ ∈ (Finset.univ : Finset (activeSet ρ L ≃ B)).filter (IsFeasibleBij ends H ρ L),
        eval ξ (regionalPoly F ends H (lowChild ends ρ L σ)) *
          eval ξ (regionalPoly F ends H (highChild ends ρ L U σ)) := by
  rw [Q_eq, coeff_sum]
  have h1 : ∀ σ ∈ (Finset.univ : Finset (activeSet ρ L ≃ B)).filter (IsFeasibleBij ends H ρ L),
      eval ξ (regionalPoly F ends H (lowChild ends ρ L σ)) *
          eval ξ (regionalPoly F ends H (highChild ends ρ L U σ)) =
      ∑ P ∈ ρ.sols ends H, if Matches ends σ P then
        ∏ i : ρ.I, (wtl ξ (sOf ends L (P i)) * wtl ξ (sOf ends U (P i))) else 0 := by
    intro σ hσ
    rw [← sum_matched hρ hcut σ hB (Finset.mem_filter.1 hσ).2 ξ, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hS := mem_sols.1 hP
  rw [coeff_term hρ hcut hS ξ B hB]
  by_cases hex : ∃ σ : activeSet ρ L ≃ B, Matches ends σ P
  · obtain ⟨σ0, h0⟩ := hex
    rw [if_pos ⟨σ0, h0⟩, Finset.sum_eq_single σ0]
    · rw [if_pos h0]
    · intro σ _ hne
      rw [if_neg]
      intro hm
      apply hne
      ext1 i
      exact Subtype.ext (matching_unique hcut hB hB hS hm h0 i)
    · intro hn
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, matches_feasible hS h0⟩) hn
  · rw [if_neg hex]
    exact (Finset.sum_eq_zero fun σ _ => by rw [if_neg (fun hm => hex ⟨σ, hm⟩)]).symm

lemma card_of_equiv {B' : Finset (Fin M)} (σ' : activeSet ρ L ≃ B') :
    B'.card = (activeSet ρ L).card := by
  simpa using (Fintype.card_congr σ').symm

lemma Q_homog (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (ξ : Fin M → F) :
    (cutRestrict ends L U ξ (regionalPoly F ends H ρ)).IsHomogeneous (activeSet ρ L).card := by
  rw [Q_eq]
  refine IsHomogeneous.sum _ _ _ fun P hP => ?_
  obtain ⟨B', σ', hB', hm', hform⟩ := key_form hρ hcut (mem_sols.1 hP) ξ
  rw [hform]
  apply IsHomogeneous.C_mul
  apply isHomogeneous_monomial
  rw [setExp_degree, card_of_equiv σ']

lemma Q_support (hρ : ρ.WF) (hcut : IsMonotoneCut ends H ρ L U) (ξ : Fin M → F)
    (d : Fin M →₀ ℕ)
    (hd : d ∈ (cutRestrict ends L U ξ (regionalPoly F ends H ρ)).support) (e : Fin M) :
    d e ≤ 1 := by
  rw [mem_support_iff, Q_eq, coeff_sum] at hd
  obtain ⟨P, hP, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  obtain ⟨B', σ', hB', hm', hform⟩ := key_form hρ hcut (mem_sols.1 hP) ξ
  rw [hform, coeff_C_mul, coeff_monomial] at hne
  have : setExp B' = d := by
    by_contra h
    exact hne (by rw [if_neg h, mul_zero])
  rw [← this, setExp_apply]
  split_ifs <;> simp

end final

end DisjointPathsDAG.Dev.L32

namespace DisjointPathsDAG

open MvPolynomial

open Classical in
theorem chk_lemma_3_2 {V : Type} [Fintype V] [DecidableEq V] {M k : ℕ} (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (ends : Fin M → V × V) (H : Fin k → Set (Fin M × Bool)) (ρ : RegInst V k)
    (hρ : ρ.WF) (L U : Finset V) (hcut : IsMonotoneCut ends H ρ L U) (ξ : Fin M → F) :
    (cutRestrict ends L U ξ (regionalPoly F ends H ρ)).IsHomogeneous (activeSet ρ L).card ∧
    (∀ d ∈ (cutRestrict ends L U ξ (regionalPoly F ends H ρ)).support, ∀ e, d e ≤ 1) ∧
    (∀ B : Finset (Fin M), B ⊆ cutEdges ends L U → B.card = (activeSet ρ L).card →
      (cutRestrict ends L U ξ (regionalPoly F ends H ρ)).coeff (setExp B) =
        ∑ σ ∈ (Finset.univ : Finset (activeSet ρ L ≃ B)).filter (IsFeasibleBij ends H ρ L),
          eval ξ (regionalPoly F ends H (lowChild ends ρ L σ)) *
            eval ξ (regionalPoly F ends H (highChild ends ρ L U σ)) ∧
      ((Finset.univ : Finset (activeSet ρ L ≃ B)).filter (IsFeasibleBij ends H ρ L)).card ≤
        (activeSet ρ L).card.factorial) ∧
    (∀ B : Finset (Fin M), B ⊆ cutEdges ends L U → B.card = (activeSet ρ L).card →
      (cutRestrict ends L U ξ (regionalPoly F ends H ρ)).coeff (setExp B) ≠ 0 →
      ∃ σ : activeSet ρ L ≃ B, IsFeasibleBij ends H ρ L σ ∧
        eval ξ (regionalPoly F ends H (lowChild ends ρ L σ)) ≠ 0 ∧
        eval ξ (regionalPoly F ends H (highChild ends ρ L U σ)) ≠ 0) := by
  refine ⟨Dev.L32.Q_homog hρ hcut ξ, fun d hd e => Dev.L32.Q_support hρ hcut ξ d hd e, ?_, ?_⟩
  · intro B hB hcard
    refine ⟨Dev.L32.coeff_formula hρ hcut ξ B hB, ?_⟩
    refine (Finset.card_le_univ _).trans ?_
    by_cases hne : Nonempty (activeSet ρ L ≃ B)
    · obtain ⟨e⟩ := hne
      rw [Fintype.card_equiv e]
      simp
    · rw [not_nonempty_iff] at hne
      simp
  · intro B hB hcard hne
    rw [Dev.L32.coeff_formula hρ hcut ξ B hB] at hne
    obtain ⟨σ, hσ, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨σ, (Finset.mem_filter.1 hσ).2, left_ne_zero_of_mul hne', right_ne_zero_of_mul hne'⟩

end DisjointPathsDAG
end

theorem solution : type_of% @DisjointPathsDAG.chk_lemma_3_2 := @DisjointPathsDAG.chk_lemma_3_2
