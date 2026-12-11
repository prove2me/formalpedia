-- Prove2me | solution 1 for WeakTree3.length_le
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T17:05:03.155898+00:00
-- url     : https://prove2.me/submissions/72f5af40-2280-4ab7-a70f-744d02253cb4

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches
set_option linter.unusedSimpArgs false

/-!
Kernel-only proof of one opening-branch of the weak-tree(3) upper bound, faithfully
ported from the Dstty/weak-tree3 Lean repository (Giroux, arXiv:2601.19658). The
transitive module closure is inlined verbatim (modulo import lines). All claims are
proved in the kernel with `by decide` on small concrete facts and `omega`; there is
no `native_decide`, `sorry`, `admit`, or custom axiom.
-/

/-! === inline module TreeSemanticsReduction === -/
namespace WeakTree3

/-- Maximal vertex addresses, i.e. the leaves of the finite tree. -/
def IsLeaf (t : RootedTree) (x : Address) : Prop :=
  x ∈ t.vertices ∧ ∀ y ∈ t.vertices, Ancestor x y → x = y

/-- Each vertex lies on a path to a leaf. -/
theorem exists_leaf_above {t : RootedTree} {x : Address} (hx : x ∈ t.vertices) :
    ∃ y, IsLeaf t y ∧ Ancestor x y := by
  have list_max : ∀ (l : List Address) (z : Address), z ∈ l →
      ∃ y ∈ l, ∀ w ∈ l, w.length ≤ y.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      intro z hz
      cases l with
      | nil => exact ⟨a, by simp, by simp⟩
      | cons b l =>
        obtain ⟨y,hy,hy'⟩ := ih b List.mem_cons_self
        by_cases h : a.length ≤ y.length
        · refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hm
          · exact h
          · exact hy' w hm
        · refine ⟨a,List.mem_cons_self,?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hm
          · exact Nat.le_refl _
          · exact Nat.le_trans (hy' _ hm) (by omega)
  let candidates := t.vertices.filter (fun y => decide (Ancestor x y))
  have hx' : x ∈ candidates := by simp [candidates,hx,ancestor_refl]
  obtain ⟨y,hy,hbest⟩ := list_max candidates x hx'
  have hym : y ∈ t.vertices ∧ Ancestor x y := by simpa [candidates] using hy
  refine ⟨y,⟨hym.1,?_⟩,hym.2⟩
  intro z hz h
  have hz' : z ∈ candidates := by simp [candidates,hz,ancestor_trans hym.2 h]
  exact ancestor_eq_of_length h (Nat.le_antisymm (ancestor_length h) (hbest _ hz'))

/-- The distinct leaves of a tree are incomparable. -/
theorem leaf_incomparable {t : RootedTree} {x y : Address} (hx : IsLeaf t x) (hy : IsLeaf t y)
    (hne : x ≠ y) : ¬ Ancestor x y := fun h => hne (hx.2 _ hy.1 h)

private theorem address_prefix_comparable {w z x : Address} (a : Ancestor w x) (b : Ancestor z x) :
    Ancestor w z ∨ Ancestor z w := List.prefix_or_prefix_of_prefix a b

/-- Given a meet of x and y and a meet of x and z, the shorter (if distinct)
    is also the meet of y and z. -/
theorem meet_three_of_strict {p q x y z : Address} (hxy : Meet p x y) (hxz : Meet q x z)
    (hpq : Ancestor p q) (hne : p ≠ q) : Meet p y z := by
  refine ⟨hxy.2.1, ancestor_trans hpq hxz.2.1,?_⟩
  intro r hry hrz
  rcases address_prefix_comparable hrz hxz.2.1 with hrq | hqr
  · exact hxy.2.2 _ (ancestor_trans hrq hxz.1) hry
  · have hqp := hxy.2.2 q hxz.1 (ancestor_trans hqr hry)
    exact (hne (ancestor_eq_of_length hpq (Nat.le_antisymm (ancestor_length hpq) (ancestor_length hqp)))).elim

/-- The three pairwise meets are either equal, or two are equal to a proper ancestor of the third. -/
theorem three_meets {x y z : Address} :
    (∃ p, Meet p x y ∧ Meet p x z ∧ Meet p y z) ∨
    (∃ p q, Meet p x y ∧ Meet p x z ∧ Meet q y z ∧ Ancestor p q ∧ p ≠ q) ∨
    (∃ p q, Meet p y x ∧ Meet p y z ∧ Meet q x z ∧ Ancestor p q ∧ p ≠ q) ∨
    (∃ p q, Meet p z x ∧ Meet p z y ∧ Meet q x y ∧ Ancestor p q ∧ p ≠ q) := by
  obtain ⟨p,hp⟩ := meet_exists x y
  obtain ⟨q,hq⟩ := meet_exists x z
  obtain ⟨r,hr⟩ := meet_exists y z
  by_cases he : p = q
  · subst q
    by_cases he' : p = r
    · subst r; exact Or.inl ⟨p,hp,hq,hr⟩
    · rcases address_prefix_comparable hp.2.1 hr.1 with hpr | hrp
      · exact Or.inr (Or.inl ⟨p,r,hp,hq,hr,hpr,he'⟩)
      · have h := meet_three_of_strict hr (meet_comm hp) hrp (Ne.symm he')
        have he := meet_unique h (meet_comm hq)
        exact (he' he.symm).elim
  · rcases address_prefix_comparable hp.1 hq.1 with hpq | hqp
    · have h := meet_three_of_strict hp hq hpq he
      exact Or.inr (Or.inr (Or.inl ⟨p,q,meet_comm hp,h,hq,hpq,he⟩))
    · have h := meet_three_of_strict hq hp hqp (Ne.symm he)
      exact Or.inr (Or.inr (Or.inr ⟨q,p,meet_comm hq,h,hp,hqp,Ne.symm he⟩))

private theorem embed_of_map {s t : RootedTree} (f : Address → Address)
    (hf : ∀ x ∈ s.vertices, f x ∈ t.vertices)
    (hi : ∀ x ∈ s.vertices, ∀ y ∈ s.vertices, f x = f y → x = y)
    (hm : ∀ w ∈ s.vertices, ∀ x ∈ s.vertices, ∀ y ∈ s.vertices, Meet w x y → Meet (f w) (f x) (f y)) :
    Embeds s t := by
  refine ⟨fun x => ⟨f x.val,hf _ x.property⟩,?_,?_⟩
  · intro x y h
    exact Subtype.ext (hi _ x.property _ y.property (congrArg (fun z : Node t => z.val) h))
  · intro w x y h
    exact hm _ w.property _ x.property _ y.property h

private theorem strictMeet_of_incomp {p x y : Address} (h : Meet p x y)
    (hxy : ¬ Ancestor x y) (hyx : ¬ Ancestor y x) : StrictMeet p x y := by
  refine ⟨h,?_,?_⟩
  · rintro rfl; exact hxy h.2.1
  · rintro rfl; exact hyx h.1

private theorem star_mem_reduction {x : Address} (h : x ∈ starTree.vertices) :
    x = [] ∨ x = [1] ∨ x = [2] ∨ x = [3] := by simpa [starTree] using h

private theorem meet_preserved_from_table (f : Address → Address) {p w x y : Address}
    (hm : Meet w x y) (h₀ : Meet p x y) (hf : Meet (f p) (f x) (f y)) :
    Meet (f w) (f x) (f y) := by rw [meet_unique hm h₀]; exact hf

/-- Three mutually incomparable descendants with a common pairwise meet contain a three-leaf star. -/
theorem star_embeds_of_meet3 {t : RootedTree} {p x y z : Address}
    (hp : p ∈ t.vertices) (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hz : z ∈ t.vertices)
    (hxy : StrictMeet p x y) (hxz : StrictMeet p x z) (hyz : StrictMeet p y z) : Embeds starTree t := by
  let f : Address → Address
    | [1] => x
    | [2] => y
    | [3] => z
    | _ => p
  have epx := hxy.2.1
  have epy := hxy.2.2
  have epz := hxz.2.2
  have exy : x ≠ y := fun e => strictMeet_not_ancestor hxy (e ▸ ancestor_refl _)
  have exz : x ≠ z := fun e => strictMeet_not_ancestor hxz (e ▸ ancestor_refl _)
  have eyz : y ≠ z := fun e => strictMeet_not_ancestor hyz (e ▸ ancestor_refl _)
  apply embed_of_map f
  · intro u hu
    rcases star_mem_reduction hu with rfl | rfl | rfl | rfl <;> assumption
  · intro u hu v hv e
    rcases star_mem_reduction hu with rfl | rfl | rfl | rfl <;>
      rcases star_mem_reduction hv with rfl | rfl | rfl | rfl <;>
      first | rfl | exact (epx e).elim | exact (epy e).elim | exact (epz e).elim |
        exact (exy e).elim | exact (exz e).elim | exact (eyz e).elim |
        exact (epx e.symm).elim | exact (epy e.symm).elim | exact (epz e.symm).elim |
        exact (exy e.symm).elim | exact (exz e.symm).elim | exact (eyz e.symm).elim
  · intro w _ u hu v hv hm
    have table₁ : ∀ {i j : Nat}, i ≠ j → Meet ([] : Address) [i] [j] := fun he => meet_diverge (p:=[]) (l:=[]) (r:=[]) he
    rcases star_mem_reduction hu with rfl | rfl | rfl | rfl <;>
      rcases star_mem_reduction hv with rfl | rfl | rfl | rfl <;>
      first
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_refl _)) (meet_of_ancestor (ancestor_refl _))
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxy.1.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxy.1.2.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxz.1.2.1)
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxy.1.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxy.1.2.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxz.1.2.1))
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hxy.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hxz.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hyz.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hxy.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hxz.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hyz.1)

private theorem comb_mem_reduction {x : Address} (h : x ∈ combTree.vertices) :
    x = [] ∨ x = [1] ∨ x = [2] ∨ x = [2,1] ∨ x = [2,2] := by simpa [combTree] using h

/-- An adjacent two-fork comb embeds into any tree witnessing the same branching pattern. -/
theorem comb_embeds_of_meets {t : RootedTree} {p q x y z : Address}
    (hp : p ∈ t.vertices) (hq : q ∈ t.vertices) (hx : x ∈ t.vertices)
    (hy : y ∈ t.vertices) (hz : z ∈ t.vertices)
    (hpxq : StrictMeet p x q) (hpxy : StrictMeet p x y) (hpxz : StrictMeet p x z)
    (hqyz : StrictMeet q y z) : Embeds combTree t := by
  let f : Address → Address
    | [1] => x
    | [2] => q
    | [2,1] => y
    | [2,2] => z
    | _ => p
  have epx := hpxq.2.1
  have epq := hpxq.2.2
  have epy := hpxy.2.2
  have epz := hpxz.2.2
  have eqy := hqyz.2.1
  have eqz := hqyz.2.2
  have neq_of_strict : ∀ {p x y}, StrictMeet p x y → x ≠ y :=
    fun h e => strictMeet_not_ancestor h (e ▸ ancestor_refl _)
  have exq := neq_of_strict hpxq
  have exy := neq_of_strict hpxy
  have exz := neq_of_strict hpxz
  have eyz := neq_of_strict hqyz
  apply embed_of_map f
  · intro u hu
    rcases comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro u hu v hv e
    rcases comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases comb_mem_reduction hv with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (epx e).elim | exact (epq e).elim | exact (epy e).elim | exact (epz e).elim |
        exact (eqy e).elim | exact (eqz e).elim | exact (exq e).elim | exact (exy e).elim |
        exact (exz e).elim | exact (eyz e).elim |
        exact (epx e.symm).elim | exact (epq e.symm).elim | exact (epy e.symm).elim | exact (epz e.symm).elim |
        exact (eqy e.symm).elim | exact (eqz e.symm).elim | exact (exq e.symm).elim | exact (exy e.symm).elim |
        exact (exz e.symm).elim | exact (eyz e.symm).elim
  · intro w _ u hu v hv hm
    have table₁ : ∀ {i j : Nat} {l r : Address}, i ≠ j → Meet ([] : Address) (i::l) (j::r) :=
      fun he => meet_diverge (p:=[]) he
    have table₂ : ∀ {i : Nat}, Meet ([2] : Address) [2] [2,i] := fun {i} => meet_of_ancestor ⟨[i],rfl⟩
    have table₃ : Meet ([2] : Address) [2,1] [2,2] := meet_diverge (p:=[2]) (l:=[]) (r:=[]) (by decide : 1 ≠ 2)
    rcases comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases comb_mem_reduction hv with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_refl _)) (meet_of_ancestor (ancestor_refl _))
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxq.1.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxq.1.2.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxy.1.2.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxz.1.2.1)
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxq.1.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxq.1.2.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxy.1.2.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxz.1.2.1))
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hpxq.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hpxy.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hpxz.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxq.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxy.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxz.1)
      | exact meet_preserved_from_table f hm table₂ (meet_of_ancestor hqyz.1.1)
      | exact meet_preserved_from_table f hm table₂ (meet_of_ancestor hqyz.1.2.1)
      | exact meet_preserved_from_table f hm (meet_comm table₂) (meet_comm (meet_of_ancestor hqyz.1.1))
      | exact meet_preserved_from_table f hm (meet_comm table₂) (meet_comm (meet_of_ancestor hqyz.1.2.1))
      | exact meet_preserved_from_table f hm table₃ hqyz.1
      | exact meet_preserved_from_table f hm (meet_comm table₃) (meet_comm hqyz.1)

private theorem comb_of_three_leaves {t : RootedTree} {p q x y z : Address}
    (hx : IsLeaf t x) (hy : IsLeaf t y) (hz : IsLeaf t z)
    (hne₁ : x ≠ y) (hne₂ : x ≠ z) (hne₃ : y ≠ z)
    (hxy : Meet p x y) (hxz : Meet p x z) (hyz : Meet q y z)
    (hpq : Ancestor p q) (hne : p ≠ q) : Embeds combTree t := by
  have hsxy := strictMeet_of_incomp hxy (leaf_incomparable hx hy hne₁) (leaf_incomparable hy hx (Ne.symm hne₁))
  have hsxz := strictMeet_of_incomp hxz (leaf_incomparable hx hz hne₂) (leaf_incomparable hz hx (Ne.symm hne₂))
  have hsyz := strictMeet_of_incomp hyz (leaf_incomparable hy hz hne₃) (leaf_incomparable hz hy (Ne.symm hne₃))
  have hpxq : Meet p x q := ⟨hxy.1,hpq,fun w hw hq => hxy.2.2 w hw (ancestor_trans hq hyz.1)⟩
  exact comb_embeds_of_meets (t.prefixClosed _ _ hx.1 hxy.1) (t.prefixClosed _ _ hy.1 hyz.1)
    hx.1 hy.1 hz.1 ⟨hpxq,hsxy.2.1,hne⟩ hsxy hsxz hsyz

/-- A tree with three distinct leaves contains at least one of the two opening trees. -/
theorem star_or_comb_of_three_leaves {t : RootedTree} {x y z : Address}
    (hx : IsLeaf t x) (hy : IsLeaf t y) (hz : IsLeaf t z)
    (hne₁ : x ≠ y) (hne₂ : x ≠ z) (hne₃ : y ≠ z) : Embeds starTree t ∨ Embeds combTree t := by
  rcases three_meets (x:=x) (y:=y) (z:=z) with ⟨p,hxy,hxz,hyz⟩ |
    ⟨p,q,hxy,hxz,hyz,hpq,hne⟩ | ⟨p,q,hyx,hyz,hxz,hpq,hne⟩ | ⟨p,q,hzx,hzy,hxy,hpq,hne⟩
  · exact Or.inl (star_embeds_of_meet3 (t.prefixClosed _ _ hx.1 hxy.1) hx.1 hy.1 hz.1
      (strictMeet_of_incomp hxy (leaf_incomparable hx hy hne₁) (leaf_incomparable hy hx (Ne.symm hne₁)))
      (strictMeet_of_incomp hxz (leaf_incomparable hx hz hne₂) (leaf_incomparable hz hx (Ne.symm hne₂)))
      (strictMeet_of_incomp hyz (leaf_incomparable hy hz hne₃) (leaf_incomparable hz hy (Ne.symm hne₃))))
  · exact Or.inr (comb_of_three_leaves hx hy hz hne₁ hne₂ hne₃ hxy hxz hyz hpq hne)
  · exact Or.inr (comb_of_three_leaves hy hx hz (Ne.symm hne₁) hne₃ hne₂ hyx hyz hxz hpq hne)
  · exact Or.inr (comb_of_three_leaves hz hx hy (Ne.symm hne₂) (Ne.symm hne₃) hne₁ hzx hzy hxy hpq hne)

private theorem nodup_subset_length {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (hs : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    have har := hs List.mem_cons_self
    have hsub : l ⊆ r.erase a := by
      intro x hx
      exact (hr.mem_erase_iff).2 ⟨fun e => (List.nodup_cons.mp hl).1 (e ▸ hx), hs (List.mem_cons_of_mem _ hx)⟩
    have hle := ih (List.nodup_cons.mp hl).2 (hr.erase _) hsub
    rw [List.length_erase_of_mem har] at hle
    have hpos : 0 < r.length := List.length_pos_of_mem har
    simp only [List.length_cons]
    omega

private theorem nodup_map_reduction {α β : Type} {l : List α} (f : α → β) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons,List.map_cons,List.mem_map] at hl ⊢
    refine ⟨?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b,hb,e⟩
    have h := hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e
    exact hl.1 (h ▸ hb)

private theorem nodup_append_reduction {α : Type} {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ x ∈ l, x ∈ r → False) : (l++r).Nodup := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    simp only [List.cons_append,List.nodup_cons] at hl ⊢
    refine ⟨?_,ih hl.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    intro h; exact (List.mem_append.mp h).elim hl.1 (hd a List.mem_cons_self)

private theorem size_eq_of_vertex_sets {t : RootedTree} {l : List Address} (hl : l.Nodup)
    (h : ∀ x, x ∈ t.vertices ↔ x ∈ l) : t.vertices.length = l.length :=
  Nat.le_antisymm (nodup_subset_length t.nodup hl (fun _ hx => (h _).mp hx))
    (nodup_subset_length hl t.nodup (fun _ hx => (h _).mpr hx))

/-- A finite embedding between trees of equal size has an inverse embedding. -/
theorem embeds_reverse_of_size_eq {s t : RootedTree} (he : Embeds s t)
    (hlen : s.vertices.length = t.vertices.length) : Embeds t s := by
  classical
  obtain ⟨f,hi,hf⟩ := he
  let F : Address → Address := fun x => if hx : x ∈ s.vertices then (f ⟨x,hx⟩).val else []
  have hF (x : Node s) : F x.val = (f x).val := by simp [F,x.property]
  have hm : (s.vertices.map F).Nodup := by
    apply nodup_map_reduction F s.nodup
    intro x hx y hy e
    let a : Node s := ⟨x,hx⟩
    let b : Node s := ⟨y,hy⟩
    have e' : F a.val = F b.val := e
    rw [hF,hF] at e'
    exact congrArg (fun z : Node s => z.val) (hi a b (Subtype.ext e'))
  have hsub : s.vertices.map F ⊆ t.vertices := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    let a : Node s := ⟨y,hy⟩
    change F a.val ∈ t.vertices
    rw [hF]; exact (f a).property
  have hs : ∀ y : Node t, ∃ x, f x = y := by
    intro y
    by_cases hy : y.val ∈ s.vertices.map F
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hy
      let a : Node s := ⟨x,hx⟩
      refine ⟨a,Subtype.ext ?_⟩
      exact (hF a).symm.trans e
    · have hs' : s.vertices.map F ⊆ t.vertices.erase y.val := by
        intro x hx
        exact t.nodup.mem_erase_iff.mpr ⟨fun e => hy (e ▸ hx),hsub hx⟩
      have hle := nodup_subset_length hm (t.nodup.erase _) hs'
      rw [List.length_map, hlen,List.length_erase_of_mem y.property] at hle
      have hp := List.length_pos_of_mem y.property
      omega
  let g (y : Node t) : Node s := Classical.choose (hs y)
  have hfg (y : Node t) : f (g y) = y := Classical.choose_spec (hs y)
  refine ⟨g,?_,?_⟩
  · intro x y e; exact (hfg x).symm.trans ((congrArg f e).trans (hfg y))
  · intro w u v hw
    obtain ⟨p,hp⟩ := meet_exists (g u).val (g v).val
    let P : Node s := ⟨p,s.prefixClosed _ _ (g u).property hp.1⟩
    have hk := hf P (g u) (g v) hp
    rw [hfg,hfg] at hk
    have he := hi P (g w) (Subtype.ext ((meet_unique hk hw).trans
      (congrArg (fun x : Node t => x.val) (hfg w)).symm))
    have hp' : Meet P.val (g u).val (g v).val := hp
    simpa [he] using hp'

private theorem prefix_eq_take {x p : Address} (h : Ancestor x p) : x = p.take x.length :=
  List.prefix_iff_eq_take.mp h

private def path (p : Address) : List Address := (List.range (p.length+1)).map (fun i => p.take i)

private theorem path_mem (p x : Address) : x ∈ path p ↔ Ancestor x p := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.take_prefix _ _
  · intro h
    exact List.mem_map.mpr ⟨x.length,List.mem_range.mpr (by have h' := ancestor_length h; omega),(prefix_eq_take h).symm⟩

private theorem path_nodup (p : Address) : (path p).Nodup := by
  apply nodup_map_reduction _ List.nodup_range
  intro i hi j hj e
  have hik := List.mem_range.mp hi
  have hjk := List.mem_range.mp hj
  have hle := congrArg List.length e
  simp only [List.length_take,Nat.min_eq_left (by omega : i ≤ p.length),Nat.min_eq_left (by omega : j ≤ p.length)] at hle
  exact hle

private theorem size_of_one_leaf {t : RootedTree} {p : Address} (hp : IsLeaf t p)
    (h : ∀ x, IsLeaf t x → x = p) : t.vertices.length = p.length+1 := by
  have he := size_eq_of_vertex_sets (path_nodup p) (fun x => by
    rw [path_mem]
    refine ⟨?_,fun h => t.prefixClosed _ _ hp.1 h⟩
    intro hx
    obtain ⟨y,hy,hxy⟩ := exists_leaf_above hx
    simpa [h y hy] using hxy)
  simpa [path] using he

private def pathTail (p : Address) (k : Nat) : List Address :=
  (List.range (p.length-k)).map (fun i => p.take (k+1+i))

private theorem pathTail_mem {p x : Address} {k : Nat} :
    x ∈ pathTail p k ↔ Ancestor x p ∧ k < x.length := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    refine ⟨List.take_prefix _ _,?_⟩
    simp [Nat.min_eq_left (by omega : k+1+i ≤ p.length)]; omega
  · rintro ⟨h,hlen⟩
    have hle := ancestor_length h
    apply List.mem_map.mpr
    refine ⟨x.length-k-1,List.mem_range.mpr (by omega),?_⟩
    rw [show k+1+(x.length-k-1)=x.length by omega]
    exact (prefix_eq_take h).symm

private theorem pathTail_nodup (p : Address) (k : Nat) : (pathTail p k).Nodup := by
  apply nodup_map_reduction _ List.nodup_range
  intro i hi j hj e
  have hik := List.mem_range.mp hi
  have hjk := List.mem_range.mp hj
  have hle := congrArg List.length e
  simp only [List.length_take,Nat.min_eq_left (by omega : k+1+i ≤ p.length),Nat.min_eq_left (by omega : k+1+j ≤ p.length)] at hle
  omega

private theorem size_of_two_leaves {t : RootedTree} {p q w : Address} (hp : IsLeaf t p) (hq : IsLeaf t q)
    (h : ∀ x, IsLeaf t x → x = p ∨ x = q) (hm : Meet w p q) :
    t.vertices.length = p.length+1+(q.length-w.length) := by
  have hn : (path p ++ pathTail q w.length).Nodup := by
    apply nodup_append_reduction (path_nodup _) (pathTail_nodup _ _)
    intro x hx hx'
    have hx₁ := (path_mem _ _).mp hx
    have hx₂ := pathTail_mem.mp hx'
    have hle := ancestor_length (hm.2.2 _ hx₁ hx₂.1)
    omega
  have he := size_eq_of_vertex_sets hn (fun x => by
    rw [List.mem_append,path_mem,pathTail_mem]
    refine ⟨?_,fun hx => hx.elim (fun k => t.prefixClosed _ _ hp.1 k) (fun k => t.prefixClosed _ _ hq.1 k.1)⟩
    intro hx
    obtain ⟨y,hy,hxy⟩ := exists_leaf_above hx
    rcases h y hy with rfl | rfl
    · exact Or.inl hxy
    · by_cases hle : w.length < x.length
      · exact Or.inr ⟨hxy,hle⟩
      · exact Or.inl (ancestor_trans (ancestor_of_prefix_length hxy hm.2.1 (by omega)) hm.1))
  simpa [path,pathTail] using he

/-- The canonical tree has the same size and admits embeddings in both directions. -/
def SameShape (s t : RootedTree) : Prop := s.vertices.length = t.vertices.length ∧ Embeds s t ∧ Embeds t s

/-- Canonical reduction for the standard opening, directly from the address semantics. -/
theorem standard_opening_shapes (t : RootedTree) (hs : ¬ Embeds starTree t) (hc : ¬ Embeds combTree t) :
    (∃ n, SameShape (chainTree n) t) ∨ (∃ d a b, b ≤ a ∧ SameShape (forkTree d a b) t) := by
  classical
  obtain ⟨p,hp,_⟩ := exists_leaf_above t.root
  by_cases h : ∃ q, IsLeaf t q ∧ p ≠ q
  · obtain ⟨q,hq,hpq⟩ := h
    have honly (x : Address) (hx : IsLeaf t x) : x = p ∨ x = q := by
      by_cases hpx : x = p
      · exact Or.inl hpx
      · by_cases hqx : x = q
        · exact Or.inr hqx
        · exact ((star_or_comb_of_three_leaves hp hq hx hpq (Ne.symm hpx) (Ne.symm hqx)).elim hs hc).elim
    have build (x y : Address) (hx : IsLeaf t x) (hy : IsLeaf t y) (hne : x ≠ y)
        (honly : ∀ z, IsLeaf t z → z = x ∨ z = y) (hle : y.length ≤ x.length) :
        ∃ d a b, b ≤ a ∧ SameShape (forkTree d a b) t := by
      obtain ⟨w,hw⟩ := meet_exists x y
      have hk := strictMeet_of_incomp hw (leaf_incomparable hx hy hne) (leaf_incomparable hy hx (Ne.symm hne))
      have hlt₁ : w.length < x.length := by
        have hle₁ := ancestor_length hw.1
        exact (Nat.lt_of_le_of_ne hle₁ (fun e => hk.2.1 (ancestor_eq_of_length hw.1 e)))
      have hlt₂ : w.length < y.length := by
        have hle₂ := ancestor_length hw.2.1
        exact (Nat.lt_of_le_of_ne hle₂ (fun e => hk.2.2 (ancestor_eq_of_length hw.2.1 e)))
      let a := x.length-w.length-1
      let b := y.length-w.length-1
      have hab : b ≤ a := by dsimp [a,b]; omega
      have hsz : (forkTree w.length a b).vertices.length = t.vertices.length := by
        rw [forkTree_size,size_of_two_leaves hx hy honly hw]
        dsimp [a,b]; omega
      have he : Embeds (forkTree w.length a b) t := by
        apply forkTree_embeds_of_witness
        exact ⟨w,x,y,t.prefixClosed _ _ hx.1 hw.1,hx.1,hy.1,hw,Nat.le_refl _,by dsimp [a]; omega,by dsimp [b]; omega⟩
      exact ⟨w.length,a,b,hab,hsz,he,embeds_reverse_of_size_eq he hsz⟩
    rcases Nat.le_total q.length p.length with hqp | hpq'
    · exact Or.inr (build p q hp hq hpq honly hqp)
    · exact Or.inr (build q p hq hp (Ne.symm hpq) (fun z hz => (honly z hz).symm) hpq')
  · have honly (x : Address) (hx : IsLeaf t x) : x = p := by
      by_cases e : x = p
      · exact e
      · exact (h ⟨x,hx,Ne.symm e⟩).elim
    have hsz : (chainTree p.length).vertices.length = t.vertices.length := by
      rw [chainTree_size,size_of_one_leaf hp honly]
    have he := chainTree_embeds_tree_iff.mpr ⟨p,hp.1,Nat.le_refl _⟩
    exact Or.inl ⟨p.length,hsz,he,embeds_reverse_of_size_eq he hsz⟩

theorem sameShape_embeds_iff {s t u v : RootedTree} (hs : SameShape s t) (hu : SameShape u v) :
    Embeds s u ↔ Embeds t v :=
  ⟨fun h => embeds_trans (embeds_trans hs.2.2 h) hu.2.1,
   fun h => embeds_trans (embeds_trans hs.2.1 h) hu.2.2⟩

/-- In the standard opening model, a chain embeds in a sorted fork exactly up to its height. -/
theorem chainTree_embeds_forkTree_iff {n t a b : Nat} (hab : b ≤ a) :
    Embeds (chainTree n) (forkTree t a b) ↔ n ≤ t+a+1 := by
  rw [chainTree_embeds_tree_iff]
  constructor
  · rintro ⟨x,hx,hl⟩
    rcases mem_forkTree.mp hx with ⟨i,hi,e⟩ | ⟨i,hi,e⟩ | ⟨i,hi,e⟩
    · rw [e,List.length_replicate] at hl; omega
    · rw [e,armAddr_length] at hl; omega
    · rw [e,armAddr_length] at hl; omega
  · intro h
    refine ⟨armAddr t 0 a,mem_forkTree.mpr (Or.inr (Or.inl ⟨a,Nat.le_refl _,rfl⟩)),?_⟩
    rw [armAddr_length]; omega

end WeakTree3

/-! === inline module FirstOpening === -/
/-! The first two opening classifications in the prefix-closed address model. -/
namespace WeakTree3

private theorem opening_nodup_length {xs ys : List Address} (hx : xs.Nodup) (hy : ys.Nodup)
    (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := hsub List.mem_cons_self
    have hxs : xs ⊆ ys.erase a := by
      intro b hb
      exact (hy.mem_erase_iff).2 ⟨fun e => (List.nodup_cons.mp hx).1 (e ▸ hb),
        hsub (List.mem_cons_of_mem _ hb)⟩
    have h := ih (List.nodup_cons.mp hx).2 (hy.erase _) hxs
    have hp := List.length_pos_of_mem ha
    rw [List.length_erase_of_mem ha] at h
    simp only [List.length_cons]
    omega

private theorem opening_map_nodup {l : List Address} (f : Address → Address) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons,List.map_cons,List.mem_map] at hl ⊢
    refine ⟨?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx)
      y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b,hb,e⟩
    exact hl.1 ((hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e) ▸ hb)

/-- An injection on address-tree vertices cannot decrease vertex count. -/
theorem size_le_of_embeds {s t : RootedTree} (h : Embeds s t) :
    s.vertices.length ≤ t.vertices.length := by
  obtain ⟨f,hi,_⟩ := h
  let F : Address → Address := fun x => if hx : x ∈ s.vertices then (f ⟨x,hx⟩).val else []
  have hF (x : Node s) : F x.val = (f x).val := by simp [F,x.property]
  have hnodup : (s.vertices.map F).Nodup := by
    apply opening_map_nodup F s.nodup
    intro x hx y hy e
    let a : Node s := ⟨x,hx⟩
    let b : Node s := ⟨y,hy⟩
    change F a.val = F b.val at e
    rw [hF,hF] at e
    exact congrArg Subtype.val (hi a b (Subtype.ext e))
  have hsub : s.vertices.map F ⊆ t.vertices := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    let a : Node s := ⟨y,hy⟩
    change F a.val ∈ t.vertices
    rw [hF]
    exact (f a).property
  simpa only [List.length_map] using opening_nodup_length hnodup t.nodup hsub

/-- The first-move extension options, all of size four. `forkTree` counts
arm lengths minus one, so `forkTree 0 1 0` has arm lengths two and one. -/
def FirstOpening.Choices (t : RootedTree) : Prop :=
  t = chainTree 3 ∨ t = forkTree 0 1 0 ∨ t = forkTree 1 0 0 ∨ t = starTree

theorem FirstOpening.choices_size {t : RootedTree} (h : Choices t) : t.vertices.length = 4 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- Every first move is covered by one of the four size-four openings. -/
theorem FirstOpening.cover (t : RootedTree) (hle : t.vertices.length ≤ 4) :
    ∃ s, Choices s ∧ Embeds t s := by
  by_cases hstar : Embeds starTree t
  · have hl := size_le_of_embeds hstar
    rw [starTree_size] at hl
    exact ⟨starTree, Or.inr (Or.inr (Or.inr rfl)),
      embeds_reverse_of_size_eq hstar (by rw [starTree_size]; omega)⟩
  have hcomb : ¬ Embeds combTree t := by
    intro h
    have hl := size_le_of_embeds h
    rw [combTree_size] at hl
    omega
  rcases standard_opening_shapes t hstar hcomb with ⟨n,hs⟩ | ⟨d,a,b,hab,hs⟩
  · have hl := hs.1
    rw [chainTree_size] at hl
    exact ⟨chainTree 3, Or.inl rfl, embeds_trans hs.2.2 (chainTree_embeds_iff.mpr (by omega))⟩
  · have hl := hs.1
    rw [forkTree_size] at hl
    by_cases hd : d = 0
    · exact ⟨forkTree 0 1 0, Or.inr (Or.inl rfl), embeds_trans hs.2.2
        ((forkTree_embeds_iff hab (by decide)).mpr ⟨by omega,by omega,by omega⟩)⟩
    · exact ⟨forkTree 1 0 0, Or.inr (Or.inr (Or.inl rfl)), embeds_trans hs.2.2
        ((forkTree_embeds_iff hab (by decide)).mpr ⟨by omega,by omega,by omega⟩)⟩

/-- If the first move has size four already, this classification preserves
size and the original tree embeds both ways with its representative. -/
theorem FirstOpening.exact (t : RootedTree) (he : t.vertices.length = 4) :
    ∃ s, Choices s ∧ SameShape s t := by
  obtain ⟨s,hc,h⟩ := cover t (by omega)
  have hl := (choices_size hc).trans he.symm
  exact ⟨s, hc, hl, embeds_reverse_of_size_eq h hl.symm, h⟩

/-- Second moves following the star, listed at maximal budget five. -/
def FirstOpening.AfterStar (t : RootedTree) : Prop :=
  t = combTree ∨ t = chainTree 4 ∨ t = forkTree 0 2 0 ∨ t = forkTree 0 1 1 ∨
  t = forkTree 1 1 0 ∨ t = forkTree 2 0 0

theorem FirstOpening.afterStar_size {t : RootedTree} (h : AfterStar t) : t.vertices.length = 5 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem FirstOpening.afterStar_avoids_star {t : RootedTree} (h : AfterStar t) :
    ¬ Embeds starTree t := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_starTree_embeds_combTree
  · exact not_starTree_embeds_chainTree
  all_goals exact not_starTree_embeds_forkTree

/-- Every legal second move after the star extends to a legal opening of full
budget, including the standard comb case. -/
theorem FirstOpening.afterStar_cover (t : RootedTree) (hle : t.vertices.length ≤ 5)
    (hstar : ¬ Embeds starTree t) : ∃ s, AfterStar s ∧ Embeds t s := by
  by_cases hcomb : Embeds combTree t
  · have hl := size_le_of_embeds hcomb
    rw [combTree_size] at hl
    exact ⟨combTree, Or.inl rfl, embeds_reverse_of_size_eq hcomb (by rw [combTree_size]; omega)⟩
  rcases standard_opening_shapes t hstar hcomb with ⟨n,hs⟩ | ⟨d,a,b,hab,hs⟩
  · have hl := hs.1
    rw [chainTree_size] at hl
    exact ⟨chainTree 4, Or.inr (Or.inl rfl), embeds_trans hs.2.2
      (chainTree_embeds_iff.mpr (by omega))⟩
  · have hl := hs.1
    rw [forkTree_size] at hl
    by_cases h₂ : 2 ≤ d
    · exact ⟨forkTree 2 0 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
          ⟨by omega,by omega,by omega⟩)⟩
    · by_cases h₁ : d = 1
      · exact ⟨forkTree 1 1 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
            ⟨by omega,by omega,by omega⟩)⟩
      · by_cases hb : b = 0
        · exact ⟨forkTree 0 2 0, Or.inr (Or.inr (Or.inl rfl)),
            embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
              ⟨by omega,by omega,by omega⟩)⟩
        · exact ⟨forkTree 0 1 1, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
            embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
              ⟨by omega,by omega,by omega⟩)⟩

theorem FirstOpening.afterStar_exact (t : RootedTree) (he : t.vertices.length = 5)
    (hstar : ¬ Embeds starTree t) : ∃ s, AfterStar s ∧ SameShape s t := by
  obtain ⟨s,hc,h⟩ := afterStar_cover t (by omega) hstar
  have hl := (afterStar_size hc).trans he.symm
  exact ⟨s, hc, hl, embeds_reverse_of_size_eq h hl.symm, h⟩

/-- A legal extension of the first move leaves the entire old tail legal. -/
theorem FirstOpening.replace_head {s t : RootedTree} {tail : List RootedTree}
    (h : Embeds s t) (bad : (s :: tail).Pairwise fun p q => ¬ Embeds p q) :
    (t :: tail).Pairwise fun p q => ¬ Embeds p q := by
  obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp bad
  exact List.pairwise_cons.mpr ⟨fun q hq htq => hhead q hq (embeds_trans h htq), htail⟩

/-- Normalize the first two positions without changing the length or the tail.
Nonstar starts need only have their first position normalized. Star starts
also have their second position normalized to one of the six full-budget moves. -/
theorem FirstOpening.classify_two (p q : RootedTree) (tail : List RootedTree)
    (hp : p.vertices.length ≤ 4) (hq : q.vertices.length ≤ 5)
    (bad : (p :: q :: tail).Pairwise fun s t => ¬ Embeds s t) :
    (∃ p', (p' = chainTree 3 ∨ p' = forkTree 0 1 0 ∨ p' = forkTree 1 0 0) ∧
      (p' :: q :: tail).Pairwise (fun s t => ¬ Embeds s t)) ∨
    ∃ q', AfterStar q' ∧ (starTree :: q' :: tail).Pairwise (fun s t => ¬ Embeds s t) := by
  obtain ⟨p', hp', hpp'⟩ := cover p hp
  have hb := replace_head hpp' bad
  rcases hp' with h | h | h | rfl
  · exact Or.inl ⟨p', Or.inl h, hb⟩
  · exact Or.inl ⟨p', Or.inr (Or.inl h), hb⟩
  · exact Or.inl ⟨p', Or.inr (Or.inr h), hb⟩
  · obtain ⟨hs, hqt⟩ := List.pairwise_cons.mp hb
    obtain ⟨q', hq', hqq'⟩ := afterStar_cover q hq (hs q List.mem_cons_self)
    refine Or.inr ⟨q', hq', List.pairwise_cons.mpr ⟨?_, replace_head hqq' hqt⟩⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact afterStar_avoids_star hq'
    · exact hs t (List.mem_cons_of_mem _ ht)

end WeakTree3

/-! === inline module RowCharging === -/
/-! A generic row/exception charging bound with a budget growing by one
per move. Row covers may overlap: the input `row` assigns each move to just
one row, or to the exceptional moves. Ranks start at zero. -/
namespace WeakTree3.RowCharging

universe u v
variable {α : Type u} {ρ : Type v}


/-- `none` is an exceptional move; `some r` assigns the move to row `r`. -/
def exceptions (row : α → Option ρ) (xs : List α) : Nat :=
  (xs.filter fun x => (row x).isNone).length

/-- Along the history, earlier moves of the same row have larger rank. -/
def RowStrict (row : α → Option ρ) (rank : α → Nat) (xs : List α) : Prop :=
  xs.Pairwise fun x y => ∀ r, row x = some r → row y = some r → rank y < rank x

private theorem fits_filter_credit (size : α → Nat) (keep : α → Bool)
    {B : Nat} {xs : List α} (hf : Fits size B xs) :
    Fits size (B + (xs.filter fun x => !(keep x)).length) (xs.filter keep) := by
  induction xs generalizing B with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := hf
    have hind := ih ht
    cases h : keep x with
    | false => simpa [h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hind
    | true =>
      simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hind⟩

private theorem filter_lengths (keep : α → Bool) (xs : List α) :
    (xs.filter keep).length + (xs.filter fun x => !(keep x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : keep x <;> simp [h] <;> omega

private theorem descending_length (rank : α → Nat) (xs : List α) (k : Nat)
    (hs : xs.Pairwise fun x y => rank y < rank x) (hk : ∀ x ∈ xs, rank x < k) :
    xs.length ≤ k := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hhead, ht⟩ := List.pairwise_cons.mp hs
    have htail := ih (rank x) ht hhead
    have hx := hk x (by simp)
    simp only [List.length_cons]
    omega

/-- If at most `E` moves are exceptional, and every other move is assigned to a
row in `rows`, the final next budget is at most `(B+E) * 2^rows.length`.
Each rank need only be less than the size of the move to which it is assigned.
The list of rows need not be duplicate-free (duplicates only weaken the bound). -/
theorem final_budget_le [DecidableEq ρ] (size rank : α → Nat)
    (row : α → Option ρ) (rows : List ρ) (xs : List α) (B E : Nat)
    (hf : Fits size B xs) (hst : RowStrict row rank xs)
    (hcover : ∀ x ∈ xs, ∀ r, row x = some r → r ∈ rows)
    (hrank : ∀ x ∈ xs, ∀ r, row x = some r → rank x < size x)
    (hexc : exceptions row xs ≤ E) :
    B + xs.length ≤ (B+E) * 2^rows.length := by
  match xs with
  | [] =>
    have h : 1 ≤ 2^rows.length := Nat.pow_pos (by decide)
    simpa using calc
      B ≤ B+E := by omega
      _ = (B+E)*1 := by simp
      _ ≤ (B+E)*2^rows.length := Nat.mul_le_mul_left _ h
  | x :: xt =>
    have hx := hf.1
    have hfit := hf.2
    obtain ⟨hhead, hpair⟩ := List.pairwise_cons.mp hst
    cases he : row x with
    | none =>
      have hcount : 1 + exceptions row xt ≤ E := by
        simpa [exceptions, he, Nat.add_comm] using hexc
      have hrec := final_budget_le size rank row rows xt (B+1) (E-1) hfit hpair
        (fun y hy => hcover y (by simp [hy]))
        (fun y hy => hrank y (by simp [hy])) (by omega)
      have hB : B+1+(E-1) = B+E := by omega
      simpa [List.length_cons, hB, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
    | some r =>
      -- Charge the whole first row now and delete it from the remaining history.
      -- Fits is preserved after raising the starting budget by the deleted count.
      let keep : α → Bool := fun y => decide (row y ≠ some r)
      let ys := (x::xt).filter keep
      let charged := ((x::xt).filter fun y => !(keep y)).length
      have hmem := hcover x (by simp) r he
      have hrows := List.length_erase_of_mem hmem
      have hrowspos := List.length_pos_of_mem hmem
      have hcharge : charged ≤ B := by
        have hp : (xt.filter (fun y => !(keep y))).Pairwise (fun a b => rank b < rank a) := by
          let p : α → Bool := fun y => !(keep y)
          have hi : xt.Pairwise (fun a b => p a = true → p b = true → rank b < rank a) := by
            apply hpair.imp
            intro a b hab ha hb
            exact hab r (by simpa [p, keep] using ha) (by simpa [p, keep] using hb)
          simpa [p] using (List.pairwise_filter (p := p)).mpr hi
        have hbelow : ∀ y ∈ xt.filter (fun y => !(keep y)), rank y < rank x := by
          intro y hy
          obtain ⟨hy, hrow⟩ := List.mem_filter.mp hy
          exact hhead y hy r he (by simpa [keep] using hrow)
        have ht := descending_length rank _ (rank x) hp hbelow
        have hr := hrank x (by simp) r he
        have hc : charged = 1 + (xt.filter (fun y => !(keep y))).length := by
          simp [charged, keep, he, Nat.add_comm]
        omega
      have hycover : ∀ y ∈ ys, ∀ s, row y = some s → s ∈ rows.erase r := by
        intro y hy s hs
        obtain ⟨hy, hk⟩ := List.mem_filter.mp hy
        have hne : s ≠ r := by simpa [keep, hs] using hk
        exact (List.mem_erase_of_ne hne).2 (hcover y hy s hs)
      have hyrank : ∀ y ∈ ys, ∀ s, row y = some s → rank y < size y :=
        fun y hy => hrank y (List.mem_filter.mp hy).1
      have hyexc : exceptions row ys ≤ E := by
        have hs : ys.Sublist (x::xt) := List.filter_sublist
        exact Nat.le_trans (hs.filter (fun y => (row y).isNone)).length_le hexc
      have hyfit : Fits size (B+charged) ys := fits_filter_credit size keep hf
      have hyst : RowStrict row rank ys := List.Pairwise.filter _ hst
      have hrec := final_budget_le size rank row (rows.erase r) ys (B+charged) E
        hyfit hyst hycover hyrank hyexc
      have hsum : ys.length + charged = (x::xt).length := filter_lengths keep _
      have hpow : 2^rows.length = 2 * 2^(rows.erase r).length := by
        have hlen : rows.length = (rows.erase r).length+1 := by omega
        rw [hlen, Nat.pow_succ, Nat.mul_comm]
      calc
        B + (x::xt).length = B + charged + ys.length := by omega
        _ ≤ (B+charged+E)*2^(rows.erase r).length := hrec
        _ ≤ (2*(B+E))*2^(rows.erase r).length := Nat.mul_le_mul_right _ (by omega)
        _ = (B+E)*2^rows.length := by rw [hpow]; ac_rfl
termination_by (rows.length, xs.length)
decreasing_by
  · simp_wf
    omega
  · simp_wf
    omega

/-- Derive strict row descent from a bad history: within a row, nondecreasing
rank would imply an embedding (or any other forbidden forward relation). -/
theorem rowStrict_of_bad (row : α → Option ρ) (rank : α → Nat) (embeds : α → α → Prop)
    {xs : List α} (hbad : xs.Pairwise fun x y => ¬ embeds x y)
    (hrow : ∀ x y r, row x = some r → row y = some r → rank x ≤ rank y → embeds x y) :
    RowStrict row rank xs :=
  hbad.imp (fun h r hx hy => Nat.lt_of_not_ge (fun hle => h (hrow _ _ r hx hy hle)))

private theorem length_le_cover [DecidableEq α] {xs ys : List α}
    (hn : xs.Nodup) (hc : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xt ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    have hm := hc x (by simp)
    have hb := ih (ys := ys.erase x) ht (fun y hy =>
      (List.mem_erase_of_ne (by intro he; exact hx (he ▸ hy))).2 (hc y (by simp [hy])))
    have hl := List.length_erase_of_mem hm
    have hpos := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

/-- Bound the exceptional count by an explicit point cover. This only needs
uniqueness of the exceptional subsequence. -/
theorem exceptions_le_cover [DecidableEq α] (row : α → Option ρ) (xs points : List α)
    (hn : (xs.filter fun x => (row x).isNone).Nodup)
    (hc : ∀ x ∈ xs, row x = none → x ∈ points) :
    exceptions row xs ≤ points.length :=
  length_le_cover hn (fun x hx =>
    let ⟨hm, he⟩ := List.mem_filter.mp hx
    hc x hm (by simpa using he))

/-- Row/point cover form of the bound. Reflexivity of the forbidden relation
makes the bad history duplicate-free, so each exceptional point is charged
at most once. This is the form used in the opening analyses. -/
theorem final_budget_le_of_cover [DecidableEq α] [DecidableEq ρ]
    (size rank : α → Nat) (row : α → Option ρ) (embeds : α → α → Prop)
    (rows : List ρ) (points xs : List α) (B : Nat)
    (hf : Fits size B xs) (hbad : xs.Pairwise fun x y => ¬ embeds x y)
    (hrefl : ∀ x, embeds x x)
    (hrow : ∀ x y r, row x = some r → row y = some r → rank x ≤ rank y → embeds x y)
    (hcover : ∀ x ∈ xs, ∀ r, row x = some r → r ∈ rows)
    (hrank : ∀ x ∈ xs, ∀ r, row x = some r → rank x < size x)
    (hpoints : ∀ x ∈ xs, row x = none → x ∈ points) :
    B + xs.length ≤ (B+points.length) * 2^rows.length := by
  have hnodup : xs.Nodup := hbad.imp (by
    intro x y h he
    subst y
    exact h (hrefl x))
  exact final_budget_le size rank row rows xs B points.length hf
    (rowStrict_of_bad row rank embeds hbad hrow) hcover hrank
    (exceptions_le_cover row xs points (List.Pairwise.filter _ hnodup) hpoints)

end WeakTree3.RowCharging

/-! === inline module BroomOpening === -/
/-! The opening `forkTree 0 1 0` (a root fork with arms of two and one edges). -/
namespace WeakTree3
namespace BroomOpening

private abbrev Opening := forkTree 0 1 0

private theorem strictMeet_unit {t : RootedTree} (h : ¬ Embeds Opening t)
    {w u v : Address} (hu : u ∈ t.vertices) (hv : v ∈ t.vertices)
    (hm : StrictMeet w u v) : u.length = w.length+1 ∧ v.length = w.length+1 := by
  have hu' := ancestor_length hm.1.1
  have hv' := ancestor_length hm.1.2.1
  have hsu : w.length < u.length := Nat.lt_of_le_of_ne hu' (fun e => hm.2.1 (ancestor_eq_of_length hm.1.1 e))
  have hsv : w.length < v.length := Nat.lt_of_le_of_ne hv' (fun e => hm.2.2 (ancestor_eq_of_length hm.1.2.1 e))
  constructor
  · by_cases ht : w.length+2 ≤ u.length
    · exact False.elim (h (forkTree_embeds_of_witness ⟨w,u,v,t.prefixClosed _ _ hu hm.1.1,hu,hv,hm.1,by omega,by omega,by omega⟩))
    · omega
  · by_cases ht : w.length+2 ≤ v.length
    · exact False.elim (h (forkTree_embeds_of_witness ⟨w,v,u,t.prefixClosed _ _ hv hm.1.2.1,hv,hu,meet_comm hm.1,by omega,by omega,by omega⟩))
    · omega

private theorem leaf_meet {t : RootedTree} {w u v : Address}
    (hu : IsLeaf t u) (hv : IsLeaf t v) (hne : u ≠ v) (hm : Meet w u v) : StrictMeet w u v := by
  refine ⟨hm, ?_, ?_⟩
  · intro e
    exact hne (hu.2 v hv.1 (e ▸ hm.2.1))
  · intro e
    exact hne ((hv.2 u hu.1 (e ▸ hm.1)).symm)

/-- A broom has one branching pivot. Its other vertices are exactly the spine
prefixes of the pivot and the distinct listed one-step children. -/
structure Broom (t : RootedTree) where
  pivot : Address
  leaves : List Address
  nodup : leaves.Nodup
  many : 2 ≤ leaves.length
  leaf_mem : ∀ x ∈ leaves, x ∈ t.vertices
  leaf_child : ∀ x ∈ leaves, Ancestor pivot x ∧ x.length = pivot.length+1
  spine_mem : ∀ x, Ancestor x pivot → x ∈ t.vertices
  cover : ∀ x ∈ t.vertices, Ancestor x pivot ∨ x ∈ leaves

private theorem prefixes_before {a b p : Address} (ha : Ancestor a p) (hb : Ancestor b p)
    (h : a.length = b.length) : a = b :=
  ancestor_eq_of_length (ancestor_of_prefix_length ha hb (by omega)) h

private theorem list_pair_of_ne {α : Type} {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : 2 ≤ l.length := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    cases l with
    | nil => simp at hx hy; exact False.elim (hxy (hx.trans hy.symm))
    | cons b l => simp

/-- A legal successor to the root fork is a chain or a broom. -/
theorem cover (t : RootedTree) (h : ¬ Embeds Opening t) :
    (∃ n, SameShape (chainTree n) t) ∨ Nonempty (Broom t) := by
  obtain ⟨p,hp,_⟩ := exists_leaf_above t.root
  by_cases hq : ∃ q, IsLeaf t q ∧ p ≠ q
  · obtain ⟨q,hq,hpq⟩ := hq
    obtain ⟨w,hw⟩ := meet_exists p q
    obtain ⟨hpl,hql⟩ := strictMeet_unit h hp.1 hq.1 (leaf_meet hp hq hpq hw)
    have child (x : Address) (hx : IsLeaf t x) : Ancestor w x ∧ x.length = w.length+1 := by
      by_cases e : p = x
      · exact e ▸ ⟨hw.1,hpl⟩
      · obtain ⟨v,hv⟩ := meet_exists p x
        obtain ⟨hpv,hxv⟩ := strictMeet_unit h hp.1 hx.1 (leaf_meet hp hx e hv)
        have he : v = w := prefixes_before hv.1 hw.1 (by omega)
        exact ⟨he ▸ hv.2.1, he ▸ hxv⟩
    let leaves := t.vertices.filter fun x => x.length == w.length+1
    have leaf_iff (x : Address) : x ∈ leaves ↔ IsLeaf t x := by
      constructor
      · intro hx
        obtain ⟨hxm,hxl⟩ := List.mem_filter.mp hx
        obtain ⟨y,hy,hxy⟩ := exists_leaf_above hxm
        have e := ancestor_eq_of_length hxy ((beq_iff_eq.mp hxl).trans (child y hy).2.symm)
        exact e ▸ hy
      · intro hx
        exact List.mem_filter.mpr ⟨hx.1,beq_iff_eq.mpr (child x hx).2⟩
    refine Or.inr ⟨⟨w,leaves,t.nodup.filter _,list_pair_of_ne ((leaf_iff p).2 hp) ((leaf_iff q).2 hq) hpq,
      (fun x hx => ((leaf_iff x).1 hx).1), (fun x hx => child x ((leaf_iff x).1 hx)),?_,?_⟩⟩
    · intro x hx
      exact t.prefixClosed _ _ hp.1 (ancestor_trans hx hw.1)
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := exists_leaf_above hx
      have hc := child y hy
      by_cases he : x = y
      · exact Or.inr ((leaf_iff x).2 (he ▸ hy))
      · have hl : x.length < y.length := Nat.lt_of_le_of_ne (ancestor_length hxy)
          (fun e => he (ancestor_eq_of_length hxy e))
        exact Or.inl (ancestor_of_prefix_length hxy hc.1 (by omega))
  · have single (x : Address) (hx : IsLeaf t x) : x = p := by
      by_cases e : x = p
      · exact e
      exact False.elim (hq ⟨x,hx,Ne.symm e⟩)
    have size : t.vertices.length ≤ p.length+1 := by
      have ss : ¬ Embeds starTree t := by
        intro he
        obtain ⟨f,hi,hm⟩ := he
        let a : Node starTree := ⟨[1],by decide⟩
        let b : Node starTree := ⟨[2],by decide⟩
        obtain ⟨x,hx,hax⟩ := exists_leaf_above (f a).property
        obtain ⟨y,hy,hby⟩ := exists_leaf_above (f b).property
        rw [single x hx] at hax
        rw [single y hy] at hby
        let r : Node starTree := ⟨[],by decide⟩
        have hab : Meet r.val a.val b.val := meet_diverge (by decide : 1 ≠ 2)
        rcases List.prefix_or_prefix_of_prefix hax hby with h₁ | h₂
        · have := embed_reflects_ancestor hi hm hab h₁
          change Ancestor [1] [2] at this
          exact (by decide : ¬ Ancestor [1] [2]) this
        · have := embed_reflects_ancestor hi hm (meet_comm hab) h₂
          change Ancestor [2] [1] at this
          exact (by decide : ¬ Ancestor [2] [1]) this
      have hc : ¬ Embeds combTree t := by
        intro he
        apply h
        exact embeds_trans (forkTree_embeds_of_witness
          ⟨[],[2,1],[1],by decide,by decide,by decide,meet_diverge (by decide : 2 ≠ 1),by decide,by decide,by decide⟩) he
      rcases standard_opening_shapes t ss hc with ⟨n,hs⟩ | ⟨d,a,b,hab,hs⟩
      · rw [← hs.1,chainTree_size]
        obtain ⟨u,hu,hl⟩ := chainTree_embeds_tree_iff.mp hs.2.1
        obtain ⟨y,hy,huy⟩ := exists_leaf_above hu
        rw [single y hy] at huy
        have := ancestor_length huy
        omega
      · obtain ⟨w,u,v,hw,hu,hv,hm,hd,ha,hb⟩ := forkTree_embeds_witness_iff.mp hs.2.1
        obtain ⟨x,hx,hux⟩ := exists_leaf_above hu
        obtain ⟨y,hy,hvy⟩ := exists_leaf_above hv
        rw [single x hx] at hux
        rw [single y hy] at hvy
        rcases List.prefix_or_prefix_of_prefix hux hvy with he | he
        · have eq := meet_unique (meet_of_ancestor he) hm
          rw [eq] at ha
          omega
        · have eq := meet_unique (meet_of_ancestor he) (meet_comm hm)
          rw [eq] at hb
          omega
    have he := chainTree_embeds_tree_iff.mpr ⟨p,hp.1,Nat.le_refl _⟩
    have hs : (chainTree p.length).vertices.length = t.vertices.length := by
      have hb := size_le_of_embeds he
      rw [chainTree_size] at hb ⊢
      omega
    exact Or.inl ⟨p.length,hs,he,embeds_reverse_of_size_eq he hs⟩

private theorem map_nd {α β : Type} {l : List α} (f : α → β) (h : l.Nodup)
    (hi : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih hl (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    rintro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact hx ((hi y (List.mem_cons_of_mem _ hy) x List.mem_cons_self he) ▸ hy)

private theorem add_nd {α : Type} {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ x, x ∈ l → x ∈ r → False) : (l ++ r).Nodup := by
  induction l with
  | nil => exact hr
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    exact List.nodup_cons.mpr ⟨fun hm => (List.mem_append.mp hm).elim hx (hd x List.mem_cons_self),
      ih hl (fun y hy => hd y (List.mem_cons_of_mem _ hy))⟩

private theorem len_sub {α : Type} [DecidableEq α] {l r : List α} (hl : l.Nodup)
    (hr : r.Nodup) (hs : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    have hx' := hs List.mem_cons_self
    have hlen := ih hl (hr.erase x) (fun y hy => (hr.mem_erase_iff).2
      ⟨fun he => hx (he ▸ hy),hs (List.mem_cons_of_mem _ hy)⟩)
    rw [List.length_erase_of_mem hx'] at hlen
    have := List.length_pos_of_mem hx'
    simp only [List.length_cons]
    omega

private def spine (w : Address) := (List.range (w.length+1)).map (fun n => w.take n)

private theorem mem_spine {x w : Address} : x ∈ spine w ↔ Ancestor x w := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact List.take_prefix _ _
  · intro h
    exact List.mem_map.mpr ⟨x.length,List.mem_range.mpr (by have := ancestor_length h; omega),
      (List.prefix_iff_eq_take.mp h).symm⟩

private theorem spine_nd (w : Address) : (spine w).Nodup := by
  apply map_nd _ List.nodup_range
  intro a ha b hb he
  simp only [List.mem_range] at ha hb
  have eq := congrArg List.length he
  simp only [List.length_take,Nat.min_eq_left (show a ≤ w.length by omega),
    Nat.min_eq_left (show b ≤ w.length by omega)] at eq
  exact eq

theorem Broom.size {t : RootedTree} (b : Broom t) :
    t.vertices.length = b.pivot.length + 1 + b.leaves.length := by
  have hn : (spine b.pivot ++ b.leaves).Nodup := add_nd (spine_nd _) b.nodup fun x hx hy => by
    have h := ancestor_length (mem_spine.mp hx)
    have hh := (b.leaf_child x hy).2
    omega
  have hsub₁ : t.vertices ⊆ spine b.pivot ++ b.leaves := fun x hx => List.mem_append.mpr
    ((b.cover x hx).imp mem_spine.mpr id)
  have hsub₂ : spine b.pivot ++ b.leaves ⊆ t.vertices := fun x hx =>
    (List.mem_append.mp hx).elim (fun hm => b.spine_mem x (mem_spine.mp hm)) (b.leaf_mem x)
  have e := Nat.le_antisymm (len_sub t.nodup hn hsub₁) (len_sub hn t.nodup hsub₂)
  simpa [spine] using e

private theorem unit_meet {w u v : Address} (hu : Ancestor w u) (hv : Ancestor w v)
    (hlu : u.length = w.length+1) (hlv : v.length = w.length+1) (hne : u ≠ v) : Meet w u v := by
  refine ⟨hu,hv,?_⟩
  intro x hxu hxv
  have hxl : x.length ≤ w.length := by
    by_cases hle : x.length ≤ w.length
    · exact hle
    · have heu := ancestor_eq_of_length hxu (by have := ancestor_length hxu; omega)
      have hev := ancestor_eq_of_length hxv (by have := ancestor_length hxv; omega)
      exact False.elim (hne (heu.symm.trans hev))
  exact ancestor_of_prefix_length hxu hu hxl

private theorem idx_inj_on {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (he : l.idxOf x = l.idxOf y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.idxOf_cons,List.idxOf_cons] at he
    have eq₁ : (a == x) = true ↔ a = x := beq_iff_eq
    have eq₂ : (a == y) = true ↔ a = y := beq_iff_eq
    cases h₁ : (a == x) <;> cases h₂ : (a == y) <;> simp [h₁,h₂] at he
    · exact ih ((List.mem_cons.mp hx).resolve_left (fun h => by simp [eq₁.mpr h.symm] at h₁))
        ((List.mem_cons.mp hy).resolve_left (fun h => by simp [eq₂.mpr h.symm] at h₂)) he
    · exact (eq₁.mp h₁).symm.trans (eq₂.mp h₂)

private theorem getElem_inj_on {α : Type} {l : List α} (hn : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (he : l[i] = l[j]) : i = j := by
  exact (List.getElem?_inj hi hn).mp (by simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using congrArg some he)

private theorem idxOf_lt_length {l : List Address} {x : Address} (hx : x ∈ l) : l.idxOf x < l.length := by
  rw [List.idxOf]
  exact (List.findIdx_lt_length).2 ⟨x, hx, by simp⟩

/-- Coordinate comparison suffices for embeddings between brooms. -/
theorem Broom.embeds_of_le {s t : RootedTree} (a : Broom s) (b : Broom t)
    (hd : a.pivot.length ≤ b.pivot.length) (hm : a.leaves.length ≤ b.leaves.length) : Embeds s t := by
  let pivotMap (x : Address) := b.pivot.take (b.pivot.length-a.pivot.length+x.length)
  let F (x : Address) : Address := if hi : a.leaves.idxOf x < b.leaves.length then b.leaves[a.leaves.idxOf x] else pivotMap x
  -- For nonleaves, use only the spine, even if the target has excess leaf capacity.
  let f (x : Address) := if x ∈ a.leaves then F x else pivotMap x
  have ap (x : Address) (hx : Ancestor x a.pivot) : x ∉ a.leaves := by
    intro he
    have hl := (a.leaf_child x he).2
    have := ancestor_length hx
    omega
  have fp (x : Address) (hx : Ancestor x a.pivot) : f x = pivotMap x := by simp [f,ap x hx]
  have fl (x : Address) (hx : x ∈ a.leaves) : f x = b.leaves[a.leaves.idxOf x]'(Nat.lt_of_lt_of_le (idxOf_lt_length hx) hm) := by
    have h := Nat.lt_of_lt_of_le (idxOf_lt_length hx) hm
    simp [f,F,hx,h]
  have pl (x : Address) (hx : Ancestor x a.pivot) : (pivotMap x).length = b.pivot.length-a.pivot.length+x.length := by
    have h := ancestor_length hx
    simp [pivotMap,Nat.min_eq_left (show b.pivot.length-a.pivot.length+x.length ≤ b.pivot.length by omega)]
  have fa (x : Address) (hx : Ancestor x a.pivot) : Ancestor (f x) b.pivot := by
    rw [fp x hx]
    exact List.take_prefix _ _
  have fb (x : Address) (hx : x ∈ a.leaves) : f x ∈ b.leaves := by
    rw [fl x hx]
    exact List.getElem_mem _
  have fm (x : Address) (hx : x ∈ s.vertices) : f x ∈ t.vertices := by
    rcases a.cover x hx with hx | hx
    · exact b.spine_mem _ (fa x hx)
    · exact b.leaf_mem _ (fb x hx)
  have fi (x y : Address) (hx : x ∈ s.vertices) (hy : y ∈ s.vertices) (he : f x = f y) : x = y := by
    rcases a.cover x hx with hx | hx <;> rcases a.cover y hy with hy | hy
    · have e := congrArg List.length he
      rw [fp x hx,fp y hy,pl x hx,pl y hy] at e
      exact prefixes_before hx hy (by omega)
    · have h₁ := ancestor_length (fa x hx)
      have h₂ := (b.leaf_child _ (fb y hy)).2
      rw [he] at h₁
      omega
    · have h₁ := ancestor_length (fa y hy)
      have h₂ := (b.leaf_child _ (fb x hx)).2
      rw [← he] at h₁
      omega
    · rw [fl x hx,fl y hy] at he
      exact idx_inj_on hx hy (getElem_inj_on b.nodup _ _ he)
  have fpivot : f a.pivot = b.pivot := by
    rw [fp _ (ancestor_refl _)]
    simp [pivotMap, Nat.sub_add_cancel hd]
  have fp_le {x y : Address} (hx : Ancestor x a.pivot) (hy : Ancestor y a.pivot)
      (h : x.length ≤ y.length) : Ancestor (f x) (f y) := by
    apply ancestor_of_prefix_length (fa x hx) (fa y hy)
    rw [fp x hx,fp y hy,pl x hx,pl y hy]
    omega
  refine ⟨fun x => ⟨f x.val,fm _ x.property⟩, fun x y h => Subtype.ext (fi _ _ x.property y.property (congrArg Subtype.val h)),?_⟩
  intro w u v hw
  change Meet (f w.val) (f u.val) (f v.val)
  rcases a.cover _ u.property with hu | hu <;> rcases a.cover _ v.property with hv | hv
  · rcases List.prefix_or_prefix_of_prefix hu hv with he | he
    · have e := meet_unique hw (meet_of_ancestor he)
      rw [e]
      exact meet_of_ancestor (fp_le hu hv (ancestor_length he))
    · have e := meet_unique hw (meet_comm (meet_of_ancestor he))
      rw [e]
      exact meet_comm (meet_of_ancestor (fp_le hv hu (ancestor_length he)))
  · have e := meet_unique hw (meet_of_ancestor (ancestor_trans hu (a.leaf_child _ hv).1))
    rw [e]
    exact meet_of_ancestor (ancestor_trans (fa _ hu) (b.leaf_child _ (fb _ hv)).1)
  · have e := meet_unique hw (meet_comm (meet_of_ancestor (ancestor_trans hv (a.leaf_child _ hu).1)))
    rw [e]
    exact meet_comm (meet_of_ancestor (ancestor_trans (fa _ hv) (b.leaf_child _ (fb _ hu)).1))
  · by_cases e : u.val = v.val
    · have hu' := meet_unique hw (show Meet u.val u.val v.val from e ▸ meet_of_ancestor (ancestor_refl _))
      rw [hu',e]
      exact meet_of_ancestor (ancestor_refl _)
    · have e' := meet_unique hw (unit_meet (a.leaf_child _ hu).1 (a.leaf_child _ hv).1
        (a.leaf_child _ hu).2 (a.leaf_child _ hv).2 e)
      rw [e',fpivot]
      exact unit_meet (b.leaf_child _ (fb _ hu)).1 (b.leaf_child _ (fb _ hv)).1
        (b.leaf_child _ (fb _ hu)).2 (b.leaf_child _ (fb _ hv)).2 (fun he => e (fi _ _ u.property v.property he))

private theorem Broom.chain_embeds {t : RootedTree} (b : Broom t) {n : Nat}
    (h : n ≤ b.pivot.length+1) : Embeds (chainTree n) t := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil b.leaves (show b.leaves ≠ [] by
    intro e
    have := b.many
    simp [e] at this)
  exact chainTree_embeds_tree_iff.mpr ⟨x,b.leaf_mem _ hx,(b.leaf_child _ hx).2 ▸ h⟩

private inductive Code where
  | chain (depth : Nat)
  | broom (depth leaves : Nat)
  deriving DecidableEq

private def size : Code → Nat
  | .chain d => d+1
  | .broom d m => d+1+m

private def Rel : Code → Code → Prop
  | .chain d, .chain d' => d ≤ d'
  | .chain d, .broom d' _ => d ≤ d'+1
  | .broom d m, .broom d' m' => d ≤ d' ∧ m ≤ m'
  | .broom .., .chain _ => False

private def Valid : Code → Prop
  | .chain _ => True
  | .broom _ m => 2 ≤ m

private def Represents (t : RootedTree) : Code → Prop
  | .chain d => SameShape (chainTree d) t
  | .broom d m => ∃ b : Broom t, b.pivot.length = d ∧ b.leaves.length = m

private theorem represents_exists (t : RootedTree) (h : ¬ Embeds Opening t) :
    ∃ p, Represents t p := by
  rcases cover t h with ⟨n,hn⟩ | ⟨⟨b⟩⟩
  · exact ⟨.chain n,hn⟩
  · exact ⟨.broom b.pivot.length b.leaves.length,b,rfl,rfl⟩

private theorem represents_size {t : RootedTree} {p : Code} (h : Represents t p) :
    size p = t.vertices.length := by
  cases p with
  | chain d => exact (chainTree_size d).symm.trans h.1
  | broom d m =>
    obtain ⟨b,hd,hm⟩ := h
    simpa [size,hd,hm] using b.size.symm

private theorem represents_valid {t : RootedTree} {p : Code} (h : Represents t p) : Valid p := by
  cases p with
  | chain => trivial
  | broom d m =>
    obtain ⟨b,hd,hm⟩ := h
    exact hm ▸ b.many

private theorem represents_rel {s t : RootedTree} {p q : Code} (hp : Represents s p)
    (hq : Represents t q) (h : Rel p q) : Embeds s t := by
  cases p with
  | chain d =>
    cases q with
    | chain d' => exact (sameShape_embeds_iff hp hq).mp (chainTree_embeds_iff.mpr h)
    | broom d' m' =>
      obtain ⟨b,hd,hm⟩ := hq
      exact embeds_trans hp.2.2 (b.chain_embeds (hd.symm ▸ h))
  | broom d m =>
    cases q with
    | chain d' => exact False.elim h
    | broom d' m' =>
      obtain ⟨a,hd,hm⟩ := hp
      obtain ⟨b,hd',hm'⟩ := hq
      exact a.embeds_of_le b (by rw [hd,hd']; exact h.1) (by rw [hm,hm']; exact h.2)

private inductive RepList : List RootedTree → List Code → Prop where
  | nil : RepList [] []
  | cons {t c ts cs} : Represents t c → RepList ts cs → RepList (t :: ts) (c :: cs)

/-- Convert any actual legal tail to a list of coordinates, with size preserved. -/
private theorem codes {ts : List RootedTree} (avoid : ∀ t ∈ ts, ¬ Embeds Opening t) :
    ∃ cs : List Code, RepList ts cs := by
  induction ts with
  | nil => exact ⟨[], .nil⟩
  | cons t ts ih =>
    obtain ⟨c,hc⟩ := represents_exists t (avoid _ List.mem_cons_self)
    obtain ⟨cs,hcs⟩ := ih (fun q hq => avoid q (List.mem_cons_of_mem _ hq))
    exact ⟨c :: cs,.cons hc hcs⟩

private theorem codes_properties {ts : List RootedTree} {cs : List Code} (hr : RepList ts cs) :
    ∀ B, RowCharging.Fits (fun t : RootedTree => t.vertices.length) B ts →
      ts.Pairwise (fun p q => ¬ Embeds p q) →
      RowCharging.Fits size B cs ∧ cs.Pairwise (fun p q => ¬ Rel p q) ∧
      (∀ x ∈ cs, Valid x) ∧ ts.length = cs.length := by
  induction hr with
  | nil => simp [RowCharging.Fits]
  | @cons t c ts cs ht hts ih =>
    intro B hf hb
    obtain ⟨h₁,h₂⟩ := hf
    obtain ⟨h₃,h₄⟩ := List.pairwise_cons.mp hb
    obtain ⟨hfit,hbad,hvalid,hlen⟩ := ih (B+1) h₂ h₄
    refine ⟨⟨by rw [represents_size ht]; exact h₁,hfit⟩,List.pairwise_cons.mpr ⟨?_,hbad⟩,?_,by simp [hlen]⟩
    · intro x hx hrel
      have all {as : List RootedTree} {bs : List Code} (h : RepList as bs) :
          ∀ q ∈ bs, ∃ p ∈ as, Represents p q := by
        induction h with
        | nil => simp
        | @cons p q ps qs hp _ ih =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · exact ⟨p,List.mem_cons_self,hp⟩
          · obtain ⟨z,hz,hz'⟩ := ih x h
            exact ⟨z,List.mem_cons_of_mem _ hz,hz'⟩
      obtain ⟨p,hp,hpr⟩ := all hts x hx
      exact h₃ p hp (represents_rel ht hpr hrel)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact represents_valid ht
      · exact hvalid x h

private inductive Row where
  | chain
  | depth (d : Nat)
  | leaves (m : Nat)
  deriving DecidableEq

private def row (cut : Nat) : Code → Option Row
  | .chain _ => some .chain
  | .broom d m => if d < cut then some (.depth d) else some (.leaves m)

private def rank (cut : Nat) : Code → Nat
  | .chain d => d
  | .broom d m => if d < cut then m else d

private def rows (d m : Nat) : List Row :=
  .chain :: (List.range d).map Row.depth ++ (List.range (m-2)).map (fun i => Row.leaves (i+2))

private theorem rows_len (d m : Nat) : (rows d m).length = 1+d+(m-2) := by simp [rows]; omega

private theorem row_rel (cut : Nat) (x y : Code) (r : Row) (hx : row cut x = some r)
    (hy : row cut y = some r) (hr : rank cut x ≤ rank cut y) : Rel x y := by
  cases x with
  | chain a =>
    cases y with
    | chain b => exact hr
    | broom b m =>
      simp [row] at hx
      subst r
      by_cases h : b < cut <;> simp [row,h] at hy
  | broom a m =>
    cases y with
    | chain b =>
      simp [row] at hy
      subst r
      by_cases h : a < cut <;> simp [row,h] at hx
    | broom b n =>
      have he := hx.trans hy.symm
      by_cases ha : a < cut <;> by_cases hb : b < cut <;> simp [row,ha,hb] at he
      · simp [rank,ha,hb] at hr
        exact ⟨Nat.le_of_eq he,hr⟩
      · simp [rank,ha,hb] at hr
        exact ⟨hr,Nat.le_of_eq he⟩

private theorem rank_lt (cut : Nat) (x : Code) : rank cut x < size x := by
  cases x <;> simp [rank,size]
  split <;> omega

private theorem no_exceptions (cut : Nat) (xs : List Code) : RowCharging.exceptions (row cut) xs = 0 := by
  have h (x : Code) : (row cut x).isNone = false := by
    cases x <;> simp [row]
    split <;> rfl
  simp [RowCharging.exceptions,h]

private theorem row_mem (d m : Nat) (x : Code) (r : Row) (hv : Valid x)
    (bound : ∀ a n, x = .broom a n → a < d ∨ n < m)
    (hr : row d x = some r) : r ∈ rows d m := by
  cases x with
  | chain c => simp [row] at hr; simp [rows,← hr]
  | broom a n =>
    have hh := bound a n rfl
    simp only [row] at hr
    split at hr
    · rename_i h
      have e : Row.depth a = r := Option.some.inj hr
      rw [← e]
      simp [rows,h]
    · rename_i h
      have e : Row.leaves n = r := Option.some.inj hr
      have hn := hh.resolve_left h
      have hn' : 2 ≤ n := hv
      rw [← e]
      simp only [rows,List.mem_cons,List.mem_append,List.mem_map,List.mem_range]
      exact Or.inr ⟨n-2,by omega,by congr 1; omega⟩

private theorem small_tail (cs : List Code) (fit : RowCharging.Fits size 5 cs)
    (bad : cs.Pairwise (fun p q => ¬ Rel p q)) (valid : ∀ x ∈ cs, Valid x) :
    5 + cs.length ≤ 96 := by
  cases cs with
  | nil => decide
  | cons c cs =>
    obtain ⟨hf,hft⟩ := fit
    obtain ⟨hb,hbt⟩ := List.pairwise_cons.mp bad
    have hv : Valid c := valid _ List.mem_cons_self
    have vv : ∀ x ∈ cs, Valid x := fun x hx => valid x (List.mem_cons_of_mem _ hx)
    have aux (d m : Nat) (hc : ∀ x ∈ cs, ∀ a n, x = .broom a n → a < d ∨ n < m)
        (hn : (rows d m).length ≤ 4) : 6 + cs.length ≤ 96 := by
      have hh := RowCharging.final_budget_le size (rank d) (row d) (rows d m) cs 6 0 hft
        (RowCharging.rowStrict_of_bad (row d) (rank d) Rel hbt (row_rel d))
        (fun x hx r hr => row_mem d m x r (vv x hx) (hc x hx) hr)
        (fun x _ _ _ => rank_lt d x) (by simp [no_exceptions])
      have hp : 2^(rows d m).length ≤ 2^4 := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      exact Nat.le_trans hh (Nat.mul_le_mul_left 6 hp)
    have hh : 6 + cs.length ≤ 96 := by
      cases c with
      | chain n =>
        simp [size] at hf
        apply aux (n-1) 2
        · intro x hx a m he
          subst x
          have h := hb (.broom a m) hx
          change ¬ n ≤ a+1 at h
          exact Or.inl (by omega)
        · rw [rows_len]; omega
      | broom d m =>
        change d+1+m ≤ 5 at hf
        change 2 ≤ m at hv
        apply aux d m
        · intro x hx a n he
          subst x
          have h := hb (.broom a n) hx
          change ¬ (d ≤ a ∧ m ≤ n) at h
          by_cases hd : a < d
          · exact Or.inl hd
          · exact Or.inr (by omega)
        · rw [rows_len]; omega
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

/-- The full bad list beginning with the four-node root fork has length at
most 92 (equivalently, its final next budget is at most 96). -/
theorem length_le (ts : List RootedTree)
    (fit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 5 ts)
    (bad : (forkTree 0 1 0 :: ts).Pairwise (fun p q => ¬ Embeds p q)) :
    (forkTree 0 1 0 :: ts).length ≤ 92 := by
  obtain ⟨havoid,ht⟩ := List.pairwise_cons.mp bad
  obtain ⟨cs,hr⟩ := codes havoid
  obtain ⟨hf,hb,hv,hlen⟩ := codes_properties hr 5 fit ht
  have h := small_tail cs hf hb hv
  simp only [List.length_cons]
  omega

#print axioms length_le

end BroomOpening
end WeakTree3

theorem solution (ts : List WeakTree3.RootedTree)
    (fit : WeakTree3.RowCharging.Fits (fun t : WeakTree3.RootedTree => t.vertices.length) 5 ts)
    (bad : (WeakTree3.forkTree 0 1 0 :: ts).Pairwise (fun p q => ¬ WeakTree3.Embeds p q)) :
    (WeakTree3.forkTree 0 1 0 :: ts).length ≤ 92 := by
  exact WeakTree3.BroomOpening.length_le ts fit bad
