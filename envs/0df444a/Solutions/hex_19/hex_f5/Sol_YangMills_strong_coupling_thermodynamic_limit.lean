-- Prove2me | solution 1 for YangMills.strong_coupling_thermodynamic_limit
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-04T16:13:08.802111+00:00
-- url     : https://prove2.me/submissions/8dc03240-798c-4da0-a7d6-0b223182995c

import Definitions.hex_e8.hex_5c.Def_YangMills_Wilson_lattice
import Mathlib


/-! Existence of the thermodynamic limit of the plaquette energy at strong coupling, by gluing two tori and duplicating. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Finset

namespace CL
variable {X : Type*} [DecidableEq X] (adj : X → X → Prop)

/-- Reachability by adjacent steps inside `S`. -/
abbrev Reach (S : Finset X) : X → X → Prop := Relation.ReflTransGen (fun a b => b ∈ S ∧ adj a b)

/-- The component of `S` through `p`. -/
noncomputable def comp (S : Finset X) (p : X) : Finset X :=
  @Finset.filter X (fun x => Reach adj S p x) (fun _ => Classical.propDecidable _) S

theorem mem_comp {S : Finset X} {p x : X} : x ∈ comp adj S p ↔ x ∈ S ∧ Reach adj S p x := by
  unfold comp; exact @Finset.mem_filter X (fun x => Reach adj S p x) (fun _ => Classical.propDecidable _) S x

theorem comp_subset (S : Finset X) (p : X) : comp adj S p ⊆ S := fun _ hx => ((mem_comp adj).mp hx).1

theorem self_mem_comp {S : Finset X} {p : X} (hp : p ∈ S) : p ∈ comp adj S p :=
  (mem_comp adj).mpr ⟨hp, Relation.ReflTransGen.refl⟩

/-- a walk from `a`: the list of vertices visited after `a`, each step adjacent -/
def IsWalk : X → List X → Prop
  | _, [] => True
  | a, b :: l => adj a b ∧ IsWalk b l

theorem isWalk_append (a : X) (l₁ l₂ : List X) :
    IsWalk adj a (l₁ ++ l₂) ↔ IsWalk adj a l₁ ∧ IsWalk adj (l₁.getLastD a) l₂ := by
  induction l₁ generalizing a with
  | nil => simp [IsWalk]
  | cons b l ih =>
    simp only [List.cons_append, IsWalk, ih, List.getLastD_cons]
    tauto

theorem getLastD_append_singleton (l : List X) (a b : X) : (l ++ [a]).getLastD b = a := by
  induction l generalizing b with
  | nil => simp
  | cons c l ih => simp only [List.cons_append, List.getLastD_cons]; exact ih c

/-- all walks of length `L` from `a` along the neighbour sets `N` -/
def walksFrom (N : X → Finset X) : X → ℕ → Finset (List X)
  | _, 0 => {[]}
  | a, L + 1 => (N a).biUnion (fun q => (walksFrom N q L).image (List.cons q))

theorem walksFrom_card (N : X → Finset X) {D : ℕ} (hD : ∀ a, (N a).card ≤ D) :
    ∀ L a, (walksFrom N a L).card ≤ D ^ L := by
  intro L
  induction L with
  | zero => intro a; simp [walksFrom]
  | succ L ih =>
    intro a
    calc (walksFrom N a (L + 1)).card
        ≤ ∑ q ∈ N a, ((walksFrom N q L).image (List.cons q)).card := card_biUnion_le
      _ ≤ ∑ _q ∈ N a, D ^ L := sum_le_sum fun q _ => card_image_le.trans (ih q)
      _ = (N a).card * D ^ L := by rw [sum_const, smul_eq_mul]
      _ ≤ D * D ^ L := Nat.mul_le_mul_right _ (hD a)
      _ = D ^ (L + 1) := by ring

theorem mem_walksFrom (N : X → Finset X) (hN : ∀ a b, adj a b → b ∈ N a) :
    ∀ (w : List X) (a : X), IsWalk adj a w → w ∈ walksFrom N a w.length := by
  intro w
  induction w with
  | nil => intro a _; simp [walksFrom]
  | cons b l ih =>
    intro a h
    simp only [List.length_cons, walksFrom, mem_biUnion, mem_image]
    exact ⟨b, hN a b h.1, l, ih b h.2, rfl⟩

/-- what is reachable from `q` inside `R` is reachable inside the component of `q` -/
theorem reach_comp {R : Finset X} {q x : X} (hr : Reach adj R q x) : Reach adj (comp adj R q) q x := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih => exact Relation.ReflTransGen.tail ih ⟨(mem_comp adj).mpr ⟨hbc.1, Relation.ReflTransGen.tail hab hbc⟩, hbc.2⟩

/-- what is reachable from `p` inside `S` and lies outside the component `C` of `q` in `S \ {p}` is reachable inside `S \ C`:
a step out of `C` can only land on `p` -/
theorem reach_rest {S : Finset X} {p q y : X} (hy : Reach adj S p y) :
    y ∉ comp adj (S.erase p) q → Reach adj (S \ comp adj (S.erase p) q) p y := by
  induction hy with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | @tail a b hab hbc ih =>
    intro hbC
    by_cases haC : a ∈ comp adj (S.erase p) q
    · by_cases hbp : b = p
      · subst hbp; exact Relation.ReflTransGen.refl
      · exfalso
        apply hbC
        have ha := (mem_comp adj).mp haC
        exact (mem_comp adj).mpr ⟨mem_erase.mpr ⟨hbp, hbc.1⟩, Relation.ReflTransGen.tail ha.2 ⟨mem_erase.mpr ⟨hbp, hbc.1⟩, hbc.2⟩⟩
    · exact Relation.ReflTransGen.tail (ih haC) ⟨mem_sdiff.mpr ⟨hbc.1, hbC⟩, hbc.2⟩

/-- a point other than `p` reachable inside `S` forces a neighbour of `p` in `S \ {p}` -/
theorem nbr_of_reach {S : Finset X} {p y : X} (hy : Reach adj S p y) : y = p ∨ ∃ q ∈ S.erase p, adj p q := by
  induction hy with
  | refl => left; rfl
  | @tail a b _ hbc ih =>
    rcases ih with h | h
    · subst h
      by_cases hbp : b = a
      · left; exact hbp
      · right; exact ⟨b, mem_erase.mpr ⟨hbp, hbc.1⟩, hbc.2⟩
    · right; exact h

/-- **Every set reachable from `p` inside itself is the vertex set of a closed walk of length `2(|S|−1)` from `p`.** -/
theorem walk_exists (hsymm : ∀ x y, adj x y → adj y x) :
    ∀ n (S : Finset X) (p : X), S.card = n → p ∈ S → (∀ x ∈ S, Reach adj S p x) →
      ∃ w : List X, IsWalk adj p w ∧ w.length = 2 * (S.card - 1) ∧ w.getLastD p = p ∧ insert p w.toFinset = S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S p hn hp hreach
  have hpos : 0 < S.card := card_pos.mpr ⟨p, hp⟩
  by_cases hsing : S.erase p = ∅
  · refine ⟨[], trivial, ?_, rfl, ?_⟩
    · have h1 := card_erase_of_mem hp
      rw [hsing, card_empty] at h1
      simp only [List.length_nil]; omega
    · ext x
      simp only [List.toFinset_nil, insert_empty, mem_singleton]
      constructor
      · rintro rfl; exact hp
      · intro hx
        by_contra hxp
        have : x ∈ S.erase p := mem_erase.mpr ⟨hxp, hx⟩
        rw [hsing] at this
        simp at this
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hsing
    have hxS := mem_erase.mp hx
    obtain ⟨q, hqR, hpq⟩ := (nbr_of_reach adj (hreach x hxS.2)).resolve_left hxS.1
    have hCR : comp adj (S.erase p) q ⊆ S.erase p := comp_subset adj (S.erase p) q
    have hCS : comp adj (S.erase p) q ⊆ S := hCR.trans (erase_subset p S)
    have hqC : q ∈ comp adj (S.erase p) q := self_mem_comp adj hqR
    have hpC : p ∉ comp adj (S.erase p) q := fun h => by
      have := hCR h
      simp at this
    have hpS' : p ∈ S \ comp adj (S.erase p) q := mem_sdiff.mpr ⟨hp, hpC⟩
    have hcard : (S \ comp adj (S.erase p) q).card + (comp adj (S.erase p) q).card = S.card :=
      card_sdiff_add_card_eq_card hCS
    have hC1 : 1 ≤ (comp adj (S.erase p) q).card := card_pos.mpr ⟨q, hqC⟩
    have hS1 : 1 ≤ (S \ comp adj (S.erase p) q).card := card_pos.mpr ⟨p, hpS'⟩
    obtain ⟨w1, hw1, hl1, he1, hv1⟩ := ih (S \ comp adj (S.erase p) q).card (by omega)
      (S \ comp adj (S.erase p) q) p rfl hpS'
      (fun y hy => reach_rest adj (hreach y (mem_sdiff.mp hy).1) (mem_sdiff.mp hy).2)
    obtain ⟨w2, hw2, hl2, he2, hv2⟩ := ih (comp adj (S.erase p) q).card (by omega)
      (comp adj (S.erase p) q) q rfl hqC (fun y hy => reach_comp adj ((mem_comp adj).mp hy).2)
    refine ⟨w1 ++ q :: (w2 ++ [p]), ?_, ?_, ?_, ?_⟩
    · rw [isWalk_append, he1]
      refine ⟨hw1, hpq, ?_⟩
      rw [isWalk_append, he2]
      exact ⟨hw2, hsymm _ _ hpq, trivial⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hl1, hl2]; omega
    · rw [show w1 ++ q :: (w2 ++ [p]) = (w1 ++ q :: w2) ++ [p] by simp]
      exact getLastD_append_singleton _ _ _
    · ext y
      have e1 := Finset.ext_iff.mp hv1 y
      have e2 := Finset.ext_iff.mp hv2 y
      simp only [mem_insert, List.mem_toFinset] at e1 e2
      have e3 : y ∈ S ↔ y ∈ S \ comp adj (S.erase p) q ∨ y ∈ comp adj (S.erase p) q := by
        constructor
        · intro h
          by_cases hc : y ∈ comp adj (S.erase p) q
          · right; exact hc
          · left; exact mem_sdiff.mpr ⟨h, hc⟩
        · rintro (h | h)
          · exact (mem_sdiff.mp h).1
          · exact hCS h
      simp only [mem_insert, List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton]
      rw [e3, ← e1, ← e2]
      constructor
      · rintro (h | h | h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inl (h.resolve_right (by simp)))
      · rintro ((h | h) | (h | h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- **The count K.**  Any family of sets through `p`, of size `m`, each reachable from `p` inside itself, has at most
`D^(2(m−1))` members, when every point has at most `D` neighbours. -/
theorem count_le (hsymm : ∀ x y, adj x y → adj y x) (N : X → Finset X) (hN : ∀ a b, adj a b → b ∈ N a)
    {D : ℕ} (hD : ∀ a, (N a).card ≤ D) (p : X) (m : ℕ) (F : Finset (Finset X))
    (hF : ∀ S ∈ F, p ∈ S ∧ S.card = m ∧ ∀ x ∈ S, Reach adj S p x) :
    F.card ≤ D ^ (2 * (m - 1)) := by
  have hsub : F ⊆ (walksFrom N p (2 * (m - 1))).image (fun w => insert p w.toFinset) := by
    intro S hS
    obtain ⟨hp, hm, hr⟩ := hF S hS
    obtain ⟨w, hw, hl, -, hv⟩ := walk_exists adj hsymm S.card S p rfl hp hr
    rw [mem_image]
    refine ⟨w, ?_, hv⟩
    rw [← hm, ← hl]
    exact mem_walksFrom adj N hN w p hw
  exact (card_le_card hsub).trans (card_image_le.trans (walksFrom_card N hD _ p))

end CL

namespace CL

section Abstract
variable {ι E X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E] [Fintype X] [DecidableEq X]
variable (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (lk : X → Finset ι) (A : Finset ι)

/-- plaquettes are adjacent when they share a link; the extra point `none` stands for the links `A` of the first observable -/
def adjR : Option X → Option X → Prop
  | none, some p => ¬ Disjoint (lk p) A
  | some p, none => ¬ Disjoint (lk p) A
  | some p, some q => ¬ Disjoint (lk p) (lk q)
  | none, none => False

theorem adjR_symm : ∀ a b, adjR lk A a b → adjR lk A b a := by
  rintro (_ | a) (_ | b) h
  · exact h
  · exact h
  · exact h
  · exact fun d => h d.symm

open Classical in
/-- the members of `S` connected to `A` through `S` -/
noncomputable def Rch (S : Finset X) : Finset X :=
  S.filter (fun p => Reach (adjR lk A) (insertNone S) none (some p))

/-- the links used by `A` and by the plaquettes of `C` -/
def Vl (C : Finset X) : Finset ι := A ∪ C.biUnion lk

open Classical in
theorem mem_Rch {S : Finset X} {p : X} :
    p ∈ Rch lk A S ↔ p ∈ S ∧ Reach (adjR lk A) (insertNone S) none (some p) := by
  unfold Rch; rw [mem_filter]

theorem Rch_subset (S : Finset X) : Rch lk A S ⊆ S := fun _ h => ((mem_Rch lk A).mp h).1

theorem lk_subset_Vl {C : Finset X} {p : X} (hp : p ∈ C) : lk p ⊆ Vl lk A C := fun _ hi =>
  mem_union_right _ (mem_biUnion.mpr ⟨p, hp, hi⟩)

/-- a plaquette of `S` touching the reached links is itself reached -/
theorem touch_mem {S : Finset X} {p : X} (hp : p ∈ S) (h : ¬ Disjoint (lk p) (Vl lk A (Rch lk A S))) :
    p ∈ Rch lk A S := by
  rw [not_disjoint_iff] at h
  obtain ⟨i, hip, hiV⟩ := h
  refine (mem_Rch lk A).mpr ⟨hp, ?_⟩
  have hpS : some p ∈ insertNone S := some_mem_insertNone.mpr hp
  rcases mem_union.mp hiV with hA | hq
  · exact Relation.ReflTransGen.single ⟨hpS, not_disjoint_iff.mpr ⟨i, hip, hA⟩⟩
  · obtain ⟨q, hq, hiq⟩ := mem_biUnion.mp hq
    exact Relation.ReflTransGen.tail ((mem_Rch lk A).mp hq).2 ⟨hpS, not_disjoint_iff.mpr ⟨i, hiq, hip⟩⟩

theorem Rch_idem (S : Finset X) : Rch lk A (Rch lk A S) = Rch lk A S := by
  apply Subset.antisymm (Rch_subset lk A _)
  intro p hp
  refine (mem_Rch lk A).mpr ⟨hp, ?_⟩
  have key : ∀ b, Reach (adjR lk A) (insertNone S) none b →
      Reach (adjR lk A) (insertNone (Rch lk A S)) none b ∧ b ∈ insertNone (Rch lk A S) := by
    intro b hb
    induction hb with
    | refl => exact ⟨Relation.ReflTransGen.refl, none_mem_insertNone⟩
    | @tail a b hab hbc ih =>
      have hbm : b ∈ insertNone (Rch lk A S) := by
        cases b with
        | none => exact none_mem_insertNone
        | some t =>
          exact some_mem_insertNone.mpr ((mem_Rch lk A).mpr
            ⟨some_mem_insertNone.mp hbc.1, Relation.ReflTransGen.tail hab hbc⟩)
      exact ⟨Relation.ReflTransGen.tail ih.1 ⟨hbm, hbc.2⟩, hbm⟩
  exact (key _ ((mem_Rch lk A).mp hp).2).1

/-- adding plaquettes that avoid the links of a reached set does not change what is reached -/
theorem Rch_union {C T : Finset X} (hC : Rch lk A C = C) (hT : ∀ t ∈ T, Disjoint (lk t) (Vl lk A C)) :
    Rch lk A (C ∪ T) = C := by
  apply Subset.antisymm
  · intro p hp
    have key : ∀ b, Reach (adjR lk A) (insertNone (C ∪ T)) none b → b ∈ insertNone C := by
      intro b hb
      induction hb with
      | refl => exact none_mem_insertNone
      | @tail a b _ hbc ih =>
        cases b with
        | none => exact none_mem_insertNone
        | some t =>
          rcases mem_union.mp (some_mem_insertNone.mp hbc.1) with h | h
          · exact some_mem_insertNone.mpr h
          · exfalso
            cases a with
            | none => exact hbc.2 ((hT t h).mono_right subset_union_left)
            | some q =>
              exact hbc.2 (((hT t h).mono_right (lk_subset_Vl lk A (some_mem_insertNone.mp ih))).symm)
    exact some_mem_insertNone.mp (key _ ((mem_Rch lk A).mp hp).2)
  · intro p hp
    have hp' : p ∈ Rch lk A C := by rw [hC]; exact hp
    refine (mem_Rch lk A).mpr ⟨mem_union_left _ hp, ?_⟩
    refine Relation.ReflTransGen.mono (fun a b h => ?_) _ _ ((mem_Rch lk A).mp hp').2
    refine ⟨?_, h.2⟩
    cases b with
    | none => exact none_mem_insertNone
    | some t => exact some_mem_insertNone.mpr (mem_union_left _ (some_mem_insertNone.mp h.1))

open Classical in
/-- the plaquettes of `B` avoiding the links of `C` -/
noncomputable def Far (B C : Finset X) : Finset X := B.filter (fun t => Disjoint (lk t) (Vl lk A C))

open Classical in
theorem mem_Far {B C : Finset X} {t : X} : t ∈ Far lk A B C ↔ t ∈ B ∧ Disjoint (lk t) (Vl lk A C) := by
  unfold Far; rw [mem_filter]

theorem Far_disj {B C : Finset X} (hC : Rch lk A C = C) : Disjoint C (Far lk A B C) := by
  rw [disjoint_left]
  intro p hp hf
  have hd := ((mem_Far lk A).mp hf).2
  have he : lk p = ∅ := by
    have := hd.mono_right (lk_subset_Vl lk A hp)
    exact disjoint_self.mp this
  have hr : p ∈ Rch lk A C := by rw [hC]; exact hp
  have key : ∀ b, Reach (adjR lk A) (insertNone C) none b → b ≠ some p := by
    intro b hb
    induction hb with
    | refl => simp
    | @tail a b _ hbc _ =>
      rintro rfl
      cases a with
      | none => exact hbc.2 (by rw [he]; exact disjoint_empty_left _)
      | some q => exact hbc.2 (by rw [he]; exact disjoint_empty_right _)
  exact key _ ((mem_Rch lk A).mp hr).2 rfl

open Classical in
theorem fiber_eq {B C : Finset X} (hCB : C ⊆ B) (hC : Rch lk A C = C) :
    B.powerset.filter (fun S => Rch lk A S = C) = (Far lk A B C).powerset.image (fun T => C ∪ T) := by
  ext S
  rw [mem_filter, mem_powerset, mem_image]
  constructor
  · rintro ⟨hSB, hS⟩
    have hCS : C ⊆ S := hS ▸ Rch_subset lk A S
    refine ⟨S \ C, mem_powerset.mpr (fun t ht => ?_), union_sdiff_of_subset hCS⟩
    obtain ⟨htS, htC⟩ := mem_sdiff.mp ht
    refine (mem_Far lk A).mpr ⟨hSB htS, ?_⟩
    by_contra hd
    apply htC
    rw [← hS] at hd ⊢
    exact touch_mem lk A htS hd
  · rintro ⟨T, hT, rfl⟩
    rw [mem_powerset] at hT
    exact ⟨union_subset hCB (fun t ht => ((mem_Far lk A).mp (hT ht)).1),
      Rch_union lk A hC (fun t ht => ((mem_Far lk A).mp (hT ht)).2)⟩

/-- exchange the two copies on the links in `V` -/
def swp (V : Finset ι) (z : (ι → E) × (ι → E)) : (ι → E) × (ι → E) :=
  (fun i => if i ∈ V then z.2 i else z.1 i, fun i => if i ∈ V then z.1 i else z.2 i)

theorem swp_mp (V : Finset ι) :
    MeasurePreserving (swp (E := E) V) ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) := by
  have hτ : MeasurePreserving (fun (a : ι → E × E) i => (if i ∈ V then Prod.swap else id : E × E → E × E) (a i))
      (Measure.pi fun i => (ν i).prod (ν i)) (Measure.pi fun i => (ν i).prod (ν i)) := by
    refine measurePreserving_pi _ _ (fun i => ?_)
    split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have he := measurePreserving_arrowProdEquivProdArrow E E ι ν ν
  have := (he.comp hτ).comp (he.symm _)
  convert this using 1
  funext z
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    by_cases hi : i ∈ V <;>
    simp [swp, hi, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

theorem integral_odd (V : Finset ι) (f : (ι → E) × (ι → E) → ℝ) (hf : Measurable f)
    (hodd : ∀ z, f (swp V z) = - f z) : ∫ z, f z ∂((Measure.pi ν).prod (Measure.pi ν)) = 0 := by
  have h := swp_mp ν V
  have h1 : ∫ z, f (swp V z) ∂((Measure.pi ν).prod (Measure.pi ν))
      = ∫ z, f z ∂((Measure.pi ν).prod (Measure.pi ν)) := by
    conv_rhs => rw [← h.map_eq]
    exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm
  have h2 : ∫ z, f (swp V z) ∂((Measure.pi ν).prod (Measure.pi ν))
      = - ∫ z, f z ∂((Measure.pi ν).prod (Measure.pi ν)) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ hodd)
  linarith

theorem int_bdd {Y : Type*} [MeasurableSpace Y] (m : Measure Y) [IsFiniteMeasure m] (f : Y → ℝ) (hf : Measurable f)
    (c : ℝ) (h : ∀ y, |f y| ≤ c) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable c (ae_of_all _ (fun y => by rw [Real.norm_eq_abs]; exact h y))

variable (h : X → (ι → E) → ℝ) (B : Finset X) (A' : Finset ι)

/-- the plaquette weight `Π (1 + h_p)` -/
def wt (x : ι → E) : ℝ := ∏ p ∈ B, (1 + h p x)

open Classical in
/-- the chains: sets of plaquettes of `B` connected to `A` that reach `A'` -/
noncomputable def Chains : Finset (Finset X) :=
  B.powerset.filter (fun C => Rch lk A C = C ∧ ¬ Disjoint (Vl lk A C) A')

/-- **The clustering inequality**: the unnormalised covariance is at most `2 Z² Σ_C κ^{|C|}`. -/
theorem cov_le (ε : ℝ) (hh : ∀ p, Measurable (h p)) (h0 : ∀ p x, 0 ≤ h p x) (h1 : ∀ p x, h p x ≤ ε)
    (hloc : ∀ p x y, (∀ i ∈ lk p, x i = y i) → h p x = h p y)
    (F G : (ι → E) → ℝ) (hF : Measurable F) (hG : Measurable G) (hF1 : ∀ x, |F x| ≤ 1) (hG1 : ∀ x, |G x| ≤ 1)
    (hFl : ∀ x y, (∀ i ∈ A, x i = y i) → F x = F y) (hGl : ∀ x y, (∀ i ∈ A', x i = y i) → G x = G y) :
    |(∫ x, wt h B x ∂Measure.pi ν) * (∫ x, F x * G x * wt h B x ∂Measure.pi ν)
        - (∫ x, F x * wt h B x ∂Measure.pi ν) * (∫ x, G x * wt h B x ∂Measure.pi ν)|
      ≤ 2 * (∫ x, wt h B x ∂Measure.pi ν) ^ 2 * ∑ C ∈ Chains lk A B A', ((1 + ε) ^ 2 - 1) ^ C.card := by
  classical
  set μ := Measure.pi ν with hμ
  set κ : ℝ := (1 + ε) ^ 2 - 1 with hκ
  set w := wt h B with hw
  have hwm : Measurable w := Finset.measurable_prod _ (fun p _ => (hh p).const_add 1)
  have hw0 : ∀ x, 0 ≤ w x := fun x => prod_nonneg (fun p _ => by linarith [h0 p x])
  have hwb : ∀ x, |w x| ≤ (1 + |ε|) ^ B.card := by
    intro x
    rw [abs_of_nonneg (hw0 x), ← prod_const]
    exact prod_le_prod (fun p _ => by linarith [h0 p x]) (fun p _ => by linarith [h1 p x, le_abs_self ε])
  have iw : Integrable w μ := int_bdd μ w hwm _ hwb
  have ib : ∀ (H : (ι → E) → ℝ), Measurable H → (∀ x, |H x| ≤ 1) → Integrable (fun x => H x * w x) μ := by
    intro H hH hH1
    refine int_bdd μ _ (hH.mul hwm) ((1 + |ε|) ^ B.card) (fun x => ?_)
    rw [abs_mul]
    calc |H x| * |w x| ≤ 1 * (1 + |ε|) ^ B.card :=
          mul_le_mul (hH1 x) (hwb x) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hFG : Measurable (fun x => F x * G x) := hF.mul hG
  have hFG1 : ∀ x, |F x * G x| ≤ 1 := fun x => by
    rw [abs_mul]; exact mul_le_one₀ (hF1 x) (abs_nonneg _) (hG1 x)
  set k : X → (ι → E) × (ι → E) → ℝ := fun p z => h p z.1 + h p z.2 + h p z.1 * h p z.2 with hk
  have hkm : ∀ p, Measurable (k p) := fun p =>
    (((hh p).comp measurable_fst).add ((hh p).comp measurable_snd)).add
      (((hh p).comp measurable_fst).mul ((hh p).comp measurable_snd))
  have hk0 : ∀ p z, 0 ≤ k p z := fun p z => by
    have a := h0 p z.1; have b := h0 p z.2
    have := mul_nonneg a b
    simp only [hk]; linarith
  have hk1 : ∀ p z, k p z ≤ κ := fun p z => by
    have a := h0 p z.1; have b := h0 p z.2
    have := mul_le_mul (h1 p z.1) (h1 p z.2) b (a.trans (h1 p z.1))
    simp only [hk, hκ]; nlinarith [h1 p z.1, h1 p z.2]
  set Δ : (ι → E) × (ι → E) → ℝ := fun z => (F z.1 - F z.2) * (G z.1 - G z.2) with hΔ
  have hΔm : Measurable Δ :=
    ((hF.comp measurable_fst).sub (hF.comp measurable_snd)).mul
      ((hG.comp measurable_fst).sub (hG.comp measurable_snd))
  have hΔb : ∀ z, |Δ z| ≤ 4 := fun z => by
    have a : |F z.1 - F z.2| ≤ 2 := (abs_sub _ _).trans (by linarith [hF1 z.1, hF1 z.2])
    have b : |G z.1 - G z.2| ≤ 2 := (abs_sub _ _).trans (by linarith [hG1 z.1, hG1 z.2])
    simp only [hΔ, abs_mul]
    exact (mul_le_mul a b (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hkprod : ∀ (S : Finset X) z, 0 ≤ ∏ p ∈ S, k p z ∧ ∏ p ∈ S, k p z ≤ κ ^ S.card := by
    intro S z
    refine ⟨prod_nonneg (fun p _ => hk0 p z), ?_⟩
    rw [← prod_const]
    exact prod_le_prod (fun p _ => hk0 p z) (fun p _ => hk1 p z)
  set term : Finset X → (ι → E) × (ι → E) → ℝ := fun S z => Δ z * ∏ p ∈ S, k p z with hterm
  have htm : ∀ S, Measurable (term S) := fun S =>
    hΔm.mul (Finset.measurable_prod _ (fun p _ => hkm p))
  have hti : ∀ S, Integrable (term S) (μ.prod μ) := by
    intro S
    refine int_bdd _ _ (htm S) (4 * |κ| ^ S.card) (fun z => ?_)
    simp only [hterm, abs_mul]
    refine mul_le_mul (hΔb z) ?_ (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg (hkprod S z).1]
    exact (hkprod S z).2.trans (by rw [← abs_pow]; exact le_abs_self _)
  have hww : ∀ z : (ι → E) × (ι → E), w z.1 * w z.2 = ∏ p ∈ B, (1 + k p z) := by
    intro z
    simp only [hw, wt, ← prod_mul_distrib]
    exact prod_congr rfl (fun p _ => by simp only [hk]; ring)
  -- the two-copy identity
  have hid : ∫ z, Δ z * (w z.1 * w z.2) ∂(μ.prod μ)
      = 2 * ((∫ x, w x ∂μ) * (∫ x, F x * G x * w x ∂μ) - (∫ x, F x * w x ∂μ) * (∫ x, G x * w x ∂μ)) := by
    have i1 := (ib _ hFG hFG1).mul_prod iw
    have i2 := (ib _ hF hF1).mul_prod (ib _ hG hG1)
    have i3 := (ib _ hG hG1).mul_prod (ib _ hF hF1)
    have i4 := iw.mul_prod (ib _ hFG hFG1)
    have e : (fun z : (ι → E) × (ι → E) => Δ z * (w z.1 * w z.2)) = fun z =>
        (F z.1 * G z.1 * w z.1) * w z.2 - (F z.1 * w z.1) * (G z.2 * w z.2)
          - (G z.1 * w z.1) * (F z.2 * w z.2) + w z.1 * (F z.2 * G z.2 * w z.2) := by
      funext z; simp only [hΔ]; ring
    have j12 : Integrable (fun z : (ι → E) × (ι → E) =>
        (F z.1 * G z.1 * w z.1) * w z.2 - (F z.1 * w z.1) * (G z.2 * w z.2)) (μ.prod μ) := i1.sub i2
    have j123 : Integrable (fun z : (ι → E) × (ι → E) =>
        (F z.1 * G z.1 * w z.1) * w z.2 - (F z.1 * w z.1) * (G z.2 * w z.2)
          - (G z.1 * w z.1) * (F z.2 * w z.2)) (μ.prod μ) := j12.sub i3
    rw [e, integral_add j123 i4, integral_sub j12 i3, integral_sub i1 i2,
      integral_prod_mul (fun x => F x * G x * w x) w,
      integral_prod_mul (fun x => F x * w x) (fun x => G x * w x),
      integral_prod_mul (fun x => G x * w x) (fun x => F x * w x),
      integral_prod_mul w (fun x => F x * G x * w x)]
    ring
  have hexp : ∫ z, Δ z * (w z.1 * w z.2) ∂(μ.prod μ) = ∑ S ∈ B.powerset, ∫ z, term S z ∂(μ.prod μ) := by
    rw [← integral_finsetSum _ (fun S _ => hti S)]
    refine integral_congr_ae (ae_of_all _ (fun z => ?_))
    simp only [hterm]
    rw [hww, prod_one_add, mul_sum]
  have hfib : ∑ S ∈ B.powerset, ∫ z, term S z ∂(μ.prod μ)
      = ∑ C ∈ B.powerset, ∑ S ∈ B.powerset.filter (fun S => Rch lk A S = C), ∫ z, term S z ∂(μ.prod μ) :=
    (sum_fiberwise_of_maps_to (fun S hS => mem_powerset.mpr
      ((Rch_subset lk A S).trans (mem_powerset.mp hS))) _).symm
  set Z := ∫ x, w x ∂μ with hZ
  have hww_int : ∫ z, w z.1 * w z.2 ∂(μ.prod μ) = Z ^ 2 := by rw [integral_prod_mul w w, sq]
  have hbound : ∀ C ∈ B.powerset,
      |∑ S ∈ B.powerset.filter (fun S => Rch lk A S = C), ∫ z, term S z ∂(μ.prod μ)|
        ≤ if (Rch lk A C = C ∧ ¬ Disjoint (Vl lk A C) A') then 4 * κ ^ C.card * Z ^ 2 else 0 := by
    intro C hC
    rw [mem_powerset] at hC
    by_cases hfix : Rch lk A C = C
    swap
    · have : B.powerset.filter (fun S => Rch lk A S = C) = ∅ := by
        rw [filter_eq_empty_iff]
        intro S _ hS
        apply hfix; rw [← hS]; exact Rch_idem lk A S
      rw [this, sum_empty, abs_zero, if_neg (fun h => hfix h.1)]
    by_cases hreach : Disjoint (Vl lk A C) A'
    · -- the chain misses the second observable: every term is odd under the exchange
      rw [if_neg (fun h => h.2 hreach), sum_eq_zero, abs_zero]
      intro S hS
      rw [mem_filter, mem_powerset] at hS
      refine integral_odd ν (Vl lk A C) (term S) (htm S) (fun z => ?_)
      have hA1 : F (swp (Vl lk A C) z).1 = F z.2 := hFl _ _ (fun i hi => by
        have : i ∈ Vl lk A C := mem_union_left _ hi
        simp [swp, this])
      have hA2 : F (swp (Vl lk A C) z).2 = F z.1 := hFl _ _ (fun i hi => by
        have : i ∈ Vl lk A C := mem_union_left _ hi
        simp [swp, this])
      have hB1 : G (swp (Vl lk A C) z).1 = G z.1 := hGl _ _ (fun i hi => by
        have : i ∉ Vl lk A C := fun hv => disjoint_left.mp hreach hv hi
        simp [swp, this])
      have hB2 : G (swp (Vl lk A C) z).2 = G z.2 := hGl _ _ (fun i hi => by
        have : i ∉ Vl lk A C := fun hv => disjoint_left.mp hreach hv hi
        simp [swp, this])
      have hkS : ∀ p ∈ S, k p (swp (Vl lk A C) z) = k p z := by
        intro p hp
        by_cases hd : Disjoint (lk p) (Vl lk A C)
        · have a : h p (swp (Vl lk A C) z).1 = h p z.1 := hloc p _ _ (fun i hi => by
            have : i ∉ Vl lk A C := disjoint_left.mp hd hi
            simp [swp, this])
          have b : h p (swp (Vl lk A C) z).2 = h p z.2 := hloc p _ _ (fun i hi => by
            have : i ∉ Vl lk A C := disjoint_left.mp hd hi
            simp [swp, this])
          simp only [hk, a, b]
        · have hpC : p ∈ C := by
            rw [← hS.2] at hd ⊢
            exact touch_mem lk A hp hd
          have hs := lk_subset_Vl lk A hpC
          have a : h p (swp (Vl lk A C) z).1 = h p z.2 := hloc p _ _ (fun i hi => by
            simp [swp, hs hi])
          have b : h p (swp (Vl lk A C) z).2 = h p z.1 := hloc p _ _ (fun i hi => by
            simp [swp, hs hi])
          simp only [hk, a, b]; ring
      simp only [hterm, hΔ]
      rw [prod_congr rfl hkS, hA1, hA2, hB1, hB2]; ring
    · rw [if_pos ⟨hfix, hreach⟩, fiber_eq lk A hC hfix]
      have hdis := Far_disj lk A (B := B) hfix
      have hinj : Set.InjOn (fun T => C ∪ T) ((Far lk A B C).powerset : Set (Finset X)) := by
        intro T hT T' hT' e
        rw [mem_coe, mem_powerset] at hT hT'
        have a := union_sdiff_cancel_left (hdis.mono_right hT)
        have b := union_sdiff_cancel_left (hdis.mono_right hT')
        simp only at e
        rw [← a, ← b, e]
      rw [sum_image hinj, ← integral_finsetSum _ (fun T _ => hti _)]
      have hpt : ∀ z, |∑ T ∈ (Far lk A B C).powerset, term (C ∪ T) z| ≤ 4 * κ ^ C.card * (w z.1 * w z.2) := by
        intro z
        have e : ∑ T ∈ (Far lk A B C).powerset, term (C ∪ T) z
            = Δ z * (∏ p ∈ C, k p z) * ∏ p ∈ Far lk A B C, (1 + k p z) := by
          rw [prod_one_add, mul_sum]
          refine sum_congr rfl (fun T hT => ?_)
          rw [mem_powerset] at hT
          simp only [hterm]
          rw [prod_union (hdis.mono_right hT)]
          simp only [hΔ]; ring
        have hf0 : 0 ≤ ∏ p ∈ Far lk A B C, (1 + k p z) := prod_nonneg (fun p _ => by linarith [hk0 p z])
        have hf1 : ∏ p ∈ Far lk A B C, (1 + k p z) ≤ w z.1 * w z.2 := by
          rw [hww]
          have hsub : Far lk A B C ⊆ B := fun t ht => ((mem_Far lk A).mp ht).1
          rw [← prod_sdiff hsub]
          refine le_mul_of_one_le_left hf0 ?_
          calc (1:ℝ) = ∏ _p ∈ B \ Far lk A B C, (1:ℝ) := by simp
            _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by linarith [hk0 p z])
        rw [e, abs_mul, abs_mul, abs_of_nonneg (hkprod C z).1, abs_of_nonneg hf0]
        exact mul_le_mul (mul_le_mul (hΔb z) (hkprod C z).2 (hkprod C z).1 (by norm_num)) hf1 hf0
          (mul_nonneg (by norm_num) ((hkprod C z).1.trans (hkprod C z).2))
      have iww : Integrable (fun z : (ι → E) × (ι → E) => 4 * κ ^ C.card * (w z.1 * w z.2)) (μ.prod μ) :=
        (iw.mul_prod iw).const_mul _
      have := norm_integral_le_of_norm_le iww (ae_of_all _ (fun z => by
        rw [Real.norm_eq_abs]; exact hpt z))
      rw [Real.norm_eq_abs, integral_const_mul, hww_int] at this
      exact this
  have htot : |∫ z, Δ z * (w z.1 * w z.2) ∂(μ.prod μ)| ≤ ∑ C ∈ Chains lk A B A', 4 * κ ^ C.card * Z ^ 2 := by
    rw [hexp, hfib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans (le_of_eq ?_))
    rw [Chains, sum_filter]
  rw [hid, abs_mul, abs_two, ← sum_mul, ← mul_sum] at htot
  linarith

/-- chains are few: summing `κ^{|C|}` over them, when each is at least `n0` long -/
theorem chains_sum_le (D : ℕ) (hD : ∀ a : Option X, (@Finset.filter (Option X) (adjR lk A a)
      (Classical.decPred _) univ).card ≤ D)
    (κ : ℝ) (hκ : 0 ≤ κ) (hq : (D:ℝ) ^ 2 * κ ≤ 1 / 2) (n0 : ℕ)
    (hlong : ∀ C ∈ Chains lk A B A', n0 ≤ C.card) :
    ∑ C ∈ Chains lk A B A', κ ^ C.card ≤ 2 * ((D:ℝ) ^ 2 * κ) ^ n0 := by
  classical
  set q : ℝ := (D:ℝ) ^ 2 * κ with hqd
  have hq0 : 0 ≤ q := mul_nonneg (sq_nonneg _) hκ
  have hcount : ∀ n, ((Chains lk A B A').filter (fun C => C.card = n)).card ≤ D ^ (2 * n) := by
    intro n
    set Fm := ((Chains lk A B A').filter (fun C => C.card = n)).image (fun C => insertNone C) with hFm
    have hcard : Fm.card = ((Chains lk A B A').filter (fun C => C.card = n)).card :=
      card_image_of_injective _ insertNone.injective
    have := count_le (adjR lk A) (adjR_symm lk A)
      (fun a => @Finset.filter (Option X) (adjR lk A a) (Classical.decPred _) univ)
      (fun a b hab => by simpa using hab) hD none (n + 1) Fm (fun S hS => by
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hS
        obtain ⟨hC, hn⟩ := mem_filter.mp hC
        rw [Chains, mem_filter] at hC
        refine ⟨none_mem_insertNone, by rw [card_insertNone, hn], fun x hx => ?_⟩
        cases x with
        | none => exact Relation.ReflTransGen.refl
        | some p =>
          have hp : p ∈ Rch lk A C := by rw [hC.2.1]; exact some_mem_insertNone.mp hx
          exact ((mem_Rch lk A).mp hp).2)
    rw [← hcard]
    simpa using this
  have hmaps : ∀ C ∈ Chains lk A B A', C.card ∈ Ico n0 (Fintype.card X + 1) := fun C hC =>
    mem_Ico.mpr ⟨hlong C hC, Nat.lt_succ_of_le (card_le_univ C)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hle : ∀ n ∈ Ico n0 (Fintype.card X + 1),
      ∑ C ∈ (Chains lk A B A').filter (fun C => C.card = n), κ ^ C.card ≤ q ^ n := by
    intro n _
    rw [sum_congr rfl (fun C hC => by rw [(mem_filter.mp hC).2] : ∀ C ∈ (Chains lk A B A').filter
      (fun C => C.card = n), κ ^ C.card = κ ^ n), sum_const, nsmul_eq_mul, hqd, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount n) (pow_nonneg hκ _)
  refine (sum_le_sum hle).trans ((geom_sum_Ico_le_of_lt_one hq0 (by linarith)).trans ?_)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hq0 n0]

/-- a chain is long when a height function grows by at most one per step -/
theorem le_card_of_height (φ : Option X → ℕ) (h0 : φ none = 0) (hstep : ∀ a b, adjR lk A a b → φ b ≤ φ a + 1)
    (C : Finset X) (hC : Rch lk A C = C) (p : X) (hp : p ∈ C) : φ (some p) ≤ C.card := by
  classical
  have key : ∀ b, Reach (adjR lk A) (insertNone C) none b → ∀ j, 1 ≤ j → j ≤ φ b → ∃ q ∈ C, φ (some q) = j := by
    intro b hb
    induction hb with
    | refl => intro j h1 h2; omega
    | @tail a b _ hbc ih =>
      intro j h1 h2
      by_cases hj : j ≤ φ a
      · exact ih j h1 hj
      · have := hstep a b hbc.2
        have hjb : j = φ b := by omega
        cases b with
        | none => omega
        | some t => exact ⟨t, some_mem_insertNone.mp hbc.1, hjb.symm⟩
  have hp' : p ∈ Rch lk A C := by rw [hC]; exact hp
  have hsub : Icc 1 (φ (some p)) ⊆ C.image (fun q => φ (some q)) := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Icc.mp hj
    obtain ⟨q, hq, e⟩ := key _ ((mem_Rch lk A).mp hp').2 j h1 h2
    exact mem_image.mpr ⟨q, hq, e⟩
  have := (card_le_card hsub).trans card_image_le
  simpa using this

end Abstract

end CL

/-! ## The four-dimensional torus -/

namespace CL.T
open YangMills

variable {L N : ℕ}

abbrev Plq (L : ℕ) := Site L × Fin 4 × Fin 4

def lkp : Plq L → Finset (Link L)
  | (y, μ, ν) => {(y, μ), (shift y μ 1, ν), (shift y ν 1, μ), (y, ν)}

noncomputable def act (p : Plq L) (U : Cfg N L) : ℝ := 1 - reTr (plaquette U p.1 p.2.1 p.2.2)

def Bs (L : ℕ) : Finset (Plq L) := univ.filter (fun p => p.2.1 < p.2.2)

noncomputable def hw (β : ℝ) (p : Plq L) (U : Cfg N L) : ℝ := Real.exp (β * (2 - act p U)) - 1

instance : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
instance : SecondCountableTopology (SU N) := TopologicalSpace.Subtype.secondCountableTopology _

theorem act_cont (p : Plq L) : Continuous (act (N := N) p) := by
  have hc : ∀ l : Link L, Continuous (fun U : Cfg N L => (U l : Matrix (Fin N) (Fin N) ℂ)) :=
    fun l => continuous_subtype_val.comp (continuous_apply l)
  have e : (fun U : Cfg N L => (plaquette U p.1 p.2.1 p.2.2 : Matrix (Fin N) (Fin N) ℂ))
      = fun U => (U (p.1, p.2.1) : Matrix (Fin N) (Fin N) ℂ) * (U (shift p.1 p.2.1 1, p.2.2) : Matrix (Fin N) (Fin N) ℂ)
        * star (U (shift p.1 p.2.2 1, p.2.1) : Matrix (Fin N) (Fin N) ℂ)
        * star (U (p.1, p.2.2) : Matrix (Fin N) (Fin N) ℂ) := rfl
  have hm : Continuous (fun U : Cfg N L => (plaquette U p.1 p.2.1 p.2.2 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [e]; exact (((hc _).mul (hc _)).mul (hc _).star).mul (hc _).star
  unfold act reTr
  exact continuous_const.sub ((Complex.continuous_re.comp hm.matrix_trace).div_const _)

theorem abs_reTr_le (hN : 0 < N) (g : SU N) : |reTr g| ≤ 1 := by
  have hu : (g : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have h1 : |((g : Matrix (Fin N) (Fin N) ℂ).trace).re| ≤ N := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖Matrix.diag (g : Matrix (Fin N) (Fin N) ℂ) i‖ ≤ ∑ _i : Fin N, (1:ℝ) :=
          sum_le_sum (fun i _ => entry_norm_bound_of_unitary hu i i)
      _ = N := by simp
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  unfold reTr
  rw [abs_div, abs_of_pos hN', div_le_one hN']
  exact h1

theorem act_bounds (hN : 0 < N) (p : Plq L) (U : Cfg N L) : 0 ≤ act p U ∧ act p U ≤ 2 := by
  have h := abs_le.mp (abs_reTr_le hN (plaquette U p.1 p.2.1 p.2.2))
  unfold act
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem act_local (p : Plq L) (U V : Cfg N L) (h : ∀ l ∈ lkp p, U l = V l) : act p U = act p V := by
  obtain ⟨y, μ, ν⟩ := p
  have a := h (y, μ) (by simp [lkp])
  have b := h (shift y μ 1, ν) (by simp [lkp])
  have c := h (shift y ν 1, μ) (by simp [lkp])
  have d := h (y, ν) (by simp [lkp])
  simp only [act, plaquette, a, b, c, d]

/-! ### distance -/

theorem cd_eq {n : ℕ} [NeZero n] (u : ZMod n) : min u.val (-u).val = u.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.neg_val]
  split
  · rename_i h; simp [h]
  · rfl

theorem dist_eq (x y : Site L) : torusDist x y = ∑ μ, (x μ - y μ).valMinAbs.natAbs := by
  unfold torusDist
  refine sum_congr rfl (fun μ _ => ?_)
  rw [← cd_eq, neg_sub]

theorem dist_tri (x y z : Site L) : torusDist x z ≤ torusDist x y + torusDist y z := by
  rw [dist_eq, dist_eq, dist_eq, ← sum_add_distrib]
  refine sum_le_sum (fun μ _ => ?_)
  have e : x μ - z μ = (x μ - y μ) + (y μ - z μ) := by ring
  rw [e]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem dist_comm' (x y : Site L) : torusDist x y = torusDist y x := by
  unfold torusDist
  exact sum_congr rfl (fun μ _ => min_comm _ _)

theorem dist_self' (x : Site L) : torusDist x x = 0 := by simp [torusDist]

theorem dist_shift (x : Site L) (μ : Fin 4) : torusDist x (shift x μ 1) ≤ 1 := by
  unfold torusDist
  rw [sum_eq_single μ]
  · refine (min_le_right _ _).trans ?_
    have e : shift x μ 1 μ - x μ = 1 := by simp [shift]
    rw [e, ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  · intro ν _ hν
    simp [shift, Function.update_of_ne hν]
  · simp

theorem dist_link (p : Plq L) (l : Link L) (hl : l ∈ lkp p) : torusDist p.1 l.1 ≤ 1 := by
  obtain ⟨y, μ, ν⟩ := p
  simp only [lkp, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · simp [dist_self']
  · exact dist_shift y μ
  · exact dist_shift y ν
  · simp [dist_self']

/-! ### degrees -/

def cover (l : Link L) : Finset (Plq L) :=
  (univ : Finset (Fin 4)).biUnion (fun α =>
    {(l.1, l.2, α), (l.1, α, l.2), (shift l.1 α (-1), α, l.2), (shift l.1 α (-1), l.2, α)})

theorem shift_back (y : Site L) (μ : Fin 4) : shift (shift y μ 1) μ (-1) = y := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [shift]
  · simp [shift, Function.update_of_ne h]

theorem mem_cover (p : Plq L) (l : Link L) (hl : l ∈ lkp p) : p ∈ cover l := by
  obtain ⟨y, μ, ν⟩ := p
  simp only [lkp, mem_insert, mem_singleton] at hl
  unfold cover
  rw [mem_biUnion]
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨ν, mem_univ _, by simp⟩
  · refine ⟨μ, mem_univ _, ?_⟩
    simp [shift_back]
  · refine ⟨ν, mem_univ _, ?_⟩
    simp [shift_back]
  · exact ⟨μ, mem_univ _, by simp⟩

theorem card_cover (l : Link L) : (cover l).card ≤ 16 := by
  unfold cover
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _α : Fin 4, 4 := sum_le_sum (fun α _ => card_le_four)
    _ = 16 := by simp

theorem card_lkp (p : Plq L) : (lkp p).card ≤ 4 := by
  obtain ⟨y, μ, ν⟩ := p
  exact card_le_four

open Classical in
theorem card_touch (s : Finset (Link L)) :
    (univ.filter (fun q : Plq L => ¬ Disjoint (lkp q) s)).card ≤ s.card * 16 := by
  refine (card_le_card (t := s.biUnion cover) (fun q hq => ?_)).trans
    (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 16 (fun l _ => card_cover l)).trans (by simp)))
  obtain ⟨l, hl, hs⟩ := not_disjoint_iff.mp (mem_filter.mp hq).2
  exact mem_biUnion.mpr ⟨l, hs, mem_cover q l hl⟩

/-- the links of the plaquettes at `x` -/
def At (x : Site L) : Finset (Link L) := ((Bs L).filter (fun p => p.1 = x)).biUnion lkp

theorem card_At (x : Site L) : (At x).card ≤ 64 := by
  unfold At
  have h : ((Bs L).filter (fun p => p.1 = x)).card ≤ 16 := by
    have : (Bs L).filter (fun p => p.1 = x) ⊆ (univ : Finset (Fin 4 × Fin 4)).image (fun m => (x, m)) := by
      intro p hp
      have := (mem_filter.mp hp).2
      exact mem_image.mpr ⟨p.2, mem_univ _, by rw [← this]⟩
    exact (card_le_card this).trans (card_image_le.trans (by simp))
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 4 (fun p _ => card_lkp p)).trans ?_)
  simp only [smul_eq_mul]; omega

open Classical in
theorem degR (x : Site L) (a : Option (Plq L)) :
    (@Finset.filter (Option (Plq L)) (CL.adjR lkp (At x) a) (Classical.decPred _) univ).card ≤ 1100 := by
  cases a with
  | none =>
    have : (univ.filter (CL.adjR lkp (At x) none))
        ⊆ (univ.filter (fun q : Plq L => ¬ Disjoint (lkp q) (At x))).image some := by
      intro b hb
      have hb' := (mem_filter.mp hb).2
      cases b with
      | none => exact hb'.elim
      | some q => exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hb'⟩, rfl⟩
    refine (card_le_card this).trans (card_image_le.trans ((card_touch _).trans ?_))
    have := card_At x; omega
  | some p =>
    have : (univ.filter (CL.adjR lkp (At x) (some p)))
        ⊆ insert none ((univ.filter (fun q : Plq L => ¬ Disjoint (lkp q) (lkp p))).image some) := by
      intro b hb
      have hb' := (mem_filter.mp hb).2
      cases b with
      | none => exact mem_insert_self _ _
      | some q =>
        exact mem_insert_of_mem (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, fun d => hb' d.symm⟩, rfl⟩)
    refine (card_le_card this).trans ((card_insert_le _ _).trans ?_)
    have h1 := (card_image_le (f := some)).trans (card_touch (lkp p))
    have h2 := card_lkp p
    omega

/-! ### chains between two sites are long -/

theorem chain_long (x y : Site L) : ∀ C ∈ CL.Chains lkp (At x) (Bs L) (At y), (torusDist x y - 1) / 2 ≤ C.card := by
  intro C hC
  classical
  rw [CL.Chains, mem_filter] at hC
  obtain ⟨-, hfix, hreach⟩ := hC
  set φ : Option (Plq L) → ℕ := fun a => match a with
    | none => 0
    | some p => (torusDist x p.1 + 1) / 2 with hφ
  have hAt : ∀ (z : Site L) (l : Link L), l ∈ At z → torusDist z l.1 ≤ 1 := by
    intro z l hl
    obtain ⟨p, hp, hlp⟩ := mem_biUnion.mp hl
    rw [← (mem_filter.mp hp).2]
    exact dist_link p l hlp
  have hnear : ∀ p : Plq L, ¬ Disjoint (lkp p) (At x) → torusDist x p.1 ≤ 2 := by
    intro p h
    obtain ⟨l, hlp, hlx⟩ := not_disjoint_iff.mp h
    have a := hAt x l hlx
    have b := dist_link p l hlp
    rw [dist_comm'] at b
    exact (dist_tri x l.1 p.1).trans (by omega)
  have hshare : ∀ p q : Plq L, ¬ Disjoint (lkp p) (lkp q) → torusDist p.1 q.1 ≤ 2 := by
    intro p q h
    obtain ⟨l, hlp, hlq⟩ := not_disjoint_iff.mp h
    have a := dist_link p l hlp
    have b := dist_link q l hlq
    rw [dist_comm'] at b
    exact (dist_tri p.1 l.1 q.1).trans (by omega)
  have hstep : ∀ a b, CL.adjR lkp (At x) a b → φ b ≤ φ a + 1 := by
    rintro (_ | p) (_ | q) h
    · exact h.elim
    · have := hnear q h; simp only [hφ]; omega
    · simp only [hφ]; omega
    · have a := hshare p q h
      have b := dist_tri x p.1 q.1
      simp only [hφ]; omega
  obtain ⟨l, hlV, hly⟩ := not_disjoint_iff.mp hreach
  have hl2 := hAt y l hly
  rw [dist_comm'] at hl2
  have htri := dist_tri x l.1 y
  rcases mem_union.mp hlV with h | h
  · have := hAt x l h; omega
  · obtain ⟨p, hp, hlp⟩ := mem_biUnion.mp h
    have a := CL.le_card_of_height lkp (At x) φ rfl hstep C hfix p hp
    have b := dist_link p l hlp
    have c := dist_tri x p.1 l.1
    simp only [hφ] at a
    omega

/-! ### the Wilson expectation -/

theorem action_eq (β : ℝ) (U : Cfg N L) :
    Real.exp (-wilsonAction β U) = Real.exp (-(2 * β * (Bs L).card)) * CL.wt (hw β) (Bs L) U := by
  have e : ∑ x : Site L, plaqDensity U x = ∑ p ∈ Bs L, act p U := by
    unfold Bs plaqDensity
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl (fun x _ => ?_)
    rw [Fintype.sum_prod_type]
    rfl
  have w : CL.wt (hw β) (Bs L) U = Real.exp (∑ p ∈ Bs L, β * (2 - act p U)) := by
    unfold CL.wt hw
    rw [Real.exp_sum]
    exact prod_congr rfl (fun p _ => by ring)
  rw [w, ← Real.exp_add]
  congr 1
  unfold wilsonAction
  rw [e, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem wilsonExp_eq [MeasurableSpace (SU N)] (μG : Measure (SU N)) [IsProbabilityMeasure μG] (β : ℝ)
    (F : Cfg N L → ℝ) :
    wilsonExp L μG β F = (∫ U, F U * CL.wt (hw β) (Bs L) U ∂(Measure.pi fun _ : Link L => μG))
      / (∫ U, CL.wt (hw β) (Bs L) U ∂(Measure.pi fun _ : Link L => μG)) := by
  unfold wilsonExp
  simp_rw [action_eq]
  have e : ∀ U : Cfg N L, F U * (Real.exp (-(2 * β * (Bs L).card)) * CL.wt (hw β) (Bs L) U)
      = Real.exp (-(2 * β * (Bs L).card)) * (F U * CL.wt (hw β) (Bs L) U) := fun U => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_const_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem dens_bound (hN : 0 < N) (U : Cfg N L) (x : Site L) : |plaqDensity U x| ≤ 32 := by
  unfold plaqDensity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ μ : Fin 4, |∑ ν : Fin 4, if μ < ν then 1 - reTr (plaquette U x μ ν) else 0| ≤ 8 := by
    intro μ
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ 2 (fun ν _ => ?_)).trans (by norm_num)
    split
    · have h := act_bounds hN ((x, μ, ν) : Plq L) U
      unfold act at h
      rw [abs_of_nonneg h.1]; exact h.2
    · simp
  refine (sum_le_card_nsmul _ _ 8 (fun μ _ => this μ)).trans (by norm_num)

theorem dens_local (x : Site L) (U V : Cfg N L) (h : ∀ l ∈ At x, U l = V l) :
    plaqDensity U x = plaqDensity V x := by
  unfold plaqDensity
  refine sum_congr rfl (fun μ _ => sum_congr rfl (fun ν _ => ?_))
  split
  · rename_i hlt
    have hp : ((x, μ, ν) : Plq L) ∈ (Bs L).filter (fun p => p.1 = x) := by simp [Bs, hlt]
    exact act_local (x, μ, ν) U V (fun l hl => h l (mem_biUnion.mpr ⟨_, hp, hl⟩))
  · rfl

theorem dens_meas [MeasurableSpace (SU N)] [BorelSpace (SU N)] (x : Site L) :
    Measurable (fun U : Cfg N L => plaqDensity U x) := by
  unfold plaqDensity
  refine Finset.measurable_sum _ (fun μ _ => Finset.measurable_sum _ (fun ν _ => ?_))
  split
  · exact (act_cont ((x, μ, ν) : Plq L)).measurable
  · exact measurable_const

end CL.T


namespace CL

section Two
variable {ι E X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E] [Fintype X] [DecidableEq X]
variable (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (lk : X → Finset ι) (A : Finset ι)
variable (h1 h2 : X → (ι → E) → ℝ) (B : Finset X)

open Classical in
/-- chains from `A` that use a plaquette on which the two systems differ -/
noncomputable def Bad : Finset (Finset X) :=
  B.powerset.filter (fun C => Rch lk A C = C ∧ ∃ p ∈ C, h1 p ≠ h2 p)

open Classical in
theorem mem_Bad {C : Finset X} : C ∈ Bad lk A h1 h2 B ↔ C ⊆ B ∧ Rch lk A C = C ∧ ∃ p ∈ C, h1 p ≠ h2 p := by
  unfold Bad; rw [mem_filter, mem_powerset]

theorem wt_integrable (h : X → (ι → E) → ℝ) (ε : ℝ) (hh : ∀ p, Measurable (h p)) (h0 : ∀ p x, 0 ≤ h p x)
    (hε : ∀ p x, h p x ≤ ε) (H : (ι → E) → ℝ) (hH : Measurable H) (hH1 : ∀ x, |H x| ≤ 1) :
    Integrable (fun x => H x * wt h B x) (Measure.pi ν) := by
  have hwm : Measurable (wt h B) := Finset.measurable_prod _ (fun p _ => (hh p).const_add 1)
  refine int_bdd _ _ (hH.mul hwm) ((1 + |ε|) ^ B.card) (fun x => ?_)
  have hw0 : 0 ≤ wt h B x := prod_nonneg (fun p _ => by linarith [h0 p x])
  have hwb : wt h B x ≤ (1 + |ε|) ^ B.card := by
    rw [← prod_const]
    exact prod_le_prod (fun p _ => by linarith [h0 p x]) (fun p _ => by linarith [hε p x, le_abs_self ε])
  rw [abs_mul, abs_of_nonneg hw0]
  calc |H x| * wt h B x ≤ 1 * (1 + |ε|) ^ B.card := mul_le_mul (hH1 x) hwb hw0 zero_le_one
    _ = _ := one_mul _

theorem wt_int_ge_one (h : X → (ι → E) → ℝ) (ε : ℝ) (hh : ∀ p, Measurable (h p)) (h0 : ∀ p x, 0 ≤ h p x)
    (hε : ∀ p x, h p x ≤ ε) : 1 ≤ ∫ x, wt h B x ∂Measure.pi ν := by
  have hi := wt_integrable ν B h ε hh h0 hε (fun _ => 1) measurable_const (fun _ => by simp)
  simp only [one_mul] at hi
  have : ∫ _x : ι → E, (1:ℝ) ∂Measure.pi ν ≤ ∫ x, wt h B x ∂Measure.pi ν := by
    refine integral_mono (integrable_const _) hi (fun x => ?_)
    unfold wt
    calc (1:ℝ) = ∏ _p ∈ B, (1:ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by linarith [h0 p x])
  simpa using this

/-- **Two systems that agree near `A` give nearly the same expectation of an observable on `A`.** -/
theorem diff_le (ε : ℝ) (m1 : ∀ p, Measurable (h1 p)) (m2 : ∀ p, Measurable (h2 p))
    (a0 : ∀ p x, 0 ≤ h1 p x) (b0 : ∀ p x, 0 ≤ h2 p x) (a1 : ∀ p x, h1 p x ≤ ε) (b1 : ∀ p x, h2 p x ≤ ε)
    (l1 : ∀ p x y, (∀ i ∈ lk p, x i = y i) → h1 p x = h1 p y)
    (l2 : ∀ p x y, (∀ i ∈ lk p, x i = y i) → h2 p x = h2 p y)
    (F : (ι → E) → ℝ) (hF : Measurable F) (hF1 : ∀ x, |F x| ≤ 1)
    (hFl : ∀ x y, (∀ i ∈ A, x i = y i) → F x = F y) :
    |(∫ x, wt h2 B x ∂Measure.pi ν) * (∫ x, F x * wt h1 B x ∂Measure.pi ν)
        - (∫ x, wt h1 B x ∂Measure.pi ν) * (∫ x, F x * wt h2 B x ∂Measure.pi ν)|
      ≤ 2 * (∫ x, wt h1 B x ∂Measure.pi ν) * (∫ x, wt h2 B x ∂Measure.pi ν)
          * ∑ C ∈ Bad lk A h1 h2 B, ((1 + ε) ^ 2 - 1) ^ C.card := by
  classical
  set μ := Measure.pi ν with hμ
  set κ : ℝ := (1 + ε) ^ 2 - 1 with hκ
  set w1 := wt h1 B with hw1
  set w2 := wt h2 B with hw2
  have iw1 : Integrable w1 μ := by
    simpa using wt_integrable ν B h1 ε m1 a0 a1 (fun _ => 1) measurable_const (fun _ => by simp)
  have iw2 : Integrable w2 μ := by
    simpa using wt_integrable ν B h2 ε m2 b0 b1 (fun _ => 1) measurable_const (fun _ => by simp)
  have iF1 : Integrable (fun x => F x * w1 x) μ := wt_integrable ν B h1 ε m1 a0 a1 F hF hF1
  have iF2 : Integrable (fun x => F x * w2 x) μ := wt_integrable ν B h2 ε m2 b0 b1 F hF hF1
  set k : X → (ι → E) × (ι → E) → ℝ := fun p z => h1 p z.1 + h2 p z.2 + h1 p z.1 * h2 p z.2 with hk
  have hkm : ∀ p, Measurable (k p) := fun p =>
    (((m1 p).comp measurable_fst).add ((m2 p).comp measurable_snd)).add
      (((m1 p).comp measurable_fst).mul ((m2 p).comp measurable_snd))
  have hk0 : ∀ p z, 0 ≤ k p z := fun p z => by
    have a := a0 p z.1; have b := b0 p z.2
    have := mul_nonneg a b
    simp only [hk]; linarith
  have hk1 : ∀ p z, k p z ≤ κ := fun p z => by
    have a := a0 p z.1; have b := b0 p z.2
    have := mul_le_mul (a1 p z.1) (b1 p z.2) b (a.trans (a1 p z.1))
    simp only [hk, hκ]; nlinarith [a1 p z.1, b1 p z.2]
  set Δ : (ι → E) × (ι → E) → ℝ := fun z => F z.1 - F z.2 with hΔ
  have hΔm : Measurable Δ := (hF.comp measurable_fst).sub (hF.comp measurable_snd)
  have hΔb : ∀ z, |Δ z| ≤ 2 := fun z => (abs_sub _ _).trans (by linarith [hF1 z.1, hF1 z.2])
  have hkprod : ∀ (S : Finset X) z, 0 ≤ ∏ p ∈ S, k p z ∧ ∏ p ∈ S, k p z ≤ κ ^ S.card := by
    intro S z
    refine ⟨prod_nonneg (fun p _ => hk0 p z), ?_⟩
    rw [← prod_const]
    exact prod_le_prod (fun p _ => hk0 p z) (fun p _ => hk1 p z)
  set term : Finset X → (ι → E) × (ι → E) → ℝ := fun S z => Δ z * ∏ p ∈ S, k p z with hterm
  have htm : ∀ S, Measurable (term S) := fun S =>
    hΔm.mul (Finset.measurable_prod _ (fun p _ => hkm p))
  have hti : ∀ S, Integrable (term S) (μ.prod μ) := by
    intro S
    refine int_bdd _ _ (htm S) (2 * |κ| ^ S.card) (fun z => ?_)
    simp only [hterm, abs_mul]
    refine mul_le_mul (hΔb z) ?_ (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg (hkprod S z).1]
    exact (hkprod S z).2.trans (by rw [← abs_pow]; exact le_abs_self _)
  have hww : ∀ z : (ι → E) × (ι → E), w1 z.1 * w2 z.2 = ∏ p ∈ B, (1 + k p z) := by
    intro z
    simp only [hw1, hw2, wt, ← prod_mul_distrib]
    exact prod_congr rfl (fun p _ => by simp only [hk]; ring)
  have hid : ∫ z, Δ z * (w1 z.1 * w2 z.2) ∂(μ.prod μ)
      = (∫ x, w2 x ∂μ) * (∫ x, F x * w1 x ∂μ) - (∫ x, w1 x ∂μ) * (∫ x, F x * w2 x ∂μ) := by
    have i1 := iF1.mul_prod iw2
    have i2 := iw1.mul_prod iF2
    have e : (fun z : (ι → E) × (ι → E) => Δ z * (w1 z.1 * w2 z.2)) = fun z =>
        (F z.1 * w1 z.1) * w2 z.2 - w1 z.1 * (F z.2 * w2 z.2) := by
      funext z; simp only [hΔ]; ring
    rw [e, integral_sub i1 i2, integral_prod_mul (fun x => F x * w1 x) w2,
      integral_prod_mul w1 (fun x => F x * w2 x)]
    ring
  have hexp : ∫ z, Δ z * (w1 z.1 * w2 z.2) ∂(μ.prod μ) = ∑ S ∈ B.powerset, ∫ z, term S z ∂(μ.prod μ) := by
    rw [← integral_finsetSum _ (fun S _ => hti S)]
    refine integral_congr_ae (ae_of_all _ (fun z => ?_))
    simp only [hterm]
    rw [hww, prod_one_add, mul_sum]
  have hfib : ∑ S ∈ B.powerset, ∫ z, term S z ∂(μ.prod μ)
      = ∑ C ∈ B.powerset, ∑ S ∈ B.powerset.filter (fun S => Rch lk A S = C), ∫ z, term S z ∂(μ.prod μ) :=
    (sum_fiberwise_of_maps_to (fun S hS => mem_powerset.mpr
      ((Rch_subset lk A S).trans (mem_powerset.mp hS))) _).symm
  set Z1 := ∫ x, w1 x ∂μ with hZ1
  set Z2 := ∫ x, w2 x ∂μ with hZ2
  have hww_int : ∫ z, w1 z.1 * w2 z.2 ∂(μ.prod μ) = Z1 * Z2 := integral_prod_mul w1 w2
  have hbound : ∀ C ∈ B.powerset,
      |∑ S ∈ B.powerset.filter (fun S => Rch lk A S = C), ∫ z, term S z ∂(μ.prod μ)|
        ≤ if (Rch lk A C = C ∧ ∃ p ∈ C, h1 p ≠ h2 p) then 2 * κ ^ C.card * (Z1 * Z2) else 0 := by
    intro C hC
    rw [mem_powerset] at hC
    by_cases hfix : Rch lk A C = C
    swap
    · have : B.powerset.filter (fun S => Rch lk A S = C) = ∅ := by
        rw [filter_eq_empty_iff]
        intro S _ hS
        apply hfix; rw [← hS]; exact Rch_idem lk A S
      rw [this, sum_empty, abs_zero, if_neg (fun h => hfix h.1)]
    by_cases hbad : ∃ p ∈ C, h1 p ≠ h2 p
    swap
    · have hgood : ∀ p ∈ C, h1 p = h2 p := fun p hp => by
        by_contra h; exact hbad ⟨p, hp, h⟩
      rw [if_neg (fun h => hbad h.2), sum_eq_zero, abs_zero]
      intro S hS
      rw [mem_filter, mem_powerset] at hS
      refine integral_odd ν (Vl lk A C) (term S) (htm S) (fun z => ?_)
      have hA1 : F (swp (Vl lk A C) z).1 = F z.2 := hFl _ _ (fun i hi => by
        have : i ∈ Vl lk A C := mem_union_left _ hi
        simp [swp, this])
      have hA2 : F (swp (Vl lk A C) z).2 = F z.1 := hFl _ _ (fun i hi => by
        have : i ∈ Vl lk A C := mem_union_left _ hi
        simp [swp, this])
      have hkS : ∀ p ∈ S, k p (swp (Vl lk A C) z) = k p z := by
        intro p hp
        by_cases hd : Disjoint (lk p) (Vl lk A C)
        · have a : h1 p (swp (Vl lk A C) z).1 = h1 p z.1 := l1 p _ _ (fun i hi => by
            have : i ∉ Vl lk A C := disjoint_left.mp hd hi
            simp [swp, this])
          have b : h2 p (swp (Vl lk A C) z).2 = h2 p z.2 := l2 p _ _ (fun i hi => by
            have : i ∉ Vl lk A C := disjoint_left.mp hd hi
            simp [swp, this])
          simp only [hk, a, b]
        · have hpC : p ∈ C := by
            rw [← hS.2] at hd ⊢
            exact touch_mem lk A hp hd
          have hs := lk_subset_Vl lk A hpC
          have a : h1 p (swp (Vl lk A C) z).1 = h1 p z.2 := l1 p _ _ (fun i hi => by
            simp [swp, hs hi])
          have b : h2 p (swp (Vl lk A C) z).2 = h2 p z.1 := l2 p _ _ (fun i hi => by
            simp [swp, hs hi])
          simp only [hk, a, b, hgood p hpC]; ring
      simp only [hterm, hΔ]
      rw [prod_congr rfl hkS, hA1, hA2]; ring
    · rw [if_pos ⟨hfix, hbad⟩, fiber_eq lk A hC hfix]
      have hdis := Far_disj lk A (B := B) hfix
      have hinj : Set.InjOn (fun T => C ∪ T) ((Far lk A B C).powerset : Set (Finset X)) := by
        intro T hT T' hT' e
        rw [mem_coe, mem_powerset] at hT hT'
        have a := union_sdiff_cancel_left (hdis.mono_right hT)
        have b := union_sdiff_cancel_left (hdis.mono_right hT')
        simp only at e
        rw [← a, ← b, e]
      rw [sum_image hinj, ← integral_finsetSum _ (fun T _ => hti _)]
      have hpt : ∀ z, |∑ T ∈ (Far lk A B C).powerset, term (C ∪ T) z| ≤ 2 * κ ^ C.card * (w1 z.1 * w2 z.2) := by
        intro z
        have e : ∑ T ∈ (Far lk A B C).powerset, term (C ∪ T) z
            = Δ z * (∏ p ∈ C, k p z) * ∏ p ∈ Far lk A B C, (1 + k p z) := by
          rw [prod_one_add, mul_sum]
          refine sum_congr rfl (fun T hT => ?_)
          rw [mem_powerset] at hT
          simp only [hterm]
          rw [prod_union (hdis.mono_right hT)]
          simp only [hΔ]; ring
        have hf0 : 0 ≤ ∏ p ∈ Far lk A B C, (1 + k p z) := prod_nonneg (fun p _ => by linarith [hk0 p z])
        have hf1 : ∏ p ∈ Far lk A B C, (1 + k p z) ≤ w1 z.1 * w2 z.2 := by
          rw [hww]
          have hsub : Far lk A B C ⊆ B := fun t ht => ((mem_Far lk A).mp ht).1
          rw [← prod_sdiff hsub]
          refine le_mul_of_one_le_left hf0 ?_
          calc (1:ℝ) = ∏ _p ∈ B \ Far lk A B C, (1:ℝ) := by simp
            _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by linarith [hk0 p z])
        rw [e, abs_mul, abs_mul, abs_of_nonneg (hkprod C z).1, abs_of_nonneg hf0]
        exact mul_le_mul (mul_le_mul (hΔb z) (hkprod C z).2 (hkprod C z).1 (by norm_num)) hf1 hf0
          (mul_nonneg (by norm_num) ((hkprod C z).1.trans (hkprod C z).2))
      have iww : Integrable (fun z : (ι → E) × (ι → E) => 2 * κ ^ C.card * (w1 z.1 * w2 z.2)) (μ.prod μ) :=
        (iw1.mul_prod iw2).const_mul _
      have := norm_integral_le_of_norm_le iww (ae_of_all _ (fun z => by
        rw [Real.norm_eq_abs]; exact hpt z))
      rw [Real.norm_eq_abs, integral_const_mul, hww_int] at this
      exact this
  have htot : |∫ z, Δ z * (w1 z.1 * w2 z.2) ∂(μ.prod μ)|
      ≤ ∑ C ∈ Bad lk A h1 h2 B, 2 * κ ^ C.card * (Z1 * Z2) := by
    rw [hexp, hfib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans (le_of_eq ?_))
    rw [Bad, sum_filter]
  rw [hid, ← sum_mul, ← mul_sum] at htot
  linarith

/-- the chain count for any family of reached sets -/
theorem sum_few (𝒞 : Finset (Finset X)) (hfix : ∀ C ∈ 𝒞, Rch lk A C = C) (D : ℕ)
    (hD : ∀ a : Option X, (@Finset.filter (Option X) (adjR lk A a) (Classical.decPred _) univ).card ≤ D)
    (κ : ℝ) (hκ : 0 ≤ κ) (hq : (D:ℝ) ^ 2 * κ ≤ 1 / 2) (n0 : ℕ) (hlong : ∀ C ∈ 𝒞, n0 ≤ C.card) :
    ∑ C ∈ 𝒞, κ ^ C.card ≤ 2 * ((D:ℝ) ^ 2 * κ) ^ n0 := by
  classical
  set q : ℝ := (D:ℝ) ^ 2 * κ with hqd
  have hq0 : 0 ≤ q := mul_nonneg (sq_nonneg _) hκ
  have hcount : ∀ n, (𝒞.filter (fun C => C.card = n)).card ≤ D ^ (2 * n) := by
    intro n
    set Fm := (𝒞.filter (fun C => C.card = n)).image (fun C => insertNone C) with hFm
    have hcard : Fm.card = (𝒞.filter (fun C => C.card = n)).card :=
      card_image_of_injective _ insertNone.injective
    have := count_le (adjR lk A) (adjR_symm lk A)
      (fun a => @Finset.filter (Option X) (adjR lk A a) (Classical.decPred _) univ)
      (fun a b hab => by simpa using hab) hD none (n + 1) Fm (fun S hS => by
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hS
        obtain ⟨hC, hn⟩ := mem_filter.mp hC
        refine ⟨none_mem_insertNone, by rw [card_insertNone, hn], fun x hx => ?_⟩
        cases x with
        | none => exact Relation.ReflTransGen.refl
        | some p =>
          have hp : p ∈ Rch lk A C := by rw [hfix C hC]; exact some_mem_insertNone.mp hx
          exact ((mem_Rch lk A).mp hp).2)
    rw [← hcard]
    simpa using this
  have hmaps : ∀ C ∈ 𝒞, C.card ∈ Ico n0 (Fintype.card X + 1) := fun C hC =>
    mem_Ico.mpr ⟨hlong C hC, Nat.lt_succ_of_le (card_le_univ C)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hle : ∀ n ∈ Ico n0 (Fintype.card X + 1),
      ∑ C ∈ 𝒞.filter (fun C => C.card = n), κ ^ C.card ≤ q ^ n := by
    intro n _
    rw [sum_congr rfl (fun C hC => by rw [(mem_filter.mp hC).2] : ∀ C ∈ 𝒞.filter
      (fun C => C.card = n), κ ^ C.card = κ ^ n), sum_const, nsmul_eq_mul, hqd, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount n) (pow_nonneg hκ _)
  refine (sum_le_sum hle).trans ((geom_sum_Ico_le_of_lt_one hq0 (by linarith)).trans ?_)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hq0 n0]

/-- a product measure restricted along an injection of index sets is the product measure -/
theorem mp_comp {κ ι E : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (e : κ → ι) (he : Function.Injective e) :
    MeasurePreserving (fun ω : ι → E => ω ∘ e) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have hm : Measurable (fun ω : ι → E => ω ∘ e) := measurable_pi_lambda _ (fun k => measurable_pi_apply (e k))
  refine ⟨hm, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  have hp : (fun ω : ι → E => ω ∘ e) ⁻¹' (Set.univ.pi s)
      = Set.univ.pi (Function.extend e s (fun _ => Set.univ)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp]
    constructor
    · intro h i
      by_cases hi : ∃ k, e k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [he.extend_apply]; exact h k
      · rw [Function.extend_apply' _ _ _ hi]; trivial
    · intro h k
      have := h (e k)
      rwa [he.extend_apply] at this
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hp, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective e he (fun k => μ (s k)) _ (fun i hi => ?_) (fun k => ?_)
  · rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hi)]; exact measure_univ
  · rw [he.extend_apply]

theorem integral_comp_inj {κ ι E : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (e : κ → ι) (he : Function.Injective e) (f : (κ → E) → ℝ) (hf : Measurable f) :
    ∫ ω, f (ω ∘ e) ∂(Measure.pi fun _ : ι => μ) = ∫ x, f x ∂(Measure.pi fun _ : κ => μ) := by
  have h := mp_comp μ e he
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm

end Two

end CL

/-! ## Gluing two tori along a box -/

namespace CL.G
open YangMills CL.T Sum

variable {L M N : ℕ} (R : ℕ)

/-- the site of the other torus with the same signed coordinates -/
def tr (y : Site M) : Site L := fun μ => (((y μ).valMinAbs : ℤ) : ZMod (L + 1))

abbrev d0 {L : ℕ} (y : Site L) : ℕ := torusDist 0 y

theorem d0_eq (y : Site L) : d0 y = ∑ μ, (y μ).valMinAbs.natAbs := by
  unfold d0; rw [dist_comm', dist_eq]; simp

theorem coord_le (y : Site L) (μ : Fin 4) : (y μ).valMinAbs.natAbs ≤ d0 y := by
  rw [d0_eq]; exact single_le_sum (f := fun ν => (y ν).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ μ)

variable {R}

theorem tr_val (hL : 2 * (R + 2) ≤ L + 1) {y : Site M} (h : d0 y ≤ R + 1) (μ : Fin 4) :
    ((tr y : Site L) μ).valMinAbs = (y μ).valMinAbs := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  have := (coord_le y μ).trans h
  rw [Set.mem_Ioc]
  omega

theorem d0_tr (hL : 2 * (R + 2) ≤ L + 1) {y : Site M} (h : d0 y ≤ R + 1) : d0 (tr y : Site L) = d0 y := by
  rw [d0_eq, d0_eq]
  exact sum_congr rfl (fun μ _ => by rw [tr_val hL h])

theorem tr_tr (hL : 2 * (R + 2) ≤ L + 1) {y : Site M} (h : d0 y ≤ R + 1) : (tr (tr y : Site L) : Site M) = y := by
  funext μ
  show ((((tr y : Site L) μ).valMinAbs : ℤ) : ZMod (M + 1)) = y μ
  rw [tr_val hL h, ZMod.coe_valMinAbs]

theorem tr_zero : (tr (0 : Site M) : Site L) = 0 := by
  funext μ; simp [tr]

theorem tr_shift (hL : 2 * (R + 2) ≤ L + 1) (hM : 2 * (R + 2) ≤ M + 1) {y : Site M} (h : d0 y ≤ R) (ν : Fin 4) :
    (tr (shift y ν 1) : Site L) = shift (tr y) ν 1 := by
  funext μ
  by_cases hμ : μ = ν
  · subst hμ
    have e : (y μ + 1).valMinAbs = (y μ).valMinAbs + 1 := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨by simp [ZMod.coe_valMinAbs], ?_⟩
      have := (coord_le y μ).trans h
      rw [Set.mem_Ioc]
      omega
    simp [tr, shift, e]
  · simp [tr, shift, Function.update_of_ne hμ]

theorem d0_shift (y : Site M) (ν : Fin 4) : d0 (shift y ν 1) ≤ d0 y + 1 :=
  (dist_tri 0 y _).trans (Nat.add_le_add_left (dist_shift y ν) _)

variable (L R) in
/-- the links of the second torus, glued to those of the first inside the box -/
def e2 (l : Link M) : Link L ⊕ Link M := if d0 l.1 ≤ R + 1 then inl (tr l.1, l.2) else inr l

theorem e2_in {l : Link M} (h : d0 l.1 ≤ R + 1) : e2 L R l = inl (tr l.1, l.2) := if_pos h

theorem e2_inj (hL : 2 * (R + 2) ≤ L + 1) : Function.Injective (e2 L R (M := M)) := by
  intro a b h
  unfold e2 at h
  split at h <;> split at h <;> rename_i ha hb
  · have h' := inl.inj h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    simp only at h1 h2
    refine Prod.ext ?_ h2
    rw [← tr_tr hL ha, h1, tr_tr hL hb]
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact inr.inj h

variable (L R) in
def sg (q : Plq M) : Plq L ⊕ Plq M := if d0 q.1 ≤ R then inl (tr q.1, q.2) else inr q

theorem sg_inj (hL : 2 * (R + 2) ≤ L + 1) : Function.Injective (sg L R (M := M)) := by
  intro a b h
  unfold sg at h
  split at h <;> split at h <;> rename_i ha hb
  · have h' := inl.inj h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    simp only at h1 h2
    refine Prod.ext ?_ h2
    rw [← tr_tr hL (ha.trans (Nat.le_succ _)), h1, tr_tr hL (hb.trans (Nat.le_succ _))]
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact inr.inj h

variable (R) in
def lkX : Plq L ⊕ Plq M → Finset (Link L ⊕ Link M) :=
  Sum.elim (fun p => (lkp p).image inl) (fun q => (lkp q).image (e2 L R))

theorem plaq_box (hL : 2 * (R + 2) ≤ L + 1) (hM : 2 * (R + 2) ≤ M + 1) {y : Site M} (h : d0 y ≤ R) (μ ν : Fin 4)
    (ω : Link L ⊕ Link M → SU N) :
    plaquette (ω ∘ inl) (tr y : Site L) μ ν = plaquette (ω ∘ e2 L R) y μ ν := by
  have a : d0 y ≤ R + 1 := h.trans (Nat.le_succ _)
  have b : ∀ κ, d0 (shift y κ 1) ≤ R + 1 := fun κ => (d0_shift y κ).trans (by omega)
  unfold plaquette
  simp only [Function.comp]
  rw [← tr_shift hL hM h, ← tr_shift hL hM h, e2_in (l := (y, μ)) a, e2_in (l := (shift y μ 1, ν)) (b μ),
    e2_in (l := (shift y ν 1, μ)) (b ν), e2_in (l := (y, ν)) a]

theorem lk_box (hL : 2 * (R + 2) ≤ L + 1) (hM : 2 * (R + 2) ≤ M + 1) {q : Plq M} (h : d0 q.1 ≤ R) :
    (lkp ((tr q.1, q.2) : Plq L)).image (inl : Link L → Link L ⊕ Link M) = (lkp q).image (e2 L R) := by
  obtain ⟨y, μ, ν⟩ := q
  simp only at h
  have a : d0 y ≤ R + 1 := h.trans (Nat.le_succ _)
  have b : ∀ κ, d0 (shift y κ 1) ≤ R + 1 := fun κ => (d0_shift y κ).trans (by omega)
  simp only [lkp, image_insert, image_singleton]
  rw [← tr_shift hL hM h, ← tr_shift hL hM h, e2_in (l := (y, μ)) a, e2_in (l := (shift y μ 1, ν)) (b μ),
    e2_in (l := (shift y ν 1, μ)) (b ν), e2_in (l := (y, ν)) a]

theorem lk_sg (hL : 2 * (R + 2) ≤ L + 1) (hM : 2 * (R + 2) ≤ M + 1) (q : Plq M) :
    lkX R (sg L R q) = (lkp q).image (e2 L R) := by
  unfold sg
  split
  · rename_i h; exact lk_box hL hM h
  · rfl

variable (R) in
noncomputable def gX (β : ℝ) (x : Plq L ⊕ Plq M) (ω : Link L ⊕ Link M → SU N) : ℝ :=
  Sum.elim (fun p => CL.T.hw β p (ω ∘ inl)) (fun q => CL.T.hw β q (ω ∘ e2 L R)) x

theorem gX_sg (hL : 2 * (R + 2) ≤ L + 1) (hM : 2 * (R + 2) ≤ M + 1) (β : ℝ) (q : Plq M)
    (ω : Link L ⊕ Link M → SU N) : gX R β (sg L R q) ω = CL.T.hw β q (ω ∘ e2 L R) := by
  unfold sg
  split
  · rename_i h
    show CL.T.hw β ((tr q.1, q.2) : Plq L) (ω ∘ inl) = _
    unfold CL.T.hw CL.T.act
    simp only
    rw [plaq_box hL hM h]
  · rfl

theorem gX_local (β : ℝ) (x : Plq L ⊕ Plq M) (ω ω' : Link L ⊕ Link M → SU N) (h : ∀ a ∈ lkX R x, ω a = ω' a) :
    gX R β x ω = gX R β x ω' := by
  cases x with
  | inl p =>
    show CL.T.hw β p (ω ∘ inl) = CL.T.hw β p (ω' ∘ inl)
    unfold CL.T.hw
    rw [CL.T.act_local p (ω ∘ inl) (ω' ∘ inl) (fun l hl => h _ (mem_image_of_mem _ hl))]
  | inr q =>
    show CL.T.hw β q (ω ∘ e2 L R) = CL.T.hw β q (ω' ∘ e2 L R)
    unfold CL.T.hw
    rw [CL.T.act_local q (ω ∘ e2 L R) (ω' ∘ e2 L R) (fun l hl => h _ (mem_image_of_mem _ hl))]

/-- distance from the origin of a plaquette and of a link, on the glued set -/
def bx : Plq L ⊕ Plq M → ℕ := Sum.elim (fun p => d0 p.1) (fun q => d0 q.1)
def lb : Link L ⊕ Link M → ℕ := Sum.elim (fun l => d0 l.1) (fun l => d0 l.1)

theorem near_link {L : ℕ} (p : Plq L) (l : Link L) (hl : l ∈ lkp p) : d0 p.1 ≤ d0 l.1 + 1 ∧ d0 l.1 ≤ d0 p.1 + 1 := by
  have h := dist_link p l hl
  have h' : torusDist l.1 p.1 ≤ 1 := by rwa [dist_comm']
  exact ⟨(dist_tri 0 l.1 p.1).trans (Nat.add_le_add_left h' _),
    (dist_tri 0 p.1 l.1).trans (Nat.add_le_add_left h _)⟩

theorem lb_e2 (hL : 2 * (R + 2) ≤ L + 1) (m : Link M) : lb (e2 L R m) = d0 m.1 := by
  unfold e2
  split
  · rename_i h; exact d0_tr hL h
  · rfl

theorem near (hL : 2 * (R + 2) ≤ L + 1) (x : Plq L ⊕ Plq M) (a : Link L ⊕ Link M) (ha : a ∈ lkX R x) :
    bx x ≤ lb a + 1 ∧ lb a ≤ bx x + 1 := by
  cases x with
  | inl p =>
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    exact near_link p l hl
  | inr q =>
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    rw [lb_e2 hL]
    exact near_link q l hl

variable (L M) in
def A0 : Finset (Link L ⊕ Link M) := (CL.T.At (0 : Site L)).image inl

theorem lb_A0 (a : Link L ⊕ Link M) (h : a ∈ A0 L M) : lb a ≤ 1 := by
  obtain ⟨l, hl, rfl⟩ := mem_image.mp h
  obtain ⟨p, hp, hlp⟩ := mem_biUnion.mp hl
  have hp0 := (mem_filter.mp hp).2
  have := (near_link p l hlp).2
  rw [hp0] at this
  simpa [lb, d0, dist_self'] using this

open Classical in
theorem touchX (hL : 2 * (R + 2) ≤ L + 1) (s : Finset (Link L ⊕ Link M)) :
    (univ.filter (fun x : Plq L ⊕ Plq M => ¬ Disjoint (lkX R x) s)).card ≤ s.card * 32 := by
  have i1 : Function.Injective (inl : Link L → Link L ⊕ Link M) := inl_injective
  have i2 := e2_inj (M := M) (R := R) hL
  set s1 := s.preimage inl i1.injOn with hs1
  set s2 := s.preimage (e2 L R) i2.injOn with hs2
  have c1 : s1.card ≤ s.card := card_le_card_of_injOn inl (fun a ha => by simpa [hs1] using ha) i1.injOn
  have c2 : s2.card ≤ s.card := card_le_card_of_injOn (e2 L R) (fun a ha => by simpa [hs2] using ha) i2.injOn
  have hsub : (univ.filter (fun x : Plq L ⊕ Plq M => ¬ Disjoint (lkX R x) s))
      ⊆ (univ.filter (fun p : Plq L => ¬ Disjoint (lkp p) s1)).image inl
        ∪ (univ.filter (fun q : Plq M => ¬ Disjoint (lkp q) s2)).image inr := by
    intro x hx
    obtain ⟨a, ha, has⟩ := not_disjoint_iff.mp (mem_filter.mp hx).2
    cases x with
    | inl p =>
      obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
      refine mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr ⟨l, hl, ?_⟩⟩))
      simpa [hs1] using has
    | inr q =>
      obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
      refine mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr ⟨l, hl, ?_⟩⟩))
      simpa [hs2] using has
  have t1 := (card_image_le (f := (inl : Plq L → Plq L ⊕ Plq M))).trans (card_touch s1)
  have t2 := (card_image_le (f := (inr : Plq M → Plq L ⊕ Plq M))).trans (card_touch s2)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  omega

theorem card_lkX (x : Plq L ⊕ Plq M) : (lkX R x).card ≤ 4 := by
  cases x with
  | inl p => exact card_image_le.trans (card_lkp p)
  | inr q => exact card_image_le.trans (card_lkp q)

open Classical in
theorem degX (hL : 2 * (R + 2) ≤ L + 1) (a : Option (Plq L ⊕ Plq M)) :
    (@Finset.filter (Option (Plq L ⊕ Plq M)) (CL.adjR (lkX R) (A0 L M) a) (Classical.decPred _) univ).card ≤ 2100 := by
  cases a with
  | none =>
    have : (univ.filter (CL.adjR (lkX R) (A0 L M) none))
        ⊆ (univ.filter (fun x : Plq L ⊕ Plq M => ¬ Disjoint (lkX R x) (A0 L M))).image some := by
      intro b hb
      have hb' := (mem_filter.mp hb).2
      cases b with
      | none => exact hb'.elim
      | some q => exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hb'⟩, rfl⟩
    refine (card_le_card this).trans (card_image_le.trans ((touchX hL _).trans ?_))
    have h1 : (A0 L M).card ≤ 64 := card_image_le.trans (card_At _)
    omega
  | some p =>
    have : (univ.filter (CL.adjR (lkX R) (A0 L M) (some p)))
        ⊆ insert none ((univ.filter (fun x : Plq L ⊕ Plq M => ¬ Disjoint (lkX R x) (lkX R p))).image some) := by
      intro b hb
      have hb' := (mem_filter.mp hb).2
      cases b with
      | none => exact mem_insert_self _ _
      | some q =>
        exact mem_insert_of_mem (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, fun d => hb' d.symm⟩, rfl⟩)
    refine (card_le_card this).trans ((card_insert_le _ _).trans ?_)
    have h1 := (card_image_le (f := some)).trans (touchX hL (lkX R p))
    have h2 := card_lkX (R := R) p
    omega

variable (L M) in
def B1 : Finset (Plq L ⊕ Plq M) := (Bs L).image inl
variable (L M R) in
def B2 : Finset (Plq L ⊕ Plq M) := (Bs M).image (sg L R)

variable (R) in
noncomputable def k1 (β : ℝ) (x : Plq L ⊕ Plq M) (ω : Link L ⊕ Link M → SU N) : ℝ :=
  if x ∈ B1 L M then gX R β x ω else 0
variable (R) in
noncomputable def k2 (β : ℝ) (x : Plq L ⊕ Plq M) (ω : Link L ⊕ Link M → SU N) : ℝ :=
  if x ∈ B2 L M R then gX R β x ω else 0

theorem wt1 (β : ℝ) (ω : Link L ⊕ Link M → SU N) :
    CL.wt (k1 R β) (B1 L M ∪ B2 L M R) ω = CL.wt (CL.T.hw β) (Bs L) (ω ∘ inl) := by
  unfold CL.wt
  rw [← prod_subset (subset_union_left (s₁ := B1 L M) (s₂ := B2 L M R))
    (fun x _ hx => by simp [k1, hx]), B1, prod_image inl_injective.injOn]
  refine prod_congr rfl (fun p hp => ?_)
  have : (inl p : Plq L ⊕ Plq M) ∈ B1 L M := mem_image_of_mem _ hp
  simp only [k1, if_pos this]
  rfl

theorem wt2 (hL : 2 * (R + 2) ≤ L + 1) (hM : 2 * (R + 2) ≤ M + 1) (β : ℝ) (ω : Link L ⊕ Link M → SU N) :
    CL.wt (k2 R β) (B1 L M ∪ B2 L M R) ω = CL.wt (CL.T.hw β) (Bs M) (ω ∘ e2 L R) := by
  unfold CL.wt
  rw [← prod_subset (subset_union_right (s₁ := B1 L M) (s₂ := B2 L M R))
    (fun x _ hx => by simp [k2, hx]), B2, prod_image (sg_inj hL).injOn]
  refine prod_congr rfl (fun q hq => ?_)
  have : sg L R q ∈ B2 L M R := mem_image_of_mem _ hq
  simp only [k2, if_pos this, gX_sg hL hM]

/-- a plaquette on which the two systems differ is far from the origin -/
theorem bad_far (hL : 2 * (R + 2) ≤ L + 1) (hM : 2 * (R + 2) ≤ M + 1) (β : ℝ) (x : Plq L ⊕ Plq M)
    (h : k1 (N := N) R β x ≠ k2 R β x) : R + 1 ≤ bx x := by
  by_contra hc
  have hc' : bx x ≤ R := by omega
  apply h
  have key : x ∈ B1 L M ↔ x ∈ B2 L M R := by
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      have hp' : d0 p.1 ≤ R := hc'
      have hp1 : d0 p.1 ≤ R + 1 := hp'.trans (Nat.le_succ _)
      refine mem_image.mpr ⟨(tr p.1, p.2), ?_, ?_⟩
      · simpa [Bs] using hp
      · have : d0 (tr p.1 : Site M) ≤ R := by rw [d0_tr hM hp1]; exact hp'
        unfold sg
        rw [if_pos this]
        simp only [tr_tr hM hp1, Prod.mk.eta]
    · intro hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      unfold sg at hc' ⊢
      split
      · refine mem_image_of_mem _ ?_
        simpa [Bs] using hq
      · rename_i hn
        rw [if_neg hn] at hc'
        exact absurd hc' hn
  funext ω
  simp only [k1, k2, key]

theorem chain_far [MeasurableSpace (SU N)] (hL : 2 * (R + 2) ≤ L + 1) (hM : 2 * (R + 2) ≤ M + 1) (β : ℝ) :
    ∀ C ∈ CL.Bad (lkX R) (A0 L M) (k1 (N := N) R β) (k2 R β) (B1 L M ∪ B2 L M R), (R + 2) / 2 ≤ C.card := by
  intro C hC
  classical
  rw [CL.mem_Bad] at hC
  obtain ⟨-, hfix, x, hx, hne⟩ := hC
  set φ : Option (Plq L ⊕ Plq M) → ℕ := fun a => match a with
    | none => 0
    | some y => (bx y + 1) / 2 with hφ
  have hstep : ∀ a b, CL.adjR (lkX R) (A0 L M) a b → φ b ≤ φ a + 1 := by
    rintro (_ | p) (_ | q) h
    · exact h.elim
    · obtain ⟨a, haq, haA⟩ := not_disjoint_iff.mp h
      have h1 := (near hL q a haq).1
      have h2 := lb_A0 a haA
      simp only [hφ]; omega
    · simp only [hφ]; omega
    · obtain ⟨a, hap, haq⟩ := not_disjoint_iff.mp h
      have h1 := (near hL q a haq).1
      have h2 := (near hL p a hap).2
      simp only [hφ]; omega
  have a := CL.le_card_of_height (lkX R) (A0 L M) φ rfl hstep C hfix x hx
  have b := bad_far hL hM β x hne
  simp only [hφ] at a
  omega

theorem dens_glue (hL : 2 * (R + 2) ≤ L + 1) (hM : 2 * (R + 2) ≤ M + 1) (ω : Link L ⊕ Link M → SU N) :
    plaqDensity (ω ∘ inl) (0 : Site L) = plaqDensity (ω ∘ e2 L R) (0 : Site M) := by
  unfold plaqDensity
  refine sum_congr rfl (fun μ _ => sum_congr rfl (fun ν _ => ?_))
  have h0 : d0 (0 : Site M) ≤ R := by simp [d0, dist_self']
  rw [← plaq_box hL hM h0, tr_zero]

/-- **the finite-volume estimate**: two large tori give nearly the same plaquette energy -/
theorem close [MeasurableSpace (SU N)] [BorelSpace (SU N)] (μG : Measure (SU N)) [IsProbabilityMeasure μG]
    (hN : 0 < N) (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β < 1 / 134217728)
    (hL : 2 * (R + 2) ≤ L + 1) (hM : 2 * (R + 2) ≤ M + 1) :
    |wilsonExp L μG β (fun U => plaqDensity U 0) - wilsonExp M μG β (fun U => plaqDensity U 0)|
      ≤ 128 * (1 / 2) ^ ((R + 2) / 2) := by
  set ε : ℝ := Real.exp (2 * β) - 1 with hε
  set κ : ℝ := (1 + ε) ^ 2 - 1 with hκ
  have hε0 : 0 ≤ ε := by rw [hε]; linarith [Real.one_le_exp (show 0 ≤ 2 * β by linarith)]
  have hκe : κ = Real.exp (4 * β) - 1 := by
    rw [hκ, hε]
    have : (1 + (Real.exp (2 * β) - 1)) = Real.exp (2 * β) := by ring
    rw [this, sq, ← Real.exp_add]; ring_nf
  have hκ0 : 0 ≤ κ := by
    rw [hκe]; linarith [Real.one_le_exp (show 0 ≤ 4 * β by linarith)]
  have hκ1 : κ ≤ 8 * β := by
    rw [hκe]
    have h4 : |4 * β| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have := Real.abs_exp_sub_one_le h4
    rw [abs_of_nonneg (show 0 ≤ 4 * β by linarith)] at this
    exact (le_abs_self _).trans (this.trans (by linarith))
  have hq : ((2100:ℕ):ℝ) ^ 2 * κ ≤ 1 / 2 := by
    push_cast
    nlinarith
  have g0 : ∀ (x : Plq L ⊕ Plq M) (ω : Link L ⊕ Link M → SU N), 0 ≤ gX R β x ω ∧ gX R β x ω ≤ ε := by
    have key : ∀ {K : ℕ} (p : Plq K) (U : Cfg N K), 0 ≤ CL.T.hw β p U ∧ CL.T.hw β p U ≤ ε := by
      intro K p U
      have h := CL.T.act_bounds hN p U
      have a := Real.one_le_exp (mul_nonneg hβ0 (show 0 ≤ 2 - CL.T.act p U by linarith [h.2]))
      have b : Real.exp (β * (2 - CL.T.act p U)) ≤ Real.exp (2 * β) := Real.exp_le_exp.mpr (by nlinarith [h.1])
      unfold CL.T.hw; rw [hε]; exact ⟨by linarith, by linarith⟩
    intro x ω
    cases x with
    | inl p => exact key p _
    | inr q => exact key q _
  have gm : ∀ x : Plq L ⊕ Plq M, Measurable (gX (N := N) R β x) := by
    have key : ∀ {K : ℕ} (p : Plq K) (e : Link K → Link L ⊕ Link M),
        Measurable (fun ω : Link L ⊕ Link M → SU N => CL.T.hw β p (ω ∘ e)) := by
      intro K p e
      have hc : Continuous (CL.T.hw (N := N) β p) :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (CL.T.act_cont p)))).sub continuous_const
      exact hc.measurable.comp (measurable_pi_lambda _ (fun k => measurable_pi_apply (e k)))
    intro x
    cases x with
    | inl p => exact key p inl
    | inr q => exact key q (e2 L R)
  have m1 : ∀ x : Plq L ⊕ Plq M, Measurable (k1 (N := N) R β x) := by
    intro x; unfold k1; split
    · exact gm x
    · exact measurable_const
  have m2 : ∀ x : Plq L ⊕ Plq M, Measurable (k2 (N := N) R β x) := by
    intro x; unfold k2; split
    · exact gm x
    · exact measurable_const
  have a0 : ∀ (x : Plq L ⊕ Plq M) (ω : Link L ⊕ Link M → SU N), 0 ≤ k1 R β x ω := by
    intro x ω; unfold k1; split
    · exact (g0 x ω).1
    · exact le_refl _
  have b0 : ∀ (x : Plq L ⊕ Plq M) (ω : Link L ⊕ Link M → SU N), 0 ≤ k2 R β x ω := by
    intro x ω; unfold k2; split
    · exact (g0 x ω).1
    · exact le_refl _
  have a1 : ∀ (x : Plq L ⊕ Plq M) (ω : Link L ⊕ Link M → SU N), k1 R β x ω ≤ ε := by
    intro x ω; unfold k1; split
    · exact (g0 x ω).2
    · exact hε0
  have b1 : ∀ (x : Plq L ⊕ Plq M) (ω : Link L ⊕ Link M → SU N), k2 R β x ω ≤ ε := by
    intro x ω; unfold k2; split
    · exact (g0 x ω).2
    · exact hε0
  have l1 : ∀ (x : Plq L ⊕ Plq M) (ω ω' : Link L ⊕ Link M → SU N), (∀ i ∈ lkX R x, ω i = ω' i) →
      k1 R β x ω = k1 R β x ω' := by
    intro x ω ω' h; unfold k1; split
    · exact gX_local β x ω ω' h
    · rfl
  have l2 : ∀ (x : Plq L ⊕ Plq M) (ω ω' : Link L ⊕ Link M → SU N), (∀ i ∈ lkX R x, ω i = ω' i) →
      k2 R β x ω = k2 R β x ω' := by
    intro x ω ω' h; unfold k2; split
    · exact gX_local β x ω ω' h
    · rfl
  set F : (Link L ⊕ Link M → SU N) → ℝ := fun ω => plaqDensity (ω ∘ inl) (0 : Site L) / 32 with hF
  have hFm : Measurable F :=
    ((CL.T.dens_meas (0 : Site L)).comp (measurable_pi_lambda _ (fun k => measurable_pi_apply (inl k)))).div_const _
  have hF1 : ∀ ω, |F ω| ≤ 1 := fun ω => by
    simp only [hF, abs_div]; rw [abs_of_pos (show (0:ℝ) < 32 by norm_num), div_le_one (by norm_num)]
    exact CL.T.dens_bound hN _ _
  have hFl : ∀ ω ω' : Link L ⊕ Link M → SU N, (∀ i ∈ A0 L M, ω i = ω' i) → F ω = F ω' := by
    intro ω ω' h
    simp only [hF]
    rw [CL.T.dens_local (0 : Site L) (ω ∘ inl) (ω' ∘ inl) (fun l hl => h _ (mem_image_of_mem _ hl))]
  have key := CL.diff_le (fun _ : Link L ⊕ Link M => μG) (lkX R) (A0 L M) (k1 R β) (k2 R β) (B1 L M ∪ B2 L M R)
    ε m1 m2 a0 b0 a1 b1 l1 l2 F hFm hF1 hFl
  have hsum := CL.sum_few (lkX R) (A0 L M) (CL.Bad (lkX R) (A0 L M) (k1 (N := N) R β) (k2 R β) (B1 L M ∪ B2 L M R))
    (fun C hC => ((CL.mem_Bad _ _ _ _ _).mp hC).2.1)
    2100 (degX hL) κ hκ0 hq ((R + 2) / 2) (chain_far hL hM β)
  have z1 := CL.wt_int_ge_one (fun _ : Link L ⊕ Link M => μG) (B1 L M ∪ B2 L M R) (k1 R β) ε m1 a0 a1
  have z2 := CL.wt_int_ge_one (fun _ : Link L ⊕ Link M => μG) (B1 L M ∪ B2 L M R) (k2 R β) ε m2 b0 b1
  have wm : ∀ {K : ℕ}, Measurable (CL.wt (CL.T.hw (N := N) β) (CL.T.Bs K)) := by
    intro K
    have hc : Continuous (CL.wt (CL.T.hw (N := N) β) (CL.T.Bs K)) := by
      unfold CL.wt
      refine continuous_finsetProd _ (fun p _ => continuous_const.add ?_)
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (CL.T.act_cont p)))).sub continuous_const
    exact hc.measurable
  have dm : ∀ {K : ℕ}, Measurable (fun U : Cfg N K => plaqDensity U 0 / 32 * CL.wt (CL.T.hw β) (CL.T.Bs K) U) :=
    fun {K} => ((CL.T.dens_meas (0 : Site K)).div_const _).mul wm
  have i2 := e2_inj (M := M) (R := R) hL
  have Z1e : ∫ ω, CL.wt (k1 R β) (B1 L M ∪ B2 L M R) ω ∂(Measure.pi fun _ : Link L ⊕ Link M => μG)
      = ∫ U, CL.wt (CL.T.hw β) (CL.T.Bs L) U ∂(Measure.pi fun _ : Link L => μG) := by
    simp_rw [wt1]
    exact CL.integral_comp_inj μG _ inl_injective _ wm
  have Z2e : ∫ ω, CL.wt (k2 R β) (B1 L M ∪ B2 L M R) ω ∂(Measure.pi fun _ : Link L ⊕ Link M => μG)
      = ∫ U, CL.wt (CL.T.hw β) (CL.T.Bs M) U ∂(Measure.pi fun _ : Link M => μG) := by
    simp_rw [wt2 hL hM]
    exact CL.integral_comp_inj μG _ i2 _ wm
  have I1e : ∫ ω, F ω * CL.wt (k1 R β) (B1 L M ∪ B2 L M R) ω ∂(Measure.pi fun _ : Link L ⊕ Link M => μG)
      = ∫ U, plaqDensity U 0 / 32 * CL.wt (CL.T.hw β) (CL.T.Bs L) U ∂(Measure.pi fun _ : Link L => μG) := by
    simp_rw [wt1]
    exact CL.integral_comp_inj μG _ inl_injective _ dm
  have I2e : ∫ ω, F ω * CL.wt (k2 R β) (B1 L M ∪ B2 L M R) ω ∂(Measure.pi fun _ : Link L ⊕ Link M => μG)
      = ∫ U, plaqDensity U 0 / 32 * CL.wt (CL.T.hw β) (CL.T.Bs M) U ∂(Measure.pi fun _ : Link M => μG) := by
    have : ∀ ω : Link L ⊕ Link M → SU N, F ω = plaqDensity (ω ∘ e2 L R) (0 : Site M) / 32 := fun ω => by
      simp only [hF]; rw [dens_glue hL hM]
    simp_rw [wt2 hL hM, this]
    exact CL.integral_comp_inj μG _ i2 _ dm
  have ex : ∀ K : ℕ, wilsonExp K μG β (fun U => plaqDensity U 0)
      = 32 * ((∫ U, plaqDensity U 0 / 32 * CL.wt (CL.T.hw β) (CL.T.Bs K) U ∂(Measure.pi fun _ : Link K => μG))
        / (∫ U, CL.wt (CL.T.hw β) (CL.T.Bs K) U ∂(Measure.pi fun _ : Link K => μG))) := by
    intro K
    have : ∫ U, plaqDensity U 0 * CL.wt (CL.T.hw β) (CL.T.Bs K) U ∂(Measure.pi fun _ : Link K => μG)
        = 32 * ∫ U, plaqDensity U 0 / 32 * CL.wt (CL.T.hw β) (CL.T.Bs K) U ∂(Measure.pi fun _ : Link K => μG) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun U => by ring))
    rw [CL.T.wilsonExp_eq μG β (fun U => plaqDensity U (0 : Site K)), this, mul_div_assoc]
  rw [ex L, ex M, ← I1e, ← I2e, ← Z1e, ← Z2e]
  set Z1 := ∫ ω, CL.wt (k1 R β) (B1 L M ∪ B2 L M R) ω ∂(Measure.pi fun _ : Link L ⊕ Link M => μG)
  set Z2 := ∫ ω, CL.wt (k2 R β) (B1 L M ∪ B2 L M R) ω ∂(Measure.pi fun _ : Link L ⊕ Link M => μG)
  set I1 := ∫ ω, F ω * CL.wt (k1 R β) (B1 L M ∪ B2 L M R) ω ∂(Measure.pi fun _ : Link L ⊕ Link M => μG)
  set I2 := ∫ ω, F ω * CL.wt (k2 R β) (B1 L M ∪ B2 L M R) ω ∂(Measure.pi fun _ : Link L ⊕ Link M => μG)
  have p1 : 0 < Z1 := by linarith
  have p2 : 0 < Z2 := by linarith
  have e : 32 * (I1 / Z1) - 32 * (I2 / Z2) = 32 * ((Z2 * I1 - Z1 * I2) / (Z1 * Z2)) := by
    have := p1.ne'
    have := p2.ne'
    field_simp
  rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 32 by norm_num), abs_div, abs_of_pos (mul_pos p1 p2)]
  have hqn : (((2100:ℕ):ℝ) ^ 2 * κ) ^ ((R + 2) / 2) ≤ (1 / 2) ^ ((R + 2) / 2) :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hκ0) hq _
  have hs := hsum.trans (mul_le_mul_of_nonneg_left hqn zero_le_two)
  have : |Z2 * I1 - Z1 * I2| / (Z1 * Z2) ≤ 4 * (1 / 2) ^ ((R + 2) / 2) := by
    rw [div_le_iff₀ (mul_pos p1 p2)]
    refine key.trans ?_
    calc 2 * Z1 * Z2 * ∑ C ∈ CL.Bad (lkX R) (A0 L M) (k1 (N := N) R β) (k2 R β) (B1 L M ∪ B2 L M R), κ ^ C.card
        ≤ 2 * Z1 * Z2 * (2 * (1 / 2) ^ ((R + 2) / 2)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 4 * (1 / 2) ^ ((R + 2) / 2) * (Z1 * Z2) := by ring
  calc 32 * (|Z2 * I1 - Z1 * I2| / (Z1 * Z2)) ≤ 32 * (4 * (1 / 2) ^ ((R + 2) / 2)) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ = 128 * (1 / 2) ^ ((R + 2) / 2) := by ring

end CL.G

open YangMills Filter Topology in
set_option maxHeartbeats 800000 in
theorem solution
    (N : ℕ) (hN : 2 ≤ N) [MeasurableSpace (SU N)] [BorelSpace (SU N)]
    (μG : Measure (SU N)) [IsProbabilityMeasure μG] [μG.IsMulLeftInvariant]
    [μG.IsMulRightInvariant] :
    ∃ β₀ > 0, ∀ β : ℝ, 0 ≤ β → β < β₀ →
      ∃ P : ℝ, Tendsto (fun L : ℕ => wilsonExp L μG β fun U => plaqDensity U (0 : Site L))
        atTop (𝓝 P) := by
  refine ⟨1 / 134217728, by norm_num, fun β hβ0 hβ => ?_⟩
  have hN0 : 0 < N := by omega
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr (fun δ hδ => ?_))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 128 by positivity) (show (1:ℝ) / 2 < 1 by norm_num)
  refine ⟨4 * k + 4, fun L hL M hM => ?_⟩
  have h := CL.G.close (L := L) (M := M) (R := 2 * k) μG hN0 β hβ0 hβ (by omega) (by omega)
  have e : (2 * k + 2) / 2 = k + 1 := by omega
  rw [e] at h
  rw [Real.dist_eq]
  have hk1 : ((1:ℝ) / 2) ^ (k + 1) ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  calc _ ≤ 128 * (1 / 2) ^ (k + 1) := h
    _ < δ := by linarith

