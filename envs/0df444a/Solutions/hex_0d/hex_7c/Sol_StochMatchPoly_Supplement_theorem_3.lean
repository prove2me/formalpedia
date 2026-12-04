-- Prove2me | solution 1 for StochMatchPoly.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:15:31.915546+00:00
-- url     : https://prove2.me/submissions/fc352694-1561-4316-8fea-08d62f2b6195

import Mathlib
import Definitions.hex_5d.hex_48.Def_StochMatchPoly_mu
import Definitions.hex_19.hex_bc.Def_StochMatchPoly_edgeLaw

section
open Classical

namespace StochMatchPoly

namespace Dev.Supp

section Law
variable {α : Type*} [DecidableEq α]

/-- Expectation under independent survival, on an arbitrary index type. -/
noncomputable def ex (q : α → ℝ) (E : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ E.powerset, (∏ e ∈ E, if e ∈ S then q e else 1 - q e) * f S

theorem ex_empty (q : α → ℝ) (f : Finset α → ℝ) : ex q ∅ f = f ∅ := by
  simp [ex]

theorem ex_insert (q : α → ℝ) (E : Finset α) (a : α) (ha : a ∉ E) (f : Finset α → ℝ) :
    ex q (insert a E) f = q a * ex q E (fun S => f (insert a S)) + (1 - q a) * ex q E f := by
  unfold ex
  rw [Finset.sum_powerset_insert ha, add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self _ _)]
    have : ∏ e ∈ E, (if e ∈ insert a S then q e else 1 - q e)
        = ∏ e ∈ E, if e ∈ S then q e else 1 - q e := by
      refine Finset.prod_congr rfl fun e he => ?_
      have : e ≠ a := fun h => ha (h ▸ he)
      simp [this]
    rw [this]; ring
  · refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
    rw [Finset.prod_insert ha, if_neg haS]
    ring

theorem ex_congr (q : α → ℝ) (E : Finset α) {f g : Finset α → ℝ} (h : ∀ S ⊆ E, f S = g S) :
    ex q E f = ex q E g :=
  Finset.sum_congr rfl fun S hS => by rw [h S (Finset.mem_powerset.mp hS)]

theorem ex_add (q : α → ℝ) (E : Finset α) (f g : Finset α → ℝ) :
    ex q E (fun S => f S + g S) = ex q E f + ex q E g := by
  simp only [ex, mul_add, Finset.sum_add_distrib]

theorem ex_sub (q : α → ℝ) (E : Finset α) (f g : Finset α → ℝ) :
    ex q E (fun S => f S - g S) = ex q E f - ex q E g := by
  simp only [ex, mul_sub, Finset.sum_sub_distrib]

theorem ex_const_mul (q : α → ℝ) (E : Finset α) (c : ℝ) (f : Finset α → ℝ) :
    ex q E (fun S => c * f S) = c * ex q E f := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ex_sum {ι : Type*} (q : α → ℝ) (E : Finset α) (J : Finset ι) (f : ι → Finset α → ℝ) :
    ex q E (fun S => ∑ i ∈ J, f i S) = ∑ i ∈ J, ex q E (f i) := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_comm

theorem ex_const (q : α → ℝ) (E : Finset α) (c : ℝ) : ex q E (fun _ => c) = c := by
  induction E using Finset.induction with
  | empty => simp [ex_empty]
  | insert a E ha ih => rw [ex_insert q E a ha, ih]; ring

theorem ex_mono (q : α → ℝ) (E : Finset α) (hq : ∀ e ∈ E, 0 ≤ q e ∧ q e ≤ 1)
    {f g : Finset α → ℝ} (h : ∀ S ⊆ E, f S ≤ g S) : ex q E f ≤ ex q E g := by
  refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS))
    (Finset.prod_nonneg fun e he => ?_)
  have := hq e he
  split_ifs <;> linarith

theorem ex_union (q : α → ℝ) (A B : Finset α) (h : Disjoint A B) (f : Finset α → ℝ) :
    ex q (A ∪ B) f = ex q A (fun S => ex q B (fun T => f (S ∪ T))) := by
  induction B using Finset.induction generalizing f with
  | empty => simp [ex_empty]
  | insert a B ha ih =>
    rw [Finset.disjoint_insert_right] at h
    have haAB : a ∉ A ∪ B := by simp [h.1, ha]
    rw [Finset.union_insert, ex_insert q _ a haAB, ih h.2, ih h.2, ← ex_const_mul,
      ← ex_const_mul, ← ex_add]
    refine ex_congr q A fun S _ => ?_
    rw [ex_insert q B a ha]
    simp only [Finset.union_insert]

theorem ex_restrict (q : α → ℝ) (A E : Finset α) (h : A ⊆ E) (f : Finset α → ℝ)
    (hf : ∀ S, f S = f (S ∩ A)) : ex q E f = ex q A f := by
  have e : E = A ∪ (E \ A) := (Finset.union_sdiff_of_subset h).symm
  conv_lhs => rw [e]
  rw [ex_union q _ _ Finset.disjoint_sdiff]
  refine ex_congr q A fun S hS => ?_
  rw [← ex_const q (E \ A) (f S)]
  refine ex_congr q _ fun T hT => ?_
  rw [hf, hf S]
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact absurd h2 (Finset.mem_sdiff.mp (hT h1)).2
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl h1, h2⟩

/-- Independence of functions of two disjoint sets of coordinates. -/
theorem ex_mul (q : α → ℝ) (E A B : Finset α) (hA : A ⊆ E) (hB : B ⊆ E) (h : Disjoint A B)
    (f g : Finset α → ℝ) (hf : ∀ S, f S = f (S ∩ A)) (hg : ∀ S, g S = g (S ∩ B)) :
    ex q E (fun S => f S * g S) = ex q E f * ex q E g := by
  have key : ∀ S ⊆ A, ∀ T ⊆ B, f (S ∪ T) = f S ∧ g (S ∪ T) = g T := by
    intro S hS T hT
    have e1 : (S ∪ T) ∩ A = S ∩ A := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd (hT h1) (Finset.disjoint_left.mp h h2)
      · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
    have e2 : (S ∪ T) ∩ B = T ∩ B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h2 (Finset.disjoint_left.mp h (hS h1))
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
    exact ⟨by rw [hf, e1, ← hf], by rw [hg, e2, ← hg]⟩
  have hAB : A ∪ B ⊆ E := Finset.union_subset hA hB
  rw [ex_restrict q (A ∪ B) E hAB (fun S => f S * g S) (fun S => by
      have e1 : f S = f (S ∩ (A ∪ B)) := by
        rw [hf, hf (S ∩ (A ∪ B)), Finset.inter_assoc, Finset.union_inter_cancel_left]
      have e2 : g S = g (S ∩ (A ∪ B)) := by
        rw [hg, hg (S ∩ (A ∪ B)), Finset.inter_assoc, Finset.union_inter_cancel_right]
      rw [← e1, ← e2]),
    ex_restrict q A E hA f hf, ex_restrict q B E hB g hg, ex_union q A B h]
  rw [mul_comm, ← ex_const_mul]
  refine ex_congr q A fun S hS => ?_
  rw [mul_comm, ← ex_const_mul]
  refine ex_congr q B fun T hT => ?_
  rw [(key S hS T hT).1, (key S hS T hT).2]

theorem ex_prod {ι : Type*} (q : α → ℝ) (E : Finset α) (J : Finset ι) (A : ι → Finset α)
    (hA : ∀ i ∈ J, A i ⊆ E) (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i) (A j))
    (f : ι → Finset α → ℝ) (hf : ∀ i ∈ J, ∀ S, f i S = f i (S ∩ A i)) :
    ex q E (fun S => ∏ i ∈ J, f i S) = ∏ i ∈ J, ex q E (f i) := by
  induction J using Finset.induction with
  | empty => simp [ex_const]
  | insert a J ha ih =>
    have h1 : a ∈ insert a J := Finset.mem_insert_self _ _
    have h2 : ∀ i ∈ J, i ∈ insert a J := fun i hi => Finset.mem_insert_of_mem hi
    simp only [Finset.prod_insert ha]
    rw [ex_mul q E (A a) (J.biUnion A) (hA a h1)
      (Finset.biUnion_subset.mpr fun i hi => hA i (h2 i hi))
      ((Finset.disjoint_biUnion_right _ _ _).mpr fun i hi =>
        hd a h1 i (h2 i hi) fun e => ha (e ▸ hi))
      (f a) (fun S => ∏ i ∈ J, f i S) (hf a h1) (fun S => by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [hf i (h2 i hi), hf i (h2 i hi) (S ∩ J.biUnion A), Finset.inter_assoc,
          Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem A hi)]),
      ih (fun i hi => hA i (h2 i hi)) (fun i hi j hj => hd i (h2 i hi) j (h2 j hj))
        (fun i hi => hf i (h2 i hi))]

theorem ex_mem (q : α → ℝ) (E : Finset α) (a : α) (ha : a ∈ E) :
    ex q E (fun S => if a ∈ S then (1 : ℝ) else 0) = q a := by
  rw [ex_restrict q {a} E (by simpa using ha) _ (fun S => by simp)]
  have : ({a} : Finset α) = insert a ∅ := rfl
  rw [this, ex_insert q ∅ a (Finset.notMem_empty _)]
  simp [ex_empty]

/-- Probability that all coordinates of `A` are absent. -/
theorem ex_absent (q : α → ℝ) (E A : Finset α) (h : A ⊆ E)
    [∀ S : Finset α, Decidable (∀ a ∈ A, a ∉ S)] :
    ex q E (fun S => if ∀ a ∈ A, a ∉ S then (1 : ℝ) else 0) = ∏ a ∈ A, (1 - q a) := by
  have e : ∀ S : Finset α, (if ∀ a ∈ A, a ∉ S then (1 : ℝ) else 0)
      = ∏ a ∈ A, (1 - if a ∈ S then (1 : ℝ) else 0) := by
    intro S
    split_ifs with h1
    · exact (Finset.prod_eq_one fun a ha => by simp [h1 a ha]).symm
    · push Not at h1
      obtain ⟨a, ha, haS⟩ := h1
      exact (Finset.prod_eq_zero ha (by simp [haS])).symm
  simp only [e]
  rw [ex_prod q E A (fun a => {a}) (fun a ha => by simpa using h ha)
    (fun i _ j _ hij => by simpa using hij)
    (fun a S => 1 - if a ∈ S then (1 : ℝ) else 0) (fun a _ S => by simp)]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [ex_sub, ex_const, ex_mem q E a (h ha)]

theorem ex_map {β : Type*} [DecidableEq β] (q : β → ℝ) (g : α ↪ β) (E : Finset α) (f : Finset β → ℝ) :
    ex q (E.map g) f = ex (fun a => q (g a)) E (fun S => f (S.map g)) := by
  induction E using Finset.induction generalizing f with
  | empty => simp [ex_empty]
  | insert a E ha ih =>
    have : g a ∉ E.map g := by simpa using ha
    rw [Finset.map_insert, ex_insert q _ _ this, ih, ih, ex_insert _ _ a ha]
    simp only [Finset.map_insert]

end Law

section Graph
variable (m k : ℕ)

/-- Edge indices: private edges and core edges. -/
abbrev Idx := ((Bool × Fin m) × Fin k) ⊕ (Fin m × Fin m)

variable {m k}

/-- The core vertex `v` has no surviving private edge. -/
def bad (T : Finset (Idx m k)) (v : Bool × Fin m) : Prop := ∀ j : Fin k, Sum.inl (v, j) ∉ T

noncomputable def bd (T : Finset (Idx m k)) (v : Bool × Fin m) : ℝ := if bad T v then 1 else 0

/-- The private edges of `v`. -/
def priv (v : Bool × Fin m) : Finset (Idx m k) := Finset.univ.image fun j => Sum.inl (v, j)

theorem mem_priv (v : Bool × Fin m) (x : Idx m k) : x ∈ priv v ↔ ∃ j, Sum.inl (v, j) = x := by
  simp [priv]

theorem bad_iff_priv (T : Finset (Idx m k)) (v : Bool × Fin m) :
    bad T v ↔ ∀ a ∈ priv (k := k) v, a ∉ T := by
  simp [bad, mem_priv]

theorem bad_inter (T A : Finset (Idx m k)) (v : Bool × Fin m) (h : priv v ⊆ A) :
    bad (T ∩ A) v ↔ bad T v := by
  unfold bad
  refine forall_congr' fun j => ?_
  have : Sum.inl (v, j) ∈ A := h ((mem_priv _ _).mpr ⟨j, rfl⟩)
  simp [this]

theorem ex_bd (p : ℝ) (v : Bool × Fin m) :
    ex (fun _ => p) (Finset.univ : Finset (Idx m k)) (fun T => bd T v) = (1 - p) ^ k := by
  have e : ∀ T : Finset (Idx m k), bd T v = if ∀ a ∈ priv (k := k) v, a ∉ T then (1 : ℝ) else 0 := by
    intro T
    unfold bd
    simp only [bad_iff_priv]
  simp only [e]
  rw [ex_absent _ _ _ (Finset.subset_univ _), Finset.prod_const]
  congr 1
  unfold priv
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_univ,
    Fintype.card_fin]

/-- The index of the core edge between `v` and `w` (on opposite sides). -/
def cidx (v w : Bool × Fin m) : Idx m k :=
  if v.1 = false then Sum.inr (v.2, w.2) else Sum.inr (w.2, v.2)

theorem cidx_not_priv (v w u : Bool × Fin m) : cidx (k := k) v w ∉ priv (k := k) u := by
  unfold cidx
  split_ifs <;> simp [mem_priv]

theorem cidx_inj (v w w' : Bool × Fin m) (h1 : w.1 ≠ v.1) (h2 : w'.1 ≠ v.1)
    (h : cidx (k := k) v w = cidx v w') : w = w' := by
  have hs : w.1 = w'.1 := by
    revert h1 h2; cases v.1 <;> cases w.1 <;> cases w'.1 <;> simp
  refine Prod.ext hs ?_
  unfold cidx at h
  split_ifs at h with hv
  · exact (Prod.ext_iff.mp (Sum.inr_injective h)).2
  · exact (Prod.ext_iff.mp (Sum.inr_injective h)).1

theorem priv_disj (v w : Bool × Fin m) (h : v ≠ w) : Disjoint (priv (k := k) v) (priv w) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨j, rfl⟩ := (mem_priv _ _).mp hx
  obtain ⟨j', e⟩ := (mem_priv _ _).mp hy
  exact h (Prod.ext_iff.mp (Sum.inl_injective e)).1.symm

/-- Probability that `v` is bad and has no surviving edge to a bad vertex among `N`. -/
theorem ex_isolated (p : ℝ) (v : Bool × Fin m) (N : Finset (Bool × Fin m))
    (hN : ∀ w ∈ N, w.1 ≠ v.1) :
    ex (fun _ => p) (Finset.univ : Finset (Idx m k))
      (fun T => bd T v * ∏ w ∈ N, (1 - (if cidx v w ∈ T then (1 : ℝ) else 0) * bd T w))
      = (1 - p) ^ k * (1 - p * (1 - p) ^ k) ^ N.card := by
  have hvN : v ∉ N := fun h => hN v h rfl
  have hne : ∀ w ∈ N, w ≠ v := fun w hw e => hvN (e ▸ hw)
  set A : Bool × Fin m → Finset (Idx m k) := fun w => insert (cidx v w) (priv w) with hA
  have hbd : ∀ (T B : Finset (Idx m k)) (u), priv u ⊆ B → bd (T ∩ B) u = bd T u := by
    intro T B u h
    unfold bd
    simp only [bad_inter T B u h]
  have hg : ∀ w ∈ N, ∀ T : Finset (Idx m k),
      (1 - (if cidx v w ∈ T then (1 : ℝ) else 0) * bd T w)
        = (1 - (if cidx v w ∈ T ∩ A w then (1 : ℝ) else 0) * bd (T ∩ A w) w) := by
    intro w _ T
    rw [hbd T (A w) w (Finset.subset_insert _ _)]
    have : cidx v w ∈ A w := Finset.mem_insert_self _ _
    simp only [Finset.mem_inter, this, and_true]
  have hdisj : Disjoint (priv (k := k) v) (N.biUnion A) := by
    rw [Finset.disjoint_biUnion_right]
    intro w hw
    rw [Finset.disjoint_insert_right]
    exact ⟨cidx_not_priv _ _ _, priv_disj v w (hne w hw).symm⟩
  rw [ex_mul _ _ (priv v) (N.biUnion A) (Finset.subset_univ _) (Finset.subset_univ _) hdisj
    (fun T => bd T v) _ (fun T => (hbd T _ v (Finset.Subset.refl _)).symm) (fun T => by
      refine Finset.prod_congr rfl fun w hw => ?_
      rw [hg w hw T, hg w hw (T ∩ N.biUnion A), Finset.inter_assoc,
        Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem A hw)]),
    ex_bd, ex_prod _ _ N A (fun _ _ => Finset.subset_univ _) (fun i hi j hj hij => by
      simp only [hA]
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨?_, cidx_not_priv _ _ _, priv_disj i j hij⟩
      rw [Finset.mem_insert, not_or]
      exact ⟨fun e => hij (cidx_inj v i j (hN i hi) (hN j hj) e), cidx_not_priv _ _ _⟩)
      _ hg]
  congr 1
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [ex_sub, ex_const, ex_mul _ _ {cidx v w} (priv w) (Finset.subset_univ _)
    (Finset.subset_univ _) (by simpa using cidx_not_priv _ _ _)
    (fun T => if cidx v w ∈ T then (1 : ℝ) else 0) (fun T => bd T w) (fun T => by simp)
    (fun T => (hbd T _ w (Finset.Subset.refl _)).symm), ex_mem _ _ _ (Finset.mem_univ _), ex_bd]

/-- Second moment of the difference of the numbers of bad vertices. -/
theorem ex_diff_sq (p : ℝ) :
    ex (fun _ => p) (Finset.univ : Finset (Idx m k))
      (fun T => (∑ i : Fin m, (bd T (false, i) - bd T (true, i))) ^ 2)
      = m * (2 * ((1 - p) ^ k * (1 - (1 - p) ^ k))) := by
  set q : Idx m k → ℝ := fun _ => p
  set X : Fin m → Finset (Idx m k) → ℝ := fun i T => bd T (false, i) - bd T (true, i) with hX
  set A : Fin m → Finset (Idx m k) := fun i => priv (false, i) ∪ priv (true, i) with hA
  have hbd : ∀ (T B : Finset (Idx m k)) (u), priv u ⊆ B → bd (T ∩ B) u = bd T u := by
    intro T B u h
    unfold bd
    simp only [bad_inter T B u h]
  have hXA : ∀ i T, X i T = X i (T ∩ A i) := by
    intro i T
    simp only [hX]
    rw [hbd T (A i) (false, i) Finset.subset_union_left,
      hbd T (A i) (true, i) Finset.subset_union_right]
  have hX0 : ∀ i, ex q Finset.univ (X i) = 0 := by
    intro i
    simp only [hX, q]
    rw [ex_sub, ex_bd, ex_bd, sub_self]
  have hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    simp only [hA, Finset.disjoint_union_left, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact priv_disj _ _ (by simp [hij])
  have hdiag : ∀ i, ex q Finset.univ (fun T => X i T * X i T)
      = 2 * ((1 - p) ^ k * (1 - (1 - p) ^ k)) := by
    intro i
    have e : ∀ T : Finset (Idx m k), X i T * X i T
        = bd T (false, i) + bd T (true, i) - 2 * (bd T (false, i) * bd T (true, i)) := by
      intro T
      simp only [hX, bd]
      split_ifs <;> norm_num
    simp only [e, q]
    rw [ex_sub, ex_add, ex_const_mul, ex_mul _ _ (priv (false, i)) (priv (true, i))
      (Finset.subset_univ _) (Finset.subset_univ _) (priv_disj _ _ (by simp))
      (fun T => bd T (false, i)) (fun T => bd T (true, i))
      (fun T => (hbd T _ _ (Finset.Subset.refl _)).symm)
      (fun T => (hbd T _ _ (Finset.Subset.refl _)).symm), ex_bd, ex_bd]
    ring
  have : ∀ T : Finset (Idx m k), (∑ i, X i T) ^ 2 = ∑ i, ∑ j, X i T * X j T := by
    intro T; rw [sq, Finset.sum_mul_sum]
  change ex q Finset.univ (fun T => (∑ i, X i T) ^ 2) = _
  simp only [this]
  rw [ex_sum]
  have : ∀ i : Fin m, ex q Finset.univ (fun T => ∑ j, X i T * X j T)
      = 2 * ((1 - p) ^ k * (1 - (1 - p) ^ k)) := by
    intro i
    rw [ex_sum, Finset.sum_eq_single i, hdiag]
    · intro j _ hj
      rw [ex_mul q _ (A i) (A j) (Finset.subset_univ _) (Finset.subset_univ _)
        (hAd i j hj.symm) (X i) (X j) (hXA i) (hXA j), hX0, zero_mul]
    · simp
  simp only [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Graph

section Match
variable {m k n : ℕ}

/-- The two endpoints of the edge with index `x`. -/
def ends (φ : (Bool × Fin m) × Option (Fin k) ≃ Fin n) : Idx m k → Sym2 (Fin n)
  | Sum.inl (v, j) => s(φ (v, none), φ (v, some j))
  | Sum.inr (i, j) => s(φ ((false, i), none), φ ((true, j), none))

theorem ends_inj (φ : (Bool × Fin m) × Option (Fin k) ≃ Fin n) : Function.Injective (ends φ) := by
  rintro (⟨v, j⟩ | ⟨i, j⟩) (⟨v', j'⟩ | ⟨i', j'⟩) h <;>
    simp only [ends, Sym2.eq_iff, φ.injective.eq_iff, Prod.mk.injEq, reduceCtorEq,
      and_false, false_and, or_false, Option.some.injEq] at h
  · obtain ⟨⟨rfl, _⟩, _, rfl⟩ := h
    rfl
  · simp at h
    rw [h.1, h.2]

theorem ends_nd (φ : (Bool × Fin m) × Option (Fin k) ≃ Fin n) (x : Idx m k) :
    ¬ (ends φ x).IsDiag := by
  rcases x with ⟨v, j⟩ | ⟨i, j⟩ <;> simp [ends, φ.injective.eq_iff]

theorem core_mem_ends (φ : (Bool × Fin m) × Option (Fin k) ≃ Fin n) (v u : Bool × Fin m)
    (j : Fin k) : φ (v, none) ∈ ends φ (Sum.inl (u, j)) ↔ v = u := by
  simp [ends, φ.injective.eq_iff]

theorem core_mem_cidx (φ : (Bool × Fin m) × Option (Fin k) ≃ Fin n) (v w : Bool × Fin m)
    (h : w.1 ≠ v.1) : φ (v, none) ∈ ends φ (cidx v w) ∧ φ (w, none) ∈ ends φ (cidx v w) := by
  obtain ⟨b, i⟩ := v
  obtain ⟨b', i'⟩ := w
  cases b <;> cases b' <;> simp at h <;> simp [cidx, ends]

/-- Upper bound for the matching number of `H ∩ T`. -/
theorem mu_upper (φ : (Bool × Fin m) × Option (Fin k) ≃ Fin n) (H : Finset (Sym2 (Fin n)))
    (T : Finset (Idx m k)) (N : Bool × Fin m → Finset (Bool × Fin m))
    (hN : ∀ v w, w ∈ N v ↔ w.1 ≠ v.1 ∧ ends φ (cidx v w) ∈ H) :
    (mu (H ∩ T.map ⟨ends φ, ends_inj φ⟩) : ℝ) ≤
      ∑ v, ((1 - bd T v) + (1 / 2) *
        (bd T v - bd T v * ∏ w ∈ N v, (1 - (if cidx v w ∈ T then (1 : ℝ) else 0) * bd T w))) := by
  set P : Bool × Fin m → ℝ :=
    fun v => ∏ w ∈ N v, (1 - (if cidx v w ∈ T then (1 : ℝ) else 0) * bd T w) with hP
  set W : Bool × Fin m → ℝ := fun v => (1 - bd T v) + (1 / 2) * (bd T v - bd T v * P v) with hW
  change _ ≤ ∑ v, W v
  have hbd : ∀ v, 0 ≤ bd T v ∧ bd T v ≤ 1 := by
    intro v; unfold bd; split_ifs <;> norm_num
  have hfac : ∀ v w, 0 ≤ 1 - (if cidx v w ∈ T then (1 : ℝ) else 0) * bd T w ∧
      1 - (if cidx v w ∈ T then (1 : ℝ) else 0) * bd T w ≤ 1 := by
    intro v w
    have := hbd w
    split_ifs <;> constructor <;> linarith
  have hP01 : ∀ v, 0 ≤ P v ∧ P v ≤ 1 := fun v =>
    ⟨Finset.prod_nonneg fun w _ => (hfac v w).1,
      Finset.prod_le_one (fun w _ => (hfac v w).1) fun w _ => (hfac v w).2⟩
  have hW0 : ∀ v, 0 ≤ W v := by
    intro v
    have h1 := hbd v
    have h2 := hP01 v
    have : bd T v * P v ≤ bd T v := mul_le_of_le_one_right h1.1 h2.2
    simp only [hW]
    linarith [h1.2]
  have hWgood : ∀ v, ¬ bad T v → W v = 1 := by
    intro v h
    simp [hW, bd, h]
  have hWbad : ∀ v w, bad T v → bad T w → w ∈ N v → cidx v w ∈ T → W v = 1 / 2 := by
    intro v w hv hw hwN hc
    have : P v = 0 := Finset.prod_eq_zero hwN (by simp [hc, bd, hw])
    simp [hW, this, bd, hv]
  have hmu : ∀ M ∈ (H ∩ T.map ⟨ends φ, ends_inj φ⟩).powerset.filter IsMatchingSet,
      (M.card : ℝ) ≤ ∑ v, W v := by
    intro M hM
    obtain ⟨hsub, hmatch⟩ := Finset.mem_filter.mp hM
    rw [Finset.mem_powerset] at hsub
    have h1 : ∀ e ∈ M, (1 : ℝ) ≤ ∑ v, if φ (v, none) ∈ e then W v else 0 := by
      intro e he
      obtain ⟨heH, heT⟩ := Finset.mem_inter.mp (hsub he)
      obtain ⟨x, hxT, hx⟩ := Finset.mem_map.mp heT
      change ends φ x = e at hx
      subst hx
      have hnn : ∀ v ∈ (Finset.univ : Finset (Bool × Fin m)),
          0 ≤ (if φ (v, none) ∈ ends φ x then W v else 0) := fun v _ => by
        split_ifs
        exacts [hW0 v, le_refl 0]
      have single : ∀ v, φ (v, none) ∈ ends φ x → W v = 1 →
          (1 : ℝ) ≤ ∑ v, if φ (v, none) ∈ ends φ x then W v else 0 := by
        intro v hv h
        have := Finset.single_le_sum hnn (Finset.mem_univ v)
        rwa [if_pos hv, h] at this
      rcases x with ⟨u, j⟩ | ⟨i, j⟩
      · refine single u ((core_mem_ends φ u u j).mpr rfl) (hWgood u fun h => h j hxT)
      · set v : Bool × Fin m := (false, i) with hv
        set w : Bool × Fin m := (true, j) with hw
        have e1 : (Sum.inr (i, j) : Idx m k) = cidx v w := by simp [cidx, hv, hw]
        have e2 : (Sum.inr (i, j) : Idx m k) = cidx w v := by simp [cidx, hv, hw]
        have hmv : φ (v, none) ∈ ends φ (Sum.inr (i, j) : Idx m k) := by simp [ends, hv]
        have hmw : φ (w, none) ∈ ends φ (Sum.inr (i, j) : Idx m k) := by simp [ends, hw]
        by_cases gv : bad T v
        swap
        · exact single v hmv (hWgood v gv)
        by_cases gw : bad T w
        swap
        · exact single w hmw (hWgood w gw)
        have a1 : W v = 1 / 2 := by
          refine hWbad v w gv gw ((hN v w).mpr ⟨by simp [hv, hw], ?_⟩) (e1 ▸ hxT)
          rw [← e1]; exact heH
        have a2 : W w = 1 / 2 := by
          refine hWbad w v gw gv ((hN w v).mpr ⟨by simp [hv, hw], ?_⟩) (e2 ▸ hxT)
          rw [← e2]; exact heH
        have hvw : v ≠ w := by simp [hv, hw]
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({v, w} : Finset _))
          fun z hz _ => hnn z hz
        rw [Finset.sum_pair hvw, if_pos hmv, if_pos hmw, a1, a2] at this
        linarith
    have h2 : ∀ v, ∑ e ∈ M, (if φ (v, none) ∈ e then W v else 0) ≤ W v := by
      intro v
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : (M.filter fun e => φ (v, none) ∈ e).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
        exact hmatch.2 a ha1 b hb1 _ ha2 hb2
      have : ((M.filter fun e => φ (v, none) ∈ e).card : ℝ) ≤ 1 := by exact_mod_cast this
      exact mul_le_of_le_one_left (hW0 v) this
    have := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm] at this
    exact this.trans (Finset.sum_le_sum fun v _ => h2 v)
  have hne : ((H ∩ T.map ⟨ends φ, ends_inj φ⟩).powerset.filter IsMatchingSet).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [IsMatchingSet]⟩⟩
  obtain ⟨M, hM, e⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  unfold mu
  rw [e]
  exact hmu M hM

/-- The bad event for the greedy matching: a large empty bipartite pair among core edges. -/
def Z (t : ℕ) (T : Finset (Idx m k)) : Prop :=
  ∃ A ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
    ∃ B ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
      ∀ i ∈ A, ∀ j ∈ B, (Sum.inr (i, j) : Idx m k) ∉ T

theorem mu_lower (φ : (Bool × Fin m) × Option (Fin k) ≃ Fin n) (T : Finset (Idx m k)) (t : ℕ) :
    2 * (m : ℝ) - ((∑ i, (bd T (false, i) + bd T (true, i))) +
        |∑ i : Fin m, (bd T (false, i) - bd T (true, i))|) / 2 - t
      - m * (if Z t T then 1 else 0) ≤ (mu (T.map ⟨ends φ, ends_inj φ⟩) : ℝ) := by
  set L : Finset (Fin m) := Finset.univ.filter fun i => bad T (false, i) with hL
  set R : Finset (Fin m) := Finset.univ.filter fun i => bad T (true, i) with hR
  have hbL : ∑ i, bd T (false, i) = (L.card : ℝ) := by
    unfold bd; rw [hL, Finset.sum_boole]
  have hbR : ∑ i, bd T (true, i) = (R.card : ℝ) := by
    unfold bd; rw [hR, Finset.sum_boole]
  -- maximum matching among bad core vertices
  let Good : Finset (Fin m × Fin m) → Prop := fun P =>
    (∀ x ∈ P, x.1 ∈ L ∧ x.2 ∈ R ∧ (Sum.inr x : Idx m k) ∈ T) ∧
      Set.InjOn Prod.fst (P : Set (Fin m × Fin m)) ∧ Set.InjOn Prod.snd (P : Set (Fin m × Fin m))
  obtain ⟨P, hP, hPmax⟩ := Finset.exists_max_image (Finset.univ.filter Good) Finset.card
    ⟨∅, by simp [Good]⟩
  obtain ⟨_, hPm, hP1, hP2⟩ := Finset.mem_filter.mp hP
  set A := L \ P.image Prod.fst with hA
  set B := R \ P.image Prod.snd with hB
  have hAc : A.card + P.card = L.card := by
    have h : P.image Prod.fst ⊆ L := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact (hPm x hx).1
    rw [hA, ← Finset.card_image_of_injOn hP1]
    exact Finset.card_sdiff_add_card_eq_card h
  have hBc : B.card + P.card = R.card := by
    have h : P.image Prod.snd ⊆ R := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact (hPm x hx).2.1
    rw [hB, ← Finset.card_image_of_injOn hP2]
    exact Finset.card_sdiff_add_card_eq_card h
  have hmax : ∀ i ∈ A, ∀ j ∈ B, (Sum.inr (i, j) : Idx m k) ∉ T := by
    intro i hi j hj hc
    obtain ⟨hiL, hi'⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hjR, hj'⟩ := Finset.mem_sdiff.mp hj
    have hni : (i, j) ∉ P := fun h => hi' (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    have hG : insert (i, j) P ∈ Finset.univ.filter Good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨hiL, hjR, hc⟩
        · exact hPm x hx
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hni)]
        refine ⟨hP1, ?_⟩
        rintro ⟨x, hx, e⟩
        exact hi' (Finset.mem_image.mpr ⟨x, hx, e⟩)
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hni)]
        refine ⟨hP2, ?_⟩
        rintro ⟨x, hx, e⟩
        exact hj' (Finset.mem_image.mpr ⟨x, hx, e⟩)
    have := hPmax _ hG
    rw [Finset.card_insert_of_notMem hni] at this
    omega
  have hLm : L.card ≤ m := by simpa using Finset.card_le_univ L
  have hRm : R.card ≤ m := by simpa using Finset.card_le_univ R
  have hlow : (min L.card R.card : ℝ) - t - m * (if Z t T then 1 else 0) ≤ P.card := by
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    split_ifs with hz
    · have : (min (L.card : ℝ) R.card) ≤ m := (min_le_left _ _).trans (by exact_mod_cast hLm)
      have : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      linarith
    · have : A.card < t ∨ B.card < t := by
        by_contra h
        push Not at h
        obtain ⟨A', hA', cA⟩ := Finset.exists_subset_card_eq h.1
        obtain ⟨B', hB', cB⟩ := Finset.exists_subset_card_eq h.2
        exact hz ⟨A', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, cA⟩,
          B', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, cB⟩,
          fun i hi j hj => hmax i (hA' hi) j (hB' hj)⟩
      have : min L.card R.card ≤ P.card + t := by omega
      have : (min (L.card : ℝ) R.card) ≤ P.card + t := by exact_mod_cast this
      linarith
  -- the matching of `T`
  set Gd : Finset (Bool × Fin m) := Finset.univ.filter fun v => ¬ bad T v with hGd
  have hpick : ∀ v : Gd, ∃ j : Fin k, (Sum.inl (v.1, j) : Idx m k) ∈ T := by
    intro v
    have := (Finset.mem_filter.mp v.2).2
    unfold bad at this
    push Not at this
    exact this
  choose g hg using hpick
  set I1 : Finset (Idx m k) := Gd.attach.image fun v => Sum.inl (v.1, g v) with hI1
  set I2 : Finset (Idx m k) := P.image Sum.inr with hI2
  have hI : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, _, e⟩ := Finset.mem_image.mp h2
    exact Sum.inr_ne_inl e
  have hc1 : I1.card = Gd.card := by
    rw [hI1, Finset.card_image_of_injective, Finset.card_attach]
    intro a b h
    exact Subtype.ext (Prod.ext_iff.mp (Sum.inl_injective h)).1
  have hc2 : I2.card = P.card := Finset.card_image_of_injective _ Sum.inr_injective
  have hsubT : I1 ∪ I2 ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
      exact hg v
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact (hPm y hy).2.2
  have hcross : ∀ v : Gd, ∀ y ∈ P, ∀ z : Fin n,
      z ∈ ends φ (Sum.inl (v.1, g v)) → z ∈ ends φ (Sum.inr y : Idx m k) → False := by
    intro v y hy z h1 h2
    have hb := (Finset.mem_filter.mp v.2).2
    simp only [ends, Sym2.mem_iff] at h1 h2
    rcases h1 with rfl | rfl
    · rcases h2 with h | h
      · have e := (Prod.ext_iff.mp (φ.injective h)).1
        change (v.1 : Bool × Fin m) = (false, y.1) at e
        exact hb (by rw [e]; exact (Finset.mem_filter.mp (hPm y hy).1).2)
      · have e := (Prod.ext_iff.mp (φ.injective h)).1
        change (v.1 : Bool × Fin m) = (true, y.2) at e
        exact hb (by rw [e]; exact (Finset.mem_filter.mp (hPm y hy).2.1).2)
    · rcases h2 with h | h <;> exact absurd (Prod.ext_iff.mp (φ.injective h)).2 (by simp)
  have hM : IsMatchingSet ((I1 ∪ I2).map ⟨ends φ, ends_inj φ⟩) := by
    constructor
    · intro e he
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
      exact ends_nd φ x
    · intro e he f hf z hze hzf
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hf
      change z ∈ ends φ x at hze
      change z ∈ ends φ y at hzf
      change ends φ x = ends φ y
      congr 1
      rcases Finset.mem_union.mp hx with h1 | h1 <;> rcases Finset.mem_union.mp hy with h2 | h2
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h2
        have : v = w := by
          simp only [ends, Sym2.mem_iff] at hze hzf
          apply Subtype.ext
          rcases hze with rfl | rfl <;> rcases hzf with h | h
          · exact (Prod.ext_iff.mp (φ.injective h)).1
          · exact absurd (Prod.ext_iff.mp (φ.injective h)).2 (by simp)
          · exact absurd (Prod.ext_iff.mp (φ.injective h)).2 (by simp)
          · exact (Prod.ext_iff.mp (φ.injective h)).1
        rw [this]
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
        exact (hcross v w hw z hze hzf).elim
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h2
        exact (hcross w v hv z hzf hze).elim
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
        have : v = w := by
          simp only [ends, Sym2.mem_iff] at hze hzf
          rcases hze with rfl | rfl <;> rcases hzf with h | h
          · exact hP1 hv hw (Prod.ext_iff.mp (Prod.ext_iff.mp (φ.injective h)).1).2
          · exact absurd (Prod.ext_iff.mp (Prod.ext_iff.mp (φ.injective h)).1).1 (by simp)
          · exact absurd (Prod.ext_iff.mp (Prod.ext_iff.mp (φ.injective h)).1).1 (by simp)
          · exact hP2 hv hw (Prod.ext_iff.mp (Prod.ext_iff.mp (φ.injective h)).1).2
        rw [this]
  have hmu : Gd.card + P.card ≤ mu (T.map ⟨ends φ, ends_inj φ⟩) := by
    have : ((I1 ∪ I2).map ⟨ends φ, ends_inj φ⟩).card = Gd.card + P.card := by
      rw [Finset.card_map, Finset.card_union_of_disjoint hI, hc1, hc2]
    rw [← this]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.map_subset_map.mpr hsubT), hM⟩)
  have hGdc : (Gd.card : ℝ) = 2 * m - L.card - R.card := by
    have h : (Gd.card : ℝ) = ∑ v : Bool × Fin m, (1 - bd T v) := by
      rw [hGd, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold bd
      by_cases h : bad T v <;> simp [h]
    rw [h, Finset.sum_sub_distrib, Fintype.sum_prod_type (fun v => bd T v), Fintype.sum_bool,
      hbL, hbR]
    simp
    ring
  have hmu' : (Gd.card : ℝ) + P.card ≤ mu (T.map ⟨ends φ, ends_inj φ⟩) := by exact_mod_cast hmu
  have hmm : (min L.card R.card : ℝ)
      = ((L.card : ℝ) + R.card - |(L.card : ℝ) - R.card|) / 2 := by
    rcases le_total (L.card : ℝ) R.card with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hbL, hbR]
  linarith

theorem ex_Z (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    ex (fun _ => p) (Finset.univ : Finset (Idx m k)) (fun T => if Z t T then (1 : ℝ) else 0)
      ≤ 2 ^ m * 2 ^ m * (1 - p) ^ (t * t) := by
  set S := (Finset.univ : Finset (Fin m)).powersetCard t with hS
  have hSc : (S.card : ℝ) ≤ 2 ^ m := by
    have : S ⊆ (Finset.univ : Finset (Fin m)).powerset := fun x hx =>
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hx).1
    have := Finset.card_le_card this
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h1 : ex (fun _ => p) (Finset.univ : Finset (Idx m k)) (fun T => if Z t T then (1 : ℝ) else 0)
      ≤ ex (fun _ => p) Finset.univ (fun T => ∑ A ∈ S, ∑ B ∈ S,
        if ∀ a ∈ (A ×ˢ B).image (Sum.inr : Fin m × Fin m → Idx m k), a ∉ T then (1 : ℝ) else 0) := by
    refine ex_mono _ _ (fun _ _ => ⟨hp, hp1⟩) fun T _ => ?_
    have nn : ∀ A B : Finset (Fin m), (0 : ℝ) ≤
        if ∀ a ∈ (A ×ˢ B).image (Sum.inr : Fin m × Fin m → Idx m k), a ∉ T then 1 else 0 := by
      intro A B; split_ifs <;> norm_num
    split_ifs with h
    swap
    · exact Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => nn A B
    obtain ⟨A, hA, B, hB, hAB⟩ := h
    refine le_trans ?_ (Finset.single_le_sum
      (fun A _ => Finset.sum_nonneg fun B _ => nn A B) hA)
    refine le_trans ?_ (Finset.single_le_sum (fun B _ => nn A B) hB)
    rw [if_pos]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    exact hAB _ h1 _ h2
  refine h1.trans ?_
  rw [ex_sum]
  have : ∀ A ∈ S, ex (fun _ => p) (Finset.univ : Finset (Idx m k)) (fun T => ∑ B ∈ S,
      if ∀ a ∈ (A ×ˢ B).image (Sum.inr : Fin m × Fin m → Idx m k), a ∉ T then (1 : ℝ) else 0)
      = S.card * (1 - p) ^ (t * t) := by
    intro A hA
    rw [ex_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [ex_absent _ _ _ (Finset.subset_univ _), Finset.prod_const,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_product,
      (Finset.mem_powersetCard.mp hA).2, (Finset.mem_powersetCard.mp hB).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have h0 : 0 ≤ (1 - p) ^ (t * t) := pow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hSc hSc (Nat.cast_nonneg _) (by positivity)) h0

end Match

end Dev.Supp

end StochMatchPoly

namespace StochMatchPoly.Supplement

open StochMatchPoly StochMatchPoly.Dev.Supp

set_option maxHeartbeats 800000 in

theorem chk_theorem_3 : ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ p ε : ℝ, 0 < p → p ≤ 1 / 2 → 0 < ε → ε ≤ ε₀ →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Colorable 2 ∧
      (∀ H ⊆ G.edgeFinset,
        (1 - ε) * expect (fun _ => p) G.edgeFinset (fun T => (mu T : ℝ)) ≤
          expect (fun _ => p) G.edgeFinset (fun T => (mu (H ∩ T) : ℝ)) →
        ∃ v, c / (p * ε) ≤ (degIn H v : ℝ)) ∧
      (∀ (D : ℕ) (π : Finset (Sym2 (Fin n)) → ℝ),
        (∀ H ∈ G.edgeFinset.powerset, 0 ≤ π H) →
        ∑ H ∈ G.edgeFinset.powerset, π H = 1 →
        (∀ H ∈ G.edgeFinset.powerset, π H ≠ 0 → ∀ v, degIn H v ≤ D) →
        (1 - ε) * expect (fun _ => p) G.edgeFinset (fun T => (mu T : ℝ)) ≤
          ∑ H ∈ G.edgeFinset.powerset,
            π H * expect (fun _ => p) G.edgeFinset (fun T => (mu (H ∩ T) : ℝ)) →
        c / (p * ε) ≤ (D : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 16, by positivity, 1 / 16, by norm_num, ?_⟩
  intro p ε hp hp2 hε hε0
  have h1p : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  -- choice of `k`
  have hex : ∃ k : ℕ, (1 - p) ^ k < 4 * ε := exists_pow_lt_of_lt_one (by linarith) h1p1
  have hk0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, pow_zero] at this
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have ha4 : 4 * ε ≤ (1 - p) ^ k := not_lt.mp (Nat.find_min hex (by omega))
  have ha8 : (1 - p) ^ k ≤ 8 * ε := by
    have := Nat.find_spec hex
    rw [hk, pow_succ] at this
    have h0 : 0 ≤ (1 - p) ^ k := pow_nonneg h1p.le _
    nlinarith
  set a : ℝ := (1 - p) ^ k with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by linarith) ha4
  have ha1 : a ≤ 1 := by linarith
  -- choice of `K` and of the size
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, (1 - p) ^ K0 < 1 / 8 := exists_pow_lt_of_lt_one (by norm_num) h1p1
  set K := K0 + 1 with hKdef
  have hK : (1 - p) ^ (K * K) ≤ 1 / 8 := by
    refine le_trans (pow_le_pow_of_le_one h1p.le h1p1.le ?_) hK0.le
    rw [hKdef]; nlinarith
  obtain ⟨s, hs⟩ := exists_nat_gt (((K : ℝ) + 2) / (4 * ε ^ 2))
  have hs0 : (0 : ℝ) < s := lt_of_le_of_lt (by positivity) hs
  have hs0' : 0 < s := by exact_mod_cast hs0
  have hsbig : (K : ℝ) + 2 ≤ 4 * ε ^ 2 * s := by
    rw [div_lt_iff₀ (by positivity)] at hs
    nlinarith
  set m := s * s with hm
  have hmR : (m : ℝ) = (s : ℝ) * s := by rw [hm]; push_cast; ring
  set n := Fintype.card ((Bool × Fin m) × Option (Fin k)) with hn
  set φ : (Bool × Fin m) × Option (Fin k) ≃ Fin n := Fintype.equivFin _ with hφ
  set g : Idx m k ↪ Sym2 (Fin n) := ⟨ends φ, ends_inj φ⟩ with hg
  set E : Finset (Sym2 (Fin n)) := Finset.univ.map g with hE
  set G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) with hG
  clear_value G
  have hGE : G.edgeFinset = E := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, hG, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff,
      Finset.mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp h
    exact ends_nd φ x
  set q : Idx m k → ℝ := fun _ => p with hq
  have hq01 : ∀ e ∈ (Finset.univ : Finset (Idx m k)), 0 ≤ q e ∧ q e ≤ 1 := fun _ _ =>
    ⟨hp.le, by simp only [hq]; linarith⟩
  have htr : ∀ f : Finset (Sym2 (Fin n)) → ℝ,
      expect (fun _ => p) G.edgeFinset f = ex q Finset.univ (fun T => f (T.map g)) := by
    intro f
    rw [hGE]
    have : ∀ E' : Finset (Sym2 (Fin n)), expect (fun _ => p) E' f = ex (fun _ => p) E' f := by
      intro E'
      unfold expect edgeWeight ex
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun e _ => ?_
      split_ifs <;> rfl
    rw [this, hE, ex_map]
  -- the optimum
  have hopt : (m : ℝ) * (2 - a) - ((K : ℝ) + 1) * s - 1
      ≤ expect (fun _ => p) G.edgeFinset (fun T => (mu T : ℝ)) := by
    rw [htr]
    set t := K * s with ht
    set D : Finset (Idx m k) → ℝ := fun T => ∑ i : Fin m, (bd T (false, i) - bd T (true, i))
      with hD
    have h1 : ex q Finset.univ (fun T => 2 * (m : ℝ)
          - ((∑ i, (bd T (false, i) + bd T (true, i))) + (D T ^ 2 / s + s) / 2) / 2 - t
          - m * (if Z t T then 1 else 0))
        ≤ ex q Finset.univ (fun T => (mu (T.map g) : ℝ)) := by
      refine ex_mono _ _ hq01 fun T _ => ?_
      refine le_trans ?_ (mu_lower φ T t)
      have : |D T| ≤ (D T ^ 2 / s + s) / 2 := by
        have e : (D T ^ 2 / s + s) / 2 - |D T| = (|D T| - s) ^ 2 / (2 * s) := by
          rw [← sq_abs (D T)]
          field_simp
          ring
        have : 0 ≤ (|D T| - s) ^ 2 / (2 * (s : ℝ)) := by positivity
        linarith
      simp only [hD] at this ⊢
      linarith
    have hsum : ex q Finset.univ (fun T => ∑ i : Fin m, (bd T (false, i) + bd T (true, i)))
        = m * (2 * a) := by
      rw [ex_sum]
      have : ∀ i : Fin m, ex q Finset.univ (fun T : Finset (Idx m k) =>
          bd T (false, i) + bd T (true, i)) = 2 * a := by
        intro i
        rw [ex_add, hq, ex_bd, ex_bd, ← ha]; ring
      simp [this]
    have hsq : ex q Finset.univ (fun T => D T ^ 2) ≤ (m : ℝ) / 2 := by
      rw [hD, hq, ex_diff_sq, ← ha]
      have : 2 * (a * (1 - a)) ≤ 1 / 2 := by nlinarith [sq_nonneg (a - 1 / 2)]
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) m)
      linarith
    have hZ : (m : ℝ) * ex q Finset.univ (fun T : Finset (Idx m k) =>
        if Z t T then (1 : ℝ) else 0) ≤ 1 := by
      have h := ex_Z (m := m) (k := k) p hp.le (by linarith) t
      have h2 : (2 : ℝ) ^ m * 2 ^ m * (1 - p) ^ (t * t) ≤ (1 / 2) ^ m := by
        have e : t * t = (K * K) * m := by rw [ht, hm]; ring
        rw [e, pow_mul (1 - p), ← mul_pow, ← mul_pow]
        have h5 : 0 ≤ (1 - p) ^ (K * K) := pow_nonneg h1p.le _
        refine pow_le_pow_left₀ (by positivity) ?_ _
        linarith
      have h3 : (m : ℝ) * (1 / 2) ^ m ≤ 1 := by
        rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
        exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      exact le_trans (mul_le_mul_of_nonneg_left (h.trans h2) (Nat.cast_nonneg _)) h3
    refine le_trans ?_ h1
    have e : ∀ T : Finset (Idx m k), 2 * (m : ℝ)
          - ((∑ i, (bd T (false, i) + bd T (true, i))) + (D T ^ 2 / s + s) / 2) / 2 - t
          - m * (if Z t T then 1 else 0)
        = (2 * (m : ℝ) - s / 4 - t)
          - (1 / 2) * (∑ i, (bd T (false, i) + bd T (true, i)))
          - (1 / (4 * s)) * D T ^ 2 - m * (if Z t T then 1 else 0) := by
      intro T; ring
    simp only [e]
    rw [ex_sub, ex_sub, ex_sub, ex_const, ex_const_mul, ex_const_mul, ex_const_mul, hsum]
    have h4 : (1 / (4 * (s : ℝ))) * ex q Finset.univ (fun T => D T ^ 2) ≤ s / 8 := by
      refine le_trans (mul_le_mul_of_nonneg_left hsq (by positivity)) (le_of_eq ?_)
      rw [hmR]; field_simp; ring
    have htR : (t : ℝ) = K * s := by rw [ht]; push_cast; ring
    rw [htR]
    nlinarith
  -- the randomized statement
  have main : ∀ (D : ℕ) (π : Finset (Sym2 (Fin n)) → ℝ),
      (∀ H ∈ G.edgeFinset.powerset, 0 ≤ π H) →
      ∑ H ∈ G.edgeFinset.powerset, π H = 1 →
      (∀ H ∈ G.edgeFinset.powerset, π H ≠ 0 → ∀ v, degIn H v ≤ D) →
      (1 - ε) * expect (fun _ => p) G.edgeFinset (fun T => (mu T : ℝ)) ≤
        ∑ H ∈ G.edgeFinset.powerset,
          π H * expect (fun _ => p) G.edgeFinset (fun T => (mu (H ∩ T) : ℝ)) →
      Real.log 2 / 16 / (p * ε) ≤ (D : ℝ) := by
    intro D π hπ0 hπ1 hπD happ
    have hpa : p * a ≤ 1 / 2 := by nlinarith
    have hpa0 : 0 ≤ p * a := mul_nonneg hp.le ha0.le
    have hup : ∀ H : Finset (Sym2 (Fin n)), (∀ v, degIn H v ≤ D) →
        expect (fun _ => p) G.edgeFinset (fun T => (mu (H ∩ T) : ℝ))
          ≤ (m : ℝ) * (2 - a) - m * (a * (1 - p * a) ^ D) := by
      intro H hH
      rw [htr]
      set N : Bool × Fin m → Finset (Bool × Fin m) := fun v =>
        Finset.univ.filter fun w => w.1 ≠ v.1 ∧ ends φ (cidx v w) ∈ H with hN
      have hNmem : ∀ v w, w ∈ N v ↔ w.1 ≠ v.1 ∧ ends φ (cidx v w) ∈ H := by
        intro v w; simp [hN]
      have hNc : ∀ v, (N v).card ≤ D := by
        intro v
        refine le_trans ?_ (hH (φ (v, none)))
        unfold degIn
        refine Finset.card_le_card_of_injOn (fun w => ends φ (cidx v w)) ?_ ?_
        · intro w hw
          have h := (hNmem v w).mp hw
          rw [Finset.coe_filter]
          exact ⟨h.2, (core_mem_cidx φ v w h.1).1⟩
        · intro w hw w' hw' e
          exact cidx_inj v w w' ((hNmem v w).mp hw).1 ((hNmem v w').mp hw').1 (ends_inj φ e)
      refine le_trans (ex_mono q _ hq01 fun T _ => mu_upper φ H T N hNmem) ?_
      rw [ex_sum]
      have hv : ∀ v : Bool × Fin m, ex q Finset.univ (fun T : Finset (Idx m k) =>
          (1 - bd T v) + (1 / 2) * (bd T v - bd T v *
            ∏ w ∈ N v, (1 - (if cidx v w ∈ T then (1 : ℝ) else 0) * bd T w)))
          ≤ 1 - a / 2 - (a * (1 - p * a) ^ D) / 2 := by
        intro v
        rw [ex_add, ex_sub, ex_const, ex_const_mul, ex_sub, hq, ex_bd,
          ex_isolated p v (N v) (fun w hw => ((hNmem v w).mp hw).1), ← ha]
        have : (1 - p * a) ^ D ≤ (1 - p * a) ^ (N v).card :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (hNc v)
        have := mul_le_mul_of_nonneg_left this ha0.le
        linarith
      refine le_trans (Finset.sum_le_sum fun v _ => hv v) (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have havg : ∑ H ∈ G.edgeFinset.powerset,
          π H * expect (fun _ => p) G.edgeFinset (fun T => (mu (H ∩ T) : ℝ))
        ≤ (m : ℝ) * (2 - a) - m * (a * (1 - p * a) ^ D) := by
      have : ∀ H ∈ G.edgeFinset.powerset,
          π H * expect (fun _ => p) G.edgeFinset (fun T => (mu (H ∩ T) : ℝ))
            ≤ π H * ((m : ℝ) * (2 - a) - m * (a * (1 - p * a) ^ D)) := by
        intro H hH
        rcases eq_or_ne (π H) 0 with h | h
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hup H (hπD H hH h)) (hπ0 H hH)
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, hπ1, one_mul]
    have hchain := (mul_le_mul_of_nonneg_left hopt (by linarith : (0 : ℝ) ≤ 1 - ε)).trans
      (happ.trans havg)
    set X := a * (1 - p * a) ^ D with hX
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs0'
    have hmX : (m : ℝ) * X ≤ m * (2 * ε) := by
      have h1 : (m : ℝ) * X ≤ ε * (m * (2 - a)) + (1 - ε) * (((K : ℝ) + 1) * s + 1) := by
        nlinarith
      have h2 : (1 - ε) * (((K : ℝ) + 1) * s + 1) ≤ ((K : ℝ) + 2) * s := by
        have : 0 ≤ ((K : ℝ) + 1) * s + 1 := by positivity
        have := mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 1) this
        nlinarith
      have h3 : ((K : ℝ) + 2) * s ≤ ε * (m * a) := by
        have h4 := mul_le_mul_of_nonneg_right hsbig hs0.le
        have h5 : (4 * ε) * (ε * m) ≤ a * (ε * m) :=
          mul_le_mul_of_nonneg_right ha4 (mul_nonneg hε.le (Nat.cast_nonneg _))
        rw [hmR] at h5 ⊢
        nlinarith
      nlinarith
    have hmpos : (0 : ℝ) < m := by rw [hmR]; positivity
    have hX2 : X ≤ 2 * ε := le_of_mul_le_mul_left hmX hmpos
    have hpow : (1 - p * a) ^ D ≤ 1 / 2 := by
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_left h ha0
      linarith
    have hpos : 0 < 1 - p * a := by linarith
    have hlog : (D : ℝ) * Real.log (1 - p * a) ≤ - Real.log 2 := by
      have := Real.log_le_log (pow_pos hpos D) hpow
      rwa [Real.log_pow, one_div, Real.log_inv] at this
    have hlog2' : -(2 * (p * a)) ≤ Real.log (1 - p * a) := by
      have h := Real.one_sub_inv_le_log_of_pos hpos
      refine le_trans ?_ h
      have : (1 - p * a)⁻¹ ≤ 1 + 2 * (p * a) := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith
      linarith
    have h6 : Real.log 2 ≤ (D : ℝ) * (16 * (p * ε)) := by
      have h7 := mul_le_mul_of_nonneg_left hlog2' (Nat.cast_nonneg (α := ℝ) D)
      have h8 : 2 * (p * a) ≤ 16 * (p * ε) := by nlinarith
      have h9 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) D)
      nlinarith
    rw [div_le_iff₀ (mul_pos hp hε), div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    nlinarith
  refine ⟨n, G, ?_, ?_, main⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if xor (φ.symm v).1.1 (φ.symm v).2.isSome
      then (1 : Fin 2) else 0) ?_⟩
    intro u v huv
    rw [hG, SimpleGraph.fromEdgeSet_adj] at huv
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (Finset.mem_coe.mp huv.1)
    change ends φ x = s(u, v) at hx
    rcases x with ⟨w, j⟩ | ⟨i, j⟩ <;> simp only [ends, Sym2.eq_iff] at hx <;>
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Equiv.symm_apply_apply]
    · cases w.1 <;> simp
    · cases w.1 <;> simp
    · simp
    · simp
  · intro H hH happ
    have hm0 : 0 < m := Nat.mul_pos hs0' hs0'
    have : Nonempty (Fin n) := ⟨φ (((false, ⟨0, hm0⟩), none))⟩
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (degIn H) Finset.univ_nonempty
    refine ⟨v, main (degIn H v) (fun H' => if H' = H then 1 else 0) ?_ ?_ ?_ ?_⟩
    · intro H' _
      split_ifs <;> norm_num
    · simp [hH]
    · intro H' _ h w
      split_ifs at h with e
      · rw [e]; exact hv w (Finset.mem_univ _)
      · exact absurd rfl h
    · refine happ.trans (le_of_eq ?_)
      simp only [ite_mul, one_mul, zero_mul]
      simp [hH]

end StochMatchPoly.Supplement
end

theorem solution : type_of% @StochMatchPoly.Supplement.chk_theorem_3 := @StochMatchPoly.Supplement.chk_theorem_3
