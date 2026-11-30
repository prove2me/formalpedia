-- Prove2me | solution 1 for CollectiveTreeExploration.Async.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:09:24.383438+00:00
-- url     : https://prove2.me/submissions/b0516c83-2885-4bdd-9363-0bc2d6915895

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer
import Theorems.hex_59.hex_47.Thm_CollectiveTreeExploration_Async_Aux_fracMin_static
import Theorems.hex_d1.hex_7b.Thm_CollectiveTreeExploration_Async_Aux_fracMin_deriv

namespace CollectiveTreeExploration.Async.ELEC
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
variable {T : WTree}
theorem root_mem (hT : T.IsGameTree) : T.root ∈ T.V := by
  obtain ⟨B, hB1, -, -⟩ := hT.positiveTree
  rw [← hB1]; exact B.root.2
theorem par_mem (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) : T.par u ∈ T.V := by
  obtain ⟨B, -, hB2, -⟩ := hT.positiveTree
  rw [← hB2 ⟨u, hu⟩]; exact (B.parent ⟨u, hu⟩).2
theorem par_root (hT : T.IsGameTree) : T.par T.root = T.root := by
  obtain ⟨B, hB1, hB2, -⟩ := hT.positiveTree
  have h := hB2 B.root
  rw [B.parent_root, hB1] at h
  exact h.symm
theorem len_pos (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) :
    0 < T.len u := by
  obtain ⟨B, hB1, -, hB3⟩ := hT.positiveTree
  have hne : (⟨u, hu⟩ : {v // v ∈ T.V}) ≠ B.root := by
    intro h; apply hur; rw [← hB1, ← h]
  have := B.W_pos ⟨u, hu⟩ hne
  rwa [hB3 ⟨u, hu⟩ hur] at this
theorem exists_dep (hT : T.IsGameTree) : ∃ dep : ℕ → ℕ, dep T.root = 0 ∧
    ∀ u ∈ T.V, u ≠ T.root → dep (T.par u) + 1 = dep u := by
  obtain ⟨B, hB1, hB2, -⟩ := hT.positiveTree
  refine ⟨fun u => if h : u ∈ T.V then B.depth ⟨u, h⟩ else 0, ?_, ?_⟩
  · have hr : T.root ∈ T.V := by rw [← hB1]; exact B.root.2
    simp only [hr, dite_true]
    have : (⟨T.root, hr⟩ : {v // v ∈ T.V}) = B.root := Subtype.ext hB1.symm
    rw [this, B.depth_root]
  · intro u hu hur
    have hp : T.par u ∈ T.V := by rw [← hB2 ⟨u, hu⟩]; exact (B.parent ⟨u, hu⟩).2
    simp only [hu, hp, dite_true]
    have hne : (⟨u, hu⟩ : {v // v ∈ T.V}) ≠ B.root := by
      intro h; apply hur; rw [← hB1, ← h]
    have e : (⟨T.par u, hp⟩ : {v // v ∈ T.V}) = B.parent ⟨u, hu⟩ :=
      Subtype.ext (hB2 ⟨u, hu⟩).symm
    rw [e]; exact B.depth_parent _ hne
def dep (T' : WTree) : ℕ → ℕ :=
  if h : T'.IsGameTree then Classical.choose (exists_dep h) else fun _ => 0
theorem dep_root (hT : T.IsGameTree) : dep T T.root = 0 := by
  unfold dep; rw [dif_pos hT]; exact (Classical.choose_spec (exists_dep hT)).1
theorem dep_par (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) :
    dep T (T.par u) + 1 = dep T u := by
  unfold dep; rw [dif_pos hT]; exact (Classical.choose_spec (exists_dep hT)).2 u hu hur
theorem eq_root_of_dep (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (h : dep T u = 0) :
    u = T.root := by
  by_contra hne; have := dep_par hT hu hne; omega
theorem par_ne (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) : T.par u ≠ u := by
  intro h; have := dep_par hT hu hur; rw [h] at this; omega
theorem iter_mem (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (n : ℕ) : T.par^[n] u ∈ T.V := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact par_mem hT ih
theorem dep_iter (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (n : ℕ) :
    dep T (T.par^[n] u) = dep T u - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hb : T.par^[n] u = T.root
    · rw [hb, par_root hT, dep_root hT]; rw [hb, dep_root hT] at ih; omega
    · have := dep_par hT (iter_mem hT hu n) hb; omega
theorem iter_dep_eq_root (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    T.par^[dep T u] u = T.root := by
  apply eq_root_of_dep hT (iter_mem hT hu _); rw [dep_iter hT hu]; simp
theorem desc_root (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) : T.Desc u T.root :=
  ⟨_, iter_dep_eq_root hT hu⟩
theorem desc_refl (u : ℕ) : T.Desc u u := ⟨0, rfl⟩
theorem desc_par (u : ℕ) : T.Desc u (T.par u) := ⟨1, rfl⟩
theorem desc_trans {a b c : ℕ} (h1 : T.Desc a b) (h2 : T.Desc b c) : T.Desc a c := by
  obtain ⟨n, rfl⟩ := h1; obtain ⟨m, rfl⟩ := h2
  exact ⟨m + n, by rw [Function.iterate_add_apply]⟩
theorem desc_mem (hT : T.IsGameTree) {a b : ℕ} (ha : a ∈ T.V) (h : T.Desc a b) : b ∈ T.V := by
  obtain ⟨n, rfl⟩ := h; exact iter_mem hT ha n
theorem dep_le_of_desc (hT : T.IsGameTree) {a b : ℕ} (ha : a ∈ T.V) (h : T.Desc a b) :
    dep T b ≤ dep T a := by
  obtain ⟨n, rfl⟩ := h; rw [dep_iter hT ha]; omega
theorem dep_lt_of_desc (hT : T.IsGameTree) {a b : ℕ} (ha : a ∈ T.V) (h : T.Desc a b)
    (hab : a ≠ b) : dep T b < dep T a := by
  obtain ⟨n, rfl⟩ := h
  rw [dep_iter hT ha]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact absurd rfl hab
  · rcases Nat.eq_zero_or_pos (dep T a) with h0 | h0
    · exfalso
      have har : a = T.root := eq_root_of_dep hT ha h0
      apply hab; rw [har]; exact (Function.iterate_fixed (par_root hT) n).symm
    · omega
theorem desc_antisymm (hT : T.IsGameTree) {a b : ℕ} (ha : a ∈ T.V) (h1 : T.Desc a b)
    (h2 : T.Desc b a) : a = b := by
  by_contra hab
  have hb := desc_mem hT ha h1
  have := dep_lt_of_desc hT ha h1 hab
  have := dep_le_of_desc hT hb h2
  omega
theorem desc_total {w a b : ℕ} (h1 : T.Desc w a) (h2 : T.Desc w b) :
    T.Desc a b ∨ T.Desc b a := by
  obtain ⟨n, rfl⟩ := h1; obtain ⟨m, rfl⟩ := h2
  rcases le_total n m with h | h
  · left; refine ⟨m - n, ?_⟩; rw [← Function.iterate_add_apply]; congr 1; omega
  · right; refine ⟨n - m, ?_⟩; rw [← Function.iterate_add_apply]; congr 1; omega
theorem mem_children {c v : ℕ} : c ∈ T.children v ↔ c ∈ T.V ∧ c ≠ v ∧ T.par c = v := by
  simp [WTree.children]
theorem mem_leaves {v : ℕ} : v ∈ T.leaves ↔ v ∈ T.V ∧ T.children v = ∅ := by
  simp [WTree.leaves]
theorem leaves_subset : T.leaves ⊆ T.V := fun _ h => (mem_leaves.1 h).1
theorem child_ne_root (hT : T.IsGameTree) {c v : ℕ} (hc : c ∈ T.children v) : c ≠ T.root := by
  rw [mem_children] at hc; intro h; apply hc.2.1; rw [← hc.2.2, h, par_root hT]
theorem dep_child (hT : T.IsGameTree) {c v : ℕ} (hc : c ∈ T.children v) :
    dep T c = dep T v + 1 := by
  have h := mem_children.1 hc
  rw [← dep_par hT h.1 (child_ne_root hT hc), h.2.2]
theorem desc_of_child {c v : ℕ} (hc : c ∈ T.children v) : T.Desc c v := by
  rw [← (mem_children.1 hc).2.2]; exact desc_par c
theorem mem_children_par (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) :
    u ∈ T.children (T.par u) :=
  mem_children.2 ⟨hu, (par_ne hT hu hur).symm, rfl⟩
theorem exists_child_of_desc (hT : T.IsGameTree) {w u : ℕ} (hw : w ∈ T.V) (h : T.Desc w u)
    (hne : w ≠ u) : ∃ c ∈ T.children u, T.Desc w c := by
  have hex : ∃ n, T.par^[n] w = u := h
  have hn : T.par^[Nat.find hex] w = u := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by intro h0; apply hne; rw [← hn, h0]; rfl
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨T.par^[m] w, ?_, ⟨m, rfl⟩⟩
  rw [mem_children]
  refine ⟨iter_mem hT hw m, ?_, ?_⟩
  · intro he; exact Nat.find_min hex (show m < Nat.find hex by omega) he
  · rw [← hn, hm, Function.iterate_succ_apply']
theorem child_unique (hT : T.IsGameTree) {w u c c' : ℕ} (hc : c ∈ T.children u)
    (hc' : c' ∈ T.children u) (h1 : T.Desc w c) (h2 : T.Desc w c') : c = c' := by
  have d1 := dep_child hT hc; have d2 := dep_child hT hc'
  have hcV := (mem_children.1 hc).1
  have hc'V := (mem_children.1 hc').1
  rcases desc_total h1 h2 with h | h
  · by_contra hne; have := dep_lt_of_desc hT hcV h hne; omega
  · by_contra hne; have := dep_lt_of_desc hT hc'V h (Ne.symm hne); omega
theorem strictDesc_eq (hT : T.IsGameTree) {u : ℕ} :
    T.V.filter (fun v => T.Desc v u ∧ v ≠ u) =
      (T.children u).biUnion (fun c => T.V.filter (fun v => T.Desc v c)) := by
  ext v; simp only [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hv, hd, hne⟩
    obtain ⟨c, hc, hvc⟩ := exists_child_of_desc hT hv hd hne
    exact ⟨c, hc, hv, hvc⟩
  · rintro ⟨c, hc, hv, hvc⟩
    refine ⟨hv, desc_trans hvc (desc_of_child hc), ?_⟩
    intro he
    have h1 := dep_le_of_desc hT hv hvc
    have h2 := dep_child hT hc
    rw [he] at h1; omega
theorem sum_strictDesc (hT : T.IsGameTree) (u : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u), f v =
      ∑ c ∈ T.children u, ∑ v ∈ T.V.filter (fun v => T.Desc v c), f v := by
  rw [strictDesc_eq hT, Finset.sum_biUnion]
  intro c hc c' hc' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv hv'
  simp only [Finset.mem_filter] at hv hv'
  exact hne (child_unique hT hc hc' hv.2 hv'.2)
theorem sum_desc_split {u : ℕ} (hu : u ∈ T.V) (f : ℕ → ℝ) :
    ∑ v ∈ T.V.filter (fun v => T.Desc v u), f v =
      f u + ∑ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u), f v := by
  have : T.V.filter (fun v => T.Desc v u) =
      insert u (T.V.filter (fun v => T.Desc v u ∧ v ≠ u)) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
    · rintro ⟨hv, hd⟩
      by_cases h : v = u
      · left; exact h
      · right; exact ⟨hv, hd, h⟩
    · rintro (rfl | ⟨hv, hd, -⟩)
      · exact ⟨hu, desc_refl _⟩
      · exact ⟨hv, hd⟩
  rw [this, Finset.sum_insert]; simp
theorem sum_desc_rec (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (f : ℕ → ℝ) :
    ∑ v ∈ T.V.filter (fun v => T.Desc v u), f v =
      f u + ∑ c ∈ T.children u, ∑ v ∈ T.V.filter (fun v => T.Desc v c), f v := by
  rw [sum_desc_split hu, sum_strictDesc hT]
theorem mass_rec (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (y : ℕ → ℝ) :
    T.mass y u = y u + ∑ c ∈ T.children u, T.mass y c := by
  unfold WTree.mass; exact sum_desc_rec hT hu y
theorem mass_leaf (hT : T.IsGameTree) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) (y : ℕ → ℝ) :
    T.mass y ℓ = y ℓ := by
  rw [mass_rec hT (mem_leaves.1 hℓ).1, (mem_leaves.1 hℓ).2]; simp
theorem mass_root (hT : T.IsGameTree) (y : ℕ → ℝ) : T.mass y T.root = ∑ v ∈ T.V, y v := by
  unfold WTree.mass
  rw [Finset.filter_true_of_mem (fun v hv => desc_root hT hv)]
theorem mass_root_leaves (hT : T.IsGameTree) (y : ℕ → ℝ) (hy : ∀ v, v ∉ T.leaves → y v = 0) :
    T.mass y T.root = ∑ ℓ ∈ T.leaves, y ℓ := by
  rw [mass_root hT]
  exact (Finset.sum_subset leaves_subset (fun v _ hv => hy v hv)).symm
theorem mass_internal (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (y : ℕ → ℝ)
    (hy : ∀ v, v ∉ T.leaves → y v = 0) (hul : u ∉ T.leaves) :
    T.mass y u = ∑ c ∈ T.children u, T.mass y c := by
  rw [mass_rec hT hu, hy u hul, zero_add]
theorem mass_nonneg (y : ℕ → ℝ) (hy : ∀ v, 0 ≤ y v) (u : ℕ) : 0 ≤ T.mass y u :=
  Finset.sum_nonneg (fun v _ => hy v)
theorem exists_leaf_below (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    ∃ ℓ ∈ T.leaves, T.Desc ℓ u := by
  obtain ⟨v, hv, hmax⟩ := (T.V.filter (fun v => T.Desc v u)).exists_max_image (dep T)
    ⟨u, by simp [hu, desc_refl]⟩
  simp only [Finset.mem_filter] at hv hmax
  refine ⟨v, ?_, hv.2⟩
  rw [mem_leaves]; refine ⟨hv.1, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
  have hcm := mem_children.1 hc
  have := hmax c ⟨hcm.1, desc_trans (desc_of_child hc) hv.2⟩
  have := dep_child hT hc; omega
theorem children_nonempty {u : ℕ} (hu : u ∈ T.V) (hul : u ∉ T.leaves) :
    (T.children u).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro h; exact hul (mem_leaves.2 ⟨hu, h⟩)
theorem le_mass_of_desc (y : ℕ → ℝ) (hy : ∀ v, 0 ≤ y v) {v u : ℕ} (hv : v ∈ T.V)
    (h : T.Desc v u) : y v ≤ T.mass y u := by
  unfold WTree.mass
  exact Finset.single_le_sum (f := y) (fun w _ => hy w) (Finset.mem_filter.2 ⟨hv, h⟩)
theorem mass_mono (hT : T.IsGameTree) (y : ℕ → ℝ) (hy : ∀ v, 0 ≤ y v) {c u : ℕ}
    (hc : c ∈ T.V) (h : T.Desc c u) : T.mass y c ≤ T.mass y u := by
  unfold WTree.mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv; simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, desc_trans hv.2 h⟩
  · intro v _ _; exact hy v
theorem height_induction (hT : T.IsGameTree) (P : ℕ → Prop)
    (h : ∀ u ∈ T.V, (∀ c ∈ T.children u, P c) → P u) : ∀ u ∈ T.V, P u := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ u ∈ T.V, dep T u ≤ N :=
    ⟨T.V.sup (dep T), fun u hu => Finset.le_sup (f := dep T) hu⟩
  have key : ∀ m, ∀ u ∈ T.V, N - dep T u = m → P u := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro u hu hm; apply h u hu; intro c hc
      have := dep_child hT hc; have := hN c (mem_children.1 hc).1
      exact ih (N - dep T c) (by omega) c (mem_children.1 hc).1 rfl
  intro u hu; exact key _ u hu rfl
theorem depth_induction (hT : T.IsGameTree) (P : ℕ → Prop) (h0 : P T.root)
    (h : ∀ u ∈ T.V, u ≠ T.root → P (T.par u) → P u) : ∀ u ∈ T.V, P u := by
  have key : ∀ m, ∀ u ∈ T.V, dep T u = m → P u := by
    intro m
    induction m with
    | zero =>
      intro u hu hm; rw [eq_root_of_dep hT hu hm]; exact h0
    | succ m ih =>
      intro u hu hm
      have hne : u ≠ T.root := by intro h; rw [h, dep_root hT] at hm; omega
      exact h u hu hne (ih _ (par_mem hT hu) (by have := dep_par hT hu hne; omega))
  intro u hu; exact key _ u hu rfl
theorem anc_induction (hT : T.IsGameTree) {l : ℕ} (P : ℕ → Prop) (h0 : P l)
    (h : ∀ u, T.Desc l u → u ≠ T.root → P u → P (T.par u)) : ∀ u, T.Desc l u → P u := by
  rintro u ⟨n, rfl⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hr : T.par^[n] l = T.root
    · rw [hr, par_root hT]; rw [hr] at ih; exact ih
    · exact h _ ⟨n, rfl⟩ hr ih
theorem mem_pathVerts {a b u : ℕ} :
    u ∈ T.pathVerts a b ↔ u ∈ T.V ∧ T.Desc a u ∧ T.Desc u b ∧ u ≠ b := by
  simp [WTree.pathVerts]
theorem pathVerts_self (hT : T.IsGameTree) (a : ℕ) : T.pathVerts a a = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
  rw [mem_pathVerts] at hu
  exact hu.2.2.2 (desc_antisymm hT hu.1 hu.2.2.1 hu.2.1)
theorem pathVerts_split (hT : T.IsGameTree) {a m b : ℕ} (ha : a ∈ T.V) (h1 : T.Desc a m)
    (h2 : T.Desc m b) :
    T.pathVerts a b = T.pathVerts a m ∪ T.pathVerts m b ∧
      Disjoint (T.pathVerts a m) (T.pathVerts m b) := by
  have hm : m ∈ T.V := desc_mem hT ha h1
  constructor
  · ext u; simp only [Finset.mem_union, mem_pathVerts]; constructor
    · rintro ⟨hu, hau, hub, hne⟩
      rcases desc_total hau h1 with h | h
      · by_cases hum : u = m
        · right; subst hum; exact ⟨hu, desc_refl _, hub, hne⟩
        · left; exact ⟨hu, hau, h, hum⟩
      · right; exact ⟨hu, h, hub, hne⟩
    · rintro (⟨hu, hau, hum, hne⟩ | ⟨hu, hmu, hub, hne⟩)
      · refine ⟨hu, hau, desc_trans hum h2, ?_⟩
        intro he; subst he
        exact hne (desc_antisymm hT hu hum h2)
      · exact ⟨hu, desc_trans h1 hmu, hub, hne⟩
  · rw [Finset.disjoint_left]; intro u hu hu'
    rw [mem_pathVerts] at hu hu'
    exact hu.2.2.2 (desc_antisymm hT hu.1 hu.2.2.1 hu'.2.1)
theorem sum_pathVerts_split (hT : T.IsGameTree) {a m b : ℕ} (ha : a ∈ T.V) (h1 : T.Desc a m)
    (h2 : T.Desc m b) (f : ℕ → ℝ) :
    ∑ u ∈ T.pathVerts a b, f u = ∑ u ∈ T.pathVerts a m, f u + ∑ u ∈ T.pathVerts m b, f u := by
  obtain ⟨e, hd⟩ := pathVerts_split hT ha h1 h2
  rw [e, Finset.sum_union hd]
theorem pathVerts_par (hT : T.IsGameTree) {c : ℕ} (hc : c ∈ T.V) (hcr : c ≠ T.root) :
    T.pathVerts c (T.par c) = {c} := by
  ext u; simp only [mem_pathVerts, Finset.mem_singleton]; constructor
  · rintro ⟨hu, ⟨n, rfl⟩, hub, hne⟩
    rcases n with _ | n
    · rfl
    · exfalso; apply hne
      have hd : T.Desc (T.par c) (T.par^[n + 1] c) := ⟨n, by
        rw [Function.iterate_succ_apply]⟩
      exact (desc_antisymm hT (par_mem hT hc) hd hub).symm
  · rintro rfl; exact ⟨hc, desc_refl _, desc_par _, (par_ne hT hc hcr).symm⟩
theorem sum_by_parent (hT : T.IsGameTree) (g : ℕ → ℕ → ℝ) :
    ∑ u ∈ T.V.erase T.root, g (T.par u) u = ∑ v ∈ T.V, ∑ c ∈ T.children v, g v c := by
  have e : T.V.erase T.root = T.V.biUnion T.children := by
    ext u; simp only [Finset.mem_erase, Finset.mem_biUnion]; constructor
    · rintro ⟨hur, hu⟩; exact ⟨T.par u, par_mem hT hu, mem_children_par hT hu hur⟩
    · rintro ⟨v, -, hc⟩; exact ⟨child_ne_root hT hc, (mem_children.1 hc).1⟩
  rw [e, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro c hc
    rw [(mem_children.1 hc).2.2]
  · intro v _ v' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    exact hne ((mem_children.1 hc).2.2.symm.trans (mem_children.1 hc').2.2)
theorem sum_by_parent_sub (hT : T.IsGameTree) (u : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u), g (T.par v) v =
      ∑ w ∈ T.V.filter (fun v => T.Desc v u), ∑ c ∈ T.children w, g w c := by
  have e : T.V.filter (fun v => T.Desc v u ∧ v ≠ u) =
      (T.V.filter (fun v => T.Desc v u)).biUnion T.children := by
    ext v; simp only [Finset.mem_filter, Finset.mem_biUnion]; constructor
    · rintro ⟨hv, hd, hne⟩
      obtain ⟨n, hn⟩ := hd
      have hvr : v ≠ T.root := by
        intro h; subst h; apply hne
        rw [← hn]; exact Function.iterate_fixed (par_root hT) n |>.symm
      refine ⟨T.par v, ⟨par_mem hT hv, ?_⟩, mem_children_par hT hv hvr⟩
      rcases n with _ | n
      · exact absurd hn hne
      · exact ⟨n, by rw [← hn, Function.iterate_succ_apply]⟩
    · rintro ⟨w, ⟨hw, hwu⟩, hc⟩
      have hcm := mem_children.1 hc
      refine ⟨hcm.1, desc_trans (desc_of_child hc) hwu, ?_⟩
      intro he; subst he
      have h1 := dep_le_of_desc hT hw hwu
      have h2 := dep_child hT hc
      omega
  rw [e, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl; intro w _; apply Finset.sum_congr rfl; intro c hc
    rw [(mem_children.1 hc).2.2]
  · intro v _ v' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    exact hne ((mem_children.1 hc).2.2.symm.trans (mem_children.1 hc').2.2)
end
end CollectiveTreeExploration.Async.ELEC


namespace CollectiveTreeExploration.Async.ELEC
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
variable {T : WTree}
theorem sd_root (hT : T.IsGameTree) :
    T.V.filter (fun v => T.Desc v T.root ∧ v ≠ T.root) = T.V.erase T.root := by
  ext v; simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hv, -, hne⟩; exact ⟨hne, hv⟩
  · rintro ⟨hne, hv⟩; exact ⟨hv, desc_root hT hv, hne⟩
theorem sd_ne_root {u v : ℕ} (hv : v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u))
    (hT : T.IsGameTree) : v ≠ T.root := by
  simp only [Finset.mem_filter] at hv
  intro h; subst h
  obtain ⟨n, hn⟩ := hv.2.1
  apply hv.2.2; rw [← hn]; exact (Function.iterate_fixed (par_root hT) n).symm
theorem energy_zero (hT : T.IsGameTree) (r d D : ℕ → ℝ)
    (hr : ∀ u ∈ T.V, u ≠ T.root → 0 < r u)
    (hD : ∀ ℓ ∈ T.leaves, D ℓ = 0)
    (hohm : ∀ u ∈ T.V, u ≠ T.root → D (T.par u) - D u = r u * d u)
    (hroot : T.root ∉ T.leaves → ∑ c ∈ T.children T.root, d c = 0)
    (hkir : ∀ u ∈ T.V, u ≠ T.root → u ∉ T.leaves → d u = ∑ c ∈ T.children u, d c) :
    ∀ u ∈ T.V, u ≠ T.root → d u = 0 := by
  have h1 : ∑ u ∈ T.V.erase T.root, r u * d u ^ 2 =
      ∑ u ∈ T.V.erase T.root, D (T.par u) * d u - ∑ u ∈ T.V.erase T.root, D u * d u := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u hu
    obtain ⟨hur, huV⟩ := Finset.mem_erase.1 hu
    have := hohm u huV hur
    calc r u * d u ^ 2 = (r u * d u) * d u := by ring
      _ = _ := by rw [← this]; ring
  have h2 : ∑ u ∈ T.V.erase T.root, D (T.par u) * d u =
      ∑ u ∈ T.V.erase T.root, D u * d u := by
    rw [sum_by_parent hT (fun a b => D a * d b)]
    have hpt : ∀ v ∈ T.V, ∑ c ∈ T.children v, D v * d c =
        if v = T.root then 0 else D v * d v := by
      intro v hv
      rw [← Finset.mul_sum]
      by_cases hvl : v ∈ T.leaves
      · rw [(mem_leaves.1 hvl).2, Finset.sum_empty, mul_zero, hD v hvl, zero_mul]; simp
      · by_cases hvr : v = T.root
        · subst hvr; rw [hroot hvl, mul_zero, if_pos rfl]
        · rw [if_neg hvr, ← hkir v hv hvr hvl]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_erase_add _ _ (root_mem hT), if_pos rfl, add_zero]
    apply Finset.sum_congr rfl; intro v hv
    rw [if_neg (Finset.mem_erase.1 hv).1]
  have hE : ∑ u ∈ T.V.erase T.root, r u * d u ^ 2 = 0 := by rw [h1, h2, sub_self]
  have hnn : ∀ u ∈ T.V.erase T.root, 0 ≤ r u * d u ^ 2 := by
    intro u hu
    obtain ⟨hur, huV⟩ := Finset.mem_erase.1 hu
    exact mul_nonneg (hr u huV hur).le (sq_nonneg _)
  intro u hu hur
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hE u (Finset.mem_erase.2 ⟨hur, hu⟩)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (hr u hu hur).ne'
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
theorem sum_parts_flow (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (g θ : ℕ → ℝ)
    (hg : ∀ ℓ ∈ T.leaves, g ℓ = 0) (hθ : T.IsUnitFlowToLeaves u θ) :
    ∑ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u), (g (T.par v) - g v) * θ v = g u := by
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib, sum_by_parent_sub hT u (fun a b => g a * θ b), sum_desc_split hu,
    ← Finset.mul_sum, hθ.1, mul_one]
  have : ∑ w ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u), ∑ c ∈ T.children w, g w * θ c =
      ∑ w ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u), g w * θ w := by
    apply Finset.sum_congr rfl; intro w hw
    rw [← Finset.mul_sum]
    simp only [Finset.mem_filter] at hw
    by_cases hwl : w ∈ T.leaves
    · rw [hg w hwl]; ring
    · rw [← hθ.2 w hw.1 hw.2.1 hw.2.2 hwl]
  rw [this]; ring
theorem sum_sd_mass (hT : T.IsGameTree) (ρ H f : ℕ → ℝ) (hH : ∀ ℓ ∈ T.leaves, H ℓ = 0)
    (hpar : ∀ c ∈ T.V, c ≠ T.root → H (T.par c) = H c + ρ c)
    (hf : ∀ v ∈ T.V, v ∉ T.leaves → f v = 0) :
    ∀ u ∈ T.V, ∑ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u), ρ v * T.mass f v =
      H u * T.mass f u := by
  apply height_induction hT
  intro u hu ih
  rw [sum_strictDesc hT]
  have e1 : ∀ c ∈ T.children u, ∑ v ∈ T.V.filter (fun v => T.Desc v c), ρ v * T.mass f v =
      H u * T.mass f c := by
    intro c hc
    have hcm := mem_children.1 hc
    rw [sum_desc_split hcm.1, ih c hc, ← hcm.2.2, hpar c hcm.1 (child_ne_root hT hc)]; ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  by_cases hul : u ∈ T.leaves
  · rw [hH u hul]; ring
  · rw [mass_rec hT hu, hf u hu hul, zero_add]
end
end CollectiveTreeExploration.Async.ELEC


namespace CollectiveTreeExploration.Async.ELEC
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
def Hc (T : WTree) (k : ℕ) (u : ℕ) : ℝ :=
  T.Phi k (T.fracMin k) / k - ∑ v ∈ T.pathVerts u T.root, T.rho k v
def Vp (T : WTree) (k l : ℕ) (u : ℕ) : ℝ :=
  T.fracMin k l ^ pexp k / (k * eps k) -
    ∑ v ∈ T.pathVerts u T.root, T.netRes k v * T.mass (T.ydot k l) v
def Vv (T : WTree) (k l : ℕ) (u : ℕ) : ℝ := if u ∈ T.V then Vp T k l u else 0
def Asd (T : WTree) (k l : ℕ) (u : ℕ) : ℝ :=
  ∑ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u), T.rho k v * |T.mass (T.ydot k l) v|
theorem eps_pos {k : ℕ} (hk : 2 ≤ k) : 0 < eps k := by
  unfold eps
  apply div_pos (Real.log_pos (by norm_num))
  apply Real.log_pos
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith
theorem k_pos {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < k := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith
section Static
variable {k : ℕ} (hk : 2 ≤ k) {T : WTree} (hT : T.IsGameTree)
include hk hT
theorem y_config : T.IsFracConfig k (T.fracMin k) :=
  (Aux.fracMin_static k hk T hT).1.1
theorem y_leaf_pos {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) : 0 < T.fracMin k ℓ :=
  (Aux.fracMin_static k hk T hT).2.2.1 ℓ hℓ
theorem y_off : ∀ v ∈ T.V, v ∉ T.leaves → T.fracMin k v = 0 :=
  fun v _ hv => (y_config hk hT).1 v hv
theorem Y_pos {u : ℕ} (hu : u ∈ T.V) : 0 < T.mass (T.fracMin k) u := by
  obtain ⟨ℓ, hℓ, hd⟩ := exists_leaf_below hT hu
  exact lt_of_lt_of_le (y_leaf_pos hk hT hℓ)
    (le_mass_of_desc _ (y_config hk hT).2.1 (leaves_subset hℓ) hd)
theorem Y_root : T.mass (T.fracMin k) T.root = k := by
  rw [mass_root_leaves hT _ (y_config hk hT).1]; exact (y_config hk hT).2.2
theorem Y_kirch {u : ℕ} (hu : u ∈ T.V) (hul : u ∉ T.leaves) :
    T.mass (T.fracMin k) u = ∑ c ∈ T.children u, T.mass (T.fracMin k) c :=
  mass_internal hT hu _ (y_config hk hT).1 hul
theorem Y_mono {c u : ℕ} (hc : c ∈ T.V) (h : T.Desc c u) :
    T.mass (T.fracMin k) c ≤ T.mass (T.fracMin k) u :=
  mass_mono hT _ (y_config hk hT).2.1 hc h
theorem rho_pos {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) : 0 < T.rho k u :=
  mul_pos (len_pos hT hu hur) (Real.rpow_pos_of_pos (Y_pos hk hT hu) _)
theorem netRes_pos {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) : 0 < T.netRes k u :=
  div_pos (rho_pos hk hT hu hur) (Y_pos hk hT hu)
theorem netRes_mul {u : ℕ} (hu : u ∈ T.V) :
    T.netRes k u * T.mass (T.fracMin k) u = T.rho k u :=
  div_mul_cancel₀ _ (Y_pos hk hT hu).ne'
theorem FO {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) :
    ∑ v ∈ T.pathVerts ℓ T.root, T.rho k v = T.Phi k (T.fracMin k) / k :=
  (Aux.fracMin_static k hk T hT).2.2.2.1 ℓ hℓ
theorem Hc_leaf {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) : Hc T k ℓ = 0 := by
  unfold Hc; rw [FO hk hT hℓ, sub_self]
theorem sum_path_par (f : ℕ → ℝ) {c : ℕ} (hc : c ∈ T.V) (hcr : c ≠ T.root) :
    ∑ v ∈ T.pathVerts c T.root, f v = f c + ∑ v ∈ T.pathVerts (T.par c) T.root, f v := by
  rw [sum_pathVerts_split hT hc (desc_par c) (desc_root hT (par_mem hT hc)),
    pathVerts_par hT hc hcr, Finset.sum_singleton]
theorem Hc_par {c : ℕ} (hc : c ∈ T.V) (hcr : c ≠ T.root) :
    Hc T k (T.par c) = Hc T k c + T.rho k c := by
  unfold Hc; rw [sum_path_par hk hT _ hc hcr]; ring
theorem hgt_eq {u : ℕ} (hu : u ∈ T.V) : T.hgt k u = Hc T k u := by
  have hne : (T.leavesBelow u).Nonempty := by
    obtain ⟨ℓ, hℓ, hd⟩ := exists_leaf_below hT hu
    exact ⟨ℓ, by simp [WTree.leavesBelow, hℓ, hd]⟩
  unfold WTree.hgt; rw [dif_pos hne]
  have hm0 := Finset.min'_mem _ hne
  generalize (T.leavesBelow u).min' hne = ℓ at hm0 ⊢
  have hm : ℓ ∈ T.leaves ∧ T.Desc ℓ u := by
    unfold WTree.leavesBelow at hm0; exact Finset.mem_filter.1 hm0
  unfold WTree.approxHeightVia Hc
  have h1 := FO hk hT hm.1
  rw [sum_pathVerts_split hT (leaves_subset hm.1) hm.2 (desc_root hT hu)] at h1
  linarith
theorem Hc_nonneg : ∀ u ∈ T.V, 0 ≤ Hc T k u := by
  apply height_induction hT
  intro u hu ih
  by_cases hul : u ∈ T.leaves
  · rw [Hc_leaf hk hT hul]
  · obtain ⟨c, hc⟩ := children_nonempty hu hul
    have hcm := mem_children.1 hc
    have := Hc_par hk hT hcm.1 (child_ne_root hT hc)
    rw [hcm.2.2] at this
    rw [this]; have := ih c hc; have := rho_pos hk hT hcm.1 (child_ne_root hT hc); linarith
theorem Hc_par_pos {c : ℕ} (hc : c ∈ T.V) (hcr : c ≠ T.root) : 0 < Hc T k (T.par c) := by
  rw [Hc_par hk hT hc hcr]
  have := Hc_nonneg hk hT c hc; have := rho_pos hk hT hc hcr; linarith
theorem energy_star {u : ℕ} (hu : u ∈ T.V) :
    ∑ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u),
      T.netRes k v * (T.mass (T.fracMin k) v / T.mass (T.fracMin k) u) ^ 2 =
      Hc T k u / T.mass (T.fracMin k) u := by
  have hs := sum_sd_mass hT (T.rho k) (Hc T k) (T.fracMin k) (fun ℓ hℓ => Hc_leaf hk hT hℓ)
    (fun c hc hcr => Hc_par hk hT hc hcr) (y_off hk hT) u hu
  have hY := Y_pos hk hT hu
  have e : ∀ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u),
      T.netRes k v * (T.mass (T.fracMin k) v / T.mass (T.fracMin k) u) ^ 2 =
      T.rho k v * T.mass (T.fracMin k) v / T.mass (T.fracMin k) u ^ 2 := by
    intro v hv
    have hvV := (Finset.mem_filter.1 hv).1
    rw [← netRes_mul hk hT hvV]; field_simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, hs]
  field_simp
theorem effRes_eq {u : ℕ} (hu : u ∈ T.V) :
    T.effRes (T.netRes k) u = T.hgt k u / T.mass (T.fracMin k) u := by
  rw [hgt_eq hk hT hu]
  unfold WTree.effRes
  split_ifs with hul
  · rw [Hc_leaf hk hT hul, zero_div]
  have hY := Y_pos hk hT hu
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨fun v => T.mass (T.fracMin k) v / T.mass (T.fracMin k) u, ⟨?_, ?_⟩, ?_⟩
    · show ∑ c ∈ T.children u, T.mass (T.fracMin k) c / T.mass (T.fracMin k) u = 1
      rw [← Finset.sum_div, ← Y_kirch hk hT hu hul, div_self hY.ne']
    · intro v hv _ _ hvl
      show T.mass (T.fracMin k) v / T.mass (T.fracMin k) u =
        ∑ c ∈ T.children v, T.mass (T.fracMin k) c / T.mass (T.fracMin k) u
      rw [← Finset.sum_div, ← Y_kirch hk hT hv hvl]
    · exact energy_star hk hT hu
  · rintro x ⟨θ, hθ, rfl⟩
    have hθ' : T.IsUnitFlowToLeaves u θ := hθ
    have key : ∑ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u),
        T.netRes k v * θ v * (T.mass (T.fracMin k) v / T.mass (T.fracMin k) u) =
        Hc T k u / T.mass (T.fracMin k) u := by
      have hp := sum_parts_flow hT hu (Hc T k) θ (fun ℓ hℓ => Hc_leaf hk hT hℓ) hθ'
      rw [← hp, Finset.sum_div]
      apply Finset.sum_congr rfl; intro v hv
      have hvV := (Finset.mem_filter.1 hv).1
      have hvr := sd_ne_root hv hT
      rw [Hc_par hk hT hvV hvr, ← netRes_mul hk hT hvV]; ring
    have hle : ∑ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u),
        (2 * (T.netRes k v * θ v * (T.mass (T.fracMin k) v / T.mass (T.fracMin k) u)) -
          T.netRes k v * (T.mass (T.fracMin k) v / T.mass (T.fracMin k) u) ^ 2) ≤
        ∑ v ∈ T.V.filter (fun v => T.Desc v u ∧ v ≠ u), T.netRes k v * θ v ^ 2 := by
      apply Finset.sum_le_sum; intro v hv
      have hvV := (Finset.mem_filter.1 hv).1
      have hr := (netRes_pos hk hT hvV (sd_ne_root hv hT)).le
      nlinarith [mul_nonneg hr (sq_nonneg (θ v -
        T.mass (T.fracMin k) v / T.mass (T.fracMin k) u))]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, key, energy_star hk hT hu] at hle
    show Hc T k u / T.mass (T.fracMin k) u ≤ _
    linarith
end Static
end
end CollectiveTreeExploration.Async.ELEC


namespace CollectiveTreeExploration.Async.ELEC
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
section Dyn
variable {k : ℕ} (hk : 2 ≤ k) {T : WTree} (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root)
include hk hT hl hlr
theorem z_off : ∀ v, v ∉ T.leaves → T.ydot k l v = 0 :=
  (Aux.fracMin_deriv k hk T hT l hl hlr).2.2.1
theorem Z_root : T.mass (T.ydot k l) T.root = 0 := by
  rw [mass_root_leaves hT _ (z_off hk hT hl hlr)]
  exact (Aux.fracMin_deriv k hk T hT l hl hlr).2.2.2.1
theorem Z_kirch {u : ℕ} (hu : u ∈ T.V) (hul : u ∉ T.leaves) :
    T.mass (T.ydot k l) u = ∑ c ∈ T.children u, T.mass (T.ydot k l) c :=
  mass_internal hT hu _ (z_off hk hT hl hlr) hul
theorem Z_root_children (hr : T.root ∉ T.leaves) :
    ∑ c ∈ T.children T.root, T.mass (T.ydot k l) c = 0 := by
  rw [← Z_kirch hk hT hl hlr (root_mem hT) hr, Z_root hk hT hl hlr]
theorem phiDot_eq : T.phiDot k l = T.fracMin k l ^ pexp k :=
  (Aux.fracMin_deriv k hk T hT l hl hlr).2.1.deriv
theorem path_sum_leaf {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) :
    ∑ u ∈ T.pathVerts ℓ T.root, T.netRes k u * T.mass (T.ydot k l) u =
      (T.fracMin k l ^ pexp k / k - (if ℓ = l then T.fracMin k l ^ eps k else 0)) / eps k := by
  have h5 := (Aux.fracMin_deriv k hk T hT l hl hlr).2.2.2.2 ℓ hℓ
  have he := eps_pos hk
  have e : ∑ u ∈ T.pathVerts ℓ T.root,
      eps k * (T.rho k u / T.mass (T.fracMin k) u) * T.mass (T.ydot k l) u =
      eps k * ∑ u ∈ T.pathVerts ℓ T.root, T.netRes k u * T.mass (T.ydot k l) u := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; unfold WTree.netRes; ring
  rw [e] at h5
  rw [eq_div_iff he.ne']
  linear_combination h5
theorem Vp_leaf {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) : Vp T k l ℓ = T.netVolt k l ℓ := by
  unfold Vp WTree.netVolt
  rw [path_sum_leaf hk hT hl hlr hℓ]
  have he := eps_pos hk
  have hkp := k_pos hk
  split_ifs <;> field_simp <;> ring
theorem Vp_ohm {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) :
    Vp T k l (T.par u) - Vp T k l u = T.netRes k u * T.mass (T.ydot k l) u := by
  unfold Vp; rw [sum_path_par hk hT _ hu hur]; ring
theorem Vp_root : Vp T k l T.root = T.fracMin k l ^ pexp k / (k * eps k) := by
  unfold Vp; rw [pathVerts_self hT, Finset.sum_empty, sub_zero]
theorem Vp_l : Vp T k l l = T.fracMin k l ^ eps k / eps k := by
  rw [Vp_leaf hk hT hl hlr hl]; unfold WTree.netVolt; rw [if_pos rfl]
theorem isCurrent_Z : T.IsCurrent (T.netRes k) (T.netVolt k l) (T.mass (T.ydot k l)) :=
  ⟨Z_root_children hk hT hl hlr, fun u hu _ hul => Z_kirch hk hT hl hlr hu hul,
    ⟨Vp T k l, fun ℓ hℓ => Vp_leaf hk hT hl hlr hℓ, fun u hu hur => Vp_ohm hk hT hl hlr hu hur⟩⟩
theorem current_unique (i : ℕ → ℝ) (hi : T.IsCurrent (T.netRes k) (T.netVolt k l) i) :
    ∀ u ∈ T.V, u ≠ T.root → i u = T.mass (T.ydot k l) u := by
  obtain ⟨h1, h2, V', hV1, hV2⟩ := hi
  have := energy_zero hT (T.netRes k) (fun u => i u - T.mass (T.ydot k l) u)
    (fun u => V' u - Vp T k l u) (fun u hu hur => netRes_pos hk hT hu hur)
    (fun ℓ hℓ => by rw [hV1 ℓ hℓ, Vp_leaf hk hT hl hlr hℓ, sub_self])
    (fun u hu hur => by
      have a := hV2 u hu hur; have b := Vp_ohm hk hT hl hlr hu hur
      rw [mul_sub]; linarith)
    (fun hr => by
      rw [Finset.sum_sub_distrib, h1 hr, Z_root_children hk hT hl hlr hr, sub_self])
    (fun u hu hur hul => by
      rw [Finset.sum_sub_distrib, ← h2 u hu hur hul, ← Z_kirch hk hT hl hlr hu hul])
  intro u hu hur
  have := this u hu hur; linarith
theorem isVoltage_Vv : T.IsVoltage (T.netRes k) (T.netVolt k l) (Vv T k l) := by
  refine ⟨fun u hu => by unfold Vv; rw [if_neg hu], fun ℓ hℓ => ?_, fun u hu hul => ?_⟩
  · unfold Vv; rw [if_pos (leaves_subset hℓ)]; exact Vp_leaf hk hT hl hlr hℓ
  · have e : ∀ c ∈ T.children u, (Vv T k l u - Vv T k l c) / T.netRes k c =
        T.mass (T.ydot k l) c := by
      intro c hc
      have hcm := mem_children.1 hc
      have hcr := child_ne_root hT hc
      unfold Vv; rw [if_pos hu, if_pos hcm.1]
      have := Vp_ohm hk hT hl hlr hcm.1 hcr
      rw [hcm.2.2] at this
      rw [this, mul_div_cancel_left₀ _ (netRes_pos hk hT hcm.1 hcr).ne']
    rw [Finset.sum_congr rfl e, ← Z_kirch hk hT hl hlr hu hul]
    split_ifs with hur
    · subst hur; exact Z_root hk hT hl hlr
    · unfold Vv; rw [if_pos hu, if_pos (par_mem hT hu), Vp_ohm hk hT hl hlr hu hur,
        mul_div_cancel_left₀ _ (netRes_pos hk hT hu hur).ne']
theorem voltage_unique (V' : ℕ → ℝ) (hV : T.IsVoltage (T.netRes k) (T.netVolt k l) V') :
    V' = Vv T k l := by
  obtain ⟨h0, hL, hH⟩ := hV
  set i : ℕ → ℝ := fun u => (V' (T.par u) - V' u) / T.netRes k u with hi_def
  have hcur : T.IsCurrent (T.netRes k) (T.netVolt k l) i := by
    refine ⟨fun hr => ?_, fun u hu hur hul => ?_, ⟨V', hL, fun u hu hur => ?_⟩⟩
    · have := hH T.root (root_mem hT) hr
      rw [if_pos rfl] at this
      rw [← this]; apply Finset.sum_congr rfl; intro c hc
      simp only [hi_def]; rw [(mem_children.1 hc).2.2]
    · have := hH u hu hul
      rw [if_neg hur] at this
      simp only [hi_def]; rw [← this]; apply Finset.sum_congr rfl; intro c hc
      rw [(mem_children.1 hc).2.2]
    · simp only [hi_def]; rw [mul_div_cancel₀ _ (netRes_pos hk hT hu hur).ne']
  have hiZ := current_unique hk hT hl hlr i hcur
  have hall : ∀ u ∈ T.V, V' u = Vp T k l u := by
    intro u hu
    obtain ⟨ℓ, hℓ, hd⟩ := exists_leaf_below hT hu
    have hℓV := leaves_subset hℓ
    refine anc_induction hT (l := ℓ) (fun w => V' w = Vp T k l w) ?_ ?_ u hd
    · rw [hL ℓ hℓ, Vp_leaf hk hT hl hlr hℓ]
    · intro w hw hwr ih
      have hwV := desc_mem hT hℓV hw
      have a := hiZ w hwV hwr
      simp only [hi_def] at a
      have b := Vp_ohm hk hT hl hlr hwV hwr
      have hr := (netRes_pos hk hT hwV hwr).ne'
      rw [div_eq_iff hr] at a
      show V' (T.par w) = Vp T k l (T.par w)
      linarith
  funext u
  unfold Vv
  split_ifs with hu
  · exact hall u hu
  · exact h0 u hu
theorem networkVoltage_eq : T.networkVoltage k l = Vv T k l := by
  have hex : ∃ V, T.IsVoltage (T.netRes k) (T.netVolt k l) V :=
    ⟨_, isVoltage_Vv hk hT hl hlr⟩
  unfold WTree.networkVoltage WTree.voltage
  rw [dif_pos hex]
  exact voltage_unique hk hT hl hlr _ (Classical.choose_spec hex)
theorem step_id {c : ℕ} (hc : c ∈ T.V) (hcr : c ≠ T.root) :
    Vp T k l (T.par c) * T.mass (T.fracMin k) c - Hc T k (T.par c) * T.mass (T.ydot k l) c =
      Vp T k l c * T.mass (T.fracMin k) c - Hc T k c * T.mass (T.ydot k l) c := by
  have a := Vp_ohm hk hT hl hlr hc hcr
  have b := Hc_par hk hT hc hcr
  have d := netRes_mul hk hT hc
  have a' : Vp T k l (T.par c) = Vp T k l c + T.netRes k c * T.mass (T.ydot k l) c := by
    linarith
  rw [a', b, ← d]; ring
theorem F_eq : ∀ u ∈ T.V,
    Vp T k l u * T.mass (T.fracMin k) u - Hc T k u * T.mass (T.ydot k l) u =
      if T.Desc l u then T.fracMin k l * Vp T k l l else 0 := by
  set g : ℕ → ℝ := fun v => if v = l then T.fracMin k l * Vp T k l l else 0 with hg
  have hmass : ∀ u ∈ T.V, T.mass g u = if T.Desc l u then T.fracMin k l * Vp T k l l else 0 := by
    intro u _
    unfold WTree.mass
    rw [hg, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, leaves_subset hl, true_and]
  have key : ∀ u ∈ T.V,
      Vp T k l u * T.mass (T.fracMin k) u - Hc T k u * T.mass (T.ydot k l) u = T.mass g u := by
    apply height_induction hT
    intro u hu ih
    by_cases hul : u ∈ T.leaves
    · rw [mass_leaf hT hul (T.fracMin k), mass_leaf hT hul g, Hc_leaf hk hT hul, zero_mul,
        sub_zero, Vp_leaf hk hT hl hlr hul, hg]
      dsimp only
      unfold WTree.netVolt
      split_ifs with h
      · subst h; rw [Vp_l hk hT hl hlr]; ring
      · ring
    · rw [mass_rec hT hu g, Y_kirch hk hT hu hul, Z_kirch hk hT hl hlr hu hul,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hgu : g u = 0 := by
        rw [hg]; simp only; rw [if_neg]; rintro rfl; exact hul hl
      rw [hgu, zero_add]
      apply Finset.sum_congr rfl; intro c hc
      have hcm := mem_children.1 hc
      have := step_id hk hT hl hlr hcm.1 (child_ne_root hT hc)
      rw [hcm.2.2] at this
      rw [this, ih c hc]
  intro u hu; rw [key u hu, hmass u hu]
theorem Vp_root_nonneg : 0 ≤ Vp T k l T.root := by
  rw [Vp_root hk hT hl hlr]
  apply div_nonneg (Real.rpow_nonneg ((y_config hk hT).2.1 l) _) 
  exact mul_nonneg (k_pos hk).le (eps_pos hk).le
theorem signs : ∀ u ∈ T.V, 0 ≤ Vp T k l u ∧ (T.Desc l u → T.mass (T.ydot k l) u ≤ 0) ∧
    (¬ T.Desc l u → 0 ≤ T.mass (T.ydot k l) u) := by
  apply depth_induction hT
  · refine ⟨Vp_root_nonneg hk hT hl hlr, fun _ => ?_, fun _ => ?_⟩ <;>
      rw [Z_root hk hT hl hlr]
  · intro u hu hur ih
    obtain ⟨ihV, ihA, -⟩ := ih
    have hw := par_mem hT hu
    have st := step_id hk hT hl hlr hu hur
    have Fu := F_eq hk hT hl hlr u hu
    have Fw := F_eq hk hT hl hlr (T.par u) hw
    have ohm := Vp_ohm hk hT hl hlr hu hur
    have hHw := Hc_par_pos hk hT hu hur
    have hHu := Hc_nonneg hk hT u hu
    have hYu := Y_pos hk hT hu
    have hr := netRes_pos hk hT hu hur
    by_cases hd : T.Desc l u
    · have hdw : T.Desc l (T.par u) := desc_trans hd (desc_par u)
      rw [if_pos hd] at Fu; rw [if_pos hdw] at Fw
      have hZw := ihA hdw
      have hHw0 := Hc_nonneg hk hT _ hw
      have hYm := Y_mono hk hT hu (desc_par u)
      have h1 : Vp T k l (T.par u) * T.mass (T.fracMin k) (T.par u) ≤
          T.fracMin k l * Vp T k l l := by nlinarith
      have h2 : Vp T k l (T.par u) * T.mass (T.fracMin k) u ≤
          Vp T k l (T.par u) * T.mass (T.fracMin k) (T.par u) :=
        mul_le_mul_of_nonneg_left hYm ihV
      have hZu : T.mass (T.ydot k l) u ≤ 0 := by
        by_contra hcon; push Not at hcon
        have : 0 < Hc T k (T.par u) * T.mass (T.ydot k l) u := mul_pos hHw hcon
        linarith
      refine ⟨?_, fun _ => hZu, fun h => absurd hd h⟩
      have : T.netRes k u * T.mass (T.ydot k l) u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le hZu
      linarith
    · rw [if_neg hd] at Fu
      have hZu : 0 ≤ T.mass (T.ydot k l) u := by
        by_contra hcon; push Not at hcon
        have : Hc T k (T.par u) * T.mass (T.ydot k l) u < 0 := mul_neg_of_pos_of_neg hHw hcon
        have : 0 ≤ Vp T k l (T.par u) * T.mass (T.fracMin k) u := mul_nonneg ihV hYu.le
        linarith
      refine ⟨?_, fun h => absurd h hd, fun _ => hZu⟩
      have : 0 ≤ Vp T k l u * T.mass (T.fracMin k) u := by
        have := mul_nonneg hHu hZu; linarith
      by_contra hcon; push Not at hcon
      have : Vp T k l u * T.mass (T.fracMin k) u < 0 := mul_neg_of_neg_of_pos hcon hYu
      linarith
end Dyn
end
end CollectiveTreeExploration.Async.ELEC


namespace CollectiveTreeExploration.Async.ELEC
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
section Bound
variable {k : ℕ} (hk : 2 ≤ k) {T : WTree} (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root)
include hk hT hl hlr
theorem off_subtree {c : ℕ} (hc : c ∈ T.V) (hnd : ¬ T.Desc l c) :
    ∑ v ∈ T.V.filter (fun v => T.Desc v c), T.rho k v * |T.mass (T.ydot k l) v| =
      (T.rho k c + Hc T k c) * T.mass (T.ydot k l) c := by
  have e : ∀ v ∈ T.V.filter (fun v => T.Desc v c),
      T.rho k v * |T.mass (T.ydot k l) v| = T.rho k v * T.mass (T.ydot k l) v := by
    intro v hv
    obtain ⟨hvV, hvc⟩ := Finset.mem_filter.1 hv
    have hnv : ¬ T.Desc l v := fun h => hnd (desc_trans h hvc)
    rw [abs_of_nonneg ((signs hk hT hl hlr v hvV).2.2 hnv)]
  rw [Finset.sum_congr rfl e, sum_desc_split hc,
    sum_sd_mass hT (T.rho k) (Hc T k) (T.ydot k l) (fun ℓ hℓ => Hc_leaf hk hT hℓ)
      (fun c hc hcr => Hc_par hk hT hc hcr) (fun v _ hv => z_off hk hT hl hlr v hv) c hc]
  ring
theorem a_pos : 0 < T.fracMin k l * Vp T k l l := by
  rw [Vp_l hk hT hl hlr]
  have hy := y_leaf_pos hk hT hl
  exact mul_pos hy (div_pos (Real.rpow_pos_of_pos hy _) (eps_pos hk))
theorem Vp_par_bound {w : ℕ} (hw : w ∈ T.V) (hd : T.Desc l w) :
    Vp T k l w * T.mass (T.fracMin k) w ≤ T.fracMin k l * Vp T k l l := by
  have F := F_eq hk hT hl hlr w hw
  rw [if_pos hd] at F
  have hZ := (signs hk hT hl hlr w hw).2.1 hd
  have hH := Hc_nonneg hk hT w hw
  nlinarith
theorem anc_bound : ∀ u, T.Desc l u →
    Asd T k l u + Hc T k u * T.mass (T.ydot k l) u ≤
      2 * (T.fracMin k l * Vp T k l l) *
        Real.log (T.mass (T.fracMin k) u / T.fracMin k l) := by
  have hlV := leaves_subset hl
  have hy := y_leaf_pos hk hT hl
  apply anc_induction hT (l := l)
  · unfold Asd
    rw [sum_strictDesc hT, (mem_leaves.1 hl).2, Finset.sum_empty, Hc_leaf hk hT hl,
      mass_leaf hT hl (T.fracMin k), div_self hy.ne', Real.log_one]
    simp
  · intro u hd hur ih
    have hu := desc_mem hT hlV hd
    have hw := par_mem hT hu
    have huc := mem_children_par hT hu hur
    have hwl : T.par u ∉ T.leaves := by
      intro h; rw [(mem_leaves.1 h).2] at huc; simp at huc
    have hdw : T.Desc l (T.par u) := desc_trans hd (desc_par u)
    have hA : Asd T k l (T.par u) =
        -(T.rho k u * T.mass (T.ydot k l) u) + Asd T k l u +
          Hc T k (T.par u) * (T.mass (T.ydot k l) (T.par u) - T.mass (T.ydot k l) u) := by
      unfold Asd
      rw [sum_strictDesc hT, ← Finset.add_sum_erase _ _ huc, sum_desc_split hu,
        abs_of_nonpos ((signs hk hT hl hlr u hu).2.1 hd)]
      have e : ∀ c ∈ (T.children (T.par u)).erase u,
          ∑ v ∈ T.V.filter (fun v => T.Desc v c), T.rho k v * |T.mass (T.ydot k l) v| =
            Hc T k (T.par u) * T.mass (T.ydot k l) c := by
        intro c hc
        obtain ⟨hcu, hc'⟩ := Finset.mem_erase.1 hc
        have hcm := mem_children.1 hc'
        have hnd : ¬ T.Desc l c := fun h => hcu (child_unique hT hc' huc h hd)
        rw [off_subtree hk hT hl hlr hcm.1 hnd, ← hcm.2.2,
          Hc_par hk hT hcm.1 (child_ne_root hT hc')]
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_erase_eq_sub huc,
        ← Z_kirch hk hT hl hlr hw hwl]
      ring
    have hHp := Hc_par hk hT hu hur
    have st := step_id hk hT hl hlr hu hur
    have Fu := F_eq hk hT hl hlr u hu
    have Fw := F_eq hk hT hl hlr (T.par u) hw
    rw [if_pos hd] at Fu
    rw [if_pos hdw] at Fw
    have hdiff : Hc T k (T.par u) * (T.mass (T.ydot k l) (T.par u) - T.mass (T.ydot k l) u) =
        Vp T k l (T.par u) *
          (T.mass (T.fracMin k) (T.par u) - T.mass (T.fracMin k) u) := by
      linear_combination st + Fu - Fw
    have hVw := (signs hk hT hl hlr (T.par u) hw).1
    have hVb := Vp_par_bound hk hT hl hlr hw hdw
    have hYu := Y_pos hk hT hu
    have hYw := Y_pos hk hT hw
    have hYm := Y_mono hk hT hu (desc_par u)
    have ha := a_pos hk hT hl hlr
    set a := T.fracMin k l * Vp T k l l
    have hlog := Real.one_sub_inv_le_log_of_pos
      (div_pos hYw hYu : 0 < T.mass (T.fracMin k) (T.par u) / T.mass (T.fracMin k) u)
    rw [inv_div] at hlog
    have hstep : Vp T k l (T.par u) *
        (T.mass (T.fracMin k) (T.par u) - T.mass (T.fracMin k) u) ≤
        a * Real.log (T.mass (T.fracMin k) (T.par u) / T.mass (T.fracMin k) u) := by
      have e1 : Vp T k l (T.par u) *
          (T.mass (T.fracMin k) (T.par u) - T.mass (T.fracMin k) u) =
          (Vp T k l (T.par u) * T.mass (T.fracMin k) (T.par u)) *
            (1 - T.mass (T.fracMin k) u / T.mass (T.fracMin k) (T.par u)) := by
        field_simp
      have hnn : 0 ≤ 1 - T.mass (T.fracMin k) u / T.mass (T.fracMin k) (T.par u) := by
        rw [sub_nonneg, div_le_one hYw]; exact hYm
      rw [e1]
      calc _ ≤ a * (1 - T.mass (T.fracMin k) u / T.mass (T.fracMin k) (T.par u)) :=
            mul_le_mul_of_nonneg_right hVb hnn
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog ha.le
    have hsplit : Real.log (T.mass (T.fracMin k) (T.par u) / T.fracMin k l) =
        Real.log (T.mass (T.fracMin k) u / T.fracMin k l) +
          Real.log (T.mass (T.fracMin k) (T.par u) / T.mass (T.fracMin k) u) := by
      rw [Real.log_div hYw.ne' hy.ne', Real.log_div hYu.ne' hy.ne',
        Real.log_div hYw.ne' hYu.ne']; ring
    rw [hsplit, hA]
    have : Asd T k l u + Hc T k u * T.mass (T.ydot k l) u ≤
        2 * a * Real.log (T.mass (T.fracMin k) u / T.fracMin k l) := ih
    have e2 : -(T.rho k u * T.mass (T.ydot k l) u) + Asd T k l u +
        Hc T k (T.par u) * (T.mass (T.ydot k l) (T.par u) - T.mass (T.ydot k l) u) +
        Hc T k (T.par u) * T.mass (T.ydot k l) (T.par u) =
        (Asd T k l u + Hc T k u * T.mass (T.ydot k l) u) +
          2 * (Hc T k (T.par u) * (T.mass (T.ydot k l) (T.par u) - T.mass (T.ydot k l) u)) := by
      rw [hHp]; ring
    rw [e2, hdiff]
    nlinarith
theorem two_a : 2 * (T.fracMin k l * Vp T k l l) = 2 * T.fracMin k l ^ pexp k / eps k := by
  rw [Vp_l hk hT hl hlr]
  have hy := y_leaf_pos hk hT hl
  unfold pexp
  rw [Real.rpow_add hy, Real.rpow_one]
  ring
theorem rhoNorm_eq : T.rhoNormYdot k l = Asd T k l T.root := by
  unfold WTree.rhoNormYdot Asd; rw [sd_root hT]
theorem L38 : T.rhoNormYdot k l ≤
    2 * T.fracMin k l ^ pexp k / eps k * Real.log (k / T.fracMin k l) := by
  have := anc_bound hk hT hl hlr T.root (desc_root hT (leaves_subset hl))
  rw [Z_root hk hT hl hlr, mul_zero, add_zero, Y_root hk hT, two_a hk hT hl hlr] at this
  rw [rhoNorm_eq hk hT hl hlr]; exact this
theorem y_le_k : T.fracMin k l ≤ k := by
  rw [← Y_root hk hT]
  exact le_mass_of_desc _ (y_config hk hT).2.1 (leaves_subset hl) (desc_root hT (leaves_subset hl))
theorem L39 (hpar : 2 * T.fracMin k l ≤ T.mass (T.fracMin k) (T.par l)) :
    T.rhoNormYdot k l ≤
      4 * T.rho k l * (-T.mass (T.ydot k l) l) * Real.log (k / T.fracMin k l) := by
  have hlV := leaves_subset hl
  have hy := y_leaf_pos hk hT hl
  have h38 := L38 hk hT hl hlr
  rw [← two_a hk hT hl hlr] at h38
  have hw := par_mem hT hlV
  have hVb := Vp_par_bound hk hT hl hlr hw (desc_par l)
  have hVw := (signs hk hT hl hlr (T.par l) hw).1
  have ohm := Vp_ohm hk hT hl hlr hlV hlr
  have hrm := netRes_mul hk hT hlV
  rw [mass_leaf hT hl] at hrm
  have ha := a_pos hk hT hl hlr
  have hVl : 0 < Vp T k l l := by
    rcases (mul_pos_iff.1 ha) with h | h
    · exact h.2
    · exact absurd h.1 (not_lt.2 hy.le)
  have h1 : Vp T k l (T.par l) * (2 * T.fracMin k l) ≤ T.fracMin k l * Vp T k l l :=
    le_trans (mul_le_mul_of_nonneg_left hpar hVw) hVb
  have h2 : 2 * Vp T k l (T.par l) ≤ Vp T k l l := by nlinarith
  have h3 : T.fracMin k l * Vp T k l l ≤ 2 * (T.rho k l * (-T.mass (T.ydot k l) l)) := by
    rw [← hrm]
    have : T.netRes k l * T.mass (T.ydot k l) l ≤ -(Vp T k l l / 2) := by linarith
    nlinarith
  have hlog : 0 ≤ Real.log (k / T.fracMin k l) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hy, one_mul]; exact y_le_k hk hT hl hlr
  calc T.rhoNormYdot k l ≤ 2 * (T.fracMin k l * Vp T k l l) * Real.log (k / T.fracMin k l) := h38
    _ ≤ 2 * (2 * (T.rho k l * (-T.mass (T.ydot k l) l))) * Real.log (k / T.fracMin k l) := by
      apply mul_le_mul_of_nonneg_right _ hlog; linarith
    _ = _ := by ring
end Bound
end
end CollectiveTreeExploration.Async.ELEC


open CollectiveTreeExploration.Async
theorem solution (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) :
    (∃! y : ℕ → ℝ, T.IsFracMinimizer k y) ∧
    (∀ ℓ ∈ T.leaves, 0 < T.fracMin k ℓ) ∧
    ∀ l ∈ T.leaves, l ≠ T.root →
      (∀ v : ℕ, HasDerivAt (fun L : ℝ => (T.setLen l L).fracMin k v) (T.ydot k l v) (T.len l)) ∧
      (∀ u ∈ T.pathVerts l T.root, T.mass (T.ydot k l) u ≤ 0) ∧
      (∀ u ∈ T.V, u ∉ T.pathVerts l T.root → 0 ≤ T.mass (T.ydot k l) u) := by
  have hs := Aux.fracMin_static k hk T hT
  refine ⟨⟨T.fracMin k, hs.1, fun y hy => hs.2.1 y hy⟩, hs.2.2.1, fun l hl hlr => ?_⟩
  refine ⟨(Aux.fracMin_deriv k hk T hT l hl hlr).1, fun u hu => ?_, fun u hu hnp => ?_⟩
  · obtain ⟨huV, hd, -, -⟩ := ELEC.mem_pathVerts.1 hu
    exact (ELEC.signs hk hT hl hlr u huV).2.1 hd
  · by_cases hd : T.Desc l u
    · have hur : u = T.root := by
        by_contra hne
        exact hnp (ELEC.mem_pathVerts.2 ⟨hu, hd, ELEC.desc_root hT hu, hne⟩)
      rw [hur, ELEC.Z_root hk hT hl hlr]
    · exact (ELEC.signs hk hT hl hlr u hu).2.2 hd
