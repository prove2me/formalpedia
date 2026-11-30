-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_6_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:23:43.318131+00:00
-- url     : https://prove2.me/submissions/20b5e473-a846-4299-9397-c8414b39c209

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset

section Bern

variable {α : Type*} [DecidableEq α]

/-- Mass of `S ⊆ O` under independent Bernoulli(`p`) inclusion of the elements of `O`. -/
def bw (p : ℝ) (O S : Finset α) : ℝ := p ^ S.card * (1 - p) ^ (O.card - S.card)

/-- Expectation of `h` under the product Bernoulli(`p`) law on subsets of `O`. -/
def Ex (p : ℝ) (O : Finset α) (h : Finset α → ℝ) : ℝ := ∑ S ∈ O.powerset, bw p O S * h S

theorem Ex_congr (p : ℝ) (O : Finset α) (h h' : Finset α → ℝ) (hh : ∀ S ⊆ O, h S = h' S) :
    Ex p O h = Ex p O h' := by
  unfold Ex
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [hh S (Finset.mem_powerset.1 hS)]

theorem Ex_const (p : ℝ) (O : Finset α) (c : ℝ) : Ex p O (fun _ => c) = c := by
  unfold Ex bw
  rw [← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow]; simp

theorem Ex_mono (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (O : Finset α) (h h' : Finset α → ℝ)
    (hh : ∀ S ⊆ O, h S ≤ h' S) : Ex p O h ≤ Ex p O h' := by
  unfold Ex
  refine Finset.sum_le_sum fun S hS => ?_
  have : 0 ≤ bw p O S := by unfold bw; have : 0 ≤ 1 - p := by linarith
                            positivity
  exact mul_le_mul_of_nonneg_left (hh S (Finset.mem_powerset.1 hS)) this

theorem Ex_empty (p : ℝ) (h : Finset α → ℝ) : Ex p (∅ : Finset α) h = h ∅ := by
  unfold Ex bw; simp

theorem Ex_split (p : ℝ) (X Y : Finset α) (hXY : Disjoint X Y) (h : Finset α → ℝ) :
    Ex p (X ∪ Y) h = Ex p X (fun A => Ex p Y (fun B => h (A ∪ B))) := by
  unfold Ex
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product' (f := fun A B => bw p X A * (bw p Y B * h (A ∪ B)))]
  symm
  refine Finset.sum_nbij' (fun AB => AB.1 ∪ AB.2) (fun S => (S ∩ X, S ∩ Y)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    simp only [Finset.mem_powerset]
    exact Finset.union_subset_union hAB.1 hAB.2
  · intro S hS
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    have hBX : B ∩ X = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]
      exact (hXY.mono_right hAB.2).symm
    have hAY : A ∩ Y = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]
      exact hXY.mono_left hAB.1
    simp only [Finset.union_inter_distrib_right, hBX, hAY, Finset.union_empty, Finset.empty_union,
      Finset.inter_eq_left.2 hAB.1, Finset.inter_eq_left.2 hAB.2]
  · intro S hS
    simp only [Finset.mem_powerset] at hS
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hS]
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    simp only
    have hdis : Disjoint A B := (hXY.mono_left hAB.1).mono_right hAB.2
    unfold bw
    rw [Finset.card_union_of_disjoint hdis, Finset.card_union_of_disjoint hXY]
    have h1 := Finset.card_le_card hAB.1
    have h2 := Finset.card_le_card hAB.2
    rw [show X.card + Y.card - (A.card + B.card) = (X.card - A.card) + (Y.card - B.card) by omega,
      pow_add, pow_add]
    ring

/-- If `h` only looks at `S ∩ Z`, the expectation over `O ⊇ Z` equals that over `Z`. -/
theorem Ex_local (p : ℝ) (O Z : Finset α) (hZ : Z ⊆ O) (h : Finset α → ℝ)
    (hloc : ∀ S ⊆ O, h S = h (S ∩ Z)) : Ex p O h = Ex p Z h := by
  have hO : O = Z ∪ (O \ Z) := (Finset.union_sdiff_of_subset hZ).symm
  have hd : Disjoint Z (O \ Z) := Finset.disjoint_sdiff
  rw [hO, Ex_split p Z (O \ Z) hd]
  refine Ex_congr p Z _ _ fun A hA => ?_
  rw [Ex_congr p (O \ Z) _ (fun _ => h A), Ex_const]
  intro B hB
  have hsub : A ∪ B ⊆ O := by
    rw [hO]; exact Finset.union_subset_union hA hB
  rw [hloc _ hsub]
  congr 1
  have hBZ : B ∩ Z = ∅ := by
    rw [← Finset.disjoint_iff_inter_eq_empty]
    exact (hd.mono_right hB).symm
  rw [Finset.union_inter_distrib_right, hBZ, Finset.union_empty, Finset.inter_eq_left.2 hA]

/-- The probability that the random subset is empty, as a two-valued expectation. -/
theorem Ex_ite_empty (p : ℝ) (O : Finset α) (a b : ℝ) :
    Ex p O (fun B => if B = ∅ then a else b) = (1 - p) ^ O.card * a + (1 - (1 - p) ^ O.card) * b := by
  have : (fun B : Finset α => if B = ∅ then a else b) =
      fun B => b + (if B = ∅ then a - b else 0) := by
    funext B; split_ifs <;> ring
  rw [this]
  unfold Ex
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 := Ex_const p O b
  unfold Ex at h1
  rw [h1]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.empty_mem_powerset, if_true]
  unfold bw; simp; ring

end Bern

/-! ## The binomial operator -/

/-- `Kb q m φ = 𝔼 φ(Bin(m, q))`, defined by peeling one trial. -/
def Kb (q : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, φ => φ 0
  | m + 1, φ => Kb q m (fun b => (1 - q) * φ b + q * φ (b + 1))

theorem Kb_succ (q : ℝ) (m : ℕ) (φ : ℕ → ℝ) :
    Kb q (m + 1) φ = Kb q m (fun b => (1 - q) * φ b + q * φ (b + 1)) := rfl

theorem Kb_congr (q : ℝ) (m : ℕ) (φ ψ : ℕ → ℝ) (h : ∀ b ≤ m, φ b = ψ b) : Kb q m φ = Kb q m ψ := by
  induction m generalizing φ ψ with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    rw [Kb_succ, Kb_succ]
    exact ih _ _ fun b hb => by rw [h b (by omega), h (b + 1) (by omega)]

theorem Kb_const (q : ℝ) (m : ℕ) (c : ℝ) : Kb q m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Kb_succ]
    have : (fun _ : ℕ => (1 - q) * c + q * c) = fun _ => c := by funext; ring
    rw [this, ih]

theorem Kb_add (q : ℝ) (m : ℕ) (φ ψ : ℕ → ℝ) :
    Kb q m (fun b => φ b + ψ b) = Kb q m φ + Kb q m ψ := by
  induction m generalizing φ ψ with
  | zero => rfl
  | succ m ih =>
    rw [Kb_succ, Kb_succ, Kb_succ, ← ih]
    congr 1; funext b; ring

theorem Kb_smul (q : ℝ) (m : ℕ) (c : ℝ) (φ : ℕ → ℝ) :
    Kb q m (fun b => c * φ b) = c * Kb q m φ := by
  induction m generalizing φ with
  | zero => rfl
  | succ m ih =>
    rw [Kb_succ, Kb_succ, ← ih]
    congr 1; funext b; ring

theorem Kb_mono (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) (φ ψ : ℕ → ℝ)
    (h : ∀ b ≤ m, φ b ≤ ψ b) : Kb q m φ ≤ Kb q m ψ := by
  induction m generalizing φ ψ with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    rw [Kb_succ, Kb_succ]
    refine ih _ _ fun b hb => ?_
    have h1 := h b (by omega)
    have h2 := h (b + 1) (by omega)
    have : 0 ≤ 1 - q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 this, mul_le_mul_of_nonneg_left h2 hq0]

theorem Kb_pow (q : ℝ) (m : ℕ) (x : ℝ) : Kb q m (fun b => x ^ b) = (1 - q + q * x) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Kb_succ]
    have : (fun b : ℕ => (1 - q) * x ^ b + q * x ^ (b + 1)) = fun b => (1 - q + q * x) * x ^ b := by
      funext b; ring
    rw [this, Kb_smul, ih]; ring

theorem Kb_id (q : ℝ) (m : ℕ) : Kb q m (fun b => (b : ℝ)) = m * q := by
  induction m with
  | zero => simp [Kb]
  | succ m ih =>
    rw [Kb_succ]
    have : (fun b : ℕ => (1 - q) * (b : ℝ) + q * ((b + 1 : ℕ) : ℝ)) = fun b : ℕ => (b : ℝ) + q := by
      funext b; push_cast; ring
    rw [this, Kb_add, ih, Kb_const]; push_cast; ring

theorem Kb_zero_q (m : ℕ) (φ : ℕ → ℝ) : Kb 0 m φ = φ 0 := by
  induction m generalizing φ with
  | zero => rfl
  | succ m ih => rw [Kb_succ, ih]; ring

/-! ## The layer law -/

section Layer

variable {β : Type*} [DecidableEq β]

/-- The heads in `W` hit by some arc of `A` from `F`. -/
def layer (F W : Finset β) (A : Finset (β × β)) : Finset β :=
  W.filter fun y => ∃ x ∈ F, (x, y) ∈ A

theorem layer_insert (F W : Finset β) (y : β) (hy : y ∉ W) (A B : Finset (β × β))
    (hA : A ⊆ F ×ˢ W) (hB : B ⊆ F ×ˢ {y}) :
    (layer F (insert y W) (A ∪ B)).card = (layer F W A).card + (if B = ∅ then 0 else 1) := by
  have key : layer F (insert y W) (A ∪ B) =
      if B = ∅ then layer F W A else insert y (layer F W A) := by
    ext w
    simp only [layer, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    have hAy : ∀ x, (x, y) ∉ A := fun x hx => hy (Finset.mem_product.1 (hA hx)).2
    have hBw : ∀ x w, (x, w) ∈ B → w = y := fun x w hx =>
      Finset.mem_singleton.1 (Finset.mem_product.1 (hB hx)).2
    split_ifs with hB0
    · subst hB0
      simp only [Finset.notMem_empty, or_false, Finset.mem_filter]
      constructor
      · rintro ⟨hw | hw, x, hx, hxA⟩
        · subst hw; exact absurd hxA (hAy x)
        · exact ⟨hw, x, hx, hxA⟩
      · rintro ⟨hw, x, hx, hxA⟩; exact ⟨Or.inr hw, x, hx, hxA⟩
    · simp only [Finset.mem_insert, Finset.mem_filter]
      obtain ⟨⟨x0, y0⟩, he⟩ := Finset.nonempty_iff_ne_empty.2 hB0
      have hx0 : x0 ∈ F := (Finset.mem_product.1 (hB he)).1
      have hy0 : y0 = y := hBw _ _ he
      constructor
      · rintro ⟨hw | hw, x, hx, hxA | hxB⟩
        · exact Or.inl hw
        · exact Or.inl hw
        · exact Or.inr ⟨hw, x, hx, hxA⟩
        · exact Or.inl (hBw _ _ hxB)
      · rintro (hw | ⟨hw, x, hx, hxA⟩)
        · subst hw; subst hy0; exact ⟨Or.inl rfl, x0, hx0, Or.inr he⟩
        · exact ⟨Or.inr hw, x, hx, Or.inl hxA⟩
  rw [key]
  split_ifs with hB0
  · simp
  · rw [Finset.card_insert_of_notMem]
    intro hm; exact hy (Finset.mem_filter.1 hm).1

/-- Layer law: the number of hit heads is `Bin(|W|, 1 - (1-p)^{|F|})`. -/
theorem Ex_layer (p : ℝ) (F : Finset β) (W : Finset β) (φ : ℕ → ℝ) :
    Ex p (F ×ˢ W) (fun A => φ (layer F W A).card) = Kb (1 - (1 - p) ^ F.card) W.card φ := by
  induction W using Finset.induction_on generalizing φ with
  | empty =>
    simp only [Finset.product_empty, Ex_empty, Finset.card_empty]
    rfl
  | insert y W hy ih =>
    have hsplit : F ×ˢ insert y W = F ×ˢ W ∪ F ×ˢ {y} := by
      rw [Finset.insert_eq, Finset.product_union, Finset.union_comm]
    have hdis : Disjoint (F ×ˢ W) (F ×ˢ {y}) := by
      rw [Finset.disjoint_product]; right
      exact Finset.disjoint_singleton_right.2 hy
    rw [hsplit, Ex_split p _ _ hdis, Finset.card_insert_of_notMem hy, Kb_succ, ← ih]
    refine Ex_congr p _ _ _ fun A hA => ?_
    rw [Ex_congr p (F ×ˢ {y}) _
      (fun B => if B = ∅ then φ (layer F W A).card else φ ((layer F W A).card + 1)),
      Ex_ite_empty]
    · rw [Finset.card_product, Finset.card_singleton, mul_one]; ring
    · intro B hB
      rw [layer_insert F W y hy A B hA hB]
      split_ifs <;> simp

end Layer

/-! ## Breadth-first search on an arc set -/

section BFS

variable {β : Type*} [DecidableEq β] [Fintype β]

/-- The next BFS layer: undiscovered vertices hit from the current frontier. -/
def nxt (S : Finset (β × β)) (V F : Finset β) : Finset β := layer F Vᶜ S

/-- One BFS step on the state (discovered set, frontier). -/
def bfsStep (S : Finset (β × β)) (st : Finset β × Finset β) : Finset β × Finset β :=
  (st.1 ∪ nxt S st.1 st.2, nxt S st.1 st.2)

/-- The BFS state after `k` steps. -/
def bfs (S : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) : Finset β × Finset β :=
  (bfsStep S)^[k] st

theorem bfs_succ (S : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) :
    bfs S st (k + 1) = bfs S (bfsStep S st) k := by
  unfold bfs; rw [Function.iterate_succ_apply]

theorem bfs_succ' (S : Finset (β × β)) (st : Finset β × Finset β) (k : ℕ) :
    bfs S st (k + 1) = bfsStep S (bfs S st k) := by
  unfold bfs; rw [Function.iterate_succ_apply']

theorem nxt_subset_compl (S : Finset (β × β)) (V F : Finset β) : nxt S V F ⊆ Vᶜ :=
  Finset.filter_subset _ _

/-- BFS from `(V, F)` only looks at arcs whose tail is in `F` or outside `V`. -/
theorem bfs_local (k : ℕ) : ∀ (V F : Finset β) (S S' : Finset (β × β)),
    (∀ x y, (x ∈ F ∨ x ∉ V) → ((x, y) ∈ S ↔ (x, y) ∈ S')) → bfs S (V, F) k = bfs S' (V, F) k := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro V F S S' hSS
    have hn : nxt S V F = nxt S' V F := by
      unfold nxt layer
      refine Finset.filter_congr fun y _ => ?_
      constructor
      · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (hSS x y (Or.inl hx)).1 h⟩
      · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (hSS x y (Or.inl hx)).2 h⟩
    rw [bfs_succ, bfs_succ]
    unfold bfsStep
    simp only
    rw [hn]
    apply ih
    intro x y hx
    apply hSS
    right
    rcases hx with hx | hx
    · exact Finset.mem_compl.1 (nxt_subset_compl S' V F hx)
    · intro hV; exact hx (Finset.mem_union_left _ hV)

end BFS

end ExactDynamicSSSP.ExpectedUpdate.RG


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset

/-! ## The layer-size chain -/

/-- Probability that a fixed vertex is hit from a frontier of size `z`. -/
def qz (p : ℝ) (z : ℕ) : ℝ := 1 - (1 - p) ^ z

/-- Transition operator of the (discovered, frontier) size chain. -/
def Pop (n : ℕ) (p : ℝ) (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun u z => Kb (qz p z) (n - u) (fun b => f (u + b) b)

/-- Indicator of a nonempty frontier. -/
def f0 : ℕ → ℕ → ℝ := fun _ z => if 1 ≤ z then 1 else 0

/-- `fch n p k u z`: probability that the frontier is nonempty after `k` steps. -/
def fch (n : ℕ) (p : ℝ) (k : ℕ) : ℕ → ℕ → ℝ := (Pop n p)^[k] f0

theorem fch_zero (n : ℕ) (p : ℝ) : fch n p 0 = f0 := rfl

theorem fch_succ (n : ℕ) (p : ℝ) (k : ℕ) : fch n p (k + 1) = Pop n p (fch n p k) := by
  unfold fch; rw [Function.iterate_succ_apply']

section DL

variable {β : Type*} [DecidableEq β] [Fintype β]

theorem nxt_congr (S S' : Finset (β × β)) (V F : Finset β)
    (h : ∀ x ∈ F, ∀ y, y ∉ V → ((x, y) ∈ S ↔ (x, y) ∈ S')) : nxt S V F = nxt S' V F := by
  unfold nxt layer
  refine Finset.filter_congr fun y hy => ?_
  have hy' : y ∉ V := Finset.mem_compl.1 hy
  constructor
  · rintro ⟨x, hx, h'⟩; exact ⟨x, hx, (h x hx y hy').1 h'⟩
  · rintro ⟨x, hx, h'⟩; exact ⟨x, hx, (h x hx y hy').2 h'⟩

/-- Deferred decisions: the frontier-nonempty probability of BFS in the product Bernoulli
digraph is given by the layer-size chain. -/
theorem Ex_bfs (p : ℝ) (k : ℕ) : ∀ V F : Finset β, F ⊆ V →
    Ex p (univ : Finset β).offDiag (fun S => if (bfs S (V, F) k).2.Nonempty then 1 else 0) =
      fch (Fintype.card β) p k V.card F.card := by
  induction k with
  | zero =>
    intro V F _
    rw [Ex_congr p _ _ (fun _ => if 1 ≤ F.card then (1:ℝ) else 0), Ex_const]
    · rfl
    · intro S _
      by_cases h1 : (bfs S (V, F) 0).2.Nonempty
      · have h2 : 1 ≤ F.card := Finset.card_pos.2 h1
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ 1 ≤ F.card := fun h => h1 (Finset.card_pos.1 h)
        rw [if_neg h1, if_neg h2]
  | succ k ih =>
    intro V F hFV
    set O : Finset (β × β) := (univ : Finset β).offDiag with hO
    set Z₁ : Finset (β × β) := F ×ˢ Vᶜ with hZ₁
    set Z₂ : Finset (β × β) := O.filter (fun e => e.1 ∉ V) with hZ₂
    have hZ₁O : Z₁ ⊆ O := by
      intro e he
      rw [Finset.mem_product] at he
      rw [hO, Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      intro h; exact (Finset.mem_compl.1 he.2) (h ▸ hFV he.1)
    have hZ₂O : Z₂ ⊆ O := Finset.filter_subset _ _
    have hdis : Disjoint Z₁ Z₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.1 h2).2 (hFV (Finset.mem_product.1 h1).1)
    -- membership of arcs with tail outside `V`
    have memZ₂ : ∀ S ⊆ O, ∀ x y, x ∉ V → ((x, y) ∈ S ↔ (x, y) ∈ S ∩ Z₂) := by
      intro S hS x y hx
      constructor
      · intro h; exact Finset.mem_inter.2 ⟨h, Finset.mem_filter.2 ⟨hS h, hx⟩⟩
      · intro h; exact (Finset.mem_inter.1 h).1
    simp_rw [bfs_succ]
    unfold bfsStep
    simp only
    -- Step 1: localize to Z₁ ∪ Z₂
    rw [Ex_local p O (Z₁ ∪ Z₂) (Finset.union_subset hZ₁O hZ₂O)]
    swap
    · intro S hS
      have hn : nxt S V F = nxt (S ∩ (Z₁ ∪ Z₂)) V F := by
        apply nxt_congr
        intro x hx y hy
        constructor
        · intro h; exact Finset.mem_inter.2 ⟨h, Finset.mem_union_left _
            (Finset.mem_product.2 ⟨hx, Finset.mem_compl.2 hy⟩)⟩
        · intro h; exact (Finset.mem_inter.1 h).1
      rw [← hn]
      rw [bfs_local k _ _ S (S ∩ (Z₁ ∪ Z₂))]
      intro x y hx
      have hxV : x ∉ V := by
        rcases hx with hx | hx
        · exact Finset.mem_compl.1 (nxt_subset_compl S V F hx)
        · intro h; exact hx (Finset.mem_union_left _ h)
      constructor
      · intro h; exact Finset.mem_inter.2 ⟨h, Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hS h, hxV⟩)⟩
      · intro h; exact (Finset.mem_inter.1 h).1
    -- Step 2: split
    rw [Ex_split p Z₁ Z₂ hdis]
    -- Step 3: inner expectation
    have inner : ∀ A ⊆ Z₁, Ex p Z₂ (fun B =>
        if (bfs (A ∪ B) (V ∪ nxt (A ∪ B) V F, nxt (A ∪ B) V F) k).2.Nonempty then 1 else 0) =
        fch (Fintype.card β) p k (V.card + (nxt A V F).card) (nxt A V F).card := by
      intro A hA
      have hNsub : nxt A V F ⊆ V ∪ nxt A V F := Finset.subset_union_right
      have hcard : (V ∪ nxt A V F).card = V.card + (nxt A V F).card := by
        rw [Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact Finset.mem_compl.1 (nxt_subset_compl A V F hx') hx
      rw [← hcard, ← ih _ _ hNsub]
      rw [Ex_local p O Z₂ hZ₂O (fun S =>
        if (bfs S (V ∪ nxt A V F, nxt A V F) k).2.Nonempty then 1 else 0)]
      · refine Ex_congr p Z₂ _ _ fun B hB => ?_
        have hn : nxt (A ∪ B) V F = nxt A V F := by
          apply nxt_congr
          intro x hx y _
          constructor
          · intro h
            rcases Finset.mem_union.1 h with h | h
            · exact h
            · exact absurd (hFV hx) (Finset.mem_filter.1 (hB h)).2
          · intro h; exact Finset.mem_union_left _ h
        rw [hn, bfs_local k _ _ (A ∪ B) B]
        intro x y hx
        have hxV : x ∉ V := by
          rcases hx with hx | hx
          · exact Finset.mem_compl.1 (nxt_subset_compl A V F hx)
          · intro h; exact hx (Finset.mem_union_left _ h)
        constructor
        · intro h
          rcases Finset.mem_union.1 h with h | h
          · exact absurd (hFV (Finset.mem_product.1 (hA h)).1) hxV
          · exact h
        · intro h; exact Finset.mem_union_right _ h
      · intro S hS
        rw [bfs_local k _ _ S (S ∩ Z₂)]
        intro x y hx
        have hxV : x ∉ V := by
          rcases hx with hx | hx
          · exact Finset.mem_compl.1 (nxt_subset_compl A V F hx)
          · intro h; exact hx (Finset.mem_union_left _ h)
        exact memZ₂ S hS x y hxV
    rw [Ex_congr p Z₁ _ (fun A => (fun b => fch (Fintype.card β) p k (V.card + b) b)
      (layer F Vᶜ A).card)]
    · rw [hZ₁]
      refine (Ex_layer p F Vᶜ (fun b => fch (Fintype.card β) p k (V.card + b) b)).trans ?_
      rw [fch_succ, Finset.card_compl]
      rfl
    · intro A hA
      rw [inner A hA]
      rfl

end DL

end ExactDynamicSSSP.ExpectedUpdate.RG


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem rg_isWalkFrom_singleton (G : WDigraph n) (a b c : Fin n) :
    G.IsWalkFrom a b [c] ↔ a = c ∧ b = c := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_singleton,
    Option.some.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by simp, List.isChain_singleton _⟩, h1.symm, h2.symm⟩

theorem rg_isWalkFrom_cons_cons (G : WDigraph n) (a b c d : Fin n) (l : List (Fin n)) :
    G.IsWalkFrom a b (c :: d :: l) ↔ a = c ∧ G.Adj c d ∧ G.IsWalkFrom d b (d :: l) := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_cons_cons,
    Option.some.injEq, List.isChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3.symm, h1, h2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3⟩, h1.symm, h4⟩

theorem rg_walk_ne_nil {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : l ≠ [] := h.1.1

theorem rg_isWalkFrom_append_single (G : WDigraph n) {b c : Fin n} (hbc : G.Adj b c) :
    ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l → G.IsWalkFrom a c (l ++ [c]) := by
  intro l
  induction l with
  | nil => intro a h; exact absurd rfl (rg_walk_ne_nil h)
  | cons d l ih =>
    intro a h
    cases l with
    | nil =>
      obtain ⟨h1, h2⟩ := (rg_isWalkFrom_singleton G a b d).1 h
      subst h1 h2
      exact (rg_isWalkFrom_cons_cons G _ _ _ _ []).2
        ⟨rfl, hbc, (rg_isWalkFrom_singleton G _ _ _).2 ⟨rfl, rfl⟩⟩
    | cons e l =>
      obtain ⟨rfl, hde, hw⟩ := (rg_isWalkFrom_cons_cons G a b d e l).1 h
      exact (rg_isWalkFrom_cons_cons G a c a e (l ++ [c])).2 ⟨rfl, hde, ih e hw⟩

theorem mem_nxt {β : Type*} [DecidableEq β] [Fintype β] (S : Finset (β × β)) (V F : Finset β) (y : β) :
    y ∈ nxt S V F ↔ y ∉ V ∧ ∃ x ∈ F, (x, y) ∈ S := by
  unfold nxt layer; rw [Finset.mem_filter, Finset.mem_compl]

section BG

variable (G : WDigraph n) (S : Finset (Fin n × Fin n))
  (hG : ∀ x y, G.Adj x y ↔ (x, y) ∈ S ∧ x ≠ y) (s : Fin n)

/-- discovered set after `i` BFS steps from `s` -/
def Vb (i : ℕ) : Finset (Fin n) := (bfs S ({s}, {s}) i).1
/-- frontier after `i` BFS steps from `s` -/
def Fb (i : ℕ) : Finset (Fin n) := (bfs S ({s}, {s}) i).2

theorem Vb_succ (i : ℕ) : Vb S s (i + 1) = Vb S s i ∪ Fb S s (i + 1) := by
  unfold Vb Fb; rw [bfs_succ']; rfl

theorem Fb_succ (i : ℕ) : Fb S s (i + 1) = nxt S (Vb S s i) (Fb S s i) := by
  unfold Vb Fb; rw [bfs_succ']; rfl

theorem Fb_sub (i : ℕ) : Fb S s i ⊆ Vb S s i := by
  cases i with
  | zero => exact le_rfl
  | succ i => rw [Vb_succ]; exact Finset.subset_union_right

theorem Vb_mono_succ (i : ℕ) : Vb S s i ⊆ Vb S s (i + 1) := by
  rw [Vb_succ]; exact Finset.subset_union_left

theorem Vb_mono {i j : ℕ} (h : i ≤ j) : Vb S s i ⊆ Vb S s j := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (Vb_mono_succ S s j)
    · rw [le_antisymm h h']

theorem frontier_step (i : ℕ) (x y : Fin n) (hx : x ∈ Fb S s i) (hxy : (x, y) ∈ S) :
    y ∈ Vb S s (i + 1) := by
  by_cases hy : y ∈ Vb S s i
  · exact Vb_mono_succ S s i hy
  · rw [Vb_succ, Fb_succ]
    apply Finset.mem_union_right
    exact (mem_nxt _ _ _ _).2 ⟨hy, x, hx, hxy⟩

theorem adj_step (i : ℕ) (x y : Fin n) (hx : x ∈ Vb S s i) (hxy : (x, y) ∈ S) :
    y ∈ Vb S s (i + 1) := by
  induction i with
  | zero => exact frontier_step S s 0 x y hx hxy
  | succ i ih =>
    rw [Vb_succ] at hx
    rcases Finset.mem_union.1 hx with h | h
    · exact Vb_mono_succ S s _ (ih h)
    · exact frontier_step S s _ x y h hxy

include hG in
theorem walk_mem : ∀ (l : List (Fin n)) (x y : Fin n) (i : ℕ), G.IsWalkFrom x y l →
    x ∈ Vb S s i → y ∈ Vb S s (i + WDigraph.hops l) := by
  intro l
  induction l with
  | nil => intro x y i h; exact absurd rfl (rg_walk_ne_nil h)
  | cons a t ih =>
    intro x y i h hx
    cases t with
    | nil =>
      obtain ⟨h1, h2⟩ := (rg_isWalkFrom_singleton G x y a).1 h
      subst h1 h2
      simpa [WDigraph.hops] using hx
    | cons b t =>
      obtain ⟨hxa, hab, hw⟩ := (rg_isWalkFrom_cons_cons G x y a b t).1 h
      subst hxa
      have hb := adj_step S s i x b hx ((hG x b).1 hab).1
      have := ih b y (i + 1) hw hb
      have e : WDigraph.hops (x :: b :: t) = WDigraph.hops (b :: t) + 1 := by
        simp [WDigraph.hops]
      rw [e]; rwa [show i + (WDigraph.hops (b :: t) + 1) = i + 1 + WDigraph.hops (b :: t) by ring]

include hG in
theorem mem_walk (i : ℕ) : ∀ y ∈ Vb S s i, ∃ l, G.IsWalkFrom s y l ∧ WDigraph.hops l ≤ i := by
  induction i with
  | zero =>
    intro y hy
    have : y = s := Finset.mem_singleton.1 hy
    subst this
    exact ⟨[y], (rg_isWalkFrom_singleton G _ _ _).2 ⟨rfl, rfl⟩, by simp [WDigraph.hops]⟩
  | succ i ih =>
    intro y hy
    rw [Vb_succ, Fb_succ] at hy
    rcases Finset.mem_union.1 hy with h | h
    · obtain ⟨l, hl, hh⟩ := ih y h; exact ⟨l, hl, by omega⟩
    · obtain ⟨hyV, x, hx, hxy⟩ := (mem_nxt _ _ _ _).1 h
      have hxV := Fb_sub S s i hx
      have hne : x ≠ y := by
        intro e; subst e; exact hyV hxV
      obtain ⟨l, hl, hh⟩ := ih x hxV
      refine ⟨l ++ [y], rg_isWalkFrom_append_single G ((hG x y).2 ⟨hxy, hne⟩) l s hl, ?_⟩
      simp only [WDigraph.hops, List.length_append, List.length_singleton] at hh ⊢
      omega

theorem stable (k : ℕ) (hk : Fb S s k = ∅) (j : ℕ) : Vb S s (k + j) = Vb S s k ∧ Fb S s (k + j) = ∅ := by
  induction j with
  | zero => exact ⟨rfl, hk⟩
  | succ j ih =>
    have hF : Fb S s (k + j + 1) = ∅ := by
      rw [Fb_succ, ih.2]; unfold nxt layer; simp
    refine ⟨?_, hF⟩
    rw [← add_assoc, Vb_succ, hF, Finset.union_empty, ih.1]

include hG in
theorem udist_le_of_empty (k : ℕ) (hk : Fb S s k = ∅) (x : Fin n) : G.udist s x ≤ k := by
  classical
  unfold WDigraph.udist
  split_ifs with hR
  · obtain ⟨l, hl⟩ := hR
    have hx := walk_mem G S hG s l s x 0 hl (by simp [Vb, bfs])
    rw [zero_add] at hx
    have hxk : x ∈ Vb S s k := by
      rcases le_or_gt (WDigraph.hops l) k with h | h
      · exact Vb_mono S s h hx
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h.le
        rw [hj, (stable S s k hk j).1] at hx; exact hx
    obtain ⟨l', hl', hh⟩ := mem_walk G S hG s k x hxk
    exact (Nat.sInf_le (show WDigraph.hops l' ∈ {k | ∃ l, G.IsWalkFrom s x l ∧ WDigraph.hops l = k}
      from ⟨l', hl', rfl⟩)).trans hh
  · exact Nat.zero_le _

end BG

theorem sample_adj (g : Sample n) (x y : Fin n) : g.graph.Adj x y ↔ (x, y) ∈ g.1 ∧ x ≠ y := by
  unfold WDigraph.Adj Sample.graph
  simp only
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact h

/-- A finite distance larger than `k` forces a nonempty `k`-th BFS layer. -/
theorem bfs_nonempty_of_lt (g : Sample n) (s : Fin n) (k : ℕ) (h : k < maxFinDist s g) :
    (bfs g.1 ({s}, {s}) k).2.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have : maxFinDist s g ≤ k := by
    unfold maxFinDist
    apply Finset.sup_le
    intro x _
    exact udist_le_of_empty g.graph g.1 (sample_adj g) s k hne x
  omega

end ExactDynamicSSSP.ExpectedUpdate.RG


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset MeasureTheory ProbabilityTheory ExactDynamicSSSP.ExpectedUpdate
open scoped ENNReal

/-- binomial term -/
def bt (N : ℕ) (p : ℝ) (k : ℕ) : ℝ := (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

theorem bt_ratio (N : ℕ) (p : ℝ) (k : ℕ) (hk : k < N) :
    bt N p (k + 1) * ((k + 1 : ℝ) * (1 - p)) = bt N p k * (((N - k : ℕ) : ℝ) * p) := by
  unfold bt
  have hc := Nat.choose_succ_right_eq N k
  have hc' : ((N.choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hpow : (1 - p) ^ (N - k) = (1 - p) ^ (N - (k + 1)) * (1 - p) := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow, pow_succ p k]
  push_cast at hc' ⊢
  linear_combination (p ^ k * (1 - p) ^ (N - (k + 1)) * (1 - p) * p) * hc'

/-- The binomial distribution with `p = j/N` has its mode at `j`. -/
theorem bt_le_mode (N j : ℕ) (hjN : j ≤ N) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) :
    bt N ((j : ℝ) / N) k ≤ bt N ((j : ℝ) / N) j := by
  set p : ℝ := (j : ℝ) / N with hp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hNr]; exact_mod_cast hjN
  have btnn : ∀ k, 0 ≤ bt N p k := fun k => by
    unfold bt; have : 0 ≤ 1 - p := by linarith
    positivity
  rcases eq_or_lt_of_le hjN with hjN' | hjN'
  · -- p = 1
    subst hjN'
    have hp1' : p = 1 := by rw [hp, div_self hNr.ne']
    rcases eq_or_lt_of_le hk with hk' | hk'
    · rw [hk']
    · unfold bt
      rw [hp1', sub_self, zero_pow (by omega)]
      simp
  have hpl : p < 1 := by rw [hp, div_lt_one hNr]; exact_mod_cast hjN'
  have h1p : 0 < 1 - p := by linarith
  -- key ratio facts
  have up : ∀ k, k < j → bt N p k ≤ bt N p (k + 1) := by
    intro k hkj
    have hr := bt_ratio N p k (by omega)
    have hpos : 0 < (k + 1 : ℝ) * (1 - p) := by positivity
    have hcmp : (k + 1 : ℝ) * (1 - p) ≤ ((N - k : ℕ) : ℝ) * p := by
      rw [Nat.cast_sub (by omega), hp]
      rw [show ((k : ℝ) + 1) * (1 - (j : ℝ) / N) = ((k + 1) * (N - j)) / N by field_simp]
      rw [show ((N : ℝ) - k) * ((j : ℝ) / N) = ((N - k) * j) / N by field_simp]
      apply div_le_div_of_nonneg_right _ hNr.le
      have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
      nlinarith
    have := mul_le_mul_of_nonneg_left hcmp (btnn k)
    rw [← hr] at this
    exact le_of_mul_le_mul_right this hpos
  have down : ∀ k, j ≤ k → k < N → bt N p (k + 1) ≤ bt N p k := by
    intro k hjk hkN
    have hr := bt_ratio N p k hkN
    have hpos : 0 < (k + 1 : ℝ) * (1 - p) := by positivity
    have hcmp : ((N - k : ℕ) : ℝ) * p ≤ (k + 1 : ℝ) * (1 - p) := by
      rw [Nat.cast_sub (by omega), hp]
      rw [show ((k : ℝ) + 1) * (1 - (j : ℝ) / N) = ((k + 1) * (N - j)) / N by field_simp]
      rw [show ((N : ℝ) - k) * ((j : ℝ) / N) = ((N - k) * j) / N by field_simp]
      apply div_le_div_of_nonneg_right _ hNr.le
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      have : (j : ℝ) ≤ N := by exact_mod_cast hjN
      nlinarith
    have := mul_le_mul_of_nonneg_left hcmp (btnn k)
    rw [← hr] at this
    exact le_of_mul_le_mul_right this hpos
  have upall : ∀ d k, k + d = j → bt N p k ≤ bt N p j := by
    intro d
    induction d with
    | zero => intro k hk; rw [← hk, add_zero]
    | succ d ih => intro k hk; exact (up k (by omega)).trans (ih (k + 1) (by omega))
  have downall : ∀ d, j + d ≤ N → bt N p (j + d) ≤ bt N p j := by
    intro d
    induction d with
    | zero => intro _; rw [add_zero]
    | succ d ih => intro hd; exact (down (j + d) (by omega) (by omega)).trans (ih (by omega))
  rcases le_or_gt k j with hkj | hkj
  · exact upall (j - k) k (by omega)
  · have := downall (k - j) (by omega)
    rwa [show j + (k - j) = k by omega] at this

theorem bt_sum (N : ℕ) (p : ℝ) : ∑ k ∈ range (N + 1), bt N p k = 1 := by
  have := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at this
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bt; ring

theorem one_le_mode (N j : ℕ) (hjN : j ≤ N) (hN : 0 < N) :
    1 ≤ ((N : ℝ) + 1) * bt N ((j : ℝ) / N) j := by
  calc (1 : ℝ) = ∑ k ∈ range (N + 1), bt N ((j : ℝ) / N) k := (bt_sum N _).symm
    _ ≤ ∑ _k ∈ range (N + 1), bt N ((j : ℝ) / N) j :=
        Finset.sum_le_sum fun k hk => bt_le_mode N j hjN hN k (by simpa [Nat.lt_succ_iff] using hk)
    _ = ((N : ℝ) + 1) * bt N ((j : ℝ) / N) j := by simp

theorem rg_card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = numPairs n := by
  unfold offDiagPairs numPairs
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

theorem rg_arcSets_eq (n j : ℕ) :
    arcSetsOfSize n j = ↑((offDiagPairs n).powersetCard j) := by
  ext S; simp [arcSetsOfSize, Finset.mem_powersetCard]

/-- Transfer from the uniform `j`-arc model to the product Bernoulli(`j/N`) model. -/
theorem uniform_le_D (n j : ℕ) (hj : j ≤ numPairs n) (hN : 0 < numPairs n)
    (P : Finset (Fin n × Fin n) → Prop) [DecidablePred P] :
    uniformOn (arcSetsOfSize n j) {S | P S} ≤
      ENNReal.ofReal (((numPairs n : ℝ) + 1) *
        Ex ((j : ℝ) / numPairs n) (offDiagPairs n) (fun S => if P S then 1 else 0)) := by
  classical
  set O := offDiagPairs n
  set N := numPairs n
  set p : ℝ := (j : ℝ) / N with hp
  have hOc : O.card = N := rg_card_offDiagPairs n
  set T := O.powersetCard j
  rw [rg_arcSets_eq]
  have hmeas : MeasurableSet (↑T : Set (Finset (Fin n × Fin n))) :=
    (Set.to_countable _).measurableSet
  have hset : (↑T : Set (Finset (Fin n × Fin n))) ∩ {S | P S} = ↑(T.filter P) := by
    ext S; simp
  have hre : uniformOn (↑T : Set (Finset (Fin n × Fin n))) {S | P S} =
      uniformOn (↑T : Set (Finset (Fin n × Fin n))) ↑(T.filter P) := by
    rw [uniformOn, ← cond_inter_self hmeas, hset]
  rw [hre, uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  rw [Finset.card_powersetCard, hOc]
  have hNj : 0 < N.choose j := Nat.choose_pos hj
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hNj)]
  apply ENNReal.ofReal_le_ofReal
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by exact_mod_cast hN)]; exact_mod_cast hj
  have h1p : 0 ≤ 1 - p := by linarith
  -- lower bound for the Bernoulli expectation
  have hEx : ((T.filter P).card : ℝ) * (p ^ j * (1 - p) ^ (N - j)) ≤
      Ex p O (fun S => if P S then 1 else 0) := by
    unfold Ex
    have hsub : T.filter P ⊆ O.powerset := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      exact Finset.mem_powerset.2 hS.1.1
    calc ((T.filter P).card : ℝ) * (p ^ j * (1 - p) ^ (N - j))
        = ∑ S ∈ T.filter P, bw p O S * (if P S then 1 else 0) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rw [if_pos hS.2]; unfold bw; rw [hS.1.2, hOc]; simp
      _ ≤ ∑ S ∈ O.powerset, bw p O S * (if P S then 1 else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro S _ _
          unfold bw
          split_ifs <;> positivity
  have hmode := one_le_mode N j hj hN
  unfold bt at hmode
  rw [← hp] at hmode
  have hc : (0 : ℝ) < N.choose j := by exact_mod_cast hNj
  rw [div_le_iff₀ hc]
  have hF : (0 : ℝ) ≤ (T.filter P).card := by positivity
  calc ((T.filter P).card : ℝ) = (T.filter P).card * 1 := by ring
    _ ≤ (T.filter P).card * (((N : ℝ) + 1) * ((N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j))) :=
        mul_le_mul_of_nonneg_left hmode hF
    _ = ((N : ℝ) + 1) * (((T.filter P).card : ℝ) * (p ^ j * (1 - p) ^ (N - j))) * N.choose j := by
        ring
    _ ≤ ((N : ℝ) + 1) * Ex p O (fun S => if P S then 1 else 0) * N.choose j := by
        apply mul_le_mul_of_nonneg_right _ hc.le
        exact mul_le_mul_of_nonneg_left hEx (by positivity)

/-- For an event on arc sets, `gnm` equals the uniform arc-set law. -/
theorem gnm_le_uniform (n : ℕ) (C : ℝ) (hC : 0 < C) (j : ℕ) (A : Set (Finset (Fin n × Fin n))) :
    gnm n C j (A ×ˢ Set.univ) ≤ uniformOn (arcSetsOfSize n j) A := by
  unfold gnm
  have : ∀ i : Fin n × Fin n, IsProbabilityMeasure (unifIco C) := fun _ => by
    unfold unifIco
    apply cond_isProbabilityMeasure_of_finite
    · rw [Real.volume_Ico]; simp [hC]
    · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hpi : IsProbabilityMeasure (Measure.pi fun _ : Fin n × Fin n => unifIco C) := by
    haveI := this; infer_instance
  rw [Measure.prod_prod, measure_univ, mul_one]

end ExactDynamicSSSP.ExpectedUpdate.RG


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset

section Basic

variable (n : ℕ) (p : ℝ)

theorem qz_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ) : 0 ≤ qz p z := by
  unfold qz
  have : (1 - p) ^ z ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

theorem qz_le_one (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ) : qz p z ≤ 1 := by
  unfold qz
  have : 0 ≤ (1 - p) ^ z := pow_nonneg (by linarith) z
  linarith

theorem qz_le_mul (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ) : qz p z ≤ p * z := by
  unfold qz
  have := one_add_mul_le_pow (a := -p) (by linarith) z
  rw [← sub_eq_add_neg] at this
  nlinarith

theorem qz_mono (p₁ : ℝ) (hp0 : 0 ≤ p) (hpp : p ≤ p₁) (hp1 : p₁ ≤ 1) (z : ℕ) : qz p z ≤ qz p₁ z := by
  unfold qz
  have : (1 - p₁) ^ z ≤ (1 - p) ^ z := pow_le_pow_left₀ (by linarith) (by linarith) z
  linarith

theorem Pop_apply (f : ℕ → ℕ → ℝ) (u z : ℕ) :
    Pop n p f u z = Kb (qz p z) (n - u) (fun b => f (u + b) b) := rfl

theorem fch_succ_apply (k u z : ℕ) :
    fch n p (k + 1) u z = Kb (qz p z) (n - u) (fun b => fch n p k (u + b) b) := by
  rw [fch_succ]; rfl

theorem fch_bounds (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : ∀ u z, 0 ≤ fch n p k u z ∧ fch n p k u z ≤ 1 := by
  induction k with
  | zero => intro u z; simp only [fch_zero, f0]; split_ifs <;> norm_num
  | succ k ih =>
    intro u z
    rw [fch_succ_apply]
    have hq0 := qz_nonneg p hp0 hp1 z
    have hq1 := qz_le_one p hp0 hp1 z
    constructor
    · have := Kb_mono _ hq0 hq1 (n - u) (fun _ => (0 : ℝ)) _ (fun b _ => (ih (u + b) b).1)
      rwa [Kb_const] at this
    · have := Kb_mono _ hq0 hq1 (n - u) _ (fun _ => (1 : ℝ)) (fun b _ => (ih (u + b) b).2)
      rwa [Kb_const] at this

theorem fch_zero_frontier (k u : ℕ) : fch n p k u 0 = 0 := by
  induction k generalizing u with
  | zero => simp [fch_zero, f0]
  | succ k ih =>
    rw [fch_succ_apply]
    have : qz p 0 = 0 := by simp [qz]
    rw [this, Kb_zero_q]; simp only [add_zero]; exact ih u

theorem fch_add (t h : ℕ) : fch n p (h + t) = (Pop n p)^[h] (fch n p t) := by
  unfold fch; rw [Function.iterate_add_apply]

end Basic

/-! ## Galton–Watson comparison -/

/-- Survival probabilities of the dominating Galton–Watson process with `Bin(n, p₁)` offspring. -/
def Qs (n : ℕ) (p₁ : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => 1 - (1 - p₁ * Qs n p₁ t) ^ n

theorem Qs_bounds (n : ℕ) (p₁ : ℝ) (hp0 : 0 ≤ p₁) (hp1 : p₁ ≤ 1) (t : ℕ) :
    0 ≤ Qs n p₁ t ∧ Qs n p₁ t ≤ 1 := by
  induction t with
  | zero => simp [Qs]
  | succ t ih =>
    simp only [Qs]
    have h1 : 0 ≤ p₁ * Qs n p₁ t := mul_nonneg hp0 ih.1
    have h2 : p₁ * Qs n p₁ t ≤ 1 := by nlinarith [ih.1, ih.2]
    have h3 : 0 ≤ (1 - p₁ * Qs n p₁ t) ^ n := pow_nonneg (by linarith) n
    have h4 : (1 - p₁ * Qs n p₁ t) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    constructor <;> linarith

theorem convex_step (Q p₁ : ℝ) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hp0 : 0 ≤ p₁) (hp1 : p₁ ≤ 1) (z : ℕ) :
    (1 - p₁ * Q) ^ z ≤ 1 - Q * qz p₁ z := by
  have hy : (1 - p₁) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  have hx : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 zero_le_one
  have h1Q : (0 : ℝ) ≤ 1 - Q := by linarith
  have hc := (convexOn_pow z).2 hx hy h1Q hQ0 (by ring : (1 - Q) + Q = 1)
  simp only [smul_eq_mul, one_pow, mul_one] at hc
  unfold qz
  have e : 1 - Q + Q * (1 - p₁) = 1 - p₁ * Q := by ring
  rw [e] at hc
  linarith

theorem fch_le_Q (n : ℕ) (p p₁ : ℝ) (hp0 : 0 ≤ p) (hpp : p ≤ p₁) (hp1 : p₁ ≤ 1) (t : ℕ) :
    ∀ u z, fch n p t u z ≤ 1 - (1 - Qs n p₁ t) ^ z := by
  induction t with
  | zero =>
    intro u z
    simp only [fch_zero, f0, Qs, sub_self]
    rcases Nat.eq_zero_or_pos z with hz | hz
    · subst hz; simp
    · have hz' : 1 ≤ z := hz
      rw [if_pos hz', zero_pow hz.ne']; norm_num
  | succ t ih =>
    intro u z
    have hp₁0 : 0 ≤ p₁ := hp0.trans hpp
    obtain ⟨hQ0, hQ1⟩ := Qs_bounds n p₁ hp₁0 hp1 t
    set Q := Qs n p₁ t
    have hpl : p ≤ 1 := hpp.trans hp1
    have hq0 := qz_nonneg p hp0 hpl z
    have hq1 := qz_le_one p hp0 hpl z
    rw [fch_succ_apply]
    have h1 := Kb_mono (qz p z) hq0 hq1 (n - u) (fun b => fch n p t (u + b) b)
      (fun b => 1 + (-1) * (1 - Q) ^ b)
      (fun b _ => by have := ih (u + b) b; linarith)
    rw [Kb_add, Kb_const, Kb_smul, Kb_pow] at h1
    refine h1.trans ?_
    -- (1 - qQ)^(n-u) ≥ ((1 - p₁ Q)^n)^z
    have hb0 : 0 ≤ 1 - qz p z * Q := by nlinarith
    have hb1 : 1 - qz p z * Q ≤ 1 := by nlinarith
    have e1 : 1 - qz p z + qz p z * (1 - Q) = 1 - qz p z * Q := by ring
    rw [e1]
    have h2 : (1 - qz p z * Q) ^ n ≤ (1 - qz p z * Q) ^ (n - u) :=
      pow_le_pow_of_le_one hb0 hb1 (Nat.sub_le n u)
    have hcs := convex_step Q p₁ hQ0 hQ1 hp₁0 hp1 z
    have hqm := qz_mono p p₁ hp0 hpp hp1 z
    have h3 : (1 - p₁ * Q) ^ z ≤ 1 - qz p z * Q := by nlinarith
    have h4 : ((1 - p₁ * Q) ^ z) ^ n ≤ (1 - qz p z * Q) ^ n :=
      pow_le_pow_left₀ (pow_nonneg (by nlinarith) z) h3 n
    have e2 : (1 - Qs n p₁ (t + 1)) = (1 - p₁ * Q) ^ n := by simp only [Qs]; ring
    rw [e2, ← pow_mul, mul_comm n z, pow_mul]
    linarith

/-! ## The one-step estimate of the critical survival recursion -/

theorem bonferroni (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - m * x + m * (m - 1) / 2 * x ^ 2 - m * (m - 1) * (m - 2) / 6 * x ^ 3 ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0 ≤ (m : ℝ) * (m - 1) * (m - 2) := by
      rcases Nat.lt_or_ge m 2 with h | h
      · interval_cases m <;> norm_num
      · have : (2 : ℝ) ≤ m := by exact_mod_cast h
        have h1 : 0 ≤ (m : ℝ) - 1 := by linarith
        have h2 : 0 ≤ (m : ℝ) - 2 := by linarith
        positivity
    rw [pow_succ (1 - x) m]
    have h1x : 0 ≤ 1 - x := by linarith
    have := mul_le_mul_of_nonneg_right ih h1x
    push_cast
    have hx4 : 0 ≤ (m : ℝ) * (m - 1) * (m - 2) / 6 * x ^ 4 := by positivity
    have key : 1 - (m + 1) * x + (m + 1) * (m + 1 - 1) / 2 * x ^ 2 - (m + 1) * (m + 1 - 1) * (m + 1 - 2) / 6 * x ^ 3
      = (1 - m * x + m * (m - 1) / 2 * x ^ 2 - m * (m - 1) * (m - 2) / 6 * x ^ 3) * (1 - x)
        - (m : ℝ) * (m - 1) * (m - 2) / 6 * x ^ 4 := by ring
    linarith

theorem step_bound (N : ℕ) (lam Q : ℝ) (hN : 10 ≤ N) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 11 / 10)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    1 - (1 - lam / N * Q) ^ N ≤ lam * Q - Q ^ 2 / 4 := by
  have hNr : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set x := lam / N * Q with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_mul_eq_mul_div, div_le_one hNpos]; nlinarith
  have hb := bonferroni x hx0 hx1 N
  have e1 : (N : ℝ) * x = lam * Q := by rw [hx]; field_simp
  have e2 : (N : ℝ) * (N - 1) / 2 * x ^ 2 = ((N - 1) / N) * lam ^ 2 * Q ^ 2 / 2 := by
    rw [hx]; field_simp
  have e3 : (N : ℝ) * (N - 1) * (N - 2) / 6 * x ^ 3 =
      ((N - 1) * (N - 2) / N ^ 2) * lam ^ 3 * Q ^ 3 / 6 := by
    rw [hx]; field_simp
  rw [e1, e2, e3] at hb
  have hA : (9 : ℝ) / 10 ≤ (N - 1) / N := by
    rw [le_div_iff₀ hNpos]; linarith
  have hB0 : 0 ≤ ((N : ℝ) - 1) * (N - 2) / N ^ 2 := by
    apply div_nonneg _ (by positivity); nlinarith
  have hB : ((N : ℝ) - 1) * (N - 2) / N ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hQ3 : Q ^ 3 ≤ Q ^ 2 := by
    have : Q ^ 3 = Q ^ 2 * Q := by ring
    rw [this]; nlinarith [sq_nonneg Q]
  have hl3 : 0 ≤ lam ^ 3 := by positivity
  have t1 : (9 / 10) * lam ^ 2 * Q ^ 2 / 2 ≤ ((N - 1) / N) * lam ^ 2 * Q ^ 2 / 2 := by
    have : 0 ≤ lam ^ 2 * Q ^ 2 := by positivity
    nlinarith
  have t2 : ((N - 1) * (N - 2) / N ^ 2) * lam ^ 3 * Q ^ 3 / 6 ≤ lam ^ 3 * Q ^ 2 / 6 := by
    have : ((N - 1) * (N - 2) / N ^ 2) * Q ^ 3 ≤ 1 * Q ^ 2 := by
      calc ((N - 1) * (N - 2) / N ^ 2) * Q ^ 3 ≤ ((N - 1) * (N - 2) / N ^ 2) * Q ^ 2 :=
            mul_le_mul_of_nonneg_left hQ3 hB0
        _ ≤ 1 * Q ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg Q)
    nlinarith
  have t3 : Q ^ 2 / 4 ≤ (9 / 10) * lam ^ 2 * Q ^ 2 / 2 - lam ^ 3 * Q ^ 2 / 6 := by
    have hk : 1 / 4 ≤ (9 / 10) * lam ^ 2 / 2 - lam ^ 3 / 6 := by
      have : lam ^ 2 * (9 / 20 - lam / 6) ≥ 1 * (9 / 20 - 11 / 60) := by
        apply mul_le_mul _ (by linarith) (by norm_num) (by positivity)
        nlinarith
      nlinarith
    have : 0 ≤ Q ^ 2 := sq_nonneg Q
    nlinarith
  linarith

theorem Qs_le (N : ℕ) (lam : ℝ) (hN : 10 ≤ N) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 11 / 10) (t : ℕ)
    (ht : (lam - 1) * (t + 12) ≤ 2) : Qs N (lam / N) t ≤ 12 / (t + 12) := by
  have hNr : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hp0 : 0 ≤ lam / N := by positivity
  have hp1 : lam / N ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  induction t with
  | zero => simp [Qs]
  | succ t ih =>
    have ih' := ih (by push_cast at ht; nlinarith)
    obtain ⟨hQ0, hQ1⟩ := Qs_bounds N (lam / N) hp0 hp1 t
    set Q := Qs N (lam / N) t
    simp only [Qs]
    have hs := step_bound N lam Q hN hl1 hl2 hQ0 hQ1
    set B : ℝ := 12 / ((t : ℝ) + 12) with hB
    have hB1 : B ≤ 1 := by rw [hB, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    -- monotonicity of φ(Q) = lam Q - Q²/4 on [0,1]
    have hmono : lam * Q - Q ^ 2 / 4 ≤ lam * B - B ^ 2 / 4 := by nlinarith
    have hfin : lam * B - B ^ 2 / 4 ≤ 12 / ((↑(t + 1) : ℝ) + 12) := by
      push_cast
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      rw [hB]
      have hs0 : (0 : ℝ) < t + 12 := by linarith
      have hs1 : (0 : ℝ) < t + 1 + 12 := by linarith
      rw [div_pow, show lam * (12 / ((t : ℝ) + 12)) - 12 ^ 2 / ((t : ℝ) + 12) ^ 2 / 4 =
        (12 * lam * (t + 12) - 36) / ((t : ℝ) + 12) ^ 2 by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) hs1]
      push_cast at ht
      nlinarith
    linarith

end ExactDynamicSSSP.ExpectedUpdate.RG


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset

section Main

variable (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

include hp0 hp1 in
/-- Positivity of the iterated transition operator on the invariant region. -/
theorem iter_le (v₀ : ℕ) (c : ℝ) (g k : ℕ → ℕ → ℝ)
    (hgk : ∀ u z, z ≤ u → u ≤ n → v₀ ≤ u - z → g u z ≤ c * k u z) (h : ℕ) :
    ∀ u z, z ≤ u → u ≤ n → v₀ ≤ u - z → (Pop n p)^[h] g u z ≤ c * (Pop n p)^[h] k u z := by
  induction h with
  | zero => exact hgk
  | succ h ih =>
    intro u z hzu hun hv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Pop_apply, Pop_apply,
      ← Kb_smul]
    apply Kb_mono _ (qz_nonneg p hp0 hp1 z) (qz_le_one p hp0 hp1 z)
    intro b hb
    exact ih (u + b) b (by omega) (by omega) (by omega)

include hp0 hp1 in
/-- Subcritical regime: once at least `U` vertices are discovered the frontier decays. -/
theorem subcrit (κ : ℝ) (U : ℕ) (hsub : ∀ u, U ≤ u → ((n - u : ℕ) : ℝ) * p ≤ 1 - κ) (hκ1 : κ ≤ 1)
    (t : ℕ) : ∀ u z, U ≤ u → fch n p t u z ≤ z * (1 - κ) ^ t := by
  induction t with
  | zero =>
    intro u z _
    simp only [fch_zero, f0, pow_zero, mul_one]
    split_ifs with h
    · exact_mod_cast h
    · exact Nat.cast_nonneg z
  | succ t ih =>
    intro u z hu
    rw [fch_succ_apply]
    have hq0 := qz_nonneg p hp0 hp1 z
    have hq1 := qz_le_one p hp0 hp1 z
    have h1 := Kb_mono (qz p z) hq0 hq1 (n - u) (fun b => fch n p t (u + b) b)
      (fun b => (1 - κ) ^ t * (b : ℝ)) (fun b _ => by
        have := ih (u + b) b (by omega); linarith)
    rw [Kb_smul, Kb_id] at h1
    refine h1.trans ?_
    have hk : 0 ≤ (1 - κ) ^ t := pow_nonneg (by linarith) t
    have hm : ((n - u : ℕ) : ℝ) * qz p z ≤ ((n - u : ℕ) : ℝ) * p * z := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (qz_le_mul p hp0 hp1 z) (Nat.cast_nonneg _)
    have hs : ((n - u : ℕ) : ℝ) * p * z ≤ (1 - κ) * z :=
      mul_le_mul_of_nonneg_right (hsub u hu) (Nat.cast_nonneg z)
    rw [pow_succ]
    nlinarith

include hp0 hp1 in
/-- The window/drift recursion: `m` windows of length `h` each kill the search with
probability at least `1/2` (from a frontier smaller than `hf`), at most `b` large-frontier
steps happen before `U` vertices are discovered, then `g` subcritical steps. -/
theorem chain_bound (κ : ℝ) (h hf U : ℕ)
    (hwin : ∀ u z, 1 ≤ z → z < hf → fch n p h u z ≤ 1 / 2)
    (hsub : ∀ u, U ≤ u → ((n - u : ℕ) : ℝ) * p ≤ 1 - κ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (m : ℕ) :
    ∀ b g t u z, z ≤ u → u ≤ n → U ≤ (u - z) + b * hf → m * h + b + g ≤ t →
      fch n p t u z ≤ (1 / 2) ^ m + n * (1 - κ) ^ g := by
  have hκ' : 0 ≤ 1 - κ := by linarith
  have rhs_nonneg : ∀ m g : ℕ, 0 ≤ (1 / 2 : ℝ) ^ m + n * (1 - κ) ^ g := fun m g => by positivity
  have hsc : ∀ g t u z, z ≤ n → U ≤ u → g ≤ t → fch n p t u z ≤ n * (1 - κ) ^ g := by
    intro g t u z hzn hu hgt
    have h1 := subcrit n p hp0 hp1 κ U hsub hκ1 t u z hu
    have h2 : (1 - κ) ^ t ≤ (1 - κ) ^ g := pow_le_pow_of_le_one hκ' (by linarith) hgt
    have h3 : (z : ℝ) ≤ n := by exact_mod_cast hzn
    calc fch n p t u z ≤ z * (1 - κ) ^ t := h1
      _ ≤ n * (1 - κ) ^ g := mul_le_mul h3 h2 (pow_nonneg hκ' t) (Nat.cast_nonneg n)
  induction m with
  | zero =>
    intro b g t u z _ _ _ _
    have := (fch_bounds n p hp0 hp1 t u z).2
    have : 0 ≤ (n : ℝ) * (1 - κ) ^ g := by positivity
    simp only [pow_zero]; linarith
  | succ m ihm =>
    intro b
    induction b with
    | zero =>
      intro g t u z hzu hun hU ht
      have hu : U ≤ u := by omega
      exact (hsc g t u z (by omega) hu (by omega)).trans (by
        have : (0 : ℝ) ≤ (1 / 2) ^ (m + 1) := by positivity
        linarith)
    | succ b ihb =>
      intro g t u z hzu hun hU ht
      rcases Nat.eq_zero_or_pos z with hz0 | hz0
      · subst hz0; rw [fch_zero_frontier]; exact rhs_nonneg _ _
      by_cases hu : U ≤ u
      · exact (hsc g t u z (by omega) hu (by omega)).trans (by
          have : (0 : ℝ) ≤ (1 / 2) ^ (m + 1) := by positivity
          linarith)
      push Not at hu
      by_cases hzf : hf ≤ z
      · -- large frontier: one step, uses the budget `b`
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        rw [fch_succ_apply]
        have hq0 := qz_nonneg p hp0 hp1 z
        have hq1 := qz_le_one p hp0 hp1 z
        have := Kb_mono (qz p z) hq0 hq1 (n - u) (fun b' => fch n p t' (u + b') b')
          (fun _ => (1 / 2 : ℝ) ^ (m + 1) + n * (1 - κ) ^ g) (fun b' hb' => by
            apply ihb g t' (u + b') b' (by omega) (by omega) _ (by
              have : (m + 1) * h + (b + 1) + g ≤ t' + 1 := ht
              nlinarith)
            rw [Nat.add_sub_cancel]
            have : (b + 1) * hf = b * hf + hf := by ring
            omega)
        rwa [Kb_const] at this
      · -- small frontier: a window of `h` steps
        push Not at hzf
        obtain ⟨t', rfl⟩ : ∃ t', t = h + t' := ⟨t - h, by
          have : (m + 1) * h = m * h + h := by ring
          omega⟩
        rw [fch_add]
        have hc0 := rhs_nonneg m g
        have key := iter_le n p hp0 hp1 (u - z) ((1 / 2) ^ m + n * (1 - κ) ^ g)
          (fch n p t') f0 (fun u' z' hz' hu' hv' => by
            rcases Nat.eq_zero_or_pos z' with h0 | h0
            · subst h0; rw [fch_zero_frontier]; simp [f0]
            · have : f0 u' z' = 1 := if_pos h0
              rw [this, mul_one]
              apply ihm (b + 1) g t' u' z' hz' hu' (by omega)
              have : (m + 1) * h = m * h + h := by ring
              omega) h u z hzu hun le_rfl
        have hw := hwin u z hz0 hzf
        have e : (Pop n p)^[h] f0 = fch n p h := rfl
        rw [e] at key
        calc (Pop n p)^[h] (fch n p t') u z
            ≤ ((1 / 2) ^ m + n * (1 - κ) ^ g) * fch n p h u z := key
          _ ≤ ((1 / 2) ^ m + n * (1 - κ) ^ g) * (1 / 2) := mul_le_mul_of_nonneg_left hw hc0
          _ ≤ (1 / 2) ^ (m + 1) + n * (1 - κ) ^ g := by
            have : 0 ≤ (n : ℝ) * (1 - κ) ^ g := by positivity
            rw [pow_succ]; nlinarith

end Main

end ExactDynamicSSSP.ExpectedUpdate.RG


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset ExactDynamicSSSP.ExpectedUpdate

/-- window scale -/
noncomputable def thetaC (a δ : ℝ) : ℝ := min (1 / (a + 2)) (δ / 63)
/-- drift scale -/
noncomputable def MC (a δ : ℝ) : ℝ := a + 2 + 30 / δ
/-- threshold for `n^{1/3}` -/
noncomputable def nu0 (a δ : ℝ) : ℝ := max (12 * (a + 2)) (max (30 / δ) (96 / thetaC a δ)) + 1
/-- threshold for `log n` -/
noncomputable def L0 (a δ : ℝ) : ℝ := max 1 (3 * (48 * MC a δ / thetaC a δ + 2) / δ)

theorem numPairs_cast (n : ℕ) (hn : 1 ≤ n) : (numPairs n : ℝ) = n * ((n : ℝ) - 1) := by
  unfold numPairs; rw [Nat.cast_mul, Nat.cast_sub hn]; simp

theorem win_lemma (n h hf : ℕ) (p lam : ℝ) (hp0 : 0 ≤ p) (hpp : p ≤ lam / n) (hn10 : 10 ≤ n)
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 11 / 10) (hh : (lam - 1) * ((h : ℝ) + 12) ≤ 2) (hf24 : 24 * hf ≤ h) :
    ∀ u z, 1 ≤ z → z < hf → fch n p h u z ≤ 1 / 2 := by
  intro u z hz1 hz2
  have hnr : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have hp₁1 : lam / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 := fch_le_Q n p (lam / n) hp0 hpp hp₁1 h u z
  obtain ⟨hQ0, hQ1⟩ := Qs_bounds n (lam / n) (by positivity) hp₁1 h
  have hQ := Qs_le n lam hn10 hlam1 hlam2 h hh
  have hb := one_add_mul_le_pow (a := -Qs n (lam / n) h) (by linarith) z
  have hz24 : 24 * (z + 1) ≤ h := by omega
  have hz24r : 24 * ((z : ℝ) + 1) ≤ h := by exact_mod_cast hz24
  have hhpos : (0 : ℝ) < h + 12 := by positivity
  have : (z : ℝ) * (12 / (h + 12)) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hhpos (by norm_num)]; linarith
  have hzQ : (z : ℝ) * Qs n (lam / n) h ≤ (z : ℝ) * (12 / (h + 12)) :=
    mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg z)
  rw [← sub_eq_add_neg] at hb
  linarith

theorem sub_lemma (a M ν κ p : ℝ) (n U : ℕ) (hνpos : 0 < ν) (hnr : (n : ℝ) = ν ^ 3)
    (ha2 : 0 ≤ a + 2) (hM : 0 ≤ M) (hp0 : 0 ≤ p) (hpp : p ≤ (1 + (a + 2) / ν) / n)
    (hU : M * ν ^ 2 ≤ U) (hκ : κ = (M - a - 2) / ν) (hκ1 : κ ≤ 1) :
    ∀ u, U ≤ u → ((n - u : ℕ) : ℝ) * p ≤ 1 - κ := by
  intro u hu
  have hnpos : (0 : ℝ) < n := by rw [hnr]; positivity
  rcases le_or_gt n u with hnu | hnu
  · rw [Nat.sub_eq_zero_of_le hnu]; simp; linarith
  · rw [Nat.cast_sub hnu.le]
    have hur : (U : ℝ) ≤ u := by exact_mod_cast hu
    have hun : (u : ℝ) < n := by exact_mod_cast hnu
    have h1 : (0 : ℝ) ≤ n - u := by linarith
    have h2 : (n : ℝ) - u ≤ n - M * ν ^ 2 := by linarith
    have hp1 : 0 ≤ (1 + (a + 2) / ν) / n := by positivity
    calc ((n : ℝ) - u) * p ≤ ((n : ℝ) - u) * ((1 + (a + 2) / ν) / n) :=
          mul_le_mul_of_nonneg_left hpp h1
      _ ≤ ((n : ℝ) - M * ν ^ 2) * ((1 + (a + 2) / ν) / n) := mul_le_mul_of_nonneg_right h2 hp1
      _ = 1 - κ - (a + 2) * M / ν ^ 2 := by
          rw [hκ, hnr]; field_simp; ring
      _ ≤ 1 - κ := by
          have : 0 ≤ (a + 2) * M / ν ^ 2 := by positivity
          linarith

theorem p_le (a ν : ℝ) (n j : ℕ) (ha : 0 ≤ a) (hνpos : 0 < ν) (hnr : (n : ℝ) = ν ^ 3)
    (hν : a + 3 ≤ ν) (hn : 2 ≤ n) (hj : (j : ℝ) ≤ n + a * ν ^ 2) :
    (j : ℝ) / numPairs n ≤ (1 + (a + 2) / ν) / n := by
  have hnr2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : (numPairs n : ℝ) = n * ((n : ℝ) - 1) := numPairs_cast n (by omega)
  have hNpos : (0 : ℝ) < numPairs n := by rw [hNr]; nlinarith
  have hjl : (j : ℝ) ≤ (1 + (a + 2) / ν) * ((n : ℝ) - 1) := by
    have key : (1 + (a + 2) / ν) * ((n : ℝ) - 1) - (n + a * ν ^ 2) = 2 * ν ^ 2 - 1 - (a + 2) / ν := by
      rw [hnr]; field_simp; ring
    have : (a + 2) / ν ≤ 1 := by rw [div_le_one hνpos]; linarith
    have : 1 ≤ ν ^ 2 := by nlinarith
    linarith
  rw [div_le_div_iff₀ hNpos (by linarith), hNr]
  have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have := mul_le_mul_of_nonneg_right hjl (show (0 : ℝ) ≤ n by linarith)
  nlinarith

/-- Parametric D(n,p) tail: windows of length `h`, frontier threshold `hf`, drift threshold
`U ≥ M ν²`, budget `b`, `m` windows and `g` drift steps. -/
theorem param_bound (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn10 : 10 ≤ n) (ν : ℝ) (hνpos : 0 < ν)
    (hnr : (n : ℝ) = ν ^ 3) (hν : 12 * (a + 2) ≤ ν) (p : ℝ) (hp0 : 0 ≤ p)
    (hpp : p ≤ (1 + (a + 2) / ν) / n) (h hf U b m g T : ℕ) (hf24 : 24 * hf ≤ h)
    (hh : (a + 2) / ν * ((h : ℝ) + 12) ≤ 2) (M : ℝ) (hM : a + 2 ≤ M) (hU : M * ν ^ 2 ≤ U)
    (hκ1 : (M - a - 2) / ν ≤ 1) (hbU : U ≤ b * hf) (hT : m * h + b + g ≤ T) :
    fch n p T 1 1 ≤ (1 / 2) ^ m + n * (1 - (M - a - 2) / ν) ^ g := by
  have hnr10 : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have hη : (a + 2) / ν ≤ 1 / 12 := by
    rw [div_le_iff₀ hνpos]; linarith
  have hη0 : 0 ≤ (a + 2) / ν := by positivity
  have hlam1 : 1 ≤ 1 + (a + 2) / ν := by linarith
  have hlam2 : 1 + (a + 2) / ν ≤ 11 / 10 := by linarith
  have hp1 : p ≤ 1 := by
    refine hpp.trans ?_
    rw [div_le_one (by linarith)]; linarith
  have hwin := win_lemma n h hf p (1 + (a + 2) / ν) hp0 hpp hn10 hlam1 hlam2
    (by rw [add_sub_cancel_left]; exact hh) hf24
  have hsub := sub_lemma a M ν ((M - a - 2) / ν) p n U hνpos hnr (by linarith) (by linarith) hp0 hpp
    hU rfl hκ1
  have hκ0 : 0 ≤ (M - a - 2) / ν := div_nonneg (by linarith) hνpos.le
  exact chain_bound n p hp0 hp1 ((M - a - 2) / ν) h hf U hwin hsub hκ0 hκ1 m b g T 1 1 le_rfl
    (by omega) (by rw [Nat.sub_self, zero_add]; exact hbU) hT

end ExactDynamicSSSP.ExpectedUpdate.RG


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset ExactDynamicSSSP.ExpectedUpdate

theorem time_lemma (δ θ M ν L : ℝ) (hδ : 0 < δ) (hθpos : 0 < θ) (hθ2 : θ ≤ δ / 63) (hM : 0 ≤ M)
    (hνpos : 0 < ν) (hνge1 : 1 ≤ ν) (hθν : 96 ≤ θ * ν) (hL1 : 1 ≤ L)
    (hL2 : 3 * (48 * M / θ + 2) / δ ≤ L) (h hf U m g : ℕ)
    (hh1 : (h : ℝ) ≤ θ * ν) (hhf24 : θ * ν / 48 ≤ hf) (hU2 : (U : ℝ) < M * ν ^ 2 + 1)
    (hm1 : (m : ℝ) < 20 * L + 1) (hg1 : (g : ℝ) ≤ δ * ν * L / 3) :
    m * h + (U / hf + 1) + g ≤ ⌊δ * ν * L⌋₊ := by
  apply Nat.le_floor
  push_cast
  have hb1 : ((U / hf : ℕ) : ℝ) ≤ (U : ℝ) / hf := Nat.cast_div_le
  have hfr : (0 : ℝ) < hf := by linarith
  have hb2 : (U : ℝ) / hf ≤ (M * ν ^ 2 + 1) / (θ * ν / 48) := by
    apply div_le_div₀ (by positivity) hU2.le (by positivity) hhf24
  have hb3 : (M * ν ^ 2 + 1) / (θ * ν / 48) = 48 * M / θ * ν + 48 / (θ * ν) := by
    field_simp
  have hb4 : 48 / (θ * ν) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hmh : (m : ℝ) * h ≤ δ * ν * L / 3 := by
    calc (m : ℝ) * h ≤ (20 * L + 1) * (θ * ν) :=
          mul_le_mul hm1.le hh1 (Nat.cast_nonneg _) (by positivity)
      _ ≤ (21 * L) * (θ * ν) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = 21 * θ * (ν * L) := by ring
      _ ≤ 21 * (δ / 63) * (ν * L) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = δ * ν * L / 3 := by ring
  have hML : 48 * M / θ + 2 ≤ δ * L / 3 := by
    rw [div_le_iff₀ hδ] at hL2; linarith
  have h1 : (48 * M / θ + 2) * ν ≤ δ * L / 3 * ν := mul_le_mul_of_nonneg_right hML hνpos.le
  have h48 : 0 ≤ 48 * M / θ := by positivity
  have h2 : 48 * M / θ * ν + 2 ≤ (48 * M / θ + 2) * ν := by nlinarith
  have h3 : δ * L / 3 * ν = δ * ν * L / 3 := by ring
  linarith

theorem numerics (δ ν L κ : ℝ) (n m g : ℕ) (hδ : 0 < δ) (hνpos : 0 < ν) (hν2 : 30 / δ + 1 ≤ ν)
    (hL1 : 1 ≤ L) (hLn : Real.exp L = n) (hκ : κ = 30 / δ / ν) (hκ1 : κ ≤ 1)
    (hm2 : 20 * L ≤ m) (hg2 : δ * ν * L / 3 - 1 < g) :
    (1 / 2 : ℝ) ^ m + n * (1 - κ) ^ g ≤ 2 * Real.exp (-8 * L) := by
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hA : (1 / 2 : ℝ) ^ m ≤ Real.exp (-8 * L) := by
    have e : (1 / 2 : ℝ) ^ m = Real.exp (m * Real.log (1 / 2)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e, Real.exp_le_exp, one_div, Real.log_inv]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hB : (n : ℝ) * (1 - κ) ^ g ≤ Real.exp (-8 * L) := by
    have h1 : (1 - κ) ^ g ≤ Real.exp (-κ) ^ g :=
      pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-κ); linarith) g
    rw [← Real.exp_nat_mul] at h1
    have hκg : 9 * L ≤ g * κ := by
      have e : (δ * ν * L / 3 - 1) * κ = 10 * L - 30 / δ / ν := by
        rw [hκ]; field_simp; ring
      have h30 : 30 / δ / ν ≤ 1 := by rw [div_le_one hνpos]; linarith
      have : (δ * ν * L / 3 - 1) * κ ≤ g * κ := mul_le_mul_of_nonneg_right hg2.le hκ0
      linarith
    have hnpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (n : ℝ) * (1 - κ) ^ g ≤ Real.exp L * Real.exp (g * -κ) := by
          rw [hLn]; exact mul_le_mul_of_nonneg_left h1 hnpos
      _ = Real.exp (L - g * κ) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-8 * L) := by rw [Real.exp_le_exp]; linarith
  linarith

theorem core_bound (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) (n j : ℕ) (ν L : ℝ) (hνpos : 0 < ν)
    (hnr : (n : ℝ) = ν ^ 3) (hLn : Real.exp L = n) (hν0 : nu0 a δ ≤ ν) (hL0 : L0 a δ ≤ L)
    (hj : (j : ℝ) ≤ n + a * ν ^ 2) :
    fch n ((j : ℝ) / numPairs n) ⌊δ * ν * L⌋₊ 1 1 ≤ 2 * Real.exp (-8 * L) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = thetaC a δ := ⟨_, rfl⟩
  have ha2 : 0 < a + 2 := by linarith
  have hθpos : 0 < θ := by rw [hθ]; exact lt_min (by positivity) (by positivity)
  have hθ1 : θ ≤ 1 / (a + 2) := by rw [hθ]; exact min_le_left _ _
  have hθ2 : θ ≤ δ / 63 := by rw [hθ]; exact min_le_right _ _
  have hθa : θ * (a + 2) ≤ 1 := by rwa [le_div_iff₀ ha2] at hθ1
  have hmax : max (12 * (a + 2)) (max (30 / δ) (96 / θ)) + 1 ≤ ν := by rw [hθ]; exact hν0
  have hm1 := le_max_left (12 * (a + 2)) (max (30 / δ) (96 / θ))
  have hm2 := le_max_right (12 * (a + 2)) (max (30 / δ) (96 / θ))
  have hm3 := le_max_left (30 / δ) (96 / θ)
  have hm4 := le_max_right (30 / δ) (96 / θ)
  have hν1 : 12 * (a + 2) + 1 ≤ ν := by linarith
  have hν2 : 30 / δ + 1 ≤ ν := by linarith
  have hν3 : 96 / θ + 1 ≤ ν := by linarith
  have hLm : max 1 (3 * (48 * MC a δ / θ + 2) / δ) ≤ L := by rw [hθ]; exact hL0
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLm
  have hL2 : 3 * (48 * MC a δ / θ + 2) / δ ≤ L := le_trans (le_max_right _ _) hLm
  have hνge1 : 1 ≤ ν := by linarith
  have hθν : 96 ≤ θ * ν := by
    have : 96 / θ ≤ ν := by linarith
    rwa [div_le_iff₀ hθpos, mul_comm] at this
  have hn10 : (10 : ℝ) ≤ n := by rw [hnr]; nlinarith
  have hn10' : 10 ≤ n := by exact_mod_cast hn10
  have hM0 : 0 ≤ MC a δ := by unfold MC; positivity
  have hMa : MC a δ - a - 2 = 30 / δ := by unfold MC; ring
  -- parameters
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = ⌊θ * ν⌋₊ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = ⌈MC a δ * ν ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈20 * L⌉₊ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = ⌊δ * ν * L / 3⌋₊ := ⟨_, rfl⟩
  have hh1 : (h : ℝ) ≤ θ * ν := by rw [hh]; exact Nat.floor_le (by positivity)
  have hh2 : θ * ν - 1 < h := by
    have := Nat.lt_floor_add_one (θ * ν); rw [← hh] at this; linarith
  have hhf24 : θ * ν / 48 ≤ ((h / 24 : ℕ) : ℝ) := by
    have : h < 24 * (h / 24 + 1) := by omega
    have : (h : ℝ) < 24 * (((h / 24 : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hfpos : 0 < h / 24 := by
    have : (2 : ℝ) ≤ ((h / 24 : ℕ) : ℝ) := by linarith
    have : (2 : ℕ) ≤ h / 24 := by exact_mod_cast this
    omega
  have hU1 : MC a δ * ν ^ 2 ≤ U := by rw [hU]; exact Nat.le_ceil _
  have hU2 : (U : ℝ) < MC a δ * ν ^ 2 + 1 := by rw [hU]; exact Nat.ceil_lt_add_one (by positivity)
  have hm1' : (m : ℝ) < 20 * L + 1 := by rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
  have hm2' : 20 * L ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hg1 : (g : ℝ) ≤ δ * ν * L / 3 := by rw [hg]; exact Nat.floor_le (by positivity)
  have hg2 : δ * ν * L / 3 - 1 < g := by
    have := Nat.lt_floor_add_one (δ * ν * L / 3); rw [← hg] at this; linarith
  have htime := time_lemma δ θ (MC a δ) ν L hδ hθpos hθ2 hM0 hνpos hνge1 hθν hL1 hL2 h (h / 24) U
    m g hh1 hhf24 hU2 hm1' hg1
  have hκ1 : (MC a δ - a - 2) / ν ≤ 1 := by
    rw [hMa, div_le_one hνpos]; linarith
  have hbU : U ≤ (U / (h / 24) + 1) * (h / 24) := by
    have := Nat.div_add_mod U (h / 24)
    have := Nat.mod_lt U hfpos
    rw [add_mul, one_mul, mul_comm]
    omega
  have hMge : a + 2 ≤ MC a δ := by
    unfold MC; have : 0 ≤ 30 / δ := by positivity
    linarith
  have hpb := param_bound a ha n hn10' ν hνpos hnr (by linarith) ((j : ℝ) / numPairs n)
    (by positivity) (p_le a ν n j ha hνpos hnr (by linarith) (by omega) hj) h (h / 24) U
    (U / (h / 24) + 1) m g _ (Nat.mul_div_le h 24) (by
      have : (a + 2) / ν * (h : ℝ) ≤ 1 := by
        calc (a + 2) / ν * (h : ℝ) ≤ (a + 2) / ν * (θ * ν) :=
              mul_le_mul_of_nonneg_left hh1 (by positivity)
          _ = θ * (a + 2) := by field_simp
          _ ≤ 1 := hθa
      have h12 : (a + 2) / ν * 12 ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hνpos]; linarith
      have e2 : (a + 2) / ν * ((h : ℝ) + 12) = (a + 2) / ν * h + (a + 2) / ν * 12 := by ring
      rw [e2]; linarith) (MC a δ) hMge hU1 hκ1 hbU htime
  refine hpb.trans ?_
  rw [hMa]
  exact numerics δ ν L (30 / δ / ν) n m g hδ hνpos hν2 hL1 hLn rfl (by rw [← hMa]; exact hκ1)
    hm2' hg2

end ExactDynamicSSSP.ExpectedUpdate.RG


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset MeasureTheory ProbabilityTheory ExactDynamicSSSP.ExpectedUpdate
open scoped ENNReal

/-- The `gnm` probability of a nonempty BFS frontier after `T` steps, bounded by the chain. -/
theorem gnm_bfs_le (n : ℕ) (C : ℝ) (hC : 0 < C) (s : Fin n) (j T : ℕ) (hj : j ≤ numPairs n)
    (hN : 0 < numPairs n) :
    gnm n C j ({S | (bfs S ({s}, {s}) T).2.Nonempty} ×ˢ Set.univ) ≤
      ENNReal.ofReal (((numPairs n : ℝ) + 1) * fch n ((j : ℝ) / numPairs n) T 1 1) := by
  refine (gnm_le_uniform n C hC j _).trans ?_
  refine (uniform_le_D n j hj hN (fun S => (bfs S ({s}, {s}) T).2.Nonempty)).trans ?_
  apply le_of_eq
  congr 2
  have := Ex_bfs (β := Fin n) ((j : ℝ) / numPairs n) T {s} {s} le_rfl
  rw [Fintype.card_fin, Finset.card_singleton] at this
  exact this

theorem rpow_third_cube (n : ℕ) : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

theorem rpow_two_thirds (n : ℕ) : (n : ℝ) ^ ((2 : ℝ) / 3) = ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

theorem critical_radius_main (C : ℝ) (hC : 0 < C) (a : ℝ) (ha : 0 ≤ a) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (s : Fin n) (j : ℕ),
      (j : ℝ) ≤ n + a * (n : ℝ) ^ ((2 : ℝ) / 3) → j ≤ numPairs n →
        gnm n C j {g | δ * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n < (maxFinDist s g : ℝ)} ≤
          ENNReal.ofReal ((n : ℝ) ^ (-3 : ℝ)) := by
  refine ⟨⌈nu0 a δ⌉₊ ^ 3 + ⌈Real.exp (L0 a δ)⌉₊ + 10, ?_⟩
  intro n hn s j hj hjN
  set ν := (n : ℝ) ^ ((1 : ℝ) / 3) with hν
  set L := Real.log n with hL
  have hn10 : 10 ≤ n := by omega
  have hn10r : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have hnpos : (0 : ℝ) < n := by linarith
  have hνpos : 0 < ν := Real.rpow_pos_of_pos hnpos _
  have hnr : (n : ℝ) = ν ^ 3 := (rpow_third_cube n).symm
  have hLn : Real.exp L = n := Real.exp_log hnpos
  have hν0 : nu0 a δ ≤ ν := by
    have hc : (⌈nu0 a δ⌉₊ : ℝ) ^ 3 ≤ ν ^ 3 := by
      rw [← hnr]; have : ⌈nu0 a δ⌉₊ ^ 3 ≤ n := by omega
      exact_mod_cast this
    have := le_of_pow_le_pow_left₀ (by norm_num) hνpos.le hc
    exact (Nat.le_ceil _).trans this
  have hL0 : L0 a δ ≤ L := by
    have h1 : Real.exp (L0 a δ) ≤ n := by
      have := Nat.le_ceil (Real.exp (L0 a δ))
      have h2 : (⌈Real.exp (L0 a δ)⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈Real.exp (L0 a δ)⌉₊ ≤ n)
      linarith
    rw [hL, Real.le_log_iff_exp_le hnpos]; exact h1
  have hj' : (j : ℝ) ≤ n + a * ν ^ 2 := by rw [hν, ← rpow_two_thirds]; exact hj
  have hcore := core_bound a δ ha hδ n j ν L hνpos hnr hLn hν0 hL0 hj'
  have hN : 0 < numPairs n := by unfold numPairs; apply Nat.mul_pos <;> omega
  set T := ⌊δ * ν * L⌋₊ with hT
  have hsub : {g : Sample n | δ * ν * L < (maxFinDist s g : ℝ)} ⊆
      {S | (bfs S ({s}, {s}) T).2.Nonempty} ×ˢ Set.univ := by
    intro g hg
    refine ⟨?_, Set.mem_univ _⟩
    apply bfs_nonempty_of_lt
    have hTle : (T : ℝ) ≤ δ * ν * L := Nat.floor_le (by
      have : 0 ≤ L := by rw [hL]; exact Real.log_nonneg (by linarith)
      positivity)
    have : (T : ℝ) < maxFinDist s g := lt_of_le_of_lt hTle hg
    exact_mod_cast this
  refine (measure_mono hsub).trans ((gnm_bfs_le n C hC s j T hjN hN).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hNr : (numPairs n : ℝ) = n * ((n : ℝ) - 1) := numPairs_cast n (by omega)
  have hN1 : (numPairs n : ℝ) + 1 ≤ Real.exp (2 * L) := by
    rw [show 2 * L = L + L by ring, Real.exp_add, hLn, hNr]; nlinarith
  have hN0 : (0 : ℝ) ≤ (numPairs n : ℝ) + 1 := by positivity
  have hrp : (n : ℝ) ^ (-3 : ℝ) = Real.exp (-3 * L) := by
    rw [Real.rpow_def_of_pos hnpos, hL]; ring_nf
  rw [hrp]
  have hL3 : 2 ≤ Real.exp (3 * L) := by
    rw [show 3 * L = L + L + L by ring, Real.exp_add, Real.exp_add, hLn]; nlinarith
  calc ((numPairs n : ℝ) + 1) * fch n ((j : ℝ) / numPairs n) T 1 1
      ≤ ((numPairs n : ℝ) + 1) * (2 * Real.exp (-8 * L)) := mul_le_mul_of_nonneg_left hcore hN0
    _ ≤ Real.exp (2 * L) * (2 * Real.exp (-8 * L)) :=
        mul_le_mul_of_nonneg_right hN1 (by positivity)
    _ = 2 * Real.exp (-3 * L) * Real.exp (-3 * L) := by
        rw [mul_comm, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (3 * L) * Real.exp (-3 * L) * Real.exp (-3 * L) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hL3 (by positivity)
    _ = Real.exp (-3 * L) := by rw [← Real.exp_add]; ring_nf; simp

end ExactDynamicSSSP.ExpectedUpdate.RG



set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset ExactDynamicSSSP.ExpectedUpdate

/-- time constant for Lemma 6.7 -/
noncomputable def B67 (a : ℝ) : ℝ := 71 / (a + 2) + 48 * (a + 2) * (a + 42) + 3

theorem time67 (a ν L Λ : ℝ) (ha : 0 ≤ a) (hνpos : 0 < ν) (hΛ : Λ ^ 3 = L) (hΛ1 : 1 ≤ Λ)
    (hν : 96 * (a + 2) * Λ ≤ ν) (h hf U m g : ℕ)
    (hh1 : (h : ℝ) ≤ ν / ((a + 2) * Λ)) (hhf24 : ν / ((a + 2) * Λ) / 48 ≤ hf)
    (hU2 : (U : ℝ) < (a + 2 + 40 * Λ) * ν ^ 2 + 1)
    (hm1 : (m : ℝ) < 70 * L + 1) (hg1 : (g : ℝ) ≤ ν * Λ ^ 2) :
    m * h + (U / hf + 1) + g ≤ ⌊B67 a * ν * Λ ^ 2⌋₊ := by
  have ha2 : 0 < a + 2 := by linarith
  have hL1 : 1 ≤ L := by
    rw [← hΛ]; have : 1 ≤ Λ ^ 2 := by nlinarith
    nlinarith
  set w := ν / ((a + 2) * Λ) with hw
  have hwpos : 0 < w := by positivity
  have hw96 : 96 ≤ w := by rw [hw, le_div_iff₀ (by positivity)]; linarith
  apply Nat.le_floor
  push_cast
  have hb1 : ((U / hf : ℕ) : ℝ) ≤ (U : ℝ) / hf := Nat.cast_div_le
  have hfr : (0 : ℝ) < hf := by linarith
  have hb2 : (U : ℝ) / hf ≤ ((a + 2 + 40 * Λ) * ν ^ 2 + 1) / (w / 48) := by
    apply div_le_div₀ (by positivity) hU2.le (by positivity) hhf24
  have hb3 : ((a + 2 + 40 * Λ) * ν ^ 2 + 1) / (w / 48) =
      48 * (a + 2) * Λ * (a + 2 + 40 * Λ) * ν + 48 * (a + 2) * Λ / ν := by
    rw [hw]; field_simp
  have hb4 : 48 * (a + 2) * Λ / ν ≤ 1 := by rw [div_le_one hνpos]; nlinarith
  have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
  have hb5 : 48 * (a + 2) * Λ * (a + 2 + 40 * Λ) * ν ≤ 48 * (a + 2) * (a + 42) * Λ ^ 2 * ν := by
    have e : 48 * (a + 2) * Λ * (a + 2 + 40 * Λ) * ν =
        48 * (a + 2) * ν * ((a + 2) * Λ + 40 * Λ ^ 2) := by ring
    have e2 : 48 * (a + 2) * (a + 42) * Λ ^ 2 * ν = 48 * (a + 2) * ν * ((a + 42) * Λ ^ 2) := by ring
    rw [e, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have hmh : (m : ℝ) * h ≤ 71 / (a + 2) * ν * Λ ^ 2 := by
    calc (m : ℝ) * h ≤ (70 * L + 1) * w :=
          mul_le_mul hm1.le hh1 (Nat.cast_nonneg _) (by linarith)
      _ ≤ (71 * L) * w := by
          apply mul_le_mul_of_nonneg_right _ hwpos.le; linarith
      _ = 71 / (a + 2) * ν * Λ ^ 2 := by
          rw [hw, ← hΛ]; field_simp
  have hνΛ : 1 ≤ ν * Λ ^ 2 := by nlinarith
  unfold B67
  nlinarith

theorem numerics67 (ν L Λ κ : ℝ) (n m g : ℕ) (hνpos : 0 < ν) (hΛ : Λ ^ 3 = L) (hΛ1 : 1 ≤ Λ)
    (hν : 40 * Λ ≤ ν) (hLn : Real.exp L = n) (hκ : κ = 40 * Λ / ν) (hκ1 : κ ≤ 1)
    (hm2 : 70 * L ≤ m) (hg2 : ν * Λ ^ 2 - 1 < g) :
    (1 / 2 : ℝ) ^ m + n * (1 - κ) ^ g ≤ 2 * Real.exp (-33 * L) := by
  have hL1 : 1 ≤ L := by
    rw [← hΛ]; have : 1 ≤ Λ ^ 2 := by nlinarith
    nlinarith
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hA : (1 / 2 : ℝ) ^ m ≤ Real.exp (-33 * L) := by
    have e : (1 / 2 : ℝ) ^ m = Real.exp (m * Real.log (1 / 2)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e, Real.exp_le_exp, one_div, Real.log_inv]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hB : (n : ℝ) * (1 - κ) ^ g ≤ Real.exp (-33 * L) := by
    have h1 : (1 - κ) ^ g ≤ Real.exp (-κ) ^ g :=
      pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-κ); linarith) g
    rw [← Real.exp_nat_mul] at h1
    have hκg : 34 * L ≤ g * κ := by
      have e : (ν * Λ ^ 2 - 1) * κ = 40 * L - 40 * Λ / ν := by
        rw [hκ, ← hΛ]; field_simp
      have h30 : 40 * Λ / ν ≤ 1 := by rw [div_le_one hνpos]; linarith
      have : (ν * Λ ^ 2 - 1) * κ ≤ g * κ := mul_le_mul_of_nonneg_right hg2.le hκ0
      linarith
    have hnpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (n : ℝ) * (1 - κ) ^ g ≤ Real.exp L * Real.exp (g * -κ) := by
          rw [hLn]; exact mul_le_mul_of_nonneg_left h1 hnpos
      _ = Real.exp (L - g * κ) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-33 * L) := by rw [Real.exp_le_exp]; linarith
  linarith

theorem core67 (a : ℝ) (ha : 0 ≤ a) (n j : ℕ) (ν L Λ : ℝ) (hνpos : 0 < ν)
    (hnr : (n : ℝ) = ν ^ 3) (hLn : Real.exp L = n) (hΛ : Λ ^ 3 = L) (hΛ1 : 1 ≤ Λ)
    (hν : 96 * (a + 2) * Λ ≤ ν) (hj : (j : ℝ) ≤ n + a * ν ^ 2) :
    fch n ((j : ℝ) / numPairs n) ⌊B67 a * ν * Λ ^ 2⌋₊ 1 1 ≤ 2 * Real.exp (-33 * L) := by
  have ha2 : 0 < a + 2 := by linarith
  have hν12 : 12 * (a + 2) ≤ ν := by nlinarith
  have hν40 : 40 * Λ ≤ ν := by nlinarith
  have hνge1 : 1 ≤ ν := by nlinarith
  have hn10 : (10 : ℝ) ≤ n := by rw [hnr]; nlinarith
  have hn10' : 10 ≤ n := by exact_mod_cast hn10
  have hL1 : 1 ≤ L := by
    rw [← hΛ]; have : 1 ≤ Λ ^ 2 := by nlinarith
    nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = ν / ((a + 2) * Λ) := ⟨_, rfl⟩
  have hwpos : 0 < w := by rw [hw]; positivity
  have hw96 : 96 ≤ w := by rw [hw, le_div_iff₀ (by positivity)]; linarith
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = ⌊w⌋₊ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = ⌈(a + 2 + 40 * Λ) * ν ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈70 * L⌉₊ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = ⌊ν * Λ ^ 2⌋₊ := ⟨_, rfl⟩
  have hh1 : (h : ℝ) ≤ w := by rw [hh]; exact Nat.floor_le hwpos.le
  have hh2 : w - 1 < h := by
    have := Nat.lt_floor_add_one w; rw [← hh] at this; linarith
  have hhf24 : w / 48 ≤ ((h / 24 : ℕ) : ℝ) := by
    have : h < 24 * (h / 24 + 1) := by omega
    have : (h : ℝ) < 24 * (((h / 24 : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hfpos : 0 < h / 24 := by
    have : (2 : ℝ) ≤ ((h / 24 : ℕ) : ℝ) := by linarith
    have : (2 : ℕ) ≤ h / 24 := by exact_mod_cast this
    omega
  have hU1 : (a + 2 + 40 * Λ) * ν ^ 2 ≤ U := by rw [hU]; exact Nat.le_ceil _
  have hU2 : (U : ℝ) < (a + 2 + 40 * Λ) * ν ^ 2 + 1 := by
    rw [hU]; exact Nat.ceil_lt_add_one (by positivity)
  have hm1' : (m : ℝ) < 70 * L + 1 := by rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
  have hm2' : 70 * L ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hg1 : (g : ℝ) ≤ ν * Λ ^ 2 := by rw [hg]; exact Nat.floor_le (by positivity)
  have hg2 : ν * Λ ^ 2 - 1 < g := by
    have := Nat.lt_floor_add_one (ν * Λ ^ 2); rw [← hg] at this; linarith
  have htime := time67 a ν L Λ ha hνpos hΛ hΛ1 hν h (h / 24) U m g (by rw [← hw]; exact hh1)
    (by rw [← hw]; exact hhf24) hU2 hm1' hg1
  have hMa : a + 2 + 40 * Λ - a - 2 = 40 * Λ := by ring
  have hκ1 : (a + 2 + 40 * Λ - a - 2) / ν ≤ 1 := by
    rw [hMa, div_le_one hνpos]; linarith
  have hbU : U ≤ (U / (h / 24) + 1) * (h / 24) := by
    have := Nat.div_add_mod U (h / 24)
    have := Nat.mod_lt U hfpos
    rw [add_mul, one_mul, mul_comm]
    omega
  have hMge : a + 2 ≤ a + 2 + 40 * Λ := by linarith
  have hhh : (a + 2) / ν * ((h : ℝ) + 12) ≤ 2 := by
    have : (a + 2) / ν * (h : ℝ) ≤ 1 := by
      calc (a + 2) / ν * (h : ℝ) ≤ (a + 2) / ν * w :=
            mul_le_mul_of_nonneg_left hh1 (by positivity)
        _ = 1 / Λ := by rw [hw]; field_simp
        _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hΛ1
    have h12 : (a + 2) / ν * 12 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hνpos]; linarith
    have e2 : (a + 2) / ν * ((h : ℝ) + 12) = (a + 2) / ν * h + (a + 2) / ν * 12 := by ring
    rw [e2]; linarith
  have hpb := param_bound a ha n hn10' ν hνpos hnr hν12 ((j : ℝ) / numPairs n)
    (by positivity) (p_le a ν n j ha hνpos hnr (by nlinarith) (by omega) hj) h (h / 24) U
    (U / (h / 24) + 1) m g _ (Nat.mul_div_le h 24) hhh (a + 2 + 40 * Λ) hMge hU1 hκ1 hbU htime
  refine hpb.trans ?_
  rw [hMa]
  exact numerics67 ν L Λ (40 * Λ / ν) n m g hνpos hΛ hΛ1 hν40 hLn rfl (by rw [← hMa]; exact hκ1)
    hm2' hg2

end ExactDynamicSSSP.ExpectedUpdate.RG


set_option linter.unusedSectionVars false

namespace ExactDynamicSSSP.ExpectedUpdate.RG

open Finset MeasureTheory ProbabilityTheory ExactDynamicSSSP.ExpectedUpdate
open scoped ENNReal

theorem card_Vb_ge {n : ℕ} (g : Sample n) (s : Fin n) :
    ∀ k, k < maxFinDist s g → k + 1 ≤ (Vb g.1 s k).card := by
  intro k
  induction k with
  | zero => intro _; simp [Vb, bfs]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hne : (Fb g.1 s (k + 1)).Nonempty := bfs_nonempty_of_lt g s (k + 1) hk
    rw [Vb_succ, Finset.card_union_of_disjoint]
    · have := Finset.card_pos.2 hne; omega
    · rw [Fb_succ, Finset.disjoint_left]
      intro x hx hx'
      exact ((mem_nxt _ _ _ _).1 hx').1 hx

theorem maxFinDist_le {n : ℕ} (g : Sample n) (s : Fin n) : maxFinDist s g ≤ n := by
  rcases Nat.eq_zero_or_pos (maxFinDist s g) with h | h
  · omega
  · have := card_Vb_ge g s (maxFinDist s g - 1) (by omega)
    have h2 := Finset.card_le_univ (Vb g.1 s (maxFinDist s g - 1))
    rw [Fintype.card_fin] at h2
    omega

theorem lemma_6_7_main (C : ℝ) (hC : 0 < C) (a : ℝ) (ha : 0 ≤ a) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 3 ≤ n → ∀ (s : Fin n) (j : ℕ),
      (n : ℝ) / 2 ≤ j → (j : ℝ) ≤ n + a * (n : ℝ) ^ ((2 : ℝ) / 3) → j ≤ numPairs n →
        gnm n C j {g | b * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n ^ ((2 : ℝ) / 3) <
            (maxFinDist s g : ℝ)} ≤ ENNReal.ofReal ((n : ℝ) ^ (-30 : ℝ)) := by
  set K : ℝ := 96 * (a + 2) with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  set n₀ : ℕ := ⌈4 * K ^ 6⌉₊ + 3 with hn₀
  have hB0 : 0 < B67 a := by unfold B67; positivity
  refine ⟨max (B67 a) n₀ + 1, by positivity, ?_⟩
  intro n hn3 s j _ hj hjN
  set ν := (n : ℝ) ^ ((1 : ℝ) / 3) with hν
  set L := Real.log n with hL
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have hνpos : 0 < ν := Real.rpow_pos_of_pos hnpos _
  have hnr : (n : ℝ) = ν ^ 3 := (rpow_third_cube n).symm
  have hLn : Real.exp L = n := Real.exp_log hnpos
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hnpos]
    have := Real.exp_one_lt_d9; linarith
  set Λ := L ^ ((1 : ℝ) / 3) with hΛdef
  have hΛ : Λ ^ 3 = L := by
    rw [hΛdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow hL1 (by norm_num)
  have hΛ2 : L ^ ((2 : ℝ) / 3) = Λ ^ 2 := by
    rw [hΛdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hν1 : 1 ≤ ν := by
    have : (1 : ℝ) ^ 3 ≤ ν ^ 3 := by rw [← hnr]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hνpos.le this
  rw [hΛ2]
  set b := max (B67 a) (n₀ : ℝ) + 1 with hb
  rcases lt_or_ge n n₀ with hsmall | hlarge
  · -- small n: the threshold exceeds n
    have hempty : {g : Sample n | b * ν * Λ ^ 2 < (maxFinDist s g : ℝ)} = ∅ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h1 : (maxFinDist s g : ℝ) ≤ n := by exact_mod_cast maxFinDist_le g s
      have h2 : (n : ℝ) ≤ n₀ := by exact_mod_cast hsmall.le
      have h3 : (n₀ : ℝ) + 1 ≤ b := by rw [hb]; linarith [le_max_right (B67 a) (n₀ : ℝ)]
      have h4 : 1 ≤ ν * Λ ^ 2 := by nlinarith
      have h5 : b ≤ b * (ν * Λ ^ 2) := by nlinarith
      nlinarith
    rw [hempty, measure_empty]; exact bot_le
  · -- large n
    have hKL : K * Λ ≤ ν := by
      have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      set r := (n : ℝ) ^ ((1 : ℝ) / 2) with hr
      have hrpos : 0 < r := Real.rpow_pos_of_pos hnpos _
      have hlog : L ≤ 2 * r := by
        have := Real.log_le_rpow_div (x := n) (ε := 1 / 2) hnpos.le (by norm_num)
        rw [hL]; rw [← hr] at this; linarith
      have hr2 : 2 * K ^ 3 ≤ r := by
        have h1 : (4 * K ^ 6 : ℝ) ≤ n := by
          have := Nat.le_ceil (4 * K ^ 6)
          have : (n₀ : ℝ) ≤ n := by exact_mod_cast hlarge
          rw [hn₀] at this; push_cast at this; linarith
        have : (2 * K ^ 3) ^ 2 ≤ r ^ 2 := by rw [hsq]; nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num) hrpos.le this
      have hcube : (K * Λ) ^ 3 ≤ ν ^ 3 := by
        rw [mul_pow, hΛ, ← hnr, ← hsq]
        have hK3 : 0 ≤ K ^ 3 := by positivity
        calc K ^ 3 * L ≤ K ^ 3 * (2 * r) := mul_le_mul_of_nonneg_left hlog hK3
          _ ≤ r * r := by nlinarith
          _ = r ^ 2 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num) hνpos.le hcube
    have hj' : (j : ℝ) ≤ n + a * ν ^ 2 := by rw [hν, ← rpow_two_thirds]; exact hj
    have hcore := core67 a ha n j ν L Λ hνpos hnr hLn hΛ hΛ1 (by rw [hK] at hKL; exact hKL) hj'
    have hN : 0 < numPairs n := by unfold numPairs; apply Nat.mul_pos <;> omega
    set T := ⌊B67 a * ν * Λ ^ 2⌋₊ with hT
    have hsub : {g : Sample n | b * ν * Λ ^ 2 < (maxFinDist s g : ℝ)} ⊆
        {S | (bfs S ({s}, {s}) T).2.Nonempty} ×ˢ Set.univ := by
      intro g hg
      refine ⟨?_, Set.mem_univ _⟩
      apply bfs_nonempty_of_lt
      have hTle : (T : ℝ) ≤ B67 a * ν * Λ ^ 2 := Nat.floor_le (by positivity)
      have hbB : B67 a * ν * Λ ^ 2 ≤ b * ν * Λ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hνpos.le
        rw [hb]; linarith [le_max_left (B67 a) (n₀ : ℝ)]
      have : (T : ℝ) < maxFinDist s g := by
        have hg' : b * ν * Λ ^ 2 < (maxFinDist s g : ℝ) := hg
        linarith
      exact_mod_cast this
    refine (measure_mono hsub).trans ((gnm_bfs_le n C hC s j T hjN hN).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hNr : (numPairs n : ℝ) = n * ((n : ℝ) - 1) := numPairs_cast n (by omega)
    have hN1 : (numPairs n : ℝ) + 1 ≤ Real.exp (2 * L) := by
      rw [show 2 * L = L + L by ring, Real.exp_add, hLn, hNr]; nlinarith
    have hN0 : (0 : ℝ) ≤ (numPairs n : ℝ) + 1 := by positivity
    have hrp : (n : ℝ) ^ (-30 : ℝ) = Real.exp (-30 * L) := by
      rw [Real.rpow_def_of_pos hnpos, hL]; ring_nf
    rw [hrp]
    have hL3 : 2 ≤ Real.exp L := by rw [hLn]; linarith
    calc ((numPairs n : ℝ) + 1) * fch n ((j : ℝ) / numPairs n) T 1 1
        ≤ ((numPairs n : ℝ) + 1) * (2 * Real.exp (-33 * L)) := mul_le_mul_of_nonneg_left hcore hN0
      _ ≤ Real.exp (2 * L) * (2 * Real.exp (-33 * L)) :=
          mul_le_mul_of_nonneg_right hN1 (by positivity)
      _ = 2 * Real.exp (-L) * Real.exp (-30 * L) := by
          rw [mul_comm, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp L * Real.exp (-L) * Real.exp (-30 * L) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hL3 (by positivity)
      _ = Real.exp (-30 * L) := by rw [← Real.exp_add]; ring_nf; simp

end ExactDynamicSSSP.ExpectedUpdate.RG

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution (C : ℝ) (hC : 0 < C) (a : ℝ) (ha : 0 ≤ a) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 3 ≤ n → ∀ (s : Fin n) (j : ℕ),
      (n : ℝ) / 2 ≤ j → (j : ℝ) ≤ n + a * (n : ℝ) ^ ((2 : ℝ) / 3) → j ≤ numPairs n →
        gnm n C j {g | b * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n ^ ((2 : ℝ) / 3) <
            (maxFinDist s g : ℝ)} ≤ ENNReal.ofReal ((n : ℝ) ^ (-30 : ℝ)) :=
  ExactDynamicSSSP.ExpectedUpdate.RG.lemma_6_7_main C hC a ha
