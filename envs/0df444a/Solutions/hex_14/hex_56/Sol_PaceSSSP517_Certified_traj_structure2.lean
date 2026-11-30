-- Prove2me | solution 1 for PaceSSSP517.Certified.traj_structure2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:53:06.094372+00:00
-- url     : https://prove2.me/submissions/16afca37-b1ec-4abd-acae-8152f588f22d

import Theorems.hex_cb.hex_6c.Thm_PaceSSSP517_Certified_advance_spec
import Theorems.hex_be.hex_37.Thm_PaceSSSP517_Certified_local_exact
set_option autoImplicit false
open scoped ENNReal NNReal
open Classical
namespace PaceSSSP517.Certified
theorem xt_traj_append {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (Fs : List (Finset (Edge n))) (F : Finset (Edge n)) :
    trajectory G H s₀ k ε (Fs ++ [F]) = advance G H s₀ k ε (trajectory G H s₀ k ε Fs) F := by
  simp [trajectory, List.foldl_append]
theorem xt_adv_rounds {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (a : State n) (F : Finset (Edge n)) :
    ∃ t, (advance G H s₀ k ε a F).rounds = a.rounds ++ [t] := by
  obtain ⟨t, heq, -⟩ := advance_spec G H s₀ k ε a F
  exact ⟨t, by rw [heq]⟩
theorem xt_foldl_prefix {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (l : List (Finset (Edge n))) :
    ∀ b : State n, ∃ X, (l.foldl (advance G H s₀ k ε) b).rounds = b.rounds ++ X ∧ X.length = l.length := by
  induction l with
  | nil => intro b; exact ⟨[], by simp, rfl⟩
  | cons F l ih =>
    intro b
    obtain ⟨t, ht⟩ := xt_adv_rounds G H s₀ k ε b F
    obtain ⟨X, hX, hl⟩ := ih (advance G H s₀ k ε b F)
    refine ⟨t :: X, ?_, by simp [hl]⟩
    rw [List.foldl_cons, hX, ht]; simp
theorem xt_len {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (Fs : List (Finset (Edge n))) :
    (trajectory G H s₀ k ε Fs).rounds.length = Fs.length := by
  obtain ⟨X, hX, hl⟩ := xt_foldl_prefix G H s₀ k ε Fs (initial G k ε)
  unfold trajectory; rw [hX]; simp [hl, initial]
theorem xt_take {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (Fs : List (Finset (Edge n))) (i : ℕ) (hi : i ≤ Fs.length) :
    (trajectory G H s₀ k ε (Fs.take i)).rounds = (trajectory G H s₀ k ε Fs).rounds.take i := by
  have hsplit : trajectory G H s₀ k ε Fs =
      (Fs.drop i).foldl (advance G H s₀ k ε) (trajectory G H s₀ k ε (Fs.take i)) := by
    unfold trajectory; rw [← List.foldl_append, List.take_append_drop]
  obtain ⟨X, hX, -⟩ := xt_foldl_prefix G H s₀ k ε (Fs.drop i) (trajectory G H s₀ k ε (Fs.take i))
  have h2 : (trajectory G H s₀ k ε Fs).rounds = (trajectory G H s₀ k ε (Fs.take i)).rounds ++ X := by
    rw [← hX, ← hsplit]
  have hl : (trajectory G H s₀ k ε (Fs.take i)).rounds.length = i := by
    rw [xt_len, List.length_take]; omega
  rw [h2, List.take_left' hl]
theorem xt_take_succ {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (Fs : List (Finset (Edge n))) (i : ℕ) (hi : i < Fs.length) :
    trajectory G H s₀ k ε (Fs.take (i + 1)) =
      advance G H s₀ k ε (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅) := by
  rw [← xt_traj_append]
  congr 1
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
theorem xt_mem_foldl {n : ℕ} (x : Edge n) :
    ∀ (l : List (Round n)) (P : Finset (Edge n)),
      x ∈ l.foldl (fun P t => P ∪ t.tree ∪ t.bulkPins) P ↔
        x ∈ P ∨ ∃ t ∈ l, x ∈ t.tree ∨ x ∈ t.bulkPins := by
  intro l
  induction l with
  | nil => intro P; simp
  | cons t l ih =>
    intro P
    rw [List.foldl_cons, ih]
    simp only [Finset.mem_union, List.mem_cons]
    constructor
    · rintro (((h | h) | h) | ⟨t', ht', h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, Or.inl rfl, Or.inl h⟩
      · exact Or.inr ⟨t, Or.inl rfl, Or.inr h⟩
      · exact Or.inr ⟨t', Or.inr ht', h'⟩
    · rintro (h | ⟨t', rfl | ht', h'⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · rcases h' with h' | h'
        · exact Or.inl (Or.inl (Or.inr h'))
        · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨t', ht', h'⟩
theorem xt_mem_pinned {n : ℕ} (G : WeightedGraph n) (a : State n) (x : Edge n) :
    x ∈ pinned G a ↔ ∃ t ∈ a.rounds, x ∈ t.tree ∨ x ∈ t.bulkPins := by
  unfold pinned
  rw [xt_mem_foldl]; simp
theorem xt_edgeWeight_append {n : ℕ} (G : WeightedGraph n) (a : State n) (t : Round n) (Q r : ℝ)
    (e : Edge n) :
    edgeWeight G ⟨a.rounds ++ [t], Q, r⟩ e = edgeWeight G a e * (if fails G t.d e then t.mu else 1) := by
  simp [edgeWeight, List.prod_append]
theorem xt_connected_mono {n : ℕ} (K K' : Finset (Edge n)) (h : K ⊆ K') (hc : Connected K) :
    Connected K' := by
  intro u v
  obtain ⟨p, h1, h2, h3⟩ := hc u v
  exact ⟨p, h1, h2, h3.imp (fun x y hxy => h hxy)⟩
theorem xt_mult_ge {n : ℕ} (k r : ℕ) (ε ρ : ℝ) : 1 ≤ multiplier n k r ε ρ := by
  unfold multiplier
  have : 0 ≤ root n k := Real.rpow_nonneg (Nat.cast_nonneg n) _
  exact le_trans (by linarith) (le_max_right _ _)
def xtInv {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (k : ℕ) (ε : ℝ) (b : State n) : Prop :=
  (0 ≤ budget n k ε → budget n k ε / 2 ≤ b.rate) ∧ b.rate ≤ budget n k ε ∧
  (∀ e, 1 ≤ edgeWeight G b e) ∧ (∀ t ∈ b.rounds, 1 ≤ t.mu ∧ 0 ≤ t.c) ∧ 0 ≤ b.Q ∧
  (G.edges.Nonempty → 0 < b.Q ∧ b.Q = ∑ e ∈ G.edges, edgeWeight G b e) ∧
  (H ⊆ G.edges → Connected H → pinned G b ⊆ G.edges)
theorem xt_inv_init {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (k : ℕ) (ε : ℝ) :
    xtInv G H k ε (initial G k ε) := by
  refine ⟨fun h => by simp [initial]; linarith, by simp [initial], ?_, by simp [initial],
    by simp [initial], ?_, ?_⟩
  · intro e; simp [edgeWeight, initial]
  · intro hne; refine ⟨by simpa [initial] using hne, ?_⟩; simp [initial, edgeWeight]
  · intro _ _ x hx; simp [xt_mem_pinned, initial] at hx
theorem xt_inv_step {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n) (k : ℕ) (ε : ℝ)
    (b : State n) (F : Finset (Edge n)) (hb : xtInv G H k ε b) :
    xtInv G H k ε (advance G H s₀ k ε b F) := by
  obtain ⟨hr1, hr2, hw, hmc, hQ0, hQ, hpin⟩ := hb
  obtain ⟨t, heq, hs, hd, htree, hbulk, hpins, hmu, hc, -⟩ := advance_spec G H s₀ k ε b F
  rw [heq]
  have hW0 : 0 ≤ violatingWeight G b (localProfile G (roundGraph G H b F) s₀) :=
    Finset.sum_nonneg (fun e _ => le_trans zero_le_one (hw e))
  have hmu1 : 1 ≤ t.mu := by
    rw [hmu]; split_ifs
    · exact le_refl _
    · exact xt_mult_ge _ _ _ _
  have hc0 : 0 ≤ t.c := by
    rw [hc]; split_ifs
    · exact le_refl _
    · exact mul_nonneg (by linarith) (div_nonneg hW0 hQ0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; dsimp only
    split_ifs with hbk
    · have := hbulk.1 hbk; linarith
    · linarith
  · dsimp only
    split_ifs
    · have : (0 : ℝ) ≤ ((violators G (localProfile G (roundGraph G H b F) s₀)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    · exact le_refl _
  · intro e; rw [xt_edgeWeight_append]
    have := hw e
    split_ifs <;> nlinarith
  · intro t' ht'
    simp only [List.mem_append, List.mem_singleton] at ht'
    rcases ht' with ht' | rfl
    · exact hmc t' ht'
    · exact ⟨hmu1, hc0⟩
  · dsimp only; exact mul_nonneg (by linarith) hQ0
  · intro hne
    obtain ⟨hQp, hQs⟩ := hQ hne
    refine ⟨mul_pos (by linarith) hQp, ?_⟩
    dsimp only
    simp only [xt_edgeWeight_append]
    have hsplit : ∀ e, edgeWeight G b e * (if fails G t.d e then t.mu else 1) =
        edgeWeight G b e + (if fails G t.d e then (t.mu - 1) * edgeWeight G b e else 0) := by
      intro e; split_ifs <;> ring
    simp only [hsplit, Finset.sum_add_distrib]
    rw [← hQs]
    have hWdef : violatingWeight G b t.d =
        ∑ e ∈ G.edges, (if fails G t.d e then edgeWeight G b e else 0) := by
      rw [violatingWeight, violators, Finset.sum_filter]
    have hsum : ∑ e ∈ G.edges, (if fails G t.d e then (t.mu - 1) * edgeWeight G b e else 0) =
        (t.mu - 1) * violatingWeight G b t.d := by
      rw [hWdef, Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
    rw [hsum, hd, hc]
    split_ifs with hbk
    · have : t.mu = 1 := by rw [hmu, if_pos hbk]
      rw [this]; ring
    · field_simp
  · intro hHE hHc x hx
    rw [xt_mem_pinned] at hx
    obtain ⟨t', ht', hx'⟩ := hx
    simp only [List.mem_append, List.mem_singleton] at ht'
    rcases ht' with ht' | rfl
    · exact hpin hHE hHc ((xt_mem_pinned G b x).2 ⟨t', ht', hx'⟩)
    · have hKE : roundGraph G H b F ⊆ G.edges := by
        intro y hy
        simp only [roundGraph, Finset.mem_union, Finset.mem_inter] at hy
        rcases hy with (hy | hy) | ⟨-, hy⟩
        · exact hHE hy
        · exact hpin hHE hHc hy
        · exact hy
      rcases hx' with hx' | hx'
      · rw [htree] at hx'
        have hKc : Connected (roundGraph G H b F) :=
          xt_connected_mono H _ (fun y hy => by simp [roundGraph, hy]) hHc
        exact hKE ((local_exact G _ s₀ hKE hKc).2.2.2.2.1 hx')
      · rw [hpins] at hx'
        split_ifs at hx'
        · simp only [violators, Finset.mem_filter] at hx'; exact hx'.1
        · simp at hx'
theorem xt_inv_traj {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n) (k : ℕ) (ε : ℝ)
    (Fs : List (Finset (Edge n))) : xtInv G H k ε (trajectory G H s₀ k ε Fs) := by
  have : ∀ (l : List (Finset (Edge n))) (b : State n), xtInv G H k ε b →
      xtInv G H k ε (l.foldl (advance G H s₀ k ε) b) := by
    intro l
    induction l with
    | nil => intro b hb; exact hb
    | cons F l ih => intro b hb; exact ih _ (xt_inv_step G H s₀ k ε b F hb)
  exact this Fs _ (xt_inv_init G H k ε)
theorem xt_roundAt_succ {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (Fs : List (Finset (Edge n))) (i : ℕ) (hi : i < Fs.length) (t : Round n)
    (ht : (trajectory G H s₀ k ε (Fs.take (i + 1))).rounds =
      (trajectory G H s₀ k ε (Fs.take i)).rounds ++ [t]) :
    roundAt (trajectory G H s₀ k ε Fs).rounds (i + 1) = t := by
  have h1 := xt_take G H s₀ k ε Fs (i + 1) hi
  have hl : (trajectory G H s₀ k ε (Fs.take i)).rounds.length = i := by
    rw [xt_len, List.length_take]; omega
  unfold roundAt
  rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, ← List.getElem?_take_of_lt (Nat.lt_succ_self i),
    ← h1, ht]
  have h2 := List.getElem?_concat_length (l := (trajectory G H s₀ k ε (Fs.take i)).rounds) (a := t)
  rw [hl] at h2
  rw [h2]; rfl
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (Fs : List (Finset (Edge n))) :
    let traj := fun (L : List (Finset (Edge n))) => trajectory G H s₀ k ε L
    (traj Fs).rounds.length = Fs.length ∧
    (∀ i ≤ Fs.length, (traj (Fs.take i)).rounds = (traj Fs).rounds.take i) ∧
    (∀ i < Fs.length, traj (Fs.take (i + 1)) = advance G H s₀ k ε (traj (Fs.take i)) (Fs.getD i ∅)) ∧
    (∀ i < Fs.length, pinned G (traj (Fs.take (i + 1))) =
      pinned G (traj (Fs.take i)) ∪ (roundAt (traj Fs).rounds (i + 1)).tree ∪
        (roundAt (traj Fs).rounds (i + 1)).bulkPins) ∧
    (∀ i j, i ≤ j → pinned G (traj (Fs.take i)) ⊆ pinned G (traj (Fs.take j))) ∧
    (H ⊆ G.edges → Connected H → pinned G (traj Fs) ⊆ G.edges) ∧
    (0 ≤ budget n k ε → budget n k ε / 2 ≤ (traj Fs).rate) ∧ (traj Fs).rate ≤ budget n k ε ∧
    (∀ e, 1 ≤ edgeWeight G (traj Fs) e) ∧
    (∀ t ∈ (traj Fs).rounds, 1 ≤ t.mu ∧ 0 ≤ t.c) ∧
    (G.edges.Nonempty → 0 < (traj Fs).Q ∧ (traj Fs).Q = ∑ e ∈ G.edges, edgeWeight G (traj Fs) e) := by
  intro traj
  obtain ⟨hr1, hr2, hw, hmc, -, hQ, hpin⟩ := xt_inv_traj G H s₀ k ε Fs
  refine ⟨xt_len G H s₀ k ε Fs, xt_take G H s₀ k ε Fs, xt_take_succ G H s₀ k ε Fs, ?_, ?_,
    hpin, hr1, hr2, hw, hmc, hQ⟩
  · intro i hi
    obtain ⟨t, ht⟩ := xt_adv_rounds G H s₀ k ε (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)
    rw [← xt_take_succ G H s₀ k ε Fs i hi] at ht
    have hra := xt_roundAt_succ G H s₀ k ε Fs i hi t ht
    show pinned G (trajectory G H s₀ k ε (Fs.take (i + 1))) =
      pinned G (trajectory G H s₀ k ε (Fs.take i)) ∪
        (roundAt (trajectory G H s₀ k ε Fs).rounds (i + 1)).tree ∪
        (roundAt (trajectory G H s₀ k ε Fs).rounds (i + 1)).bulkPins
    rw [hra]
    ext x
    simp only [xt_mem_pinned, ht, Finset.mem_union, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨t', ht' | rfl, h⟩
      · exact Or.inl (Or.inl ⟨t', ht', h⟩)
      · rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    · rintro ((⟨t', ht', h⟩ | h) | h)
      · exact ⟨t', Or.inl ht', h⟩
      · exact ⟨t, Or.inr rfl, Or.inl h⟩
      · exact ⟨t, Or.inr rfl, Or.inr h⟩
  · intro i j hij x hx
    show x ∈ pinned G (trajectory G H s₀ k ε (Fs.take j))
    change x ∈ pinned G (trajectory G H s₀ k ε (Fs.take i)) at hx
    by_cases hc : i ≤ (Fs.take j).length
    · have h := xt_take G H s₀ k ε (Fs.take j) i hc
      rw [List.take_take, Nat.min_eq_left hij] at h
      rw [xt_mem_pinned] at hx ⊢
      obtain ⟨t, ht, h'⟩ := hx
      rw [h] at ht
      exact ⟨t, List.mem_of_mem_take ht, h'⟩
    · rw [List.length_take] at hc
      have h1 : Fs.take i = Fs := List.take_of_length_le (by omega)
      have h2 : Fs.take j = Fs := List.take_of_length_le (by omega)
      rw [h1] at hx; rw [h2]; exact hx
