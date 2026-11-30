-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.redirect_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:51:51.399207+00:00
-- url     : https://prove2.me/submissions/855db375-2683-4b81-9ea5-3ddf1e88577b

import Definitions.hex_8a.hex_2c.Def_ChenCapacityTerminals_Exact_Network

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem redirect_filter_len (l : List Arc) (C : Finset ℕ) :
    (l.filter (fun e => e.head ∈ C)).length = ∑ v ∈ C, (l.filter (fun e => e.head = v)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases ha : a.head ∈ C
    · have : ∑ v ∈ C, ((if decide (a.head = v) = true then a :: l.filter (fun e => e.head = v)
          else l.filter (fun e => e.head = v)).length) =
          ∑ v ∈ C, ((l.filter (fun e => e.head = v)).length + if a.head = v then 1 else 0) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        by_cases h : a.head = v <;> simp [h]
      rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq C a.head (fun _ => 1)]
      simp [ha, ih]
    · have : ∑ v ∈ C, ((if decide (a.head = v) = true then a :: l.filter (fun e => e.head = v)
          else l.filter (fun e => e.head = v)).length) =
          ∑ v ∈ C, (l.filter (fun e => e.head = v)).length := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        have : a.head ≠ v := fun h => ha (h ▸ hv)
        simp [this]
      rw [this]; simp [ha, ih]

theorem solution (G : Network) (r : ℕ) (C : Finset ℕ) (b : ℕ → ℕ) (hG : G.Valid) (hr : r ∉ C) :
    (∀ X ⊆ C, cut ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ X = cut G X) ∧
    (∀ v ∈ C, indegree ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ v ≤ indegree G v) ∧
    ((∀ v ∈ C, 1 + indegree G v ≤ b v) →
      (⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ : Network).size ≤
        1 + mass b C) := by
  refine ⟨fun X hX => ?_, fun v _ => ?_, fun hb => ?_⟩
  · unfold cut weight
    simp only [List.map_map]
    have key : ∀ l : List Arc, (∀ e ∈ l, e.tail ∈ G.vertices) →
        ((l.filter (fun e => e.head ∈ C)).map ((fun e : Arc =>
          if e.tail ∈ insert r C \ X ∧ e.head ∈ X then e.capacity else 0) ∘
          (fun e : Arc => (⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩ : Arc)))).sum =
        (l.map (fun e => if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have hl' : ∀ e ∈ l, e.tail ∈ G.vertices := fun e he => hl e (List.mem_cons_of_mem _ he)
        have hat : a.tail ∈ G.vertices := hl a List.mem_cons_self
        have term : (if a.head ∈ C then
            (if (if a.tail ∈ C then a.tail else r) ∈ insert r C \ X ∧ a.head ∈ X then a.capacity else 0)
            else 0) = if a.tail ∈ G.vertices \ X ∧ a.head ∈ X then a.capacity else 0 := by
          by_cases hx : a.head ∈ X
          · have hc : a.head ∈ C := hX hx
            rw [if_pos hc]
            by_cases htC : a.tail ∈ C
            · rw [if_pos htC]; simp [hat, htC, hx]
            · have htX : a.tail ∉ X := fun h => htC (hX h)
              have hrX : r ∉ X := fun h => hr (hX h)
              simp only [if_neg htC, Finset.mem_sdiff, Finset.mem_insert, true_or, hrX,
                not_false_eq_true, and_self, hx, hat, htX, if_true]
          · simp [hx]
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        rw [← term, ← ih hl']
        by_cases hc : a.head ∈ C <;> simp [hc]
    exact key G.arcs (fun e he => (hG e he).1)
  · unfold indegree
    simp only [List.filter_map, List.length_map, Function.comp_def]
    rw [List.filter_filter]
    apply List.Sublist.length_le
    exact List.monotone_filter_right _ (fun a h => by simp only [Bool.and_eq_true] at h; exact h.1)
  · unfold Network.size mass
    simp only [List.length_map]
    rw [redirect_filter_len, Finset.card_insert_of_notMem hr]
    have : ∑ v ∈ C, (1 + indegree G v) ≤ ∑ v ∈ C, b v := Finset.sum_le_sum hb
    rw [Finset.sum_add_distrib] at this
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    unfold indegree at this
    omega
