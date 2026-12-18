-- Prove2me | solution 1 for WilliamsonShmoys.safe_bridge_between_unreachable_vertices
-- status  : ACCEPTED   (disprove)
-- author  : @soup
-- created : 2026-12-18T03:29:29.279632+00:00
-- url     : https://prove2.me/submissions/26767562-0114-4c45-892e-92b4954ece85

import Mathlib

set_option autoImplicit false

-- Vertices 0, 1, 2 form a triangle; 3 and 4 are isolated.
private def triangleGraph : SimpleGraph (Fin 5) where
  Adj x y := x < 3 ∧ y < 3 ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

private noncomputable def position : Fin 5 → ℝ × ℝ :=
  ![(0, 0), (1, 0), (0, 1), (1 / 3, 1 / 3), (1, 1)]

private noncomputable def side (x y : Fin 5) (t : ℝ) : ℝ × ℝ :=
  if x = 0 then (if y = 1 then (t, 0) else (0, t)) else (1 - t, t)

private lemma ordered_side {x y : Fin 5} (hlt : x < y) (h : triangleGraph.Adj x y) :
    (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) := by
  change x < 3 ∧ y < 3 ∧ x ≠ y at h
  omega

private lemma side_drawing (x y : Fin 5) (hlt : x < y) (h : triangleGraph.Adj x y) :
    ContinuousOn (side x y) (Set.Icc 0 1) ∧
    Set.InjOn (side x y) (Set.Icc 0 1) ∧
    side x y 0 = position x ∧ side x y 1 = position y ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, side x y t ≠ position w := by
  rcases ordered_side hlt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold side
      simp +decide
      fun_prop
    · intro t _ s _ heq
      simp +decide [side] at heq
      linarith
    · simp +decide [side, position]
    · simp +decide [side, position, Matrix.cons_val]
    · rintro t ⟨ht, ht'⟩ w heq
      fin_cases w <;> simp +decide [side, position] at heq <;> linarith

private lemma sides_meet_at_endpoints (x y a b : Fin 5) (hxy : x < y) (hab : a < b)
    (h : triangleGraph.Adj x y) (k : triangleGraph.Adj a b) (hne : (x, y) ≠ (a, b))
    (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1)
    (heq : side x y t = side a b s) :
    (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1) := by
  rcases ordered_side hxy h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ordered_side hab k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp +decide [side] at hne heq <;> grind

theorem solution : ¬ (∀ {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (p : V → ℝ × ℝ)
    (arc : V → V → ℝ → ℝ × ℝ)
    (hp : Function.Injective p)
    (hEdgeDrawing : ∀ x y, x < y → G.Adj x y →
      ContinuousOn (arc x y) (Set.Icc 0 1) ∧
      Set.InjOn (arc x y) (Set.Icc 0 1) ∧
      arc x y 0 = p x ∧
      arc x y 1 = p y ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc x y t ≠ p w)
    (hNoCrossing : ∀ x y a b, x < y → a < b → G.Adj x y → G.Adj a b →
      (x, y) ≠ (a, b) → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc 0 1,
        arc x y t = arc a b s → (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1))
    (u v : V) (huv : u < v) (hUnreachable : ¬ G.Reachable u v),
    ∃ bridge : ℝ → ℝ × ℝ,
      ContinuousOn bridge (Set.Icc 0 1) ∧
      Set.InjOn bridge (Set.Icc 0 1) ∧
      bridge 0 = p u ∧
      bridge 1 = p v ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, bridge t ≠ p w) ∧
      (∀ x y, x < y → G.Adj x y →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc 0 1,
          bridge t = arc x y s →
            (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1))) := by
  intro claim
  have hp : Function.Injective position := by
    intro x y h
    fin_cases x <;> fin_cases y <;> norm_num [position] at h <;> rfl
  have hu : ¬ triangleGraph.Reachable 3 4 := by
    apply SimpleGraph.not_reachable_of_neighborSet_left_eq_empty (by decide)
    exact Set.eq_empty_of_forall_notMem fun _ h => (lt_irrefl (3 : Fin 5)) h.1
  obtain ⟨bridge, hc, _, h0, h1, _, hmeet⟩ :=
    claim triangleGraph position side hp side_drawing sides_meet_at_endpoints 3 4 (by decide) hu

  -- The minimum barycentric coordinate changes sign along the bridge.
  let f : ℝ → ℝ := fun t =>
    min (bridge t).1 (min (bridge t).2 (1 - (bridge t).1 - (bridge t).2))
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    hc.fst.inf (hc.snd.inf ((continuousOn_const.sub hc.fst).sub hc.snd))
  have hsign : (0 : ℝ) ∈ Set.Ioo (f 1) (f 0) := by
    change bridge 0 = (1 / 3, 1 / 3) at h0
    change bridge 1 = (1, 1) at h1
    norm_num [Set.mem_Ioo, f, h0, h1, lt_min_iff, min_lt_iff]
  obtain ⟨t, ht, hz⟩ := intermediate_value_Ioo' zero_le_one hf hsign
  have avoid (x y : Fin 5) (hlt : x < y) (h : triangleGraph.Adj x y)
      (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : bridge t ≠ side x y s := by
    intro heq
    exact (hmeet x y hlt h t (Set.Ioo_subset_Icc_self ht) s hs heq).1.elim ht.1.ne' ht.2.ne

  -- All three coordinates are nonnegative, and one vanishes.
  unfold f at hz
  have hn := hz.ge
  simp only [le_min_iff] at hn
  obtain ⟨hx, hy, hd⟩ := hn
  simp only [min_eq_iff] at hz
  rcases hz with ⟨h, _⟩ | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩
  · apply avoid 0 2 (by decide) ⟨by decide, by decide, by decide⟩ (bridge t).2 ⟨hy, by linarith⟩
    exact Prod.ext h rfl
  · apply avoid 0 1 (by decide) ⟨by decide, by decide, by decide⟩ (bridge t).1 ⟨hx, by linarith⟩
    exact Prod.ext rfl h
  · apply avoid 1 2 (by decide) ⟨by decide, by decide, by decide⟩ (bridge t).2 ⟨hy, by linarith⟩
    exact Prod.ext (show (bridge t).1 = 1 - (bridge t).2 by linarith) rfl