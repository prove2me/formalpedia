-- Prove2me | solution 1 for DiestelGraphTheory.planar_extend_five_coloring
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:19:37.415172+00:00
-- url     : https://prove2.me/submissions/37e52db8-2dfb-42fb-8234-ce1fd343637b

import Theorems.hex_e2.hex_c3.Thm_DiestelGraphTheory_planar_kempe_separated_pair

open Set DiestelGraphTheory

universe u

private theorem extend_missing {V : Type u} (G : SimpleGraph V) (v : V)
    (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin 5)) (k : Fin 5)
    (hMissing : ∀ w : ({v}ᶜ : Set V), G.Adj v w.val → c w ≠ k) :
    G.Colorable 5 := by
  classical
  let f (x : V) : Fin 5 := if h : x = v then k else c ⟨x, h⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro x y h
  by_cases hx : x = v
  · subst x
    have hy : y ≠ v := h.ne.symm
    simpa only [f, dif_pos rfl, dif_neg hy] using (hMissing ⟨y, hy⟩ h).symm
  · by_cases hy : y = v
    · subst y
      simpa only [f, dif_neg hx, dif_pos rfl] using hMissing ⟨x, hx⟩ h.symm
    · simpa only [f, dif_neg hx, dif_neg hy] using
        c.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from h)

private theorem swap_component {V : Type u} (G : SimpleGraph V)
    (c : G.Coloring (Fin 5)) (a b : Fin 5) (x : {w | c w = a ∨ c w = b}) :
    ∃ d : G.Coloring (Fin 5), ∀ w, d w =
      @ite (Fin 5)
        (∃ h : c w = a ∨ c w = b,
          (G.induce {z | c z = a ∨ c z = b}).Reachable x ⟨w, h⟩)
        (Classical.propDecidable _) (Equiv.swap a b (c w)) (c w) := by
  classical
  let T : Set V := {z | c z = a ∨ c z = b}
  let marked (w : V) := ∃ h : w ∈ T, (G.induce T).Reachable x ⟨w, h⟩
  let f (w : V) := @ite (Fin 5) (marked w) (Classical.propDecidable _) (Equiv.swap a b (c w)) (c w)
  have swap_mem {w : V} (h : w ∈ T) : Equiv.swap a b (c w) = a ∨ Equiv.swap a b (c w) = b := by
    rcases h with ha | hb
    · exact Or.inr (by rw [ha, Equiv.swap_apply_left])
    · exact Or.inl (by rw [hb, Equiv.swap_apply_right])
  have mark_of_adj {u v : V} (h : G.Adj u v) (hu : marked u) (hv : v ∈ T) : marked v := by
    obtain ⟨hu, hreach⟩ := hu
    exact ⟨hv, hreach.trans
      (show (G.induce T).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h).reachable⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_, fun _ => rfl⟩
  intro l r h
  change f l ≠ f r
  by_cases hl : marked l <;> by_cases hr : marked r
  · simpa only [f, if_pos hl, if_pos hr] using
      (Equiv.swap a b).injective.ne (c.valid h)
  · simp only [f, if_pos hl, if_neg hr]
    intro he
    have hPair : c r = a ∨ c r = b := by
      rw [← he]
      exact swap_mem (w := l) hl.choose
    exact hr (mark_of_adj h hl hPair)
  · simp only [f, if_neg hl, if_pos hr]
    intro he
    have hPair : c l = a ∨ c l = b := by
      rw [he]
      exact swap_mem (w := r) hr.choose
    exact hl (mark_of_adj h.symm hr hPair)
  · simpa only [f, if_neg hl, if_neg hr] using c.valid h

theorem solution {V : Type u} [Finite V] (G : SimpleGraph V)
    (hG : IsPlanar G) (v : V) (hv : Nat.card (G.neighborSet v) ≤ 5)
    (hColor : (G.induce ({v}ᶜ : Set V)).Colorable 5) : G.Colorable 5 := by
  classical
  let s : Set V := {v}ᶜ
  obtain ⟨c⟩ := hColor
  by_cases used : ∀ k : Fin 5, ∃ w : s, G.Adj v w.val ∧ c w = k
  · let ncolor (w : G.neighborSet v) : Fin 5 := c ⟨w.val, (show G.Adj v w.val from w.property).ne.symm⟩
    have hSurj : Function.Surjective ncolor := by
      intro k
      obtain ⟨w, hw, h⟩ := used k
      exact ⟨⟨w.val, hw⟩, h⟩
    have hcard : Nat.card (G.neighborSet v) = 5 := by
      have h := Nat.card_le_card_of_surjective ncolor hSurj
      rw [Nat.card_fin] at h
      omega
    have hinj : Function.Injective ncolor :=
      ((Nat.bijective_iff_surjective_and_card ncolor).mpr
        ⟨hSurj, by simpa only [Nat.card_fin] using hcard⟩).1
    have unique (p q : s) (hp : G.Adj v p.val) (hq : G.Adj v q.val) (h : c p = c q) : p = q :=
      Subtype.ext (congrArg (fun w : G.neighborSet v => w.val)
        (hinj (show ncolor ⟨p.val,hp⟩ = ncolor ⟨q.val,hq⟩ from h)))
    obtain ⟨x, y, hx, hy, hd, hreach⟩ := planar_kempe_separated_pair G hG v hcard c used
    obtain ⟨d, hdEq⟩ := swap_component (G.induce s) c (c x) (c y) ⟨x, Or.inl rfl⟩
    apply extend_missing G v d (c x)
    intro w hw
    rw [hdEq w]
    split_ifs with hr
    · intro he
      have hwY : c w = c y := (Equiv.swap (c x) (c y)).injective
        (he.trans (Equiv.swap_apply_right (c x) (c y)).symm)
      have hwEq := unique w y hw hy hwY
      subst w
      obtain ⟨_, h⟩ := hr
      exact hreach h
    · intro h
      have hwEq := unique w x hw hx h
      subst w
      exact hr ⟨Or.inl rfl, SimpleGraph.Reachable.rfl⟩
  · push_neg at used
    obtain ⟨k, hk⟩ := used
    exact extend_missing G v c k (fun w hw => hk w hw)
