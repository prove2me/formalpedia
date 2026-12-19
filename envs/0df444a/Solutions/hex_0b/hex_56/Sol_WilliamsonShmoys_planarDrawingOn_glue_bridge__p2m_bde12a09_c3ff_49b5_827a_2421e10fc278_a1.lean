-- Prove2me | solution 1 for WilliamsonShmoys.planarDrawingOn_glue_bridge__p2m_bde12a09_c3ff_49b5_827a_2421e10fc278_a1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-19T00:37:51.721864+00:00
-- url     : https://prove2.me/submissions/3d507e36-ca67-4406-8fcd-5308d7f86c11

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

namespace P0WS
open Set

structure SD {V : Type} (G : SimpleGraph V) where
  p : V → ℝ × ℝ
  arc : V → V → ℝ → ℝ × ℝ
  inj : Function.Injective p
  cont : ∀ u v, G.Adj u v → ContinuousOn (arc u v) (Icc 0 1)
  injOn : ∀ u v, G.Adj u v → InjOn (arc u v) (Icc 0 1)
  a0 : ∀ u v, G.Adj u v → arc u v 0 = p u
  a1 : ∀ u v, G.Adj u v → arc u v 1 = p v
  avoid : ∀ u v, G.Adj u v → ∀ t ∈ Ioo (0:ℝ) 1, ∀ w, arc u v t ≠ p w
  cross : ∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    ∀ t ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1, arc u v t ≠ arc x y s
  symm : ∀ u v, G.Adj u v → ∀ t, arc v u t = arc u v (1 - t)

variable {V : Type} {G : SimpleGraph V}

def K (D : SD G) : Set (ℝ × ℝ) :=
  range D.p ∪ {z | ∃ x y, G.Adj x y ∧ ∃ t ∈ Icc (0:ℝ) 1, D.arc x y t = z}

lemma p_mem (D : SD G) (x : V) : D.p x ∈ K D := Or.inl ⟨x, rfl⟩

lemma arc_mem (D : SD G) {x y : V} (h : G.Adj x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    D.arc x y t ∈ K D := Or.inr ⟨x, y, h, t, ht, rfl⟩

lemma one_sub_Ioo {t : ℝ} (h : t ∈ Ioo (0:ℝ) 1) : 1 - t ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h1, h2⟩ := h; constructor <;> linarith

lemma one_sub_Icc {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : 1 - t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h1, h2⟩ := h; constructor <;> linarith

lemma Icc_cases {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : t = 0 ∨ t = 1 ∨ t ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h1, h2⟩ := h
  rcases eq_or_lt_of_le h1 with h | h
  · left; exact h.symm
  rcases eq_or_lt_of_le h2 with h' | h'
  · right; left; exact h'
  right; right; exact ⟨h, h'⟩

/-- compactness of the drawing set -/
lemma K_compact [Finite V] (D : SD G) : IsCompact (K D) := by
  have h1 : IsCompact (range D.p) := (Set.finite_range D.p).isCompact
  have h2 : {z | ∃ x y, G.Adj x y ∧ ∃ t ∈ Icc (0:ℝ) 1, D.arc x y t = z} =
      ⋃ x : V, ⋃ y : V, {z | G.Adj x y ∧ ∃ t ∈ Icc (0:ℝ) 1, D.arc x y t = z} := by
    ext z; simp
  have h3 : IsCompact {z | ∃ x y, G.Adj x y ∧ ∃ t ∈ Icc (0:ℝ) 1, D.arc x y t = z} := by
    rw [h2]
    refine isCompact_iUnion fun x => isCompact_iUnion fun y => ?_
    by_cases hxy : G.Adj x y
    · have : {z | G.Adj x y ∧ ∃ t ∈ Icc (0:ℝ) 1, D.arc x y t = z} = D.arc x y '' Icc 0 1 := by
        ext z; simp [hxy]
      rw [this]
      exact isCompact_Icc.image_of_continuousOn (D.cont x y hxy)
    · have : {z | G.Adj x y ∧ ∃ t ∈ Icc (0:ℝ) 1, D.arc x y t = z} = ∅ := by
        ext z; simp [hxy]
      rw [this]; exact isCompact_empty
  exact h1.union h3

/-- transport along a map continuous and injective on the drawing set -/
lemma transport (D : SD G) (f : ℝ × ℝ → ℝ × ℝ) (hc : ContinuousOn f (K D))
    (hi : InjOn f (K D)) :
    ∃ D' : SD G, D'.p = f ∘ D.p ∧ ∀ z ∈ K D', ∃ z0 ∈ K D, z = f z0 := by
  refine ⟨{ p := f ∘ D.p, arc := (fun x y t => f (D.arc x y t)), inj := ?_, cont := ?_,
              injOn := ?_, a0 := ?_, a1 := ?_, avoid := ?_, cross := ?_, symm := ?_ }, rfl, ?_⟩
  · intro a b h
    exact D.inj (hi (p_mem D a) (p_mem D b) h)
  · intro u v h
    exact hc.comp (D.cont u v h) (fun t ht => arc_mem D h ht)
  · intro u v h t ht s hs hts
    exact D.injOn u v h ht hs (hi (arc_mem D h ht) (arc_mem D h hs) hts)
  · intro u v h; simp [D.a0 u v h]
  · intro u v h; simp [D.a1 u v h]
  · intro u v h t ht w hw
    exact D.avoid u v h t ht w (hi (arc_mem D h (Ioo_subset_Icc_self ht)) (p_mem D w) hw)
  · intro u v x y h1 h2 hne t ht s hs heq
    exact D.cross u v x y h1 h2 hne t ht s hs
      (hi (arc_mem D h1 (Ioo_subset_Icc_self ht)) (arc_mem D h2 (Ioo_subset_Icc_self hs)) heq)
  · intro u v h t; simp [D.symm u v h]
  · rintro z (⟨x, rfl⟩ | ⟨x, y, h, t, ht, rfl⟩)
    · exact ⟨D.p x, p_mem D x, rfl⟩
    · exact ⟨D.arc x y t, arc_mem D h ht, rfl⟩

section conv
variable [Fintype V] [LinearOrder V]

lemma ofPlanar (h : WilliamsonShmoys.HasPlanarDrawingOn G) : Nonempty (SD G) := by
  obtain ⟨p, arc, hp, harc, hcr⟩ := h
  classical
  let A : V → V → ℝ → ℝ × ℝ := fun u v t => if u < v then arc u v t else arc v u (1 - t)
  have hA1 : ∀ u v, u < v → ∀ t, A u v t = arc u v t := by
    intro u v h t; simp [A, h]
  have hA2 : ∀ u v, v < u → ∀ t, A u v t = arc v u (1 - t) := by
    intro u v h t; simp [A, not_lt.mpr h.le]
  have hmaps : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => one_sub_Icc ht
  -- orientation lemma
  have orient : ∀ u v, G.Adj u v → ∀ t ∈ Ioo (0:ℝ) 1, ∃ a b, a < b ∧ G.Adj a b ∧
      s(a, b) = s(u, v) ∧ ∃ t' ∈ Ioo (0:ℝ) 1, A u v t = arc a b t' := by
    intro u v h t ht
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with huv | huv
    · exact ⟨u, v, huv, h, rfl, t, ht, hA1 u v huv t⟩
    · exact ⟨v, u, huv, h.symm, Sym2.eq_swap, 1 - t, one_sub_Ioo ht, hA2 u v huv t⟩
  refine ⟨{ p := p, arc := A, inj := hp, cont := ?_, injOn := ?_, a0 := ?_, a1 := ?_,
              avoid := ?_, cross := ?_, symm := ?_ }⟩
  · intro u v h
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with huv | huv
    · exact ((harc u v huv h).1).congr (fun t _ => hA1 u v huv t)
    · have := ((harc v u huv h.symm).1).comp
        ((continuous_const.sub continuous_id).continuousOn) hmaps
      exact this.congr (fun t _ => hA2 u v huv t)
  · intro u v h
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with huv | huv
    · intro t ht s hs hts
      rw [hA1 u v huv, hA1 u v huv] at hts
      exact (harc u v huv h).2.1 ht hs hts
    · intro t ht s hs hts
      rw [hA2 u v huv, hA2 u v huv] at hts
      have := (harc v u huv h.symm).2.1 (one_sub_Icc ht) (one_sub_Icc hs) hts
      linarith
  · intro u v h
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with huv | huv
    · rw [hA1 u v huv]; exact (harc u v huv h).2.2.1
    · rw [hA2 u v huv]; simpa using (harc v u huv h.symm).2.2.2.1
  · intro u v h
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with huv | huv
    · rw [hA1 u v huv]; exact (harc u v huv h).2.2.2.1
    · rw [hA2 u v huv]; simpa using (harc v u huv h.symm).2.2.1
  · intro u v h t ht w
    obtain ⟨a, b, hab, h', _, t', ht', he⟩ := orient u v h t ht
    rw [he]; exact (harc a b hab h').2.2.2.2 t' ht' w
  · intro u v x y h1 h2 hne t ht s hs heq
    obtain ⟨a, b, hab, h', e1, t', ht', he⟩ := orient u v h1 t ht
    obtain ⟨c, d, hcd, h'', e2, s', hs', he'⟩ := orient x y h2 s hs
    rw [he, he'] at heq
    have hne' : (a, b) ≠ (c, d) := by
      intro hh
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      exact hne (e1.symm.trans e2)
    have := hcr a b c d hab hcd h' h'' hne' t' (Ioo_subset_Icc_self ht')
      s' (Ioo_subset_Icc_self hs') heq
    rcases this.1 with h0 | h0 <;> [exact absurd h0 (ne_of_gt ht'.1); exact absurd h0 (ne_of_lt ht'.2)]
  · intro u v h t
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with huv | huv
    · rw [hA2 v u huv, hA1 u v huv]
    · rw [hA1 v u huv, hA2 u v huv]; simp

lemma toPlanar (D : SD G) : WilliamsonShmoys.HasPlanarDrawingOn G := by
  refine ⟨D.p, D.arc, D.inj, ?_, ?_⟩
  · intro u v _ h
    exact ⟨D.cont u v h, D.injOn u v h, D.a0 u v h, D.a1 u v h, D.avoid u v h⟩
  · intro u v x y huv hxy h1 h2 hne t ht s hs heq
    have hne' : s(u, v) ≠ s(x, y) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact absurd (huv.trans hxy) (lt_irrefl _)
    have key : t ∈ Ioo (0:ℝ) 1 → False := by
      intro ht'
      rcases Icc_cases hs with rfl | rfl | hs'
      · rw [D.a0 x y h2] at heq; exact D.avoid u v h1 t ht' x heq
      · rw [D.a1 x y h2] at heq; exact D.avoid u v h1 t ht' y heq
      · exact D.cross u v x y h1 h2 hne' t ht' s hs' heq
    have key2 : s ∈ Ioo (0:ℝ) 1 → False := by
      intro hs'
      rcases Icc_cases ht with rfl | rfl | ht'
      · rw [D.a0 u v h1] at heq; exact D.avoid x y h2 s hs' u heq.symm
      · rw [D.a1 u v h1] at heq; exact D.avoid x y h2 s hs' v heq.symm
      · exact key ht'
    constructor
    · rcases Icc_cases ht with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (key h).elim
    · rcases Icc_cases hs with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (key2 h).elim

end conv


/-! ## merging two drawings on complementary vertex classes -/

lemma merge (D1 D2 : SD G) (S : Set V) (hS : ∀ x y, G.Adj x y → x ∈ S → y ∈ S)
    (hdisj : ∀ z ∈ K D1, z ∉ K D2) :
    ∃ D : SD G, (∀ x ∈ S, D.p x = D1.p x) ∧ (∀ x ∉ S, D.p x = D2.p x) ∧
      ∀ z ∈ K D, z ∈ K D1 ∨ z ∈ K D2 := by
  classical
  have hS' : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S) := fun x y h => ⟨hS x y h, hS y x h.symm⟩
  let P : V → ℝ × ℝ := fun x => if x ∈ S then D1.p x else D2.p x
  let A : V → V → ℝ → ℝ × ℝ := fun x y t => if x ∈ S then D1.arc x y t else D2.arc x y t
  have hP1 : ∀ x ∈ S, P x = D1.p x := fun x hx => by simp [P, hx]
  have hP2 : ∀ x ∉ S, P x = D2.p x := fun x hx => by simp [P, hx]
  have hA1 : ∀ x y, x ∈ S → A x y = D1.arc x y := fun x y hx => by ext t <;> simp [A, hx]
  have hA2 : ∀ x y, x ∉ S → A x y = D2.arc x y := fun x y hx => by ext t <;> simp [A, hx]
  refine ⟨{ p := P, arc := A, inj := ?_, cont := ?_, injOn := ?_, a0 := ?_, a1 := ?_,
              avoid := ?_, cross := ?_, symm := ?_ }, hP1, hP2, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · rw [hP1 a ha, hP1 b hb] at hab; exact D1.inj hab
    · rw [hP1 a ha, hP2 b hb] at hab
      exact absurd (p_mem D2 b) (by rw [← hab]; exact hdisj _ (p_mem D1 a))
    · rw [hP2 a ha, hP1 b hb] at hab; exact absurd (p_mem D2 a) (by rw [hab]; exact hdisj _ (p_mem D1 b))
    · rw [hP2 a ha, hP2 b hb] at hab; exact D2.inj hab
  · intro u v h
    by_cases hu : u ∈ S
    · rw [hA1 u v hu]; exact D1.cont u v h
    · rw [hA2 u v hu]; exact D2.cont u v h
  · intro u v h
    by_cases hu : u ∈ S
    · rw [hA1 u v hu]; exact D1.injOn u v h
    · rw [hA2 u v hu]; exact D2.injOn u v h
  · intro u v h
    by_cases hu : u ∈ S
    · rw [hA1 u v hu, hP1 u hu]; exact D1.a0 u v h
    · rw [hA2 u v hu, hP2 u hu]; exact D2.a0 u v h
  · intro u v h
    by_cases hu : u ∈ S
    · rw [hA1 u v hu, hP1 v ((hS' u v h).1 hu)]; exact D1.a1 u v h
    · rw [hA2 u v hu, hP2 v (fun hv => hu ((hS' u v h).2 hv))]; exact D2.a1 u v h
  · intro u v h t ht w
    have ht' := Ioo_subset_Icc_self ht
    by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
    · rw [hA1 u v hu, hP1 w hw]; exact D1.avoid u v h t ht w
    · rw [hA1 u v hu, hP2 w hw]; intro e
      exact hdisj _ (arc_mem D1 h ht') (e ▸ p_mem D2 w)
    · rw [hA2 u v hu, hP1 w hw]; intro e
      exact hdisj _ (p_mem D1 w) (e ▸ arc_mem D2 h ht')
    · rw [hA2 u v hu, hP2 w hw]; exact D2.avoid u v h t ht w
  · intro u v x y h1 h2 hne t ht s hs
    have ht' := Ioo_subset_Icc_self ht
    have hs' := Ioo_subset_Icc_self hs
    by_cases hu : u ∈ S <;> by_cases hx : x ∈ S
    · rw [hA1 u v hu, hA1 x y hx]; exact D1.cross u v x y h1 h2 hne t ht s hs
    · rw [hA1 u v hu, hA2 x y hx]; intro e
      exact hdisj _ (arc_mem D1 h1 ht') (e ▸ arc_mem D2 h2 hs')
    · rw [hA2 u v hu, hA1 x y hx]; intro e
      exact hdisj _ (arc_mem D1 h2 hs') (e ▸ arc_mem D2 h1 ht')
    · rw [hA2 u v hu, hA2 x y hx]; exact D2.cross u v x y h1 h2 hne t ht s hs
  · intro u v h t
    by_cases hu : u ∈ S
    · rw [hA1 u v hu, hA1 v u ((hS' u v h).1 hu)]; exact D1.symm u v h t
    · rw [hA2 u v hu, hA2 v u (fun hv => hu ((hS' u v h).2 hv))]; exact D2.symm u v h t
  · rintro z (⟨x, rfl⟩ | ⟨x, y, h, t, ht, rfl⟩)
    · by_cases hx : x ∈ S
      · left; show P x ∈ _; rw [hP1 x hx]; exact p_mem D1 x
      · right; show P x ∈ _; rw [hP2 x hx]; exact p_mem D2 x
    · by_cases hx : x ∈ S
      · left; show A x y t ∈ _; rw [hA1 x y hx]; exact arc_mem D1 h ht
      · right; show A x y t ∈ _; rw [hA2 x y hx]; exact arc_mem D2 h ht

lemma merge2 {G1 G2 : SimpleGraph V} (D1 : SD G1) (D2 : SD G2) (S : Set V) (hS : ∀ x y, G.Adj x y → x ∈ S → y ∈ S)
    (h1 : ∀ x y, G.Adj x y → x ∈ S → G1.Adj x y) (h2 : ∀ x y, G.Adj x y → x ∉ S → G2.Adj x y)
    (hdisj : ∀ z ∈ K D1, z ∉ K D2) :
    ∃ D : SD G, (∀ x ∈ S, D.p x = D1.p x) ∧ (∀ x ∉ S, D.p x = D2.p x) ∧
      ∀ z ∈ K D, z ∈ K D1 ∨ z ∈ K D2 := by
  classical
  have hS' : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S) := fun x y h => ⟨hS x y h, hS y x h.symm⟩
  let P : V → ℝ × ℝ := fun x => if x ∈ S then D1.p x else D2.p x
  let A : V → V → ℝ → ℝ × ℝ := fun x y t => if x ∈ S then D1.arc x y t else D2.arc x y t
  have hP1 : ∀ x ∈ S, P x = D1.p x := fun x hx => by simp [P, hx]
  have hP2 : ∀ x ∉ S, P x = D2.p x := fun x hx => by simp [P, hx]
  have hA1 : ∀ x y, x ∈ S → A x y = D1.arc x y := fun x y hx => by ext t <;> simp [A, hx]
  have hA2 : ∀ x y, x ∉ S → A x y = D2.arc x y := fun x y hx => by ext t <;> simp [A, hx]
  refine ⟨{ p := P, arc := A, inj := ?_, cont := ?_, injOn := ?_, a0 := ?_, a1 := ?_,
              avoid := ?_, cross := ?_, symm := ?_ }, hP1, hP2, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · rw [hP1 a ha, hP1 b hb] at hab; exact D1.inj hab
    · rw [hP1 a ha, hP2 b hb] at hab
      exact absurd (p_mem D2 b) (by rw [← hab]; exact hdisj _ (p_mem D1 a))
    · rw [hP2 a ha, hP1 b hb] at hab; exact absurd (p_mem D2 a) (by rw [hab]; exact hdisj _ (p_mem D1 b))
    · rw [hP2 a ha, hP2 b hb] at hab; exact D2.inj hab
  · intro u v h
    by_cases hu : u ∈ S
    · rw [hA1 u v hu]; exact D1.cont u v (h1 u v h hu)
    · rw [hA2 u v hu]; exact D2.cont u v (h2 u v h hu)
  · intro u v h
    by_cases hu : u ∈ S
    · rw [hA1 u v hu]; exact D1.injOn u v (h1 u v h hu)
    · rw [hA2 u v hu]; exact D2.injOn u v (h2 u v h hu)
  · intro u v h
    by_cases hu : u ∈ S
    · rw [hA1 u v hu, hP1 u hu]; exact D1.a0 u v (h1 u v h hu)
    · rw [hA2 u v hu, hP2 u hu]; exact D2.a0 u v (h2 u v h hu)
  · intro u v h
    by_cases hu : u ∈ S
    · rw [hA1 u v hu, hP1 v ((hS' u v h).1 hu)]; exact D1.a1 u v (h1 u v h hu)
    · rw [hA2 u v hu, hP2 v (fun hv => hu ((hS' u v h).2 hv))]; exact D2.a1 u v (h2 u v h hu)
  · intro u v h t ht w
    have ht' := Ioo_subset_Icc_self ht
    by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
    · rw [hA1 u v hu, hP1 w hw]; exact D1.avoid u v (h1 u v h hu) t ht w
    · rw [hA1 u v hu, hP2 w hw]; intro e
      exact hdisj _ (arc_mem D1 (h1 u v h hu) ht') (e ▸ p_mem D2 w)
    · rw [hA2 u v hu, hP1 w hw]; intro e
      exact hdisj _ (p_mem D1 w) (e ▸ arc_mem D2 (h2 u v h hu) ht')
    · rw [hA2 u v hu, hP2 w hw]; exact D2.avoid u v (h2 u v h hu) t ht w
  · intro u v x y ha hb hne t ht s hs
    have ht' := Ioo_subset_Icc_self ht
    have hs' := Ioo_subset_Icc_self hs
    by_cases hu : u ∈ S <;> by_cases hx : x ∈ S
    · rw [hA1 u v hu, hA1 x y hx]; exact D1.cross u v x y (h1 u v ha hu) (h1 x y hb hx) hne t ht s hs
    · rw [hA1 u v hu, hA2 x y hx]; intro e
      exact hdisj _ (arc_mem D1 (h1 u v ha hu) ht') (e ▸ arc_mem D2 (h2 x y hb hx) hs')
    · rw [hA2 u v hu, hA1 x y hx]; intro e
      exact hdisj _ (arc_mem D1 (h1 x y hb hx) hs') (e ▸ arc_mem D2 (h2 u v ha hu) ht')
    · rw [hA2 u v hu, hA2 x y hx]; exact D2.cross u v x y (h2 u v ha hu) (h2 x y hb hx) hne t ht s hs
  · intro u v h t
    by_cases hu : u ∈ S
    · rw [hA1 u v hu, hA1 v u ((hS' u v h).1 hu)]; exact D1.symm u v (h1 u v h hu) t
    · rw [hA2 u v hu, hA2 v u (fun hv => hu ((hS' u v h).2 hv))]; exact D2.symm u v (h2 u v h hu) t
  · rintro z (⟨x, rfl⟩ | ⟨x, y, h, t, ht, rfl⟩)
    · by_cases hx : x ∈ S
      · left; show P x ∈ _; rw [hP1 x hx]; exact p_mem D1 x
      · right; show P x ∈ _; rw [hP2 x hx]; exact p_mem D2 x
    · by_cases hx : x ∈ S
      · left; show A x y t ∈ _; rw [hA1 x y hx]; exact arc_mem D1 (h1 x y h hx) ht
      · right; show A x y t ∈ _; rw [hA2 x y hx]; exact arc_mem D2 (h2 x y h hx) ht

/-! ## adding a straight edge -/

lemma addEdge (D : SD G) (u v : V) (hnadj : ¬ G.Adj u v)
    (hseg : ∀ t ∈ Ioo (0:ℝ) 1, D.p u + t • (D.p v - D.p u) ∉ K D)
    (G' : SimpleGraph V)
    (hG' : ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    Nonempty (SD G') := by
  classical
  have huv : u ≠ v := by
    rintro rfl; exact G'.irrefl ((hG' u u).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hpuv : D.p v - D.p u ≠ 0 := sub_ne_zero.mpr (fun h => huv (D.inj h).symm)
  let seg : ℝ → ℝ × ℝ := fun t => D.p u + t • (D.p v - D.p u)
  have segc : Continuous seg := by fun_prop
  have seginj : Function.Injective seg := by
    intro a b h
    simp only [seg, add_right_inj] at h
    exact smul_left_injective ℝ hpuv h
  have seg0 : seg 0 = D.p u := by simp [seg]
  have seg1 : seg 1 = D.p v := by simp [seg]
  let A : V → V → ℝ → ℝ × ℝ := fun a b t =>
    if a = u ∧ b = v then seg t else if a = v ∧ b = u then seg (1 - t) else D.arc a b t
  have hAuv : ∀ t, A u v t = seg t := fun t => by simp [A]
  have hAvu : ∀ t, A v u t = seg (1 - t) := fun t => by simp [A, huv.symm]
  have hAold : ∀ a b, G.Adj a b → ∀ t, A a b t = D.arc a b t := by
    intro a b h t
    have h1 : ¬ (a = u ∧ b = v) := by rintro ⟨rfl, rfl⟩; exact hnadj h
    have h2 : ¬ (a = v ∧ b = u) := by rintro ⟨rfl, rfl⟩; exact hnadj h.symm
    simp [A, h1, h2]
  -- classification
  have cls : ∀ a b, G'.Adj a b → (G.Adj a b) ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) :=
    fun a b h => (hG' a b).1 h
  have hmaps : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => one_sub_Icc ht
  -- interior description
  have inter : ∀ a b, G'.Adj a b → ∀ t ∈ Ioo (0:ℝ) 1,
      (G.Adj a b ∧ A a b t = D.arc a b t) ∨ (s(a, b) = s(u, v) ∧ A a b t ∉ K D) := by
    intro a b h t ht
    rcases cls a b h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h, hAold a b h t⟩
    · exact Or.inr ⟨rfl, by rw [hAuv]; exact hseg t ht⟩
    · exact Or.inr ⟨Sym2.eq_swap, by rw [hAvu]; exact hseg _ (one_sub_Ioo ht)⟩
  refine ⟨{ p := D.p, arc := A, inj := D.inj, cont := ?_, injOn := ?_, a0 := ?_, a1 := ?_,
              avoid := ?_, cross := ?_, symm := ?_ }⟩
  · intro a b h
    rcases cls a b h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (D.cont a b h).congr (fun t _ => hAold a b h t)
    · exact segc.continuousOn.congr (fun t _ => hAuv t)
    · exact (segc.comp (continuous_const.sub continuous_id)).continuousOn.congr (fun t _ => hAvu t)
  · intro a b h
    rcases cls a b h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro t ht s hs e; rw [hAold a b h, hAold a b h] at e; exact D.injOn a b h ht hs e
    · intro t _ s _ e; rw [hAuv, hAuv] at e; exact seginj e
    · intro t _ s _ e; rw [hAvu, hAvu] at e; have := seginj e; linarith
  · intro a b h
    rcases cls a b h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hAold a b h]; exact D.a0 a b h
    · rw [hAuv]; exact seg0
    · rw [hAvu]; simpa using seg1
  · intro a b h
    rcases cls a b h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hAold a b h]; exact D.a1 a b h
    · rw [hAuv]; exact seg1
    · rw [hAvu]; simpa using seg0
  · intro a b h t ht w
    rcases inter a b h t ht with ⟨h', e⟩ | ⟨_, e⟩
    · rw [e]; exact D.avoid a b h' t ht w
    · intro e'; rw [e'] at e; exact e (p_mem D w)
  · intro a b x y h1 h2 hne t ht s hs
    rcases inter a b h1 t ht with ⟨h1', e1⟩ | ⟨s1, e1⟩ <;>
      rcases inter x y h2 s hs with ⟨h2', e2⟩ | ⟨s2, e2⟩
    · rw [e1, e2]; exact D.cross a b x y h1' h2' hne t ht s hs
    · intro e; rw [e] at e1; exact e2 (e1 ▸ arc_mem D h1' (Ioo_subset_Icc_self ht))
    · intro e; rw [← e] at e2; exact e1 (e2 ▸ arc_mem D h2' (Ioo_subset_Icc_self hs))
    · exact absurd (s1.trans s2.symm) hne
  · intro a b h t
    rcases cls a b h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hAold a b h, hAold b a h.symm]; exact D.symm a b h t
    · rw [hAuv, hAvu]
    · rw [hAuv, hAvu]; simp

/-! ## rays -/

def RayR (D : SD G) (u : V) : Prop := ∀ s : ℝ, 0 < s → D.p u + (s, 0) ∉ K D
def RayL (D : SD G) (u : V) : Prop := ∀ s : ℝ, 0 < s → D.p u + (-s, 0) ∉ K D

lemma translate (D : SD G) (w : ℝ × ℝ) :
    ∃ D' : SD G, (∀ x, D'.p x = D.p x + w) ∧ ∀ z ∈ K D', ∃ z0 ∈ K D, z = z0 + w := by
  obtain ⟨D', h1, h2⟩ := transport D (fun z => z + w) (continuous_id.add continuous_const).continuousOn
    (fun a _ b _ h => by simpa using h)
  exact ⟨D', fun x => by rw [h1]; rfl, h2⟩

lemma reflect (D : SD G) (u : V) (h : RayR D u) : ∃ D' : SD G, RayL D' u := by
  obtain ⟨D', h1, h2⟩ := transport D (fun z => (-z.1, z.2)) (continuous_fst.neg.prodMk continuous_snd).continuousOn
    (fun a _ b _ h => by
      simp only [Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2)
  refine ⟨D', fun s hs hm => ?_⟩
  obtain ⟨z0, hz0, e⟩ := h2 _ hm
  rw [h1] at e
  apply h s hs
  convert hz0 using 1
  simp only [Function.comp, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e ⊢
  constructor <;> linarith [e.1, e.2]

lemma bounded [Finite V] (D : SD G) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K D, ‖z‖ ≤ R := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (K_compact D).isBounded
  exact ⟨max R 0, le_max_right _ _, fun z hz => (hR z hz).trans (le_max_left _ _)⟩

lemma combine [Finite V] (DA DB : SD G) (u v : V) (hA : RayR DA u) (hB : RayL DB v)
    (huv : ¬ G.Reachable u v) (G' : SimpleGraph V)
    (hG' : ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    Nonempty (SD G') := by
  obtain ⟨RA, hRA0, hRA⟩ := bounded DA
  obtain ⟨RB, hRB0, hRB⟩ := bounded DB
  set L : ℝ := 2 * RA + 2 * RB + 1 with hL
  obtain ⟨DA', hA1, hA2⟩ := translate DA (-DA.p u)
  obtain ⟨DB', hB1, hB2⟩ := translate DB (-DB.p v + (L, 0))
  have hdisj : ∀ z ∈ K DA', z ∉ K DB' := by
    intro z hz hz'
    obtain ⟨z0, hz0, rfl⟩ := hA2 z hz
    obtain ⟨z1, hz1, e⟩ := hB2 _ hz'
    have n1 : ‖z0 + -DA.p u‖ ≤ 2 * RA := by
      rw [← sub_eq_add_neg]
      linarith [norm_sub_le z0 (DA.p u), hRA z0 hz0, hRA _ (p_mem DA u)]
    have n2 : ‖z1 + -DB.p v‖ ≤ 2 * RB := by
      rw [← sub_eq_add_neg]
      linarith [norm_sub_le z1 (DB.p v), hRB z1 hz1, hRB _ (p_mem DB v)]
    have : ((L : ℝ), (0:ℝ)) = (z0 + -DA.p u) - (z1 + -DB.p v) := by
      rw [e]; abel
    have hn : ‖((L : ℝ), (0:ℝ))‖ ≤ 2 * RA + 2 * RB := by
      rw [this]; linarith [norm_sub_le (z0 + -DA.p u) (z1 + -DB.p v)]
    have : ‖((L : ℝ), (0:ℝ))‖ = L := by
      have hL0 : 0 ≤ L := by rw [hL]; positivity
      rw [Prod.norm_def]; simp only [norm_zero, Real.norm_eq_abs, abs_of_nonneg hL0]
      exact max_eq_left hL0
    linarith
  have hS : ∀ x y, G.Adj x y → x ∈ {x | G.Reachable u x} → y ∈ {x | G.Reachable u x} :=
    fun x y h hx => hx.trans h.reachable
  obtain ⟨D, hD1, hD2, hD3⟩ := merge DA' DB' {x | G.Reachable u x} hS hdisj
  have hpu : D.p u = 0 := by rw [hD1 u (SimpleGraph.Reachable.refl u), hA1]; simp
  have hpv : D.p v = (L, 0) := by rw [hD2 v huv, hB1]; simp
  have hnadj : ¬ G.Adj u v := fun h => huv h.reachable
  refine addEdge D u v hnadj ?_ G' hG'
  intro t ht hm
  rw [hpu, hpv, zero_add, sub_zero] at hm
  have ht0 : 0 < t * L := mul_pos ht.1 (by linarith)
  have ht1 : 0 < (1 - t) * L := mul_pos (by linarith [ht.2]) (by linarith)
  rcases hD3 _ hm with h | h
  · obtain ⟨z0, hz0, e⟩ := hA2 _ h
    apply hA (t * L) ht0
    convert hz0 using 1
    simp only [Prod.ext_iff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, mul_zero] at e ⊢
    constructor <;> linarith [e.1, e.2]
  · obtain ⟨z0, hz0, e⟩ := hB2 _ h
    apply hB ((1 - t) * L) ht1
    convert hz0 using 1
    simp only [Prod.ext_iff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, mul_zero] at e ⊢
    constructor <;> linarith [e.1, e.2]


/-! ## straightening near a vertex -/

lemma dist_ray (P v : ℝ × ℝ) (r : ℝ) : dist (P + r • v) P = |r| * ‖v‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

lemma radial {P v v' : ℝ × ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : ‖v‖ = ‖v'‖)
    (hv0 : v ≠ 0) (h : P + a • v = P + b • v') : a = b ∧ (a = 0 ∨ v = v') := by
  have h1 : a • v = b • v' := add_left_cancel h
  have h2 : a * ‖v‖ = b * ‖v'‖ := by
    have := congrArg norm h1
    rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb] at this
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hab : a = b := by rw [← hv] at h2; exact mul_right_cancel₀ hn.ne' h2
  refine ⟨hab, ?_⟩
  by_cases ha0 : a = 0
  · left; exact ha0
  · right; subst hab; exact smul_right_injective _ ha0 h1

lemma straighten [Finite V] (D : SD G) (u : V) :
    ∃ D' : SD G, ∃ d : ℝ × ℝ, 0 < d.1 ∧ ∀ α ∈ Ioc (0:ℝ) 1, D'.p u + α • d ∉ K D' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set P := D.p u with hP
  let F : Set (ℝ × ℝ) := {z | (∃ w, w ≠ u ∧ D.p w = z) ∨
      ∃ x y, G.Adj x y ∧ x ≠ u ∧ y ≠ u ∧ ∃ t ∈ Icc (0:ℝ) 1, D.arc x y t = z}
  have hFc : IsClosed F := by
    have e : F = (⋃ w : V, {z | w ≠ u ∧ D.p w = z}) ∪
        ⋃ x : V, ⋃ y : V,
          {z | G.Adj x y ∧ x ≠ u ∧ y ≠ u ∧ ∃ t ∈ Icc (0:ℝ) 1, D.arc x y t = z} := by
      ext z; simp [F]
    have : IsCompact F := by
      rw [e]
      refine (isCompact_iUnion fun w => ?_).union
        (isCompact_iUnion fun x => isCompact_iUnion fun y => ?_)
      · exact (Set.subsingleton_of_forall_eq (D.p w) (fun z hz => hz.2.symm)).isCompact
      · by_cases h : G.Adj x y ∧ x ≠ u ∧ y ≠ u
        · have : {z | G.Adj x y ∧ x ≠ u ∧ y ≠ u ∧ ∃ t ∈ Icc (0:ℝ) 1, D.arc x y t = z} =
              D.arc x y '' Icc 0 1 := by
            ext z; simp [h.1, h.2.1, h.2.2]
          rw [this]; exact isCompact_Icc.image_of_continuousOn (D.cont x y h.1)
        · have : {z | G.Adj x y ∧ x ≠ u ∧ y ≠ u ∧ ∃ t ∈ Icc (0:ℝ) 1, D.arc x y t = z} = ∅ := by
            ext z; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2, h3, _⟩; exact h ⟨h1, h2, h3⟩
          rw [this]; exact isCompact_empty
    exact this.isClosed
  have hPF : P ∉ F := by
    rintro (⟨w, hw, e⟩ | ⟨x, y, h, hx, hy, t, ht, e⟩)
    · exact hw (D.inj e)
    · rcases Icc_cases ht with rfl | rfl | ht'
      · rw [D.a0 x y h] at e; exact hx (D.inj e)
      · rw [D.a1 x y h] at e; exact hy (D.inj e)
      · exact D.avoid x y h t ht' u e
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hFc.isOpen_compl P hPF
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = r / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hF : ∀ z ∈ F, ε < dist z P := by
    intro z hz
    by_contra hcon
    push_neg at hcon
    exact hball (show z ∈ Metric.ball P r by rw [Metric.mem_ball]; linarith) hz
  have pF : ∀ w, w ≠ u → ε < dist (D.p w) P := fun w hw => hF _ (Or.inl ⟨w, hw, rfl⟩)
  have arcF : ∀ x y, G.Adj x y → x ≠ u → y ≠ u → ∀ t ∈ Icc (0:ℝ) 1,
      ε < dist (D.arc x y t) P :=
    fun x y h hx hy t ht => hF _ (Or.inr ⟨x, y, h, hx, hy, t, ht, rfl⟩)
  -- exit times
  let T : V → ℝ := fun w => sSup {t | t ∈ Icc (0:ℝ) 1 ∧ dist (D.arc u w t) P ≤ ε}
  have hT : ∀ w, G.Adj u w → 0 < T w ∧ T w < 1 ∧ dist (D.arc u w (T w)) P = ε ∧
      ∀ t ∈ Ioc (T w) 1, ε < dist (D.arc u w t) P := by
    intro w hw
    have hcont := D.cont u w hw
    have hAc : IsClosed {t | t ∈ Icc (0:ℝ) 1 ∧ dist (D.arc u w t) P ≤ ε} :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc Metric.isClosed_closedBall
    have hbdd : BddAbove {t | t ∈ Icc (0:ℝ) 1 ∧ dist (D.arc u w t) P ≤ ε} :=
      ⟨1, fun t ht => ht.1.2⟩
    have h0A : (0:ℝ) ∈ {t | t ∈ Icc (0:ℝ) 1 ∧ dist (D.arc u w t) P ≤ ε} :=
      ⟨⟨le_refl _, zero_le_one⟩, by rw [D.a0 u w hw, dist_self]; exact hε0.le⟩
    have hTA : T w ∈ {t | t ∈ Icc (0:ℝ) 1 ∧ dist (D.arc u w t) P ≤ ε} :=
      hAc.csSup_mem ⟨0, h0A⟩ hbdd
    have hle : ∀ t ∈ {t | t ∈ Icc (0:ℝ) 1 ∧ dist (D.arc u w t) P ≤ ε}, t ≤ T w :=
      fun t ht => le_csSup hbdd ht
    have hT1 : T w < 1 := by
      rcases eq_or_lt_of_le hTA.1.2 with h | h
      · exfalso; have := hTA.2; rw [h, D.a1 u w hw] at this
        linarith [pF w (G.ne_of_adj hw).symm]
      · exact h
    have hout : ∀ t ∈ Ioc (T w) 1, ε < dist (D.arc u w t) P := by
      intro t ht; by_contra hc; push_neg at hc
      linarith [hle t ⟨⟨(hTA.1.1).trans ht.1.le, ht.2⟩, hc⟩, ht.1]
    have hT0 : 0 < T w := by
      have hc0 := hcont 0 ⟨le_refl _, zero_le_one⟩
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp hc0 ε hε0
      have ht0 : 0 < min (δ/2) 1 := lt_min (by positivity) one_pos
      have htI : min (δ/2) 1 ∈ Icc (0:ℝ) 1 := ⟨ht0.le, min_le_right _ _⟩
      have h1 : dist (min (δ/2) 1) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
        have := min_le_left (δ/2) 1; linarith
      have := hδ' htI h1
      rw [D.a0 u w hw] at this
      exact lt_of_lt_of_le ht0 (hle _ ⟨htI, this.le⟩)
    have hTeq : dist (D.arc u w (T w)) P = ε := by
      refine le_antisymm hTA.2 ?_
      by_contra hc; push_neg at hc
      have hcT := hcont (T w) hTA.1
      obtain ⟨δ, hδ, hδ'⟩ :=
        Metric.continuousWithinAt_iff.mp hcT (ε - dist (D.arc u w (T w)) P) (by linarith)
      have htT : T w < min (T w + δ/2) 1 := lt_min (by linarith) hT1
      have htI : min (T w + δ/2) 1 ∈ Icc (0:ℝ) 1 := ⟨hTA.1.1.trans htT.le, min_le_right _ _⟩
      have h1 : dist (min (T w + δ/2) 1) (T w) < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have := min_le_left (T w + δ/2) 1; linarith
      have := hδ' htI h1
      have h2 : dist (D.arc u w (min (T w + δ/2) 1)) P < ε := by
        linarith [dist_triangle (D.arc u w (min (T w + δ/2) 1)) (D.arc u w (T w)) P]
      linarith [hle _ ⟨htI, h2.le⟩]
    exact ⟨hT0, hT1, hTeq, hout⟩
  let q : V → ℝ × ℝ := fun w => D.arc u w (T w)
  let S : V → ℝ → ℝ × ℝ := fun w t =>
    D.arc u w (max t (T w)) + ((P + (min t (T w) / T w) • (q w - P)) - q w)
  have hSlo : ∀ w, ∀ t, t ≤ T w → S w t = P + (t / T w) • (q w - P) := by
    intro w t ht; simp only [S, q, max_eq_right ht, min_eq_left ht]; abel
  have hShi : ∀ w, G.Adj u w → ∀ t, T w ≤ t → S w t = D.arc u w t := by
    intro w hw t ht
    simp only [S, q, max_eq_left ht, min_eq_right ht, div_self (hT w hw).1.ne', one_smul]
    abel
  have hqn : ∀ w, G.Adj u w → ‖q w - P‖ = ε := by
    intro w hw; rw [← dist_eq_norm]; exact (hT w hw).2.2.1
  have hq0 : ∀ w, G.Adj u w → q w - P ≠ 0 := fun w hw h => by
    have := hqn w hw; rw [h, norm_zero] at this; linarith
  have lo_le : ∀ w, G.Adj u w → ∀ t, 0 ≤ t → t ≤ T w → t / T w * ε ≤ ε := by
    intro w hw t h0 h1
    exact mul_le_of_le_one_left hε0.le (div_le_one_of_le₀ h1 (hT w hw).1.le)
  have cls : ∀ w, G.Adj u w → ∀ t ∈ Icc (0:ℝ) 1,
      (t ≤ T w ∧ S w t = P + (t / T w) • (q w - P) ∧ dist (S w t) P = t / T w * ε) ∨
      (T w < t ∧ S w t = D.arc u w t ∧ ε < dist (S w t) P) := by
    intro w hw t ht
    obtain ⟨h0, h1, h2, h3⟩ := hT w hw
    rcases le_or_gt t (T w) with h | h
    · left; refine ⟨h, hSlo w t h, ?_⟩
      rw [hSlo w t h, dist_ray, hqn w hw, abs_of_nonneg (div_nonneg ht.1 h0.le)]
    · right; refine ⟨h, hShi w hw t h.le, ?_⟩
      rw [hShi w hw t h.le]; exact h3 t ⟨h, ht.2⟩
  have Sc : ∀ w, G.Adj u w → ContinuousOn (S w) (Icc 0 1) := by
    intro w hw
    have hTI : T w ∈ Icc (0:ℝ) 1 := ⟨(hT w hw).1.le, (hT w hw).2.1.le⟩
    have h1 : ContinuousOn (fun t => D.arc u w (max t (T w))) (Icc 0 1) :=
      (D.cont u w hw).comp (continuous_id.max continuous_const).continuousOn
        (fun t ht => ⟨le_max_of_le_right hTI.1, max_le ht.2 hTI.2⟩)
    have h2 : Continuous (fun t : ℝ => (P + (min t (T w) / T w) • (q w - P)) - q w) := by
      fun_prop
    exact h1.add h2.continuousOn
  have S0 : ∀ w, G.Adj u w → S w 0 = P := by
    intro w hw; rw [hSlo w 0 (hT w hw).1.le]; simp
  have S1 : ∀ w, G.Adj u w → S w 1 = D.p w := by
    intro w hw; rw [hShi w hw 1 (hT w hw).2.1.le, D.a1 u w hw]
  have Si : ∀ w, G.Adj u w → InjOn (S w) (Icc 0 1) := by
    intro w hw t1 ht1 t2 ht2 e
    rcases cls w hw t1 ht1 with ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ <;>
      rcases cls w hw t2 ht2 with ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩
    · rw [b1, b2] at e
      have := smul_left_injective ℝ (hq0 w hw) (add_left_cancel e)
      exact (div_left_inj' (hT w hw).1.ne').mp this
    · exfalso; rw [e] at c1; linarith [lo_le w hw t1 ht1.1 a1]
    · exfalso; rw [e] at c1; linarith [lo_le w hw t2 ht2.1 a2]
    · rw [b1, b2] at e; exact D.injOn u w hw ht1 ht2 e
  -- new arcs
  let A : V → V → ℝ → ℝ × ℝ := fun x y t =>
    if x = u then S y t else if y = u then S x (1 - t) else D.arc x y t
  have hAu : ∀ y t, A u y t = S y t := fun y t => by simp [A]
  have hAu' : ∀ x, x ≠ u → ∀ t, A x u t = S x (1 - t) := fun x hx t => by simp [A, hx]
  have hAo : ∀ x y, x ≠ u → y ≠ u → ∀ t, A x y t = D.arc x y t :=
    fun x y hx hy t => by simp [A, hx, hy]
  have hmaps : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => one_sub_Icc ht
  -- views
  have viewI : ∀ x y, G.Adj x y → ∀ t ∈ Icc (0:ℝ) 1,
      (∃ w, G.Adj u w ∧ s(x, y) = s(u, w) ∧ ∃ t' ∈ Icc (0:ℝ) 1,
        (t ∈ Ioo (0:ℝ) 1 → t' ∈ Ioo (0:ℝ) 1) ∧ A x y t = S w t') ∨
      (x ≠ u ∧ y ≠ u ∧ A x y t = D.arc x y t) := by
    intro x y h t ht
    by_cases hx : x = u
    · subst hx; left; exact ⟨y, h, rfl, t, ht, id, hAu y t⟩
    · by_cases hy : y = u
      · subst hy; left
        exact ⟨x, h.symm, Sym2.eq_swap, 1 - t, one_sub_Icc ht, one_sub_Ioo, hAu' x hx t⟩
      · right; exact ⟨hx, hy, hAo x y hx hy t⟩
  -- free direction
  obtain ⟨y0, hy0I, hy0⟩ := (Set.Icc_infinite (show -ε < ε by linarith)).exists_notMem_finset
    (Finset.univ.image fun w => (q w - P).2)
  set d : ℝ × ℝ := (ε, y0) with hd
  have hdn : ‖d‖ = ε := by
    rw [hd, Prod.norm_def]; simp only [Real.norm_eq_abs]
    rw [abs_of_pos hε0]; exact max_eq_left (abs_le.mpr hy0I)
  have hd0 : d ≠ 0 := fun h => by rw [h, norm_zero] at hdn; linarith
  refine ⟨{ p := D.p, arc := A, inj := D.inj, cont := ?_, injOn := ?_, a0 := ?_, a1 := ?_,
              avoid := ?_, cross := ?_, symm := ?_ }, d, hε0, ?_⟩
  · intro x y h
    by_cases hx : x = u
    · subst hx; exact (Sc y h).congr (fun t _ => hAu y t)
    · by_cases hy : y = u
      · subst hy
        exact ((Sc x h.symm).comp (continuous_const.sub continuous_id).continuousOn hmaps).congr
          (fun t _ => hAu' x hx t)
      · exact (D.cont x y h).congr (fun t _ => hAo x y hx hy t)
  · intro x y h
    by_cases hx : x = u
    · subst hx; intro t ht s hs e; rw [hAu, hAu] at e; exact Si y h ht hs e
    · by_cases hy : y = u
      · subst hy; intro t ht s hs e; rw [hAu' x hx, hAu' x hx] at e
        have := Si x h.symm (one_sub_Icc ht) (one_sub_Icc hs) e; linarith
      · intro t ht s hs e; rw [hAo x y hx hy, hAo x y hx hy] at e; exact D.injOn x y h ht hs e
  · intro x y h
    by_cases hx : x = u
    · subst hx; rw [hAu]; exact S0 y h
    · by_cases hy : y = u
      · subst hy; rw [hAu' x hx]; simpa using S1 x h.symm
      · rw [hAo x y hx hy]; exact D.a0 x y h
  · intro x y h
    by_cases hx : x = u
    · subst hx; rw [hAu]; exact S1 y h
    · by_cases hy : y = u
      · subst hy; rw [hAu' x hx]; simpa using S0 x h.symm
      · rw [hAo x y hx hy]; exact D.a1 x y h
  · intro x y h t ht w'
    rcases viewI x y h t (Ioo_subset_Icc_self ht) with ⟨w, hw, _, t', ht', hio, e⟩ | ⟨hx, hy, e⟩
    · rw [e]
      have ht'' := hio ht
      rcases cls w hw t' ht' with ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩
      · intro e'
        rw [e'] at c1
        by_cases hw' : w' = u
        · rw [hw', dist_self] at c1
          have : 0 < t' / T w * ε := mul_pos (div_pos ht''.1 (hT w hw).1) hε0
          linarith
        · linarith [pF w' hw', lo_le w hw t' ht'.1 a1]
      · rw [b1]; exact D.avoid u w hw t' ht'' w'
    · rw [e]; exact D.avoid x y h t ht w'
  · intro x y x' y' h1 h2 hne t ht s hs
    rcases viewI x y h1 t (Ioo_subset_Icc_self ht) with
      ⟨w, hw, e1, t', ht', hio, e⟩ | ⟨hx, hy, e⟩ <;>
    rcases viewI x' y' h2 s (Ioo_subset_Icc_self hs) with
      ⟨w', hw', e1', s', hs', hio', e'⟩ | ⟨hx', hy', e'⟩
    · rw [e, e']
      have hww : s(u, w) ≠ s(u, w') := by rw [← e1, ← e1']; exact hne
      have ht'' := hio ht
      have hs'' := hio' hs
      rcases cls w hw t' ht' with ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ <;>
        rcases cls w' hw' s' hs' with ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩
      · rw [b1, b2]; intro eq
        obtain ⟨_, h3⟩ := radial (div_nonneg ht'.1 (hT w hw).1.le)
          (div_nonneg hs'.1 (hT w' hw').1.le) (by rw [hqn w hw, hqn w' hw']) (hq0 w hw) eq
        rcases h3 with h3 | h3
        · exact absurd h3 (div_pos ht''.1 (hT w hw).1).ne'
        · have hqq : q w = q w' := sub_left_injective h3
          exact D.cross u w u w' hw hw' hww (T w) ⟨(hT w hw).1, (hT w hw).2.1⟩
            (T w') ⟨(hT w' hw').1, (hT w' hw').2.1⟩ hqq
      · intro eq; rw [eq] at c1; linarith [lo_le w hw t' ht'.1 a1]
      · intro eq; rw [eq] at c1; linarith [lo_le w' hw' s' hs'.1 a2]
      · rw [b1, b2]; exact D.cross u w u w' hw hw' hww t' ht'' s' hs''
    · rw [e, e']
      have ht'' := hio ht
      have hne' : s(u, w) ≠ s(x', y') := by
        intro hh; rcases Sym2.eq_iff.mp hh with ⟨h3, _⟩ | ⟨h3, _⟩
        · exact hx' h3.symm
        · exact hy' h3.symm
      rcases cls w hw t' ht' with ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩
      · intro eq; rw [eq] at c1
        linarith [arcF x' y' h2 hx' hy' s (Ioo_subset_Icc_self hs), lo_le w hw t' ht'.1 a1]
      · rw [b1]; exact D.cross u w x' y' hw h2 hne' t' ht'' s hs
    · rw [e, e']
      have hs'' := hio' hs
      have hne' : s(x, y) ≠ s(u, w') := by
        intro hh; rcases Sym2.eq_iff.mp hh with ⟨h3, _⟩ | ⟨_, h3⟩
        · exact hx h3
        · exact hy h3
      rcases cls w' hw' s' hs' with ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩
      · intro eq; rw [← eq] at c2
        linarith [arcF x y h1 hx hy t (Ioo_subset_Icc_self ht), lo_le w' hw' s' hs'.1 a2]
      · rw [b2]; exact D.cross x y u w' h1 hw' hne' t ht s' hs''
    · rw [e, e']; exact D.cross x y x' y' h1 h2 hne t ht s hs
  · intro x y h t
    by_cases hx : x = u
    · subst hx; rw [hAu' y (G.ne_of_adj h).symm, hAu]
    · by_cases hy : y = u
      · subst hy; rw [hAu, hAu' x hx]; simp
      · rw [hAo x y hx hy, hAo y x hy hx]; exact D.symm x y h t
  · -- freeness
    intro α hα hm
    have hdist : dist (P + α • d) P = α * ε := by
      rw [dist_ray, hdn, abs_of_pos hα.1]
    have hαε : α * ε ≤ ε := mul_le_of_le_one_left hε0.le hα.2
    change P + α • d ∈ K _ at hm
    rcases hm with ⟨x, hx⟩ | ⟨x, y, h, t, ht, e⟩
    · change D.p x = P + α • d at hx
      by_cases hxu : x = u
      · subst hxu
        have : α • d = 0 := by
          have := hx.symm; rw [← hP] at this
          simpa using this
        rcases smul_eq_zero.mp this with h | h
        · exact absurd h hα.1.ne'
        · exact hd0 h
      · have := pF x hxu; rw [hx, hdist] at this; linarith
    · change A x y t = P + α • d at e
      rcases viewI x y h t ht with ⟨w, hw, _, t', ht', _, e'⟩ | ⟨hx, hy, e'⟩
      · rw [e'] at e
        rcases cls w hw t' ht' with ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩
        · rw [b1] at e
          obtain ⟨h3, h4⟩ := radial (div_nonneg ht'.1 (hT w hw).1.le) hα.1.le
            (by rw [hqn w hw, hdn]) (hq0 w hw) e
          rcases h4 with h4 | h4
          · rw [h4] at h3; exact absurd h3.symm hα.1.ne'
          · apply hy0
            rw [Finset.mem_image]
            exact ⟨w, Finset.mem_univ _, by rw [h4]⟩
        · rw [e, hdist] at c1; linarith
      · rw [e'] at e
        have := arcF x y h hx hy t ht; rw [e, hdist] at this; linarith

/-! ## inversion -/

def nrm (w : ℝ × ℝ) : ℝ := w.1 ^ 2 + w.2 ^ 2

lemma nrm_pos {w : ℝ × ℝ} (h : w ≠ 0) : 0 < nrm w := by
  unfold nrm
  rcases w with ⟨a, b⟩
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => h (by simp [ha, hb])
    simp only; positivity
  · simp only; positivity

noncomputable def inv (c z : ℝ × ℝ) : ℝ × ℝ :=
  (c.1 + (z.1 - c.1) / nrm (z - c), c.2 + (z.2 - c.2) / nrm (z - c))

lemma inv_inv (c z : ℝ × ℝ) (hz : z ≠ c) : inv c (inv c z) = z := by
  have hN := nrm_pos (sub_ne_zero.mpr hz)
  unfold inv nrm at *
  simp only [Prod.fst_sub, Prod.snd_sub] at *
  set a := z.1 - c.1 with ha
  set b := z.2 - c.2 with hb
  have e1 : c.1 + a / (a ^ 2 + b ^ 2) - c.1 = a / (a ^ 2 + b ^ 2) := by ring
  have e2 : c.2 + b / (a ^ 2 + b ^ 2) - c.2 = b / (a ^ 2 + b ^ 2) := by ring
  rw [e1, e2]
  have e3 : (a / (a ^ 2 + b ^ 2)) ^ 2 + (b / (a ^ 2 + b ^ 2)) ^ 2 = 1 / (a ^ 2 + b ^ 2) := by
    field_simp
  rw [e3]
  ext
  · simp only; field_simp; rw [ha]; ring
  · simp only; field_simp; rw [hb]; ring

lemma inv_line (c d : ℝ × ℝ) (k : ℝ) (hk : k ≠ 0) (hN : nrm d ≠ 0) :
    inv c (c - k • d) = c - (1 / (k * nrm d)) • d := by
  have e : c - k • d - c = -(k • d) := by abel
  have hn : nrm (c - k • d - c) = k ^ 2 * nrm d := by
    rw [e]; unfold nrm; simp; ring
  unfold inv
  rw [show (c - k • d).1 - c.1 = (c - k • d - c).1 from rfl,
    show (c - k • d).2 - c.2 = (c - k • d - c).2 from rfl, hn, e]
  ext <;> simp <;> field_simp <;> ring

lemma inv_cont (c : ℝ × ℝ) : ContinuousOn (inv c) {z | z ≠ c} := by
  have hN : ContinuousOn (fun z : ℝ × ℝ => nrm (z - c)) {z | z ≠ c} := by
    unfold nrm; fun_prop
  have hN0 : ∀ z ∈ {z : ℝ × ℝ | z ≠ c}, nrm (z - c) ≠ 0 :=
    fun z hz => (nrm_pos (sub_ne_zero.mpr hz)).ne'
  unfold inv
  refine ContinuousOn.prodMk ?_ ?_
  · exact continuousOn_const.add ((continuous_fst.sub continuous_const).continuousOn.div hN hN0)
  · exact continuousOn_const.add ((continuous_snd.sub continuous_const).continuousOn.div hN hN0)

lemma invert [Finite V] (D : SD G) (u : V) (d : ℝ × ℝ) (hd : 0 < d.1)
    (hfree : ∀ α ∈ Ioc (0:ℝ) 1, D.p u + α • d ∉ K D) : ∃ D' : SD G, RayR D' u := by
  set c := D.p u + d with hc
  have hcK : ∀ z ∈ K D, z ≠ c := by
    intro z hz e; apply hfree 1 ⟨one_pos, le_refl _⟩; rw [one_smul, ← hc, ← e]; exact hz
  let L : ℝ × ℝ → ℝ × ℝ := fun z => (-z.1 / d.1, z.2 - d.2 / d.1 * z.1)
  have hLc : Continuous L := by fun_prop
  have hLi : Function.Injective L := by
    intro a b h
    simp only [L, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : a.1 = b.1 := by
      have := h1; field_simp at this; linarith
    have e2 : a.2 = b.2 := by rw [e1] at h2; linarith
    exact Prod.ext e1 e2
  let f := fun z => L (inv c z)
  have hfc : ContinuousOn f (K D) :=
    hLc.comp_continuousOn ((inv_cont c).mono (fun z hz => hcK z hz))
  have hfi : InjOn f (K D) := by
    intro a ha b hb h
    have := hLi h
    rw [← inv_inv c a (hcK a ha), ← inv_inv c b (hcK b hb), this]
  obtain ⟨D', h1, h2⟩ := transport D f hfc hfi
  refine ⟨D', fun s hs hm => ?_⟩
  obtain ⟨x, hx, e⟩ := h2 _ hm
  rw [h1] at e
  have hxc := hcK x hx
  -- inv c x = inv c (D.p u) - s • d
  have hpc : D.p u - c = -d := by rw [hc]; abel
  have hdne : d ≠ 0 := fun h => by rw [h] at hd; simp at hd
  have hN := nrm_pos hdne
  have hnd : nrm (-d) = nrm d := by unfold nrm; simp
  have hpi : inv c (D.p u) = c - (1 / nrm d) • d := by
    have hp1 : (D.p u).1 = c.1 - d.1 := by rw [hc]; simp
    have hp2 : (D.p u).2 = c.2 - d.2 := by rw [hc]; simp
    have : nrm (D.p u - c) = nrm d := by rw [hpc, hnd]
    unfold inv
    rw [show (D.p u).1 - c.1 = (D.p u - c).1 from rfl, show (D.p u).2 - c.2 = (D.p u - c).2 from rfl,
      this, hpc]
    ext <;> simp <;> ring
  have key : inv c x = c - (1 / nrm d + s) • d := by
    simp only [Function.comp, f, L, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e
    obtain ⟨e1, e2⟩ := e
    have hd1 := hd.ne'
    have k1 : (inv c x).1 = (inv c (D.p u)).1 - s * d.1 := by field_simp at e1; linarith
    have k3 : d.2 / d.1 * ((inv c (D.p u)).1 - s * d.1) =
        d.2 / d.1 * (inv c (D.p u)).1 - s * d.2 := by field_simp
    have k2 : (inv c x).2 = (inv c (D.p u)).2 - s * d.2 := by
      rw [k1] at e2; linarith
    ext
    · rw [k1, hpi]; simp; ring
    · rw [k2, hpi]; simp; ring
  have hk : 0 < 1 / nrm d + s := by positivity
  have hx' : x = D.p u + (1 - 1 / ((1 / nrm d + s) * nrm d)) • d := by
    rw [← inv_inv c x hxc, key, inv_line c d _ hk.ne' hN.ne', hc]
    ext <;> simp <;> ring
  apply hfree (1 - 1 / ((1 / nrm d + s) * nrm d))
  · constructor
    · have : (1 / nrm d + s) * nrm d = 1 + s * nrm d := by field_simp
      rw [this, sub_pos, div_lt_one (by positivity)]
      linarith [mul_pos hs hN]
    · have : 0 < 1 / ((1 / nrm d + s) * nrm d) := by positivity
      linarith
  · rw [← hx']; exact hx

lemma normalize [Finite V] (D : SD G) (u : V) : ∃ D' : SD G, RayR D' u := by
  obtain ⟨D1, d, hd, hfree⟩ := straighten D u
  exact invert D1 u d hd hfree

lemma main [Finite V] (D : SD G) (u v : V) (huv : ¬ G.Reachable u v) (G' : SimpleGraph V)
    (hG' : ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    Nonempty (SD G') := by
  obtain ⟨DA, hA⟩ := normalize D u
  obtain ⟨DB0, hB0⟩ := normalize D v
  obtain ⟨DB, hB⟩ := reflect DB0 v hB0
  exact combine DA DB u v hA hB huv G' hG'

theorem mainPlanar {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) (u v : V) (huv : ¬ G.Reachable u v)
    (G' : SimpleGraph V)
    (hG' : ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    WilliamsonShmoys.HasPlanarDrawingOn G' := by
  obtain ⟨D⟩ := ofPlanar hG
  obtain ⟨D'⟩ := main D u v huv G' hG'
  exact toPlanar D'

end P0WS

namespace P0WS

theorem bridge {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) (u v : V) (huv : ¬ G.Reachable u v) :
    ∃ H : SimpleGraph V, WilliamsonShmoys.HasPlanarDrawingOn H ∧ G ≤ H ∧ H.Adj u v ∧
      ¬ G.Adj u v ∧ G < H ∧ H ≠ G ∧ u ≠ v ∧
      (∀ a b, H.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
      H.edgeSet = insert s(u, v) G.edgeSet ∧ s(u, v) ∉ G.edgeSet ∧
      H.edgeSet.ncard = G.edgeSet.ncard + 1 := by
  have hne : u ≠ v := by rintro rfl; exact huv (SimpleGraph.Reachable.refl u)
  have hnadj : ¬ G.Adj u v := fun h => huv h.reachable
  have hadj : ∀ a b, (G ⊔ SimpleGraph.edge u v).Adj a b ↔
      G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
  have hP := mainPlanar G hG u v huv (G ⊔ SimpleGraph.edge u v) hadj
  have hA : (G ⊔ SimpleGraph.edge u v).Adj u v := (hadj u v).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hle : G ≤ G ⊔ SimpleGraph.edge u v := le_sup_left
  have hneq : G ⊔ SimpleGraph.edge u v ≠ G := fun h => hnadj (h ▸ hA)
  have hes : (G ⊔ SimpleGraph.edge u v).edgeSet = insert s(u, v) G.edgeSet := by
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hne, Set.union_comm]
    rfl
  have hnm : s(u, v) ∉ G.edgeSet := hnadj
  refine ⟨G ⊔ SimpleGraph.edge u v, hP, hle, hA, hnadj, lt_of_le_of_ne hle hneq.symm, hneq,
    hne, hadj, hes, hnm, ?_⟩
  rw [hes, Set.ncard_insert_of_notMem hnm]

open Classical in
theorem connectAll {V : Type} [Fintype V] [LinearOrder V] (r : V) :
    ∀ (m : ℕ) (Z : SimpleGraph V), WilliamsonShmoys.HasPlanarDrawingOn Z →
      Fintype.card V - (Finset.univ.filter (fun x => Z.Reachable r x)).card ≤ m →
      ∃ H : SimpleGraph V, Z ≤ H ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧
        (∀ x, H.Reachable r x) ∧ H.edgeSet.ncard ≤ Z.edgeSet.ncard + m := by
  classical
  intro m
  induction m with
  | zero =>
    intro Z hZ hm
    refine ⟨Z, le_refl _, hZ, ?_, by simp⟩
    intro x
    have hc : (Finset.univ.filter (fun x => Z.Reachable r x)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      have := Finset.card_le_univ (Finset.univ.filter (fun x => Z.Reachable r x))
      omega
    have : x ∈ Finset.univ.filter (fun x => Z.Reachable r x) := by rw [hc]; exact Finset.mem_univ x
    simpa using this
  | succ m ih =>
    intro Z hZ hm
    by_cases hall : ∀ x, Z.Reachable r x
    · exact ⟨Z, le_refl _, hZ, hall, by omega⟩
    push_neg at hall
    obtain ⟨v, hv⟩ := hall
    obtain ⟨H1, hP1, hle1, hA1, -, -, -, -, -, -, -, hcard1⟩ := bridge Z hZ r v hv
    have hsub : Finset.univ.filter (fun x => Z.Reachable r x) ⊂
        Finset.univ.filter (fun x => H1.Reachable r x) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨v, by simp [hA1.reachable], by simp [hv]⟩
      · intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => h.mono hle1
    have hlt := Finset.card_lt_card hsub
    obtain ⟨H, hle, hP, hR, hc⟩ := ih H1 hP1 (by omega)
    exact ⟨H, hle1.trans hle, hP, hR, by omega⟩

theorem connectPlanar {V : Type} [Fintype V] [LinearOrder V] [Nonempty V] (Z : SimpleGraph V)
    (hZ : WilliamsonShmoys.HasPlanarDrawingOn Z) :
    ∃ H : SimpleGraph V, Z ≤ H ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧ H.Connected ∧
      H.edgeSet.ncard ≤ Z.edgeSet.ncard + Fintype.card V := by
  classical
  obtain ⟨r⟩ := ‹Nonempty V›
  obtain ⟨H, hle, hP, hR, hc⟩ := connectAll r (Fintype.card V) Z hZ (Nat.sub_le _ _)
  refine ⟨H, hle, hP, ?_, hc⟩
  exact SimpleGraph.Connected.mk (fun x y => (hR x).symm.trans (hR y))

theorem exists_unreachable {V : Type} [Nonempty V] (G : SimpleGraph V) (h : ¬ G.Connected) :
    ∃ u v, ¬ G.Reachable u v := by
  by_contra hc
  push_neg at hc
  exact h (SimpleGraph.Connected.mk hc)

theorem cut_unreachable {V : Type} (G : SimpleGraph V) (S : Set V)
    (hcut : ∀ a b, a ∈ S → b ∉ S → ¬ G.Adj a b) {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    ¬ G.Reachable u v := by
  rintro ⟨p⟩
  have : ∀ x y (q : G.Walk x y), x ∈ S → y ∈ S := by
    intro x y q
    induction q with
    | nil => exact id
    | cons h q ih =>
      intro hx
      apply ih
      by_contra hn
      exact hcut _ _ hx hn h
  exact hv (this _ _ p hu)


theorem planar_sup_edge {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) (u v : V) (huv : ¬ G.Reachable u v) :
    WilliamsonShmoys.HasPlanarDrawingOn (G ⊔ SimpleGraph.edge u v) := by
  have hne : u ≠ v := by rintro rfl; exact huv (SimpleGraph.Reachable.refl u)
  refine mainPlanar G hG u v huv _ ?_
  intro a b
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm

theorem planar_sup_fromRel {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) (u v : V) (huv : ¬ G.Reachable u v) :
    WilliamsonShmoys.HasPlanarDrawingOn (G ⊔ SimpleGraph.fromRel (fun x y : V => x = u ∧ y = v)) := by
  have hne : u ≠ v := by rintro rfl; exact huv (SimpleGraph.Reachable.refl u)
  refine mainPlanar G hG u v huv _ ?_
  intro a b
  rw [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro (h | ⟨_, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
  · rintro (h | h | h)
    · exact Or.inl h
    · refine Or.inr ⟨?_, Or.inl h⟩
      rcases h with ⟨rfl, rfl⟩; exact hne
    · refine Or.inr ⟨?_, Or.inr ⟨h.2, h.1⟩⟩
      rcases h with ⟨rfl, rfl⟩; exact hne.symm

end P0WS

namespace P0WS

theorem glue {V : Type} [Fintype V] [LinearOrder V] (A B : SimpleGraph V) (S : Set V)
    (hA : WilliamsonShmoys.HasPlanarDrawingOn A) (hB : WilliamsonShmoys.HasPlanarDrawingOn B)
    (hAs : ∀ a b, A.Adj a b → a ∈ S ∧ b ∈ S) (hBs : ∀ a b, B.Adj a b → a ∉ S ∧ b ∉ S)
    (u v : V) (hu : u ∈ S) (hv : v ∉ S) (H : SimpleGraph V)
    (hH : ∀ a b, H.Adj a b ↔ A.Adj a b ∨ B.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    WilliamsonShmoys.HasPlanarDrawingOn H := by
  obtain ⟨DA⟩ := ofPlanar hA
  obtain ⟨DB⟩ := ofPlanar hB
  obtain ⟨RA, hRA0, hRA⟩ := bounded DA
  obtain ⟨RB, hRB0, hRB⟩ := bounded DB
  obtain ⟨DB', -, hB2⟩ := translate DB ((RA + RB + 1 : ℝ), (0 : ℝ))
  have hdisj : ∀ z ∈ K DA, z ∉ K DB' := by
    intro z hz hz'
    obtain ⟨z0, hz0, rfl⟩ := hB2 _ hz'
    have n1 := hRA _ hz
    have n2 := hRB _ hz0
    have hw : ‖((RA + RB + 1 : ℝ), (0:ℝ))‖ = RA + RB + 1 := by
      have h0 : (0:ℝ) ≤ RA + RB + 1 := by positivity
      rw [Prod.norm_def]; simp only [norm_zero, Real.norm_eq_abs, abs_of_nonneg h0]
      exact max_eq_left h0
    have := norm_sub_le (z0 + ((RA + RB + 1 : ℝ), (0:ℝ))) z0
    rw [add_sub_cancel_left, hw] at this
    linarith
  set G0 := A ⊔ B with hG0
  have hS : ∀ x y, G0.Adj x y → x ∈ S → y ∈ S := by
    intro x y h hx
    rcases h with h | h
    · exact (hAs x y h).2
    · exact absurd hx (hBs x y h).1
  have h1 : ∀ x y, G0.Adj x y → x ∈ S → A.Adj x y := by
    intro x y h hx
    rcases h with h | h
    · exact h
    · exact absurd hx (hBs x y h).1
  have h2 : ∀ x y, G0.Adj x y → x ∉ S → B.Adj x y := by
    intro x y h hx
    rcases h with h | h
    · exact absurd (hAs x y h).1 hx
    · exact h
  obtain ⟨D, -, -, -⟩ := merge2 (G := G0) DA DB' S hS h1 h2 hdisj
  have hcut : ∀ a b, a ∈ S → b ∉ S → ¬ G0.Adj a b := by
    intro a b ha hb h
    exact hb (hS a b h ha)
  have hun := cut_unreachable G0 S hcut hu hv
  obtain ⟨D'⟩ := main D u v hun H (by
    intro a b
    rw [hH a b, hG0, SimpleGraph.sup_adj]
    tauto)
  exact toPlanar D'

end P0WS


open WilliamsonShmoys

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (A B : SimpleGraph V) (S : Set V) (u v : V)
    (hA : HasPlanarDrawingOn A) (hB : HasPlanarDrawingOn B)
    (hAs : ∀ a b, A.Adj a b → a ∈ S ∧ b ∈ S)
    (hBs : ∀ a b, B.Adj a b → a ∉ S ∧ b ∉ S)
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ H : SimpleGraph V,
      HasPlanarDrawingOn H ∧
      (∀ a b, H.Adj a b ↔
        A.Adj a b ∨ B.Adj a b ∨
          (a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  have hadj : ∀ a b, (SimpleGraph.fromRel (fun a b => A.Adj a b ∨ B.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u))).Adj a b ↔
      A.Adj a b ∨ B.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · rcases h with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · intro h
      refine ⟨?_, Or.inl h⟩
      rcases h with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact A.ne_of_adj h
      · exact B.ne_of_adj h
      · exact huv
      · exact huv.symm
  exact ⟨_, P0WS.glue A B S hA hB hAs hBs u v hu hv _ hadj, hadj⟩
