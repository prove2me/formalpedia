-- Prove2me | solution 1 for ImprovedSteinerForest.Main.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:25:32.895747+00:00
-- url     : https://prove2.me/submissions/c2ca1321-60af-4e2d-abce-39ffb93a12ea

import Mathlib
import Definitions.hex_08.hex_13.Def_ImprovedSteinerForest_Main_Instance

open ImprovedSteinerForest.Main
open scoped Classical

theorem isf51_z2 : ∀ a b c d : ZMod 2, a + b = c + d → a + c = b + d := by decide

theorem isf51_z2' : ∀ a : ZMod 2, a + a = 0 := by decide

theorem isf51_adj (I : Instance) (F : Finset I.Edge) (x y : Fin I.n) :
    (I.graph F).Adj x y ↔ x ≠ y ∧ ∃ f ∈ F, (I.eu f = x ∧ I.ev f = y) ∨ (I.eu f = y ∧ I.ev f = x) := by
  unfold Instance.graph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩⟩
    · exact ⟨h, f, hf, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨h, f, hf, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨h, f, hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨h, Or.inl ⟨f, hf, h1, h2⟩⟩
    · exact ⟨h, Or.inr ⟨f, hf, h1, h2⟩⟩

theorem isf51_mono (I : Instance) {F F' : Finset I.Edge} (h : F ⊆ F') {x y : Fin I.n}
    (hc : I.Connected F x y) : I.Connected F' x y := by
  unfold Instance.Connected at *
  refine hc.mono ?_
  intro a b hab
  rw [isf51_adj] at hab ⊢
  obtain ⟨hne, f, hf, hh⟩ := hab
  exact ⟨hne, f, h hf, hh⟩

theorem isf51_edge (I : Instance) (F : Finset I.Edge) (f : I.Edge) (hf : f ∈ F) :
    I.Connected F (I.eu f) (I.ev f) := by
  by_cases h : I.eu f = I.ev f
  · rw [h]; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((isf51_adj I F _ _).2 ⟨h, f, hf, Or.inl ⟨rfl, rfl⟩⟩)

theorem isf51_adj_conn (I : Instance) (F : Finset I.Edge) {x y : Fin I.n}
    (h : (I.graph F).Adj x y) : ∃ f ∈ F, (I.eu f = x ∧ I.ev f = y) ∨ (I.eu f = y ∧ I.ev f = x) :=
  ((isf51_adj I F x y).1 h).2

/-- walk lemma -/
theorem isf51_walk (I : Instance) (F : Finset I.Edge) (f : I.Edge) (x y : Fin I.n)
    (h : I.Connected F x y) :
    I.Connected (F.erase f) x y ∨
      ((I.Connected (F.erase f) (I.eu f) x ∨ I.Connected (F.erase f) (I.ev f) x) ∧
       (I.Connected (F.erase f) (I.eu f) y ∨ I.Connected (F.erase f) (I.ev f) y)) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b c hadj p ih =>
    obtain ⟨f', hf', hor⟩ := isf51_adj_conn I F hadj
    by_cases hff : f' = f
    · subst hff
      have hab : (I.Connected (F.erase f') (I.eu f') a ∨ I.Connected (F.erase f') (I.ev f') a) ∧
          (I.Connected (F.erase f') (I.eu f') b ∨ I.Connected (F.erase f') (I.ev f') b) := by
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2
          exact ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr (SimpleGraph.Reachable.refl _)⟩
        · subst h1; subst h2
          exact ⟨Or.inr (SimpleGraph.Reachable.refl _), Or.inl (SimpleGraph.Reachable.refl _)⟩
      right
      refine ⟨hab.1, ?_⟩
      rcases ih with h | h
      · rcases hab.2 with h' | h'
        · exact Or.inl (h'.trans h)
        · exact Or.inr (h'.trans h)
      · exact h.2
    · have hc : I.Connected (F.erase f) a b := by
        have hne : a ≠ b := hadj.ne
        apply SimpleGraph.Adj.reachable
        rw [isf51_adj]
        exact ⟨hne, f', Finset.mem_erase.2 ⟨hff, hf'⟩, hor⟩
      rcases ih with h | h
      · exact Or.inl (hc.trans h)
      · right
        refine ⟨?_, h.2⟩
        rcases h.1 with h' | h'
        · exact Or.inl (h'.trans hc.symm)
        · exact Or.inr (h'.trans hc.symm)

noncomputable def isf51_side (I : Instance) (F : Finset I.Edge) (f : I.Edge) (x : Fin I.n) : ZMod 2 :=
  if I.Connected (F.erase f) (I.eu f) x then 1 else 0

theorem isf51_row (I : Instance) (F : Finset I.Edge) (hF : I.IsForest F) (f : I.Edge)
    (hf : f ∈ F) (u v : Fin I.n) (huv : I.Connected F u v) :
    (if I.Connected F u v ∧ ¬ I.Connected (F.erase f) u v then (1 : ZMod 2) else 0) =
      isf51_side I F f u + isf51_side I F f v := by
  have hfor := (hF f hf).2
  unfold isf51_side
  by_cases hc : I.Connected (F.erase f) u v
  · have : I.Connected (F.erase f) (I.eu f) u ↔ I.Connected (F.erase f) (I.eu f) v :=
      ⟨fun h => h.trans hc, fun h => h.trans hc.symm⟩
    rw [if_neg (by tauto)]
    by_cases h1 : I.Connected (F.erase f) (I.eu f) u
    · rw [if_pos h1, if_pos (this.1 h1)]; decide
    · rw [if_neg h1, if_neg (fun h => h1 (this.2 h))]; decide
  · rw [if_pos ⟨huv, hc⟩]
    rcases isf51_walk I F f u v huv with h | ⟨hu, hv⟩
    · exact absurd h hc
    · rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact absurd (hu.symm.trans hv) hc
      · have : ¬ I.Connected (F.erase f) (I.eu f) v := fun h => hfor (h.trans hv.symm)
        rw [if_pos hu, if_neg this]; decide
      · have : ¬ I.Connected (F.erase f) (I.eu f) u := fun h => hfor (h.trans hu.symm)
        rw [if_neg this, if_pos hv]; decide
      · exact absurd (hu.symm.trans hv) hc

theorem isf51_const (I : Instance) (F : Finset I.Edge) (hF : I.IsForest F) (g : Fin I.n → ZMod 2)
    (x y : Fin I.n) (h : I.Connected F x y) :
    g x + ∑ f ∈ F, isf51_side I F f x * (g (I.eu f) + g (I.ev f)) =
      g y + ∑ f ∈ F, isf51_side I F f y * (g (I.eu f) + g (I.ev f)) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | @cons a b c hadj p ih =>
    rw [← ih]
    obtain ⟨f', hf', hor⟩ := isf51_adj_conn I F hadj
    apply isf51_z2
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_mul]
    rw [Finset.sum_eq_single f']
    · have hfor := (hF f' hf').2
      unfold isf51_side
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2
        have r : I.Connected (F.erase f') (I.eu f') (I.eu f') := SimpleGraph.Reachable.refl _
        rw [if_pos r, if_neg hfor]; simp
      · subst h1; subst h2
        have r : I.Connected (F.erase f') (I.eu f') (I.eu f') := SimpleGraph.Reachable.refl _
        rw [if_pos r, if_neg hfor]; simp [add_comm]
    · intro f hf hne
      have hc : I.Connected (F.erase f) a b := by
        apply SimpleGraph.Adj.reachable
        rw [isf51_adj]
        exact ⟨hadj.ne, f', Finset.mem_erase.2 ⟨fun h => hne h.symm, hf'⟩, hor⟩
      have : isf51_side I F f a = isf51_side I F f b := by
        unfold isf51_side
        have : I.Connected (F.erase f) (I.eu f) a ↔ I.Connected (F.erase f) (I.eu f) b :=
          ⟨fun h => h.trans hc, fun h => h.trans hc.symm⟩
        by_cases h1 : I.Connected (F.erase f) (I.eu f) a
        · rw [if_pos h1, if_pos (this.1 h1)]
        · rw [if_neg h1, if_neg (fun h => h1 (this.2 h))]
      rw [this, isf51_z2', zero_mul]
    · intro h; exact absurd hf' h

theorem isf51_ident (I : Instance) (F : Finset I.Edge) (hF : I.IsForest F) (g : Fin I.n → ZMod 2)
    (p : I.Pair) (hp : I.Connected F (I.s p) (I.t p)) :
    ∑ f ∈ F, I.row F f p * (g (I.eu f) + g (I.ev f)) = g (I.s p) + g (I.t p) := by
  have h1 : ∀ f ∈ F, I.row F f p * (g (I.eu f) + g (I.ev f)) =
      isf51_side I F f (I.s p) * (g (I.eu f) + g (I.ev f)) +
        isf51_side I F f (I.t p) * (g (I.eu f) + g (I.ev f)) := by
    intro f hf
    rw [← add_mul]
    congr 1
    exact isf51_row I F hF f hf _ _ hp
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have := isf51_const I F hF g _ _ hp
  have := isf51_z2 _ _ _ _ this
  rw [this]

theorem solution (I : Instance) (F : Finset I.Edge) (hF : I.IsForest F) (hFfeas : I.Feasible F)
    (m : ℕ) (K B : Fin m → Finset I.Pair)
    (hK : ∀ i i', i ≠ i' → Disjoint (K i) (K i')) (hB : ∀ i, B i ⊆ K i)
    (L : Finset I.Edge) (hL : ∀ i, ∀ p ∈ B i, I.Connected L (I.s p) (I.t p))
    (W : Fin m → Submodule (ZMod 2) (I.Pair → ZMod 2))
    (hW : ∀ i, W i ≤ I.supportedOn (K i))
    (hinj : ∀ i, ∀ x ∈ W i, (∀ p ∈ B i, x p = 0) → x = 0) :
    I.Feasible ((F \ F.filter (fun f => ∃ i, I.row F f ∈ W i)) ∪ L) := by
  by_contra hcon
  unfold Instance.Feasible at hcon
  push Not at hcon
  obtain ⟨p, hp⟩ := hcon
  have hHF : ∀ f ∈ F \ F.filter (fun f => ∃ i, I.row F f ∈ W i),
      I.Connected ((F \ F.filter (fun f => ∃ i, I.row F f ∈ W i)) ∪ L) (I.eu f) (I.ev f) :=
    fun f hf => isf51_mono I Finset.subset_union_left (isf51_edge I _ f hf)
  generalize hD : F.filter (fun f => ∃ i, I.row F f ∈ W i) = D at hp hHF
  generalize hH : (F \ D) ∪ L = H at hp hHF
  have hLH : L ⊆ H := hH ▸ Finset.subset_union_right
  let g : Fin I.n → ZMod 2 := fun x => if I.Connected H (I.s p) x then 1 else 0
  have hgc : ∀ a b, I.Connected H a b → g a = g b := by
    intro a b hc
    simp only [g]
    by_cases h1 : I.Connected H (I.s p) a
    · rw [if_pos h1, if_pos (show I.Connected H (I.s p) b from h1.trans hc)]
    · rw [if_neg h1, if_neg (show ¬ I.Connected H (I.s p) b from fun h => h1 (h.trans hc.symm))]
  have hgF : ∀ f ∈ F \ D, g (I.eu f) + g (I.ev f) = 0 := by
    intro f hf
    rw [hgc _ _ (hHF f hf), isf51_z2']
  let x : I.Pair → ZMod 2 := ∑ f ∈ D, (g (I.eu f) + g (I.ev f)) • I.row F f
  have hDF : D ⊆ F := hD ▸ Finset.filter_subset _ F
  have hx : ∀ q, x q = g (I.s q) + g (I.t q) := by
    intro q
    rw [← isf51_ident I F hF g q (hFfeas q)]
    simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset hDF]
    · exact Finset.sum_congr rfl (fun f _ => mul_comm _ _)
    · intro f hf hnD
      rw [hgF f (Finset.mem_sdiff.2 ⟨hf, hnD⟩), mul_zero]
  have hxB : ∀ i, ∀ q ∈ B i, x q = 0 := by
    intro i q hq
    rw [hx, hgc _ _ (isf51_mono I hLH (hL i q hq)), isf51_z2']
  have hxp : x p = 1 := by
    rw [hx]
    simp only [g]
    have r : I.Connected H (I.s p) (I.s p) := SimpleGraph.Reachable.refl _
    rw [if_pos r, if_neg hp]; decide
  have hDi : ∀ f ∈ D, ∃ i, I.row F f ∈ W i := by
    intro f hf
    rw [← hD] at hf
    exact (Finset.mem_filter.1 hf).2
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : D = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      obtain ⟨i, _⟩ := hDi f hf
      exact i.elim0
    have : x = 0 := by simp only [x, this, Finset.sum_empty]
    rw [this, Pi.zero_apply] at hxp
    exact absurd hxp (by decide)
  · let idx : I.Edge → Fin m := fun f =>
      if h : ∃ i, I.row F f ∈ W i then Classical.choose h else ⟨0, hm⟩
    have hidx : ∀ f ∈ D, I.row F f ∈ W (idx f) := by
      intro f hf
      simp only [idx, dif_pos (hDi f hf)]
      exact Classical.choose_spec (hDi f hf)
    let xi : Fin m → I.Pair → ZMod 2 := fun i =>
      ∑ f ∈ D.filter (fun f => idx f = i), (g (I.eu f) + g (I.ev f)) • I.row F f
    have hxsum : x = ∑ i, xi i := by
      simp only [x, xi]
      rw [Finset.sum_fiberwise]
    have hxiW : ∀ i, xi i ∈ W i := by
      intro i
      apply Submodule.sum_mem
      intro f hf
      obtain ⟨hfD, hfi⟩ := Finset.mem_filter.1 hf
      apply Submodule.smul_mem
      rw [← hfi]
      exact hidx f hfD
    have hsupp : ∀ i, ∀ q, q ∉ K i → xi i q = 0 := fun i q hq => hW i (hxiW i) q hq
    have hxq : ∀ j, ∀ q ∈ K j, x q = xi j q := by
      intro j q hqj
      rw [hxsum, Finset.sum_apply]
      apply Finset.sum_eq_single j
      · intro i _ hij
        exact hsupp i q (fun hq => Finset.disjoint_left.1 (hK i j hij) hq hqj)
      · intro h; exact absurd (Finset.mem_univ j) h
    have hx0 : ∀ j, xi j = 0 := fun j =>
      hinj j _ (hxiW j) (fun q hq => (hxq j q (hB j hq)).symm.trans (hxB j q hq))
    have : x = 0 := by rw [hxsum]; simp [hx0]
    rw [this, Pi.zero_apply] at hxp
    exact absurd hxp (by decide)
