-- Prove2me | Definitions.hex_f2.hex_7e.Def_EvenCycleListing723_RAM_M_Round1
-- name    : EvenCycleListing723_RAM_M_Round1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:49:39.801805+00:00
-- url     : https://prove2.me/theorems/f27ebeeb-4974-4ade-9287-c7c59388eb3d
-- title:
--   Cycle sequences, rotations and canonical forms
-- statement:
--   Rotations/reversals of cyclic sequences, the canonical form as the least representative, and the bijection between canonical cycle sequences and cycle copies.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_b2.hex_92.Def_EvenCycleListing723_Main_GraphModel

set_option autoImplicit false

/-!
# Cycle sequences, their dihedral orbits, `canonical`, and cycle copies
-/

namespace ECL
open EvenCycleListing723.Main

section lists
variable {n : ℕ}

/-- Two lists are in the same dihedral orbit. -/
def rnd_Dih (xs ys : List (Fin n)) : Prop := xs ~r ys ∨ xs.reverse ~r ys

theorem rnd_Dih_refl (xs : List (Fin n)) : rnd_Dih xs xs := Or.inl (List.IsRotated.refl _)

theorem rnd_Dih_symm {xs ys : List (Fin n)} (h : rnd_Dih xs ys) : rnd_Dih ys xs := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    have := h.reverse
    rw [List.reverse_reverse] at this
    exact this.symm

theorem rnd_Dih_trans {xs ys zs : List (Fin n)} (h1 : rnd_Dih xs ys) (h2 : rnd_Dih ys zs) :
    rnd_Dih xs zs := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.reverse.trans h2)
  · exact Or.inr (h1.trans h2)
  · left
    have := h1.reverse
    rw [List.reverse_reverse] at this
    exact this.trans h2

theorem rnd_Dih_perm {xs ys : List (Fin n)} (h : rnd_Dih xs ys) : xs.Perm ys := by
  rcases h with h | h
  · exact h.perm
  · exact (List.reverse_perm xs).symm.trans h.perm

theorem rnd_Dih_length {xs ys : List (Fin n)} (h : rnd_Dih xs ys) : xs.length = ys.length :=
  (rnd_Dih_perm h).length_eq

theorem rnd_Dih_mem {xs ys : List (Fin n)} (h : rnd_Dih xs ys) (a : Fin n) : a ∈ xs ↔ a ∈ ys :=
  (rnd_Dih_perm h).mem_iff

theorem rnd_Dih_nodup {xs ys : List (Fin n)} (h : rnd_Dih xs ys) : xs.Nodup ↔ ys.Nodup :=
  (rnd_Dih_perm h).nodup_iff

theorem rnd_Dih_rotate (xs : List (Fin n)) (i : ℕ) : rnd_Dih xs (xs.rotate i) :=
  Or.inl ⟨i, rfl⟩

theorem rnd_Dih_reverse (xs : List (Fin n)) : rnd_Dih xs xs.reverse :=
  Or.inr (List.IsRotated.refl _)

/-! ## The order used by `canonical` -/

theorem rnd_le_refl (a : List (Fin n)) : (compare a a != Ordering.gt) = true := by
  rw [Std.compare_self]; rfl

theorem rnd_le_iff (a b : List (Fin n)) : (compare a b != Ordering.gt) = true ↔ (compare a b).isLE = true := by
  cases compare a b <;> decide

theorem rnd_le_trans (a b c : List (Fin n)) : (compare a b != Ordering.gt) = true →
    (compare b c != Ordering.gt) = true → (compare a c != Ordering.gt) = true := by
  rw [rnd_le_iff, rnd_le_iff, rnd_le_iff]
  exact Std.TransOrd.isLE_trans

theorem rnd_le_total (a b : List (Fin n)) :
    ((compare a b != Ordering.gt) || (compare b a != Ordering.gt)) = true := by
  have h := (Std.OrientedOrd.eq_swap (a := a) (b := b))
  cases h1 : compare a b <;> cases h2 : compare b a <;> simp_all [Ordering.swap]

theorem rnd_le_antisymm (a b : List (Fin n)) : (compare a b != Ordering.gt) = true →
    (compare b a != Ordering.gt) = true → a = b := by
  intro h1 h2
  apply Std.LawfulEqOrd.eq_of_compare
  have h := (Std.OrientedOrd.eq_swap (a := a) (b := b))
  cases h3 : compare a b <;> cases h4 : compare b a <;> simp_all [Ordering.swap]

theorem rnd_mem_orbit {xs z : List (Fin n)} (hne : xs ≠ []) :
    z ∈ ((List.range xs.length).flatMap fun i => [xs.rotate i, xs.reverse.rotate i]) ↔
      rnd_Dih xs z := by
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, -, h | h⟩
    · exact Or.inl ⟨i, h.symm⟩
    · exact Or.inr ⟨i, h.symm⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · refine ⟨i % xs.length, Nat.mod_lt _ hpos, Or.inl ?_⟩
      rw [List.rotate_mod, h]
    · refine ⟨i % xs.length, Nat.mod_lt _ hpos, Or.inr ?_⟩
      rw [← List.length_reverse, List.rotate_mod, h]

theorem rnd_canonical_spec {xs : List (Fin n)} (hne : xs ≠ []) :
    rnd_Dih xs (canonical xs) ∧ ∀ z, rnd_Dih xs z → (compare (canonical xs) z != Ordering.gt) = true := by
  unfold canonical
  generalize hL : ((List.range xs.length).flatMap fun i => [xs.rotate i, xs.reverse.rotate i]) = L
  have hmem : ∀ z, z ∈ L ↔ rnd_Dih xs z := fun z => by rw [← hL]; exact rnd_mem_orbit hne
  have hsort := List.pairwise_mergeSort rnd_le_trans rnd_le_total L
  have hperm := List.mergeSort_perm L (fun a b => compare a b != Ordering.gt)
  generalize hM : L.mergeSort (fun a b => compare a b != Ordering.gt) = M at hsort hperm
  cases M with
  | nil =>
    exfalso
    have : xs ∈ L := (hmem xs).2 (rnd_Dih_refl xs)
    have := hperm.symm.subset this
    simp at this
  | cons a t =>
    simp only [List.headD_cons]
    refine ⟨(hmem a).1 (hperm.subset (List.mem_cons_self)), fun z hz => ?_⟩
    have hz' : z ∈ a :: t := hperm.symm.subset ((hmem z).2 hz)
    rcases List.mem_cons.1 hz' with h | h
    · subst h; exact rnd_le_refl _
    · exact List.rel_of_pairwise_cons hsort h

theorem rnd_canonical_eq {xs ys : List (Fin n)} (hne : xs ≠ []) (h : rnd_Dih xs ys) :
    canonical xs = canonical ys := by
  have hne' : ys ≠ [] := by
    intro hy; apply hne; rw [← List.length_eq_zero_iff, rnd_Dih_length h, hy]; rfl
  obtain ⟨hx1, hx2⟩ := rnd_canonical_spec hne
  obtain ⟨hy1, hy2⟩ := rnd_canonical_spec hne'
  apply rnd_le_antisymm
  · exact hx2 _ (rnd_Dih_trans h hy1)
  · exact hy2 _ (rnd_Dih_trans (rnd_Dih_symm h) hx1)

theorem rnd_canonical_ne_nil {xs : List (Fin n)} (hne : xs ≠ []) : canonical xs ≠ [] := by
  intro h
  have := rnd_Dih_length (rnd_canonical_spec hne).1
  rw [h] at this
  exact hne (List.length_eq_zero_iff.1 this)

theorem rnd_canonical_idem {xs : List (Fin n)} (hne : xs ≠ []) :
    canonical (canonical xs) = canonical xs :=
  (rnd_canonical_eq hne (rnd_canonical_spec hne).1).symm

theorem rnd_Dih_of_canonical_eq {xs ys : List (Fin n)} (hx : xs ≠ []) (hy : ys ≠ [])
    (h : canonical xs = canonical ys) : rnd_Dih xs ys := by
  have h1 := (rnd_canonical_spec hx).1
  have h2 := (rnd_canonical_spec hy).1
  rw [h] at h1
  exact rnd_Dih_trans h1 (rnd_Dih_symm h2)


/-! ## Edges of a cyclic sequence -/

theorem rnd_mod_succ {i m : ℕ} (h : i < m) : (i + 1) % m = if i + 1 < m then i + 1 else 0 := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · have : i + 1 = m := by omega
    rw [this, Nat.mod_self]

theorem rnd_mem_zip_rot (xs : List (Fin n)) (p : Fin n × Fin n) :
    p ∈ xs.zip (xs.rotate 1) ↔
      ∃ i, ∃ h : i < xs.length, p = (xs[i], xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega))) := by
  rw [List.mem_iff_getElem]
  simp only [List.length_zip, List.length_rotate, Nat.min_self, List.getElem_zip,
    List.getElem_rotate]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, h.symm⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, h.symm⟩

theorem rnd_mem_seqEdges (xs : List (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ sequenceEdges xs ↔ ∃ p ∈ xs.zip (xs.rotate 1), s(p.1, p.2) = e := by
  classical
  unfold sequenceEdges
  simp only [Finset.mem_image, List.mem_toFinset]

theorem rnd_mem_seqEdges' (xs : List (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ sequenceEdges xs ↔
      ∃ i, ∃ h : i < xs.length, e = s(xs[i], xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega))) := by
  rw [rnd_mem_seqEdges]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (rnd_mem_zip_rot xs p).1 hp
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, (rnd_mem_zip_rot xs _).2 ⟨i, hi, rfl⟩, rfl⟩

/-- The list of cyclic edges. -/
def rnd_EL (xs : List (Fin n)) : List (Sym2 (Fin n)) := (xs.zip (xs.rotate 1)).map fun p => s(p.1, p.2)

theorem rnd_seqEdges_eq (xs : List (Fin n)) : sequenceEdges xs = (rnd_EL xs).toFinset := by
  ext e
  rw [rnd_mem_seqEdges, List.mem_toFinset, rnd_EL, List.mem_map]

theorem rnd_seqEdges_rotate (xs : List (Fin n)) (j : ℕ) :
    sequenceEdges (xs.rotate j) = sequenceEdges xs := by
  ext e
  rw [rnd_mem_seqEdges, rnd_mem_seqEdges]
  have hz : (xs.rotate j).zip ((xs.rotate j).rotate 1) = (xs.zip (xs.rotate 1)).rotate j := by
    rw [List.zip_eq_zipWith, List.zip_eq_zipWith, List.zipWith_rotate_distrib _ _ _ _
      (by simp), List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [hz]
  simp only [List.mem_rotate]

theorem rnd_seqEdges_reverse_sub (xs : List (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ sequenceEdges xs.reverse → e ∈ sequenceEdges xs := by
  rw [rnd_mem_seqEdges', rnd_mem_seqEdges']
  rintro ⟨i, hi, rfl⟩
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse, List.length_reverse]
  by_cases h1 : i + 1 < xs.length
  · have hm : (i + 1) % xs.length = i + 1 := Nat.mod_eq_of_lt h1
    refine ⟨xs.length - 1 - (i + 1), by omega, ?_⟩
    have hm2 : (xs.length - 1 - (i + 1) + 1) % xs.length = xs.length - 1 - i := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hm, hm2]
    rw [Sym2.eq_swap]
  · have hi' : i = xs.length - 1 := by omega
    subst hi'
    have hm : (xs.length - 1 + 1) % xs.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    refine ⟨xs.length - 1, by omega, ?_⟩
    simp only [hm]
    rw [Sym2.eq_swap]
    congr 2; omega

theorem rnd_seqEdges_reverse (xs : List (Fin n)) : sequenceEdges xs.reverse = sequenceEdges xs := by
  ext e
  constructor
  · exact rnd_seqEdges_reverse_sub xs e
  · intro h
    apply rnd_seqEdges_reverse_sub
    rwa [List.reverse_reverse]

theorem rnd_seqEdges_Dih {xs ys : List (Fin n)} (h : rnd_Dih xs ys) :
    sequenceEdges xs = sequenceEdges ys := by
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [rnd_seqEdges_rotate]
  · rw [rnd_seqEdges_rotate, rnd_seqEdges_reverse]

theorem rnd_EL_nodup {xs : List (Fin n)} (hx : xs.Nodup) (h3 : 3 ≤ xs.length) :
    (rnd_EL xs).Nodup := by
  unfold rnd_EL
  apply List.Nodup.map_on
  · intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := (rnd_mem_zip_rot xs p).1 hp
    obtain ⟨j, hj, rfl⟩ := (rnd_mem_zip_rot xs q).1 hq
    simp only at hpq
    rcases Sym2.eq_iff.1 hpq with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have := (hx.getElem_inj_iff).1 h1
      subst this; rfl
    · exfalso
      have e1 := (hx.getElem_inj_iff).1 h1
      have e2 := (hx.getElem_inj_iff).1 h2
      rw [rnd_mod_succ hj] at e1
      rw [rnd_mod_succ hi] at e2
      split_ifs at e1 e2 <;> omega
  · apply List.Nodup.of_map Prod.fst
    rw [List.map_fst_zip (by simp)]
    exact hx

theorem rnd_card_seqEdges {xs : List (Fin n)} (hx : xs.Nodup) (h3 : 3 ≤ xs.length) :
    (sequenceEdges xs).card = xs.length := by
  classical
  rw [rnd_seqEdges_eq, List.toFinset_card_of_nodup (rnd_EL_nodup hx h3)]
  simp [rnd_EL]


/-! ## Cycle sequences -/

theorem rnd_cycleSequence_iff (G : SimpleGraph (Fin n)) (k : ℕ) (xs : List (Fin n)) :
    cycleSequence G k xs ↔ xs.length = 2 * k ∧ xs.Nodup ∧ ∀ e ∈ sequenceEdges xs, e ∈ G.edgeSet := by
  unfold cycleSequence
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h e he
    obtain ⟨p, hp, rfl⟩ := (rnd_mem_seqEdges xs e).1 he
    exact h p hp
  · intro h p hp
    exact h _ ((rnd_mem_seqEdges xs _).2 ⟨p, hp, rfl⟩)

theorem rnd_cycleSequence_Dih (G : SimpleGraph (Fin n)) (k : ℕ) {xs ys : List (Fin n)}
    (h : rnd_Dih xs ys) (hx : cycleSequence G k xs) : cycleSequence G k ys := by
  rw [rnd_cycleSequence_iff] at hx ⊢
  refine ⟨(rnd_Dih_length h) ▸ hx.1, (rnd_Dih_nodup h).1 hx.2.1, ?_⟩
  rw [← rnd_seqEdges_Dih h]
  exact hx.2.2

theorem rnd_cycleSequence_adj (G : SimpleGraph (Fin n)) (k : ℕ) {xs : List (Fin n)}
    (hx : cycleSequence G k xs) (i : ℕ) (hi : i < xs.length) :
    G.Adj xs[i] (xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega))) :=
  hx.2.2 _ ((rnd_mem_zip_rot xs _).2 ⟨i, hi, rfl⟩)

theorem rnd_cycleSequence_of_adj (G : SimpleGraph (Fin n)) (k : ℕ) {xs : List (Fin n)}
    (hl : xs.length = 2 * k) (hn : xs.Nodup)
    (h : ∀ (i : ℕ) (hi : i < xs.length), G.Adj xs[i] (xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega)))) :
    cycleSequence G k xs := by
  refine ⟨hl, hn, fun p hp => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (rnd_mem_zip_rot xs p).1 hp
  exact h i hi

/-! ## Same edge set implies same dihedral orbit -/

theorem rnd_agree {xs ys : List (Fin n)} (hx : xs.Nodup) (hy : ys.Nodup)
    (hl : xs.length = ys.length) (he : sequenceEdges xs = sequenceEdges ys)
    (h2 : 2 ≤ xs.length)
    (h0 : xs[0]'(by omega) = ys[0]'(by omega)) (h1 : xs[1]'(by omega) = ys[1]'(by omega)) :
    xs = ys := by
  have key : ∀ i (hi : i < xs.length), xs[i] = ys[i]'(by omega) ∧
      (∀ hi' : i + 1 < xs.length, xs[i + 1] = ys[i + 1]'(by omega)) := by
    intro i
    induction i with
    | zero => intro hi; exact ⟨h0, fun _ => h1⟩
    | succ i ih =>
      intro hi
      obtain ⟨ihA, ihB⟩ := ih (by omega)
      refine ⟨ihB hi, fun hi2 => ?_⟩
      -- the edge {ys[i+1], ys[i+2]} is an edge of xs
      have hmem : s(ys[i + 1]'(by omega), ys[i + 2]'(by omega)) ∈ sequenceEdges xs := by
        rw [he, rnd_mem_seqEdges']
        refine ⟨i + 1, by omega, ?_⟩
        have : (i + 1 + 1) % ys.length = i + 2 := Nat.mod_eq_of_lt (by omega)
        simp only [this]
      obtain ⟨j, hj, hj'⟩ := (rnd_mem_seqEdges' xs _).1 hmem
      rw [← ihB hi] at hj'
      rcases Sym2.eq_iff.1 hj' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have := (hx.getElem_inj_iff).1 e1
        subst this
        rw [e2]
        have : (i + 1 + 1) % xs.length = i + 2 := Nat.mod_eq_of_lt (by omega)
        simp only [this]
      · exfalso
        have e3 := (hx.getElem_inj_iff).1 e1
        rw [rnd_mod_succ hj] at e3
        by_cases hh : j + 1 < xs.length
        · rw [if_pos hh] at e3
          have hji : j = i := by omega
          subst hji
          rw [ihA] at e2
          have := (hy.getElem_inj_iff).1 e2
          omega
        · rw [if_neg hh] at e3
          omega
  apply List.ext_getElem hl
  intro i hi _
  exact (key i hi).1

theorem rnd_Dih_of_seqEdges {xs ys : List (Fin n)} (hx : xs.Nodup) (hy : ys.Nodup)
    (hl : xs.length = ys.length) (h3 : 3 ≤ xs.length)
    (he : sequenceEdges xs = sequenceEdges ys) : rnd_Dih xs ys := by
  -- locate ys[0] in xs
  have hmem : s(ys[0]'(by omega), ys[(0 + 1) % ys.length]'(Nat.mod_lt _ (by omega))) ∈ sequenceEdges xs := by
    rw [he, rnd_mem_seqEdges']; exact ⟨0, by omega, rfl⟩
  have hy0 : ys[0]'(by omega) ∈ xs := by
    obtain ⟨j, hj, hj'⟩ := (rnd_mem_seqEdges' xs _).1 hmem
    rcases Sym2.eq_iff.1 hj' with ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [e1]; exact List.getElem_mem _
    · rw [e1]; exact List.getElem_mem _
  obtain ⟨j0, hj0, hj0'⟩ := List.getElem_of_mem hy0
  set x1 := xs.rotate j0 with hx1
  have hD1 : rnd_Dih xs x1 := rnd_Dih_rotate xs j0
  have hx1n : x1.Nodup := List.nodup_rotate.2 hx
  have hx1l : x1.length = xs.length := List.length_rotate _ _
  have hx10 : x1[0]'(by omega) = ys[0]'(by omega) := by
    rw [← hj0']; simp only [hx1, List.getElem_rotate, Nat.zero_add]
    congr 1; exact Nat.mod_eq_of_lt hj0
  have he1 : sequenceEdges x1 = sequenceEdges ys := by rw [hx1, rnd_seqEdges_rotate, he]
  have hmem1 : s(ys[0]'(by omega), ys[1]'(by omega)) ∈ sequenceEdges x1 := by
    rw [he1, rnd_mem_seqEdges']
    refine ⟨0, by omega, ?_⟩
    have : (0 + 1) % ys.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [this]
  obtain ⟨j, hj, hj'⟩ := (rnd_mem_seqEdges' x1 _).1 hmem1
  rw [← hx10] at hj'
  rcases Sym2.eq_iff.1 hj' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := (hx1n.getElem_inj_iff).1 e1
    subst this
    have : (0 + 1) % x1.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [this] at e2
    have := rnd_agree hx1n hy (by omega) he1 (by omega) hx10 e2.symm
    rw [← this]; exact hD1
  · have e3 := (hx1n.getElem_inj_iff).1 e1
    rw [rnd_mod_succ hj] at e3
    have hh : ¬ (j + 1 < x1.length) := by
      intro hh; rw [if_pos hh] at e3; omega
    have hj1 : j = x1.length - 1 := by omega
    subst hj1
    set x2 := x1.reverse.rotate (x1.length - 1) with hx2
    have hD2 : rnd_Dih xs x2 := rnd_Dih_trans hD1 (rnd_Dih_trans (rnd_Dih_reverse x1)
      (rnd_Dih_rotate _ _))
    have hx2n : x2.Nodup := List.nodup_rotate.2 (List.nodup_reverse.2 hx1n)
    have hx2l : x2.length = xs.length := by simp [hx2, hx1l]
    have he2 : sequenceEdges x2 = sequenceEdges ys := by
      rw [hx2, rnd_seqEdges_rotate, rnd_seqEdges_reverse, he1]
    have hx20 : x2[0]'(by omega) = ys[0]'(by omega) := by
      rw [← hx10]
      simp only [hx2, List.getElem_rotate, List.getElem_reverse, List.length_reverse]
      congr 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    have hx21 : x2[1]'(by omega) = ys[1]'(by omega) := by
      rw [e2]
      simp only [hx2, List.getElem_rotate, List.getElem_reverse, List.length_reverse]
      congr 1
      have : (1 + (x1.length - 1)) % x1.length = 0 := by
        rw [show 1 + (x1.length - 1) = x1.length by omega, Nat.mod_self]
      rw [this]; omega
    have := rnd_agree hx2n hy (by omega) he2 (by omega) hx20 hx21
    rw [← this]; exact hD2


/-! ## Walks -/

theorem rnd_walk_edges {G : SimpleGraph (Fin n)} {a b : Fin n} (p : G.Walk a b) :
    p.edges = (p.support.dropLast.zip p.support.tail).map fun x => s(x.1, x.2) := by
  rw [← SimpleGraph.Walk.map_fst_darts, ← SimpleGraph.Walk.map_snd_darts, List.zip_map',
    List.map_map]
  rfl

theorem rnd_walk_of_list (G : SimpleGraph (Fin n)) :
    ∀ (l : List (Fin n)) (a : Fin n), (∀ p ∈ (a :: l).zip l, G.Adj p.1 p.2) →
      ∃ b, ∃ w : G.Walk a b, w.support = a :: l := by
  intro l
  induction l with
  | nil => intro a _; exact ⟨a, SimpleGraph.Walk.nil, rfl⟩
  | cons b t ih =>
    intro a h
    have hab : G.Adj a b := h (a, b) (by simp)
    obtain ⟨c, w, hw⟩ := ih b (fun p hp => h p (by
      rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp))
    exact ⟨c, SimpleGraph.Walk.cons hab w, by rw [SimpleGraph.Walk.support_cons, hw]⟩

theorem rnd_seqEdges_mem_cycleEdgeSets (G : SimpleGraph (Fin n)) {xs : List (Fin n)}
    (hx : xs.Nodup) (h3 : 3 ≤ xs.length) (hE : ∀ e ∈ sequenceEdges xs, e ∈ G.edgeSet) :
    ((sequenceEdges xs : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ∈
      ForestBackdoorFPT.cycleEdgeSets G := by
  classical
  obtain ⟨a, t, rfl⟩ : ∃ a t, xs = a :: t := by
    cases xs with
    | nil => simp at h3
    | cons a t => exact ⟨a, t, rfl⟩
  have hrot : (a :: t).rotate 1 = t ++ [a] := by
    rw [List.rotate_cons_succ, List.rotate_zero]
  have hadj : ∀ p ∈ (a :: t).zip ((a :: t).rotate 1), G.Adj p.1 p.2 := fun p hp =>
    hE _ ((rnd_mem_seqEdges _ _).2 ⟨p, hp, rfl⟩)
  have hzip : (a :: (t ++ [a])).zip (t ++ [a]) = (a :: t).zip ((a :: t).rotate 1) := by
    rw [hrot]
    have : a :: (t ++ [a]) = (a :: t) ++ [a] := rfl
    rw [this, ← List.append_nil (t ++ [a]), List.zip_append (by simp), List.append_nil]
    simp
  obtain ⟨b, w, hw⟩ := rnd_walk_of_list G (t ++ [a]) a (by rw [hzip]; exact hadj)
  have hb : b = a := by
    have := SimpleGraph.Walk.getLast_support w
    simp only [hw] at this
    rw [← this]
    simp
  subst hb
  have hdl : w.support.dropLast = b :: t := by
    rw [hw]
    have : b :: (t ++ [b]) = (b :: t) ++ [b] := rfl
    rw [this, List.dropLast_concat]
  have htl : w.support.tail = (b :: t).rotate 1 := by rw [hw, hrot]; rfl
  have hed : w.edges = rnd_EL (b :: t) := by
    rw [rnd_walk_edges, hdl, htl]; rfl
  refine ⟨b, w, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def, hed]; exact rnd_EL_nodup hx h3
    · intro hn
      have := congrArg List.length hw
      rw [hn] at this
      simp at this
    · rw [htl]; exact List.nodup_rotate.2 hx
  · ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, hed, rnd_seqEdges_eq, List.mem_toFinset]

theorem rnd_cycle_to_list (G : SimpleGraph (Fin n)) {v : Fin n} (p : G.Walk v v) (hp : p.IsCycle) :
    ∃ xs : List (Fin n), xs.Nodup ∧ xs.length = p.length ∧
      ((sequenceEdges xs : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) = {e | e ∈ p.edges} ∧
      ∀ e ∈ sequenceEdges xs, e ∈ G.edgeSet := by
  classical
  have h3 := hp.three_le_length
  refine ⟨p.support.dropLast, hp.nodup_dropLast_support, ?_, ?_⟩
  · simp [SimpleGraph.Walk.length_support]
  have hne : p.support ≠ [] := by simp
  have hsupp : p.support = p.support.dropLast ++ [v] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [SimpleGraph.Walk.getLast_support]
  have hlen : p.support.dropLast.length = p.length := by
    simp [SimpleGraph.Walk.length_support]
  obtain ⟨a, r, hr⟩ : ∃ a r, p.support.dropLast = a :: r := by
    cases h : p.support.dropLast with
    | nil => rw [h] at hlen; simp at hlen; omega
    | cons a r => exact ⟨a, r, rfl⟩
  have hcons := SimpleGraph.Walk.cons_tail_support p
  rw [hr] at hsupp
  have htl : p.support.tail = p.support.dropLast.rotate 1 := by
    rw [hr, List.rotate_cons_succ, List.rotate_zero]
    have : a = v ∧ r ++ [v] = p.support.tail := by
      have h2 : a :: (r ++ [v]) = v :: p.support.tail := by rw [hcons, hsupp]; rfl
      exact ⟨List.head_eq_of_cons_eq h2, List.tail_eq_of_cons_eq h2⟩
    rw [this.1]; exact this.2.symm
  have hed : p.edges = rnd_EL p.support.dropLast := by
    rw [rnd_walk_edges, htl]; rfl
  have hset : ((sequenceEdges p.support.dropLast : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) =
      {e | e ∈ p.edges} := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, hed, rnd_seqEdges_eq, List.mem_toFinset]
  refine ⟨hset, fun e he => ?_⟩
  have : e ∈ p.edges := by
    have := (Set.ext_iff.1 hset e).1 (Finset.mem_coe.2 he)
    exact this
  exact SimpleGraph.Walk.edges_subset_edgeSet p this


/-! ## Cycle copies -/

theorem rnd_mem_cycleCopies (G : SimpleGraph (Fin n)) (k : ℕ) (E : Finset (Sym2 (Fin n))) :
    E ∈ cycleCopies G k ↔ E.card = 2 * k ∧
      (E : Set (Sym2 (Fin n))) ∈ ForestBackdoorFPT.cycleEdgeSets G := by
  classical
  unfold cycleCopies
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]

theorem rnd_seqEdges_mem_copies (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 2 ≤ k) {xs : List (Fin n)}
    (hx : cycleSequence G k xs) : sequenceEdges xs ∈ cycleCopies G k := by
  rw [rnd_cycleSequence_iff] at hx
  obtain ⟨hl, hn, hE⟩ := hx
  rw [rnd_mem_cycleCopies]
  exact ⟨by rw [rnd_card_seqEdges hn (by omega), hl],
    rnd_seqEdges_mem_cycleEdgeSets G hn (by omega) hE⟩

theorem rnd_copies_surj (G : SimpleGraph (Fin n)) {k : ℕ} {E : Finset (Sym2 (Fin n))}
    (hE : E ∈ cycleCopies G k) : ∃ xs, cycleSequence G k xs ∧ sequenceEdges xs = E := by
  rw [rnd_mem_cycleCopies] at hE
  obtain ⟨hc, v, p, hp, hpE⟩ := hE
  obtain ⟨xs, hn, hl, hset, hG⟩ := rnd_cycle_to_list G p hp
  have hseq : sequenceEdges xs = E := by
    rw [← Finset.coe_inj, hset, hpE]
  have h3 := hp.three_le_length
  refine ⟨xs, ?_, hseq⟩
  rw [rnd_cycleSequence_iff]
  refine ⟨?_, hn, hG⟩
  rw [← hc, ← hseq, rnd_card_seqEdges hn (by omega)]

theorem rnd_ne_nil_of_cs (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 1 ≤ k) {xs : List (Fin n)}
    (hx : cycleSequence G k xs) : xs ≠ [] := by
  intro h; have := hx.1; rw [h] at this; simp at this; omega

theorem rnd_cs_canonical (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 1 ≤ k) {xs : List (Fin n)}
    (hx : cycleSequence G k xs) :
    cycleSequence G k (canonical xs) ∧ canonical (canonical xs) = canonical xs ∧
      sequenceEdges (canonical xs) = sequenceEdges xs := by
  have hne := rnd_ne_nil_of_cs G hk hx
  have hD := (rnd_canonical_spec hne).1
  exact ⟨rnd_cycleSequence_Dih G k hD hx, rnd_canonical_idem hne, (rnd_seqEdges_Dih hD).symm⟩

theorem rnd_seqEdges_inj (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 2 ≤ k) {xs ys : List (Fin n)}
    (hx : cycleSequence G k xs) (hy : cycleSequence G k ys) (hcx : canonical xs = xs)
    (hcy : canonical ys = ys) (he : sequenceEdges xs = sequenceEdges ys) : xs = ys := by
  have hD := rnd_Dih_of_seqEdges hx.2.1 hy.2.1 (by rw [hx.1, hy.1]) (by rw [hx.1]; omega) he
  rw [← hcx, ← hcy]
  exact rnd_canonical_eq (rnd_ne_nil_of_cs G (by omega) hx) hD

end lists
end ECL


