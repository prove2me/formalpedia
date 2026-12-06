-- Prove2me | solution 1 for DataValidation.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T20:36:57.008916+00:00
-- url     : https://prove2.me/submissions/344cefc4-e4b7-486e-ba7d-a16d2b64547f

import Definitions.hex_a0.hex_a9.Def_DataValidation_Obtainable

set_option autoImplicit false

open DataValidation

namespace DVLemma9

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

theorem hasPath_mono {E F : Finset (V × V)} (hEF : E ⊆ F) {u v : V} (h : HasPath E u v) :
    HasPath F u v := by
  induction h with
  | single hab => exact Relation.TransGen.single (hEF hab)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (hEF hbc)

/-- Membership in the transitive reduction, unfolded. -/
theorem mem_transReduction {E : Finset (V × V)} {e : V × V} :
    e ∈ transReduction E ↔ e ∈ E ∧ ¬ HasPath (E.erase e) e.1 e.2 := by
  classical
  unfold transReduction
  rw [Finset.mem_filter]

/-- A path in `G.erase e`, where `G ⊆ (E \ R) ∪ S`, either stays in `E \ R` or passes through an
edge `(a, b) ∈ S` other than `e`. -/
theorem path_split (E R S : Finset (V × V)) (e : V × V) (hS : S ⊆ E)
    (G : Finset (V × V)) (hG : ∀ x ∈ G, x ∈ E \ R ∨ x ∈ S) {u v : V}
    (h : HasPath (G.erase e) u v) :
    HasPath (E \ R) u v ∨
      ∃ a b : V, (a, b) ∈ S ∧ (a, b) ≠ e ∧
        Relation.ReflTransGen (fun x y => (x, y) ∈ E) u a ∧
        Relation.ReflTransGen (fun x y => (x, y) ∈ E) b v := by
  induction h with
  | @single b hab =>
    rw [Finset.mem_erase] at hab
    rcases hG _ hab.2 with h1 | h1
    · exact Or.inl (Relation.TransGen.single h1)
    · exact Or.inr ⟨u, b, h1, hab.1, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    rw [Finset.mem_erase] at hbc
    rcases ih with ih | ⟨a, b', hS', hne, h1, h2⟩
    · rcases hG _ hbc.2 with h1 | h1
      · exact Or.inl (Relation.TransGen.tail ih h1)
      · refine Or.inr ⟨b, c, h1, hbc.1, ?_, Relation.ReflTransGen.refl⟩
        exact Relation.TransGen.to_reflTransGen (hasPath_mono Finset.sdiff_subset ih)
    · have hbcE : (b, c) ∈ E := by
        rcases hG _ hbc.2 with h3 | h3
        · exact (Finset.mem_sdiff.1 h3).1
        · exact hS h3
      exact Or.inr ⟨a, b', hS', hne, h1, Relation.ReflTransGen.tail h2 hbcE⟩

/-- The vertices of `E`. -/
def verts (E : Finset (V × V)) : Finset V := E.image Prod.fst ∪ E.image Prod.snd

/-- The vertices lying between `e.1` and `e.2`. -/
noncomputable def between (E : Finset (V × V)) (e : V × V) : Finset V := by
  classical
  exact (verts E).filter fun w =>
    Relation.ReflTransGen (fun x y => (x, y) ∈ E) e.1 w ∧
      Relation.ReflTransGen (fun x y => (x, y) ∈ E) w e.2

theorem rtg_cycle {E : Finset (V × V)} (hE : IsAcyclic E) {a u : V}
    (h1 : Relation.ReflTransGen (fun x y => (x, y) ∈ E) u a)
    (h2 : Relation.ReflTransGen (fun x y => (x, y) ∈ E) a u) : a = u := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with h | h
  · exact h
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 h2 with h' | h'
    · exact h'.symm
    · exfalso
      exact hE u (Relation.TransGen.trans h h')

/-- The key step: some edge of a nonempty `S ⊆ R` lies in the transitive reduction of
`(E \ R) ∪ S`, represented as `E \ (R \ S)`. -/
theorem exists_reducible (E R S : Finset (V × V)) (hE : IsAcyclic E) (hR : R ⊆ E) (hSR : S ⊆ R)
    (hpath : ∀ e ∈ R, ¬ HasPath (E \ R) e.1 e.2) (hne : S.Nonempty) :
    ∃ e ∈ S, e ∈ transReduction (E \ (R \ S)) := by
  classical
  obtain ⟨e, heS, hmin⟩ := S.exists_min_image (fun e => (between E e).card) hne
  refine ⟨e, heS, ?_⟩
  have hSE : S ⊆ E := hSR.trans hR
  rw [mem_transReduction]
  refine ⟨?_, ?_⟩
  · rw [Finset.mem_sdiff]
    refine ⟨hSE heS, fun h => (Finset.mem_sdiff.1 h).2 heS⟩
  · intro hp
    have hG : ∀ x ∈ E \ (R \ S), x ∈ E \ R ∨ x ∈ S := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      by_cases hxR : x ∈ R
      · right
        by_contra hxS
        exact hx.2 (Finset.mem_sdiff.2 ⟨hxR, hxS⟩)
      · left
        exact Finset.mem_sdiff.2 ⟨hx.1, hxR⟩
    rcases path_split E R S e hSE _ hG hp with h | ⟨a, b, habS, habne, hua, hbv⟩
    · exact hpath e (hSR heS) h
    · -- `(a, b)` has a strictly smaller set of in-between vertices.
      have heE : e ∈ E := hSE heS
      have habE : (a, b) ∈ E := hSE habS
      have huv : Relation.ReflTransGen (fun x y => (x, y) ∈ E) e.1 e.2 :=
        Relation.ReflTransGen.single (by simpa using heE)
      have hsub : between E (a, b) ⊆ between E e := by
        intro w hw
        unfold between at hw ⊢
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, hua.trans hw.2.1, hw.2.2.trans hbv⟩
      have hlt : (between E (a, b)).card < (between E e).card := by
        apply Finset.card_lt_card
        refine ⟨hsub, ?_⟩
        intro hsup
        by_cases hau : a = e.1
        · have hbv' : b ≠ e.2 := by
            intro hb; apply habne; rw [hau, hb]
          have hvmem : e.2 ∈ between E e := by
            unfold between
            rw [Finset.mem_filter]
            refine ⟨?_, huv, Relation.ReflTransGen.refl⟩
            unfold verts
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ heE)
          have := hsup hvmem
          unfold between at this
          rw [Finset.mem_filter] at this
          exact hbv' (rtg_cycle hE this.2.2 hbv)
        · have humem : e.1 ∈ between E e := by
            unfold between
            rw [Finset.mem_filter]
            refine ⟨?_, Relation.ReflTransGen.refl, huv⟩
            unfold verts
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ heE)
          have := hsup humem
          unfold between at this
          rw [Finset.mem_filter] at this
          exact hau (rtg_cycle hE hua this.2.1)
      exact absurd (hmin (a, b) habS) (not_le.2 hlt)

/-- Construction of the order, by induction on the number of edges left to remove. -/
theorem build (E R : Finset (V × V)) (hE : IsAcyclic E) (hR : R ⊆ E)
    (hpath : ∀ e ∈ R, ¬ HasPath (E \ R) e.1 e.2) :
    ∀ (k : ℕ) (S : Finset (V × V)), S.card = k → S ⊆ R →
      ∃ l : List (V × V), l.Nodup ∧ l.toFinset = S ∧
        ∀ (i : ℕ) (hi : i < l.length),
          l[i] ∈ transReduction ((E \ (R \ S)) \ (l.take i).toFinset) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS _
    refine ⟨[], List.nodup_nil, ?_, fun i hi => absurd hi (by simp)⟩
    rw [Finset.card_eq_zero] at hS
    simp [hS]
  | succ k ih =>
    intro S hS hSR
    have hne : S.Nonempty := by
      rw [← Finset.card_pos, hS]; exact Nat.succ_pos k
    obtain ⟨e, heS, hered⟩ := exists_reducible E R S hE hR hSR hpath hne
    obtain ⟨l, hnd, hto, hl⟩ := ih (S.erase e) (by rw [Finset.card_erase_of_mem heS, hS]; rfl)
      ((Finset.erase_subset e S).trans hSR)
    refine ⟨e :: l, ?_, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨?_, hnd⟩
      intro hel
      have : e ∈ l.toFinset := List.mem_toFinset.2 hel
      rw [hto] at this
      simp at this
    · rw [List.toFinset_cons, hto, Finset.insert_erase heS]
    · intro i hi
      cases i with
      | zero =>
        simpa using hered
      | succ i =>
        have hi' : i < l.length := by simpa using hi
        have := hl i hi'
        have heq : (E \ (R \ S)) \ ((e :: l).take (i + 1)).toFinset =
            (E \ (R \ S.erase e)) \ (l.take i).toFinset := by
          ext x
          simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hxE, hxRS⟩, hx⟩
            refine ⟨⟨hxE, ?_⟩, fun h => hx (Or.inr h)⟩
            rintro ⟨hxR, hxS⟩
            apply hxRS
            refine ⟨hxR, fun hxS' => hxS ⟨fun hxe => hx (Or.inl hxe), hxS'⟩⟩
          · rintro ⟨⟨hxE, hxRS⟩, hx⟩
            have hxe : x ≠ e := by
              intro hxe
              apply hxRS
              refine ⟨hSR (hxe ▸ heS), ?_⟩
              rintro ⟨hne', _⟩
              exact hne' hxe
            refine ⟨⟨hxE, ?_⟩, ?_⟩
            · rintro ⟨hxR, hxS⟩
              exact hxRS ⟨hxR, fun h => hxS h.2⟩
            · rintro (h | h)
              · exact hxe h
              · exact hx h
        rw [heq]
        simpa using this

end DVLemma9

open DVLemma9 in
theorem solution {V : Type*} [DecidableEq V] (E R : Finset (V × V)) (hE : IsAcyclic E)
    (hR : R ⊆ E) : Obtainable E R ↔ ∀ e ∈ R, ¬ HasPath (E \ R) e.1 e.2 := by
  constructor
  · rintro ⟨l, hnd, hto, hl⟩ e heR hp
    have hel : e ∈ l := by rw [← List.mem_toFinset, hto]; exact heR
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hel
    have := (mem_transReduction.1 (hl i hi)).2
    apply this
    refine hasPath_mono ?_ hp
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_erase, Finset.mem_sdiff]
    refine ⟨fun h => hx.2 (h ▸ heR), hx.1, ?_⟩
    intro hxt
    apply hx.2
    rw [← hto]
    exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hxt))
  · intro h
    obtain ⟨l, hnd, hto, hl⟩ := build E R hE hR h R.card R rfl (subset_refl R)
    refine ⟨l, hnd, hto, ?_⟩
    intro i hi
    have := hl i hi
    simpa using this
