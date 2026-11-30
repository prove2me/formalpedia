-- Prove2me | solution 1 for CountingLinExt33.partial_patterns
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T07:06:32.313115+00:00
-- url     : https://prove2.me/submissions/8fc77f93-b4b7-488c-948a-06e84b4ffb35

import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main
open CountingLinExt33

private noncomputable def firstPattern {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) (v : Fin n) : Option (Fin n) := by
  classical
  exact if h : v ∈ B ∧ (successors P B v).Nonempty then
    some (rank.symm (((successors P B v).image rank).min' (h.2.image rank)))
  else none

private theorem first_spec {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) {v : Fin n}
    (h : v ∈ B ∧ (successors P B v).Nonempty) :
    ∃ y ∈ successors P B v, firstPattern P B rank v = some y ∧
      ∀ z ∈ successors P B v, rank y ≤ rank z := by
  classical
  let S := successors P B v
  let x := (S.image rank).min' (h.2.image rank)
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image rank) (h.2.image rank))
  refine ⟨y, hy, ?_, fun z hz => ?_⟩
  · rw [firstPattern, dif_pos h, ← hyx, Equiv.symm_apply_apply]
  · rw [hyx]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem rank hz)

private theorem first_none {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) {v : Fin n}
    (h : v ∉ B ∨ ¬ (successors P B v).Nonempty) :
    firstPattern P B rank v = none := by
  classical
  rw [firstPattern, dif_neg]
  exact fun hv => h.elim (fun hb => hb hv.1) (fun hs => hs hv.2)

private theorem first_isPattern {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) : IsPattern P B (firstPattern P B rank) :=
  fun _ => ⟨fun h => let ⟨y, hy, heq, _⟩ := first_spec P B rank h; ⟨y, hy, heq⟩,
    first_none P B rank⟩

private theorem first_le {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) {v y z : Fin n}
    (hv : v ∈ B) (hy : firstPattern P B rank v = some y) (hz : z ∈ successors P B v) :
    rank y ≤ rank z := by
  obtain ⟨a, _, ha, hmin⟩ := first_spec P B rank ⟨hv, ⟨z, hz⟩⟩
  obtain rfl := Option.some.inj (hy.symm.trans ha)
  exact hmin z hz

private theorem path_lt {n k : ℕ} {r : Fin n → Fin n → Prop} (rank : Fin n ≃ Fin k)
    (hr : ∀ x y, r x y → rank x < rank y) {x y : Fin n} (h : Relation.TransGen r x y) :
    rank x < rank y := by
  induction h with
  | single h => exact hr _ _ h
  | tail _ h ih => exact ih.trans (hr _ _ h)

private theorem first_compatible {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k)
    (hp : ∀ x y, P.lt x y → rank x < rank y) : Compatible P B (firstPattern P B rank) := by
  refine ⟨first_isPattern P B rank, fun x h => (lt_irrefl (rank x)) (path_lt rank ?_ h)⟩
  intro a b hab
  rcases hab with hab | ⟨v, hv, ha, hb, hne⟩
  · exact hp _ _ hab
  · exact lt_of_le_of_ne (first_le P B rank hv ha hb) (fun he => hne (rank.injective he))

private theorem rank_order {α : Type} [PartialOrder α] [Fintype α] {k : ℕ}
    (hk : Fintype.card α = k) : ∃ rank : α ≃ Fin k,
    ∀ x y, x ≤ y → rank x ≤ rank y := by
  classical
  let : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension α) hk).symm
  let idEquiv : α ≃ LinearExtension α := Equiv.refl α
  let f := @toLinearExtension α ‹PartialOrder α›
  exact ⟨idEquiv.trans e.toEquiv, fun x y hxy => e.monotone (f.monotone' hxy)⟩

private theorem rank_relation {n : ℕ} (r : Fin n → Fin n → Prop)
    (h : ∀ x, ¬ Relation.TransGen r x x) :
    ∃ rank : Fin n ≃ Fin n, ∀ x y, r x y → rank x < rank y := by
  let Q := reachOrder r h
  obtain ⟨rank, hrank⟩ := @rank_order (Fin n) Q _ n (by simp)
  refine ⟨rank, fun x y hxy => Nat.lt_of_le_of_ne (hrank x y ?_) ?_⟩
  · exact Or.inr (Relation.TransGen.single hxy)
  · intro he
    exact h x (Relation.TransGen.single (rank.injective (Fin.ext he) ▸ hxy))

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (_hB : Antichain P B) (T : Finset (Fin n)) (hT : T ⊆ active P B) :
    (∀ g : Fin n → Option (Fin n), IsPartialPattern P B T g → AugAcyclic P B g →
        ∃ g' : Fin n → Option (Fin n), Compatible P B g' ∧ ∀ v ∈ T, g' v = g v) ∧
    Set.ncard {g : Fin n → Option (Fin n) | IsPartialPattern P B T g ∧ AugAcyclic P B g}
      ≤ numCompatible P B ∧
    1 ≤ numCompatible P B := by
  classical
  have extend (U : Finset (Fin n)) (hU : U ⊆ active P B)
      (g : Fin n → Option (Fin n)) (hg : IsPartialPattern P B U g) (ha : AugAcyclic P B g) :
      ∃ g' : Fin n → Option (Fin n), Compatible P B g' ∧ ∀ v ∈ U, g' v = g v := by
    obtain ⟨rank, hrank⟩ := rank_relation (augmented P B g) ha
    refine ⟨firstPattern P B rank, first_compatible P B rank (fun x y hxy => hrank x y (Or.inl hxy)), ?_⟩
    intro v hv
    have hvB : v ∈ B := (Finset.mem_filter.1 (hU hv)).1
    obtain ⟨y, hy, hgy⟩ := (hg v).1 hv
    obtain ⟨z, hz, heq, hmin⟩ := first_spec P B rank ⟨hvB, ⟨y, hy⟩⟩
    have hyz : y = z := by
      by_contra hne
      exact (Nat.not_lt_of_ge (hmin y hy)) (hrank y z (Or.inr ⟨v, hvB, hgy, hz, hne⟩))
    rw [heq, hgy, hyz]
  refine ⟨extend T hT, ?_, ?_⟩
  · change Nat.card {g : Fin n → Option (Fin n) // IsPartialPattern P B T g ∧ AugAcyclic P B g}
      ≤ numCompatible P B
    let f (g : {g : Fin n → Option (Fin n) // IsPartialPattern P B T g ∧ AugAcyclic P B g}) :
      {g : Fin n → Option (Fin n) // Compatible P B g} :=
        ⟨(extend T hT g.1 g.2.1 g.2.2).choose, (extend T hT g.1 g.2.1 g.2.2).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro g g' he
      apply Subtype.ext
      funext v
      by_cases hv : v ∈ T
      · exact ((extend T hT g.1 g.2.1 g.2.2).choose_spec.2 v hv).symm.trans
          ((congrArg (fun x => x.val v) he).trans
            ((extend T hT g'.1 g'.2.1 g'.2.2).choose_spec.2 v hv))
      · exact ((g.2.1 v).2 hv).trans (((g'.2.1 v).2 hv).symm)
    simpa [numCompatible, patternSum, Nat.card_eq_fintype_card] using
      (Nat.card_le_card_of_injective f hf)
  · have hempty : IsPartialPattern P B ∅ (fun _ => none) := by simp [IsPartialPattern]
    have hacyclic : AugAcyclic P B (fun _ => none) := by
      have aux {x y : Fin n} (h : Relation.TransGen (augmented P B (fun _ => none)) x y) :
          P.lt x y := by
        induction h with
        | single h => simpa [augmented] using h
        | tail _ h ih => exact @lt_trans _ P.toPreorder _ _ _ ih (by simpa [augmented] using h)
      exact fun x h => @lt_irrefl _ P.toPreorder x (aux h)
    obtain ⟨g, hg, _⟩ := extend ∅ (Finset.empty_subset _) _ hempty hacyclic
    let : Nonempty {g : Fin n → Option (Fin n) // Compatible P B g} := ⟨⟨g, hg⟩⟩
    simpa [numCompatible, patternSum] using
      (Nat.succ_le_of_lt (Fintype.card_pos (α := {g : Fin n → Option (Fin n) // Compatible P B g})))
