-- Prove2me | solution 1 for DerandLDT.corollary_6_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:40:25.703921+00:00
-- url     : https://prove2.me/submissions/19286b20-5015-4bc1-87e9-d4c8becadde3

import Definitions.hex_2b.hex_e7.Def_DerandLDT_localAgr

set_option autoImplicit false

universe u

namespace Sol
open Classical LineVsPoint DerandLDT

variable {F : Type u} [Field F] [Fintype F]

lemma line_param (L : Line F 2) :
    ∃ (b v : Fin 2 → F), v ≠ 0 ∧ L.carrier = Set.range (fun t : F => b + t • v) := by
  obtain ⟨b, v, hv, hc⟩ := L.isFlat
  refine ⟨b, v 0, hv.ne_zero 0, ?_⟩
  rw [hc]; ext x; constructor
  · rintro ⟨t, rfl⟩; exact ⟨t 0, by simp⟩
  · rintro ⟨t, rfl⟩; exact ⟨fun _ => t, by simp⟩

lemma vspan_range (b v : Fin 2 → F) :
    vectorSpan F (Set.range (fun t : F => b + t • v)) = Submodule.span F {v} := by
  apply le_antisymm
  · rw [vectorSpan_def]; apply Submodule.span_le.2
    rintro _ ⟨_, ⟨t, rfl⟩, _, ⟨s, rfl⟩, rfl⟩
    have : (b + t • v) -ᵥ (b + s • v) = (t - s) • v := by simp [sub_smul]
    simp only [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · rw [Submodule.span_singleton_le_iff_mem]
    have h := vsub_mem_vectorSpan F (s := Set.range (fun t : F => b + t • v)) ⟨1, rfl⟩ ⟨0, rfl⟩
    simpa using h

lemma carrier_eq (L : Line F 2) (a : Fin 2 → F) (ha : a ∈ L.carrier) :
    L.carrier = {x | x - a ∈ vectorSpan F L.carrier} := by
  obtain ⟨b, v, hv, hc⟩ := line_param L
  rw [hc] at ha ⊢
  obtain ⟨t0, rfl⟩ := ha
  rw [vspan_range]; ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t - t0, by simp [sub_smul]⟩
  · rintro ⟨s, hs⟩; exact ⟨s + t0, by rw [add_smul, hs]; abel⟩

lemma line_card (L : Line F 2) :
    (Finset.univ.filter fun x : Fin 2 → F => x ∈ L.carrier).card = Fintype.card F := by
  obtain ⟨b, v, hv, hc⟩ := line_param L
  have hinj : Function.Injective (fun t : F => b + t • v) := by
    intro s t h
    simp only [add_right_inj] at h
    exact smul_left_injective F hv h
  have : (Finset.univ.filter fun x : Fin 2 → F => x ∈ L.carrier)
      = Finset.univ.image (fun t : F => b + t • v) := by
    ext x; simp [hc]
  rw [this, Finset.card_image_of_injective _ hinj, Finset.card_univ]

lemma exists_line (a : Fin 2 → F) (Δ : Submodule F (Fin 2 → F)) (hΔ : Module.finrank F Δ = 1) :
    ∃ L : Line F 2, a ∈ L.carrier ∧ vectorSpan F L.carrier = Δ := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 hΔ
  have hv0' : (v : Fin 2 → F) ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hspan : Submodule.span F {(v : Fin 2 → F)} = Δ := by
    ext x; rw [Submodule.mem_span_singleton]; constructor
    · rintro ⟨c, rfl⟩; exact Δ.smul_mem c v.2
    · intro hx; obtain ⟨c, hc⟩ := hv ⟨x, hx⟩
      exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  refine ⟨⟨Set.range (fun t : F => a + t • (v : Fin 2 → F)), a, fun _ => v, ?_, ?_⟩, ?_, ?_⟩
  · exact linearIndependent_unique_iff.2 hv0'
  · ext x; constructor
    · rintro ⟨t, rfl⟩; exact ⟨fun _ => t, by simp⟩
    · rintro ⟨t, rfl⟩; exact ⟨t 0, by simp⟩
  · exact ⟨0, by simp⟩
  · show vectorSpan F (Set.range (fun t : F => a + t • (v : Fin 2 → F))) = Δ
    rw [vspan_range, hspan]

lemma card_pairs {α β : Type*} [Fintype α] [Fintype β] (s : Finset β) (R : α → β → Prop) :
    ((Finset.univ.filter fun p : α × β => p.2 ∈ s ∧ R p.1 p.2).card : ℝ)
      = ∑ a : α, ∑ b ∈ s, if R a b then (1:ℝ) else 0 := by
  rw [← Finset.sum_boole, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_and]
  rw [← Finset.sum_filter]
  congr 1; ext b; simp

/-- edge count -/
noncomputable def E (k : ℕ) (f : (Fin 2 → F) → F) (P : LineTable F 2 k)
    (P' : Finset (Fin 2 → F)) (L' : Finset (Line F 2)) : ℝ :=
  ∑ a ∈ P', ∑ L ∈ L', if Accepted f P a L then (1:ℝ) else 0

lemma degP_le (k : ℕ) (f : (Fin 2 → F) → F) (P : LineTable F 2 k)
    (U : Finset (Submodule F (Fin 2 → F))) (L' : Finset (Line F 2)) (hL : L' ⊆ linesAlong U)
    (a : Fin 2 → F) :
    (L'.filter fun L => Accepted f P a L).card ≤ U.card := by
  apply Finset.card_le_card_of_injOn (fun L => vectorSpan F L.carrier)
  · intro L hLm
    have h1 := hL (Finset.mem_filter.1 hLm).1
    exact (Finset.mem_filter.1 h1).2
  · intro L1 h1 L2 h2 h
    have a1 := (Finset.mem_filter.1 h1).2.1
    have a2 := (Finset.mem_filter.1 h2).2.1
    apply AffFlat.ext
    rw [carrier_eq L1 a a1, carrier_eq L2 a a2]
    simp only at h
    rw [h]

lemma degL_le (k : ℕ) (f : (Fin 2 → F) → F) (P : LineTable F 2 k)
    (P' : Finset (Fin 2 → F)) (L : Line F 2) :
    (P'.filter fun a => Accepted f P a L).card ≤ Fintype.card F := by
  rw [← line_card L]
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2.1⟩

theorem main (k : ℕ)
    (U : Finset (Submodule F (Fin 2 → F))) (hU : ∀ u ∈ U, Module.finrank F u = 1)
    (f : (Fin 2 → F) → F) (P : LineVsPoint.LineTable F 2 k) (ε : ℝ) (hε : 0 < ε)
    (hagr : ε ≤ localAgr f P U) :
    ∃ (P' : Finset (Fin 2 → F)) (L' : Finset (LineVsPoint.Line F 2)), L' ⊆ linesAlong U ∧
      4 * ε / 5 * (Fintype.card F : ℝ) ^ 2 ≤ P'.card ∧
      4 * ε / 5 * ((Fintype.card F : ℝ) * U.card) ≤ L'.card ∧
      (∀ a ∈ P', ε * U.card / 10 ≤
        ((L'.filter fun L => LineVsPoint.Accepted f P a L).card : ℝ)) ∧
      (∀ L ∈ L', ε * Fintype.card F / 10 ≤
        ((P'.filter fun a => LineVsPoint.Accepted f P a L).card : ℝ)) := by
  have hq : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  -- total counts
  have hE : ((Finset.univ.filter fun xL : (Fin 2 → F) × Line F 2 =>
      xL.2 ∈ linesAlong U ∧ Accepted f P xL.1 xL.2).card : ℝ) = E k f P Finset.univ (linesAlong U) :=
    card_pairs _ _
  have hS1 : ((Finset.univ.filter fun xL : (Fin 2 → F) × Line F 2 =>
      xL.2 ∈ linesAlong U ∧ xL.1 ∈ xL.2.carrier).card : ℝ)
      = (Fintype.card F : ℝ) * (linesAlong U).card := by
    rw [card_pairs (linesAlong U) (fun (x : Fin 2 → F) (L : Line F 2) => x ∈ L.carrier),
      Finset.sum_comm]
    have : ∀ L ∈ linesAlong U, (∑ a : Fin 2 → F, if a ∈ L.carrier then (1:ℝ) else 0)
        = Fintype.card F := by
      intro L _; rw [Finset.sum_boole, line_card]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS2 : (Fintype.card F : ℝ) ^ 2 * U.card ≤
      ((Finset.univ.filter fun xL : (Fin 2 → F) × Line F 2 =>
      xL.2 ∈ linesAlong U ∧ xL.1 ∈ xL.2.carrier).card : ℝ) := by
    rw [card_pairs (linesAlong U) (fun (x : Fin 2 → F) (L : Line F 2) => x ∈ L.carrier)]
    have : ∀ a ∈ (Finset.univ : Finset (Fin 2 → F)), (U.card : ℝ) ≤
        ∑ L ∈ linesAlong U, if a ∈ L.carrier then (1:ℝ) else 0 := by
      intro a _
      rw [Finset.sum_boole]
      have : U.card ≤ ((linesAlong U).filter fun L => a ∈ L.carrier).card := by
        apply Finset.card_le_card_of_surjOn (fun L => vectorSpan F L.carrier)
        intro Δ hΔ
        obtain ⟨L, haL, hL⟩ := exists_line a Δ (hU Δ hΔ)
        refine ⟨L, ?_, hL⟩
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        refine ⟨?_, haL⟩
        unfold linesAlong
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hL]; exact hΔ⟩
      exact_mod_cast this
    refine le_trans ?_ (Finset.sum_le_sum this)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast; exact le_refl _
  set Es : ℝ := ((Finset.univ.filter fun xL : (Fin 2 → F) × Line F 2 =>
      xL.2 ∈ linesAlong U ∧ xL.1 ∈ xL.2.carrier).card : ℝ) with hEs
  have hEs_pos : 0 < Es := by
    rcases (Nat.cast_nonneg _ : (0:ℝ) ≤ Es).eq_or_lt with h | h
    · exfalso
      unfold localAgr at hagr
      rw [← h, div_zero] at hagr
      linarith
    · exact h
  have hEtot : ε * Es ≤ E k f P Finset.univ (linesAlong U) := by
    unfold localAgr at hagr
    rw [hE] at hagr
    exact (le_div_iff₀ hEs_pos).1 hagr
  -- maximizer
  let Φ : Finset (Fin 2 → F) × Finset (Line F 2) → ℝ := fun pl =>
    E k f P pl.1 pl.2 - ε * U.card / 10 * pl.1.card - ε * Fintype.card F / 10 * pl.2.card
  obtain ⟨⟨P', L'⟩, hmem, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Fin 2 → F)).powerset ×ˢ (linesAlong U).powerset) Φ
    ⟨(Finset.univ, linesAlong U), by simp⟩
  have hL' : L' ⊆ linesAlong U := by
    have := (Finset.mem_product.1 hmem).2
    exact Finset.mem_powerset.1 this
  have hdegP : ∀ a ∈ P', ε * U.card / 10 ≤
        ((L'.filter fun L => LineVsPoint.Accepted f P a L).card : ℝ) := by
    intro a ha
    by_contra hlt
    push Not at hlt
    have h1 := hmax (P'.erase a, L') (by
      rw [Finset.mem_product]; exact ⟨by simp, Finset.mem_powerset.2 hL'⟩)
    have h2 : E k f P P' L' = ((L'.filter fun L => Accepted f P a L).card : ℝ)
        + E k f P (P'.erase a) L' := by
      unfold E
      rw [← Finset.add_sum_erase _ _ ha, Finset.sum_boole]
    have h3 : ((P'.erase a).card : ℝ) + 1 = P'.card := by
      exact_mod_cast Finset.card_erase_add_one ha
    simp only [Φ] at h1
    nlinarith
  have hdegL : ∀ L ∈ L', ε * Fintype.card F / 10 ≤
        ((P'.filter fun a => LineVsPoint.Accepted f P a L).card : ℝ) := by
    intro L hL
    by_contra hlt
    push Not at hlt
    have h1 := hmax (P', L'.erase L) (by
      rw [Finset.mem_product]
      exact ⟨by simp, Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hL')⟩)
    have h2 : E k f P P' L' = ((P'.filter fun a => Accepted f P a L).card : ℝ)
        + E k f P P' (L'.erase L) := by
      unfold E
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hL, Finset.sum_boole,
        Finset.sum_comm (s := L'.erase L)]
    have h3 : ((L'.erase L).card : ℝ) + 1 = L'.card := by
      exact_mod_cast Finset.card_erase_add_one hL
    simp only [Φ] at h1
    nlinarith
  -- upper bounds on the edge count
  have hup1 : E k f P P' L' ≤ P'.card * U.card := by
    unfold E
    calc _ ≤ ∑ a ∈ P', (U.card : ℝ) := by
          apply Finset.sum_le_sum; intro a _
          rw [Finset.sum_boole]; exact_mod_cast degP_le k f P U L' hL' a
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hup2 : E k f P P' L' ≤ L'.card * Fintype.card F := by
    unfold E
    rw [Finset.sum_comm]
    calc _ ≤ ∑ L ∈ L', (Fintype.card F : ℝ) := by
          apply Finset.sum_le_sum; intro L _
          rw [Finset.sum_boole]; exact_mod_cast degL_le k f P P' L
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h0 := hmax (Finset.univ, linesAlong U) (by simp)
  simp only [Φ] at h0
  have hcu : ((Finset.univ : Finset (Fin 2 → F)).card : ℝ) = (Fintype.card F : ℝ) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [hcu] at h0
  have hP0 : (0:ℝ) ≤ P'.card := Nat.cast_nonneg _
  have hL0 : (0:ℝ) ≤ L'.card := Nat.cast_nonneg _
  have hr0 : (0:ℝ) ≤ U.card := Nat.cast_nonneg _
  -- key lower bound
  have hkey : 4 * ε / 5 * ((Fintype.card F : ℝ) ^ 2 * U.card) ≤ E k f P P' L' := by
    have e1 : 0 ≤ ε * (Es - (Fintype.card F : ℝ) ^ 2 * U.card) :=
      mul_nonneg hε.le (sub_nonneg.2 hS2)
    have e2 : 0 ≤ ε * U.card / 10 * (P'.card : ℝ) := by positivity
    have e3 : 0 ≤ ε * Fintype.card F / 10 * (L'.card : ℝ) := by positivity
    have e4 : ε * Fintype.card F / 10 * ((linesAlong U).card : ℝ) = ε * Es / 10 := by
      rw [hS1]; ring
    nlinarith
  have hr : (0:ℝ) < U.card := by
    rcases hr0.eq_or_lt with h | h
    · exfalso
      have : Es ≤ 0 := by
        have hN : ((linesAlong U).card : ℝ) ≤ 0 := by
          have hU0 : U = ∅ := by
            have : U.card = 0 := by exact_mod_cast h.symm
            exact Finset.card_eq_zero.1 this
          simp [linesAlong, hU0]
        rw [hS1]; nlinarith
      linarith
    · exact h
  refine ⟨P', L', hL', ?_, ?_, hdegP, hdegL⟩
  · have : 4 * ε / 5 * (Fintype.card F : ℝ) ^ 2 * U.card ≤ P'.card * U.card := by nlinarith
    exact le_of_mul_le_mul_right this hr
  · have : 4 * ε / 5 * ((Fintype.card F : ℝ) * U.card) * Fintype.card F
        ≤ L'.card * Fintype.card F := by nlinarith
    exact le_of_mul_le_mul_right this hq

end Sol

open Classical DerandLDT in
theorem solution (F : Type u) [Field F] [Fintype F] (k : ℕ)
    (U : Finset (Submodule F (Fin 2 → F))) (hU : ∀ u ∈ U, Module.finrank F u = 1)
    (f : (Fin 2 → F) → F) (P : LineVsPoint.LineTable F 2 k) (ε : ℝ) (hε : 0 < ε)
    (hagr : ε ≤ localAgr f P U) :
    ∃ (P' : Finset (Fin 2 → F)) (L' : Finset (LineVsPoint.Line F 2)), L' ⊆ linesAlong U ∧
      4 * ε / 5 * (Fintype.card F : ℝ) ^ 2 ≤ P'.card ∧
      4 * ε / 5 * ((Fintype.card F : ℝ) * U.card) ≤ L'.card ∧
      (∀ a ∈ P', ε * U.card / 10 ≤
        ((L'.filter fun L => LineVsPoint.Accepted f P a L).card : ℝ)) ∧
      (∀ L ∈ L', ε * Fintype.card F / 10 ≤
        ((P'.filter fun a => LineVsPoint.Accepted f P a L).card : ℝ)) := by
  exact Sol.main k U hU f P ε hε hagr
