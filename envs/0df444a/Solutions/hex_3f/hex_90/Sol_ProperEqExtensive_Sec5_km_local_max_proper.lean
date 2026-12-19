-- Prove2me | solution 1 for ProperEqExtensive.Sec5.km_local_max_proper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:19:54.401635+00:00
-- url     : https://prove2.me/submissions/afeeec5f-666e-469e-a79f-30453d66b690

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Theorems.hex_0c.hex_bb.Thm_ProperEqExtensive_Sec5_km_potential_increase

namespace ProperEqExtensive.KML

open ProperEqExtensive Classical

/-- A ranking consistent with any utility vector exists (sort by decreasing utility). -/
lemma exists_consistent {α : Type} [Fintype α] (u : α → ℝ) :
    ∃ ρ : α ≃ Fin (Fintype.card α), ∀ a b, u b < u a → ρ a < ρ b := by
  let e := Fintype.equivFin α
  let f : Fin (Fintype.card α) → ℝ := fun k => - u (e.symm k)
  let σ := Tuple.sort f
  refine ⟨e.trans σ.symm, fun a b hab => ?_⟩
  have hm := Tuple.monotone_sort f
  by_contra hn
  push_neg at hn
  have h1 : f (σ (σ.symm (e b))) ≤ f (σ (σ.symm (e a))) := hm hn
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  simp only [f, Equiv.symm_apply_apply] at h1
  linarith

theorem main {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ r : ∀ i, S i ≃ Fin (Fintype.card (S i)),
      (∀ i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s) →
      G.IsEpsProperEq ε (fun j (a : S j) => ε ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ))) ∧
    ∃ r : ∀ i, S i ≃ Fin (Fintype.card (S i)),
      ∀ i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s := by
  set P : (∀ i, S i ≃ Fin (Fintype.card (S i))) → ∀ j, S j → ℝ := fun r j a =>
    ε ^ (r j a : ℕ) / ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ) with hP
  set Φb : (∀ j, S j → ℝ) → ℝ := fun σ => ∑ s, (∏ j, σ j (s j)) * Φ s with hΦb
  have hupd : ∀ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) i (ρ : S i ≃ Fin (Fintype.card (S i))),
      Function.update (P r) i (fun a => ε ^ (ρ a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) =
        P (Function.update r i ρ) := by
    intro r i ρ
    funext j a
    by_cases h : j = i
    · subst h; simp [hP]
    · simp [hP, Function.update_of_ne h]
  have hself : ∀ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) i,
      Function.update (P r) i (fun a => ε ^ (r i a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) =
        P r := fun r i => Function.update_eq_self i (P r)
  refine ⟨fun r hloc i => ?_, ?_⟩
  · obtain ⟨ρ, hρ⟩ := exists_consistent (fun a => G.devUtil i a (P r))
    have hcons : ∀ a b, G.devUtil i b (P r) < G.devUtil i a (P r) → r i a < r i b := by
      intro a b h
      by_contra hn
      push_neg at hn
      have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ h
      have hlt : r i b < r i a := lt_of_le_of_ne hn (fun he => hne ((r i).injective he.symm))
      have hstr := (ProperEqExtensive.Sec5.km_potential_increase G Φ hpot (P r) i ρ (r i) ε hε0 hε1
        hρ).2.2 ⟨a, b, h, hlt⟩
      rw [hself, hupd] at hstr
      have := hloc i ρ
      exact absurd hstr (not_lt.2 this)
    have h1 := (ProperEqExtensive.Sec5.km_potential_increase G Φ hpot (P r) i (r i) (r i) ε hε0 hε1
      hcons).1
    rw [hself] at h1
    exact h1
  · haveI : Nonempty (∀ i, S i ≃ Fin (Fintype.card (S i))) := ⟨fun i => Fintype.equivFin (S i)⟩
    obtain ⟨r, hr⟩ := Finite.exists_max (fun r : ∀ i, S i ≃ Fin (Fintype.card (S i)) => Φb (P r))
    exact ⟨r, fun i r' => hr (Function.update r i r')⟩

end ProperEqExtensive.KML

open ProperEqExtensive Classical in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ r : ∀ i, S i ≃ Fin (Fintype.card (S i)),
      (∀ i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s) →
      G.IsEpsProperEq ε (fun j (a : S j) => ε ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ))) ∧
    ∃ r : ∀ i, S i ≃ Fin (Fintype.card (S i)),
      ∀ i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s :=
  ProperEqExtensive.KML.main G Φ hpot ε hε0 hε1
