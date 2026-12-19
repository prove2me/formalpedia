-- Prove2me | solution 1 for ProperEqExtensive.Sec5.km_potential_increase
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:04:30.262424+00:00
-- url     : https://prove2.me/submissions/f73dbe52-c440-4177-921e-f10c591fd018

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Theorems.hex_71.hex_69.Thm_ProperEqExtensive_Sec5_km_rearrangement

namespace ProperEqExtensive.KMP

open ProperEqExtensive Classical

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]

lemma prod_update (π : ∀ i, S i → ℝ) (i : ι) (q : S i → ℝ) (s : ∀ j, S j) :
    ∏ j, Function.update π i q j (s j) = q (s i) * ∏ j ∈ Finset.univ.erase i, π j (s j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Linearity of the expectation in player `i`'s own strategy. -/
lemma lin (π : ∀ i, S i → ℝ) (i : ι) (p : S i → ℝ) (f : (∀ j, S j) → ℝ) :
    ∑ s, (∏ j, Function.update π i p j (s j)) * f s =
      ∑ a, p a * ∑ s, (∏ j, Function.update π i (pureMixed a) j (s j)) * f s := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [prod_update, pureMixed]
  rw [Finset.sum_eq_single (s i)]
  · simp; ring
  · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
  · simp

/-- The involution swapping the values `a`, `b` of coordinate `i`. -/
noncomputable def swapAt (i : ι) (a b : S i) (s : ∀ j, S j) : ∀ j, S j :=
  Function.update s i (Equiv.swap a b (s i))

lemma swapAt_invol (i : ι) (a b : S i) : Function.Involutive (swapAt (S := S) i a b) := by
  intro s; funext j
  by_cases h : j = i
  · subst h; simp [swapAt]
  · simp [swapAt, Function.update_of_ne h]

/-- A coordinate-`i`-invariant function has the same expectation against every pure `a`. -/
lemma dev_const (π : ∀ i, S i → ℝ) (i : ι) (g : (∀ j, S j) → ℝ)
    (hg : ∀ s c, g (Function.update s i c) = g s) (a b : S i) :
    ∑ s, (∏ j, Function.update π i (pureMixed a) j (s j)) * g s =
      ∑ s, (∏ j, Function.update π i (pureMixed b) j (s j)) * g s := by
  let e : (∀ j, S j) ≃ (∀ j, S j) := Function.Involutive.toPerm _ (swapAt_invol i a b)
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro s _
  have h1 : g (e s) = g s := hg s _
  rw [h1]
  congr 1
  simp_rw [prod_update]
  congr 1
  · show pureMixed a (swapAt i a b s i) = pureMixed b (s i)
    simp only [swapAt, Function.update_self, pureMixed]
    by_cases h1 : s i = a
    · rw [h1]
      by_cases hab : a = b
      · subst hab; simp
      · simp [Equiv.swap_apply_left, Ne.symm hab]; exact hab
    · by_cases h2 : s i = b
      · rw [h2]; simp [Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
  · apply Finset.prod_congr rfl
    intro j hj
    show π j (swapAt i a b s j) = π j (s j)
    simp [swapAt, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem main {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (π : ∀ i, S i → ℝ) (i : ι) (ρ ρ' : S i ≃ Fin (Fintype.card (S i))) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ : ∀ a b, G.devUtil i b π < G.devUtil i a π → ρ a < ρ b) :
    G.IsEpsProperBR ε i (Function.update π i
        (fun a => ε ^ (ρ a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ))) ∧
    (∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ' a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s ≤
      ∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s) ∧
    ((∃ a b, G.devUtil i b π < G.devUtil i a π ∧ ρ' b < ρ' a) →
      ∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ' a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s <
      ∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s) := by
  set Z : ℝ := ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ) with hZ
  have hsumr : ∀ r : S i ≃ Fin (Fintype.card (S i)), ∑ a, ε ^ (r a : ℕ) = Z := fun r =>
    Equiv.sum_comp r (fun k : Fin (Fintype.card (S i)) => ε ^ (k : ℕ))
  obtain ⟨a0⟩ : Nonempty (S i) := inferInstance
  have hZpos : 0 < Z := by
    rw [← hsumr ρ]
    exact Finset.sum_pos (fun a _ => pow_pos hε0 _) ⟨a0, Finset.mem_univ _⟩
  set p : (S i ≃ Fin (Fintype.card (S i))) → S i → ℝ := fun r a => ε ^ (r a : ℕ) / Z with hp
  have hp1 : ∀ r, ∑ a, p r a = 1 := by
    intro r; simp only [hp]; rw [← Finset.sum_div, hsumr r, div_self hZpos.ne']
  -- utilities against the opponents
  set dU : S i → ℝ := fun a => G.devUtil i a π with hdU
  set D : S i → ℝ := fun a =>
    ∑ s, (∏ j, Function.update π i (pureMixed a) j (s j)) * (Φ s - G.u i s) with hD
  have hDc : ∀ a, D a = D a0 := fun a => dev_const π i (fun s => Φ s - G.u i s)
    (fun s c => by have := hpot i s c; linarith) a a0
  have hdev : ∀ a, ∑ s, (∏ j, Function.update π i (pureMixed a) j (s j)) * Φ s = dU a + D a := by
    intro a
    simp only [hdU, hD, NFGame.devUtil, NFGame.expUtil, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _
    ring
  have hpot_eq : ∀ r : S i ≃ Fin (Fintype.card (S i)), ∑ s, (∏ j, Function.update π i (p r) j (s j)) * Φ s =
      (∑ a, ε ^ (r a : ℕ) * dU a) / Z + D a0 := by
    intro r
    have hterm : ∀ a, p r a * ∑ s, (∏ j, Function.update π i (pureMixed a) j (s j)) * Φ s =
        p r a * dU a + p r a * D a0 := by
      intro a; rw [hdev, hDc a]; ring
    rw [lin π i (p r) Φ, Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib,
      ← Finset.sum_mul, hp1, one_mul, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl; intro a _; simp only [hp]; ring
  obtain ⟨hle, hlt⟩ := ProperEqExtensive.Sec5.km_rearrangement dU ρ ρ' ε hε0 hε1 hρ
  refine ⟨⟨⟨fun a => ?_, ?_⟩, fun a a' haa' => ?_⟩, ?_, fun h => ?_⟩
  · simp only [Function.update_self]; exact div_pos (pow_pos hε0 _) hZpos
  · simp only [Function.update_self]; exact hp1 ρ
  · have hdu : ∀ b, G.devUtil i b (Function.update π i (p ρ)) = G.devUtil i b π := by
      intro b; simp only [NFGame.devUtil, Function.update_idem]
    rw [hdu, hdu] at haa'
    have hr : ρ a' < ρ a := hρ a' a haa'
    simp only [Function.update_self]
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hZpos.le
    have : (ρ a' : ℕ) + 1 ≤ ρ a := hr
    calc ε ^ (ρ a : ℕ) ≤ ε ^ ((ρ a' : ℕ) + 1) := pow_le_pow_of_le_one hε0.le hε1.le this
      _ = ε * ε ^ (ρ a' : ℕ) := by ring
  · show ∑ s, (∏ j, Function.update π i (p ρ') j (s j)) * Φ s ≤
      ∑ s, (∏ j, Function.update π i (p ρ) j (s j)) * Φ s
    rw [hpot_eq, hpot_eq]
    have := div_le_div_of_nonneg_right hle hZpos.le
    linarith
  · show ∑ s, (∏ j, Function.update π i (p ρ') j (s j)) * Φ s <
      ∑ s, (∏ j, Function.update π i (p ρ) j (s j)) * Φ s
    rw [hpot_eq, hpot_eq]
    have := div_lt_div_of_pos_right (hlt h) hZpos
    linarith

end ProperEqExtensive.KMP

open ProperEqExtensive Classical in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (π : ∀ i, S i → ℝ) (i : ι) (ρ ρ' : S i ≃ Fin (Fintype.card (S i))) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ : ∀ a b, G.devUtil i b π < G.devUtil i a π → ρ a < ρ b) :
    G.IsEpsProperBR ε i (Function.update π i
        (fun a => ε ^ (ρ a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ))) ∧
    (∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ' a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s ≤
      ∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s) ∧
    ((∃ a b, G.devUtil i b π < G.devUtil i a π ∧ ρ' b < ρ' a) →
      ∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ' a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s <
      ∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s) :=
  ProperEqExtensive.KMP.main G Φ hpot π i ρ ρ' ε hε0 hε1 hρ
