-- Prove2me | solution 1 for FoundationsML.MultiClass.lee_lin_wahba_covering_number_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:47:00.10926+00:00
-- url     : https://prove2.me/submissions/4f4167f3-4141-4231-91cf-6d78b83f0c80

import Mathlib
import Theorems.hex_63.hex_b7.Thm_FoundationsML_MultiClass_lp_norm_covering_number_data_dependent_bound_measurable
import Theorems.hex_1b.hex_82.Thm_FoundationsML_MultiClass_multiclass_loss_lipschitz_constants_examples

open MeasureTheory Finset

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 2 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 < Lℓ) (hanti : Antitone ℓ)
    (hlipℓ : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => ∑ j ∈ univ.erase y, ℓ (-t j)
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ ∧
        h = fun x j => inner ℝ (w j) x}
    let B : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) → ℝ := fun S =>
      univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => ‖(S i).1‖)
    let R : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) → ℝ := fun S =>
      ⨆ V : Fin n × Fin c → Fin n × Fin c,
        (∑ ε : Fin n × Fin c → Bool,
          ⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
            ∑ a, (if ε a then (1 : ℝ) else -1) * inner ℝ (w.1 (V a).2) ((S (V a).1).1)) /
          2 ^ (n * c) / (n * c)
    (∀ h ∈ H, ∀ z : EuclideanSpace ℝ (Fin d) × Fin c, Ψ z.2 (h z.1) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : EuclideanSpace ℝ (Fin d) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) ×
        (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ h ∈ H,
      Real.sqrt ((1 / n) * ∑ i, Ψ (S i).2 (h (S i).1) ^ 2) ≤
        2 * Real.exp 1 * (Λ * B S) * n * c * (Lℓ * c)) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ ε > 4 * (Lℓ * c) * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c), ∀ ε > 4 * (Lℓ * c) * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * (Lℓ * c) ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * (Lℓ * c) / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        27 * Lℓ * c * Λ * B S * (c : ℝ) ^ (1 / 2 - 1 / max 2 p) / Real.sqrt n *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by
  intro Ψ H B R hb hm hΦ hghost hrad hBpsi hcov hlog δ hδ hδ1
  have hLD := FoundationsML.MultiClass.multiclass_loss_lipschitz_constants_examples c hc
  have hne : ∀ y : Fin c, (univ.erase y).Nonempty := fun y =>
    Finset.card_pos.1 (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  have hlipΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤
      (Lℓ * c) * univ.sup' ⟨⟨0, by omega⟩, mem_univ _⟩ (fun j => |u j - v j|) := by
    intro y u v
    have h := ((hLD y ℓ Lℓ hLℓ.le hanti hlipℓ (hne y)).2.2.2.1.2) u v
    simpa [Ψ] using h
  have hC9 := FoundationsML.MultiClass.lp_norm_covering_number_data_dependent_bound_measurable
    hn (by omega) D p Λ hp hΛ Ψ (Lℓ * c) (by positivity) hlipΨ BΨ hBΨ
    hb hm hΦ hghost hrad hBpsi hcov hlog δ hδ hδ1
  refine hC9.trans (le_of_eq ?_)
  congr 2; ext S; simp only [Set.mem_ofPred_eq]
  refine forall₂_congr fun h hh => ?_
  rw [show 27 * (Lℓ * c) = 27 * Lℓ * c by ring]
