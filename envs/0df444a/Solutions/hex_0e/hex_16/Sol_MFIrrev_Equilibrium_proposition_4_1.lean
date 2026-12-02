-- Prove2me | solution 1 for MFIrrev.Equilibrium.proposition_4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:17:18.375159+00:00
-- url     : https://prove2.me/submissions/d05f11a4-742e-4994-9c0c-09c7a9c5d05b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7f.hex_04.Thm_MFIrrev_Equilibrium_barrier_admissible
import Theorems.hex_2e.hex_67.Thm_MFIrrev_Equilibrium_proposition_4_1_verification

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (h49 : ∀ j, ∀ y : ℝ, 0 < y → (deriv (fun z => w z j) y < m.κ ↔ a j < y))
    (h410_1 : ∀ j, ∀ y : ℝ, 0 < y → y < a j →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 ≤ 0)
    (h410_2 : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (h410_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y - m.κ = 0)
    (h410_4 : ∀ j, ∀ y : ℝ, 0 < y → a j < y → deriv (fun z => w z j) y - m.κ < 0) :
    ∀ x : ℝ, 0 < x → ∀ i : Fin 2,
      IsAdmissible m P S x i (barrier m S a x) ∧
      J m P S x i Q (barrier m S a x) = w x i ∧
      ∀ I, IsAdmissible m P S x i I → J m P S x i Q I ≤ w x i := by
  intro x hx i
  have hv := proposition_4_1_verification m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ w
    hw_smooth hw_growth a ha h49 h410_1 h410_2 h410_3 h410_4 x hx i
  exact ⟨barrier_admissible m hδ hρ hA21 P S hS a ha x hx i, hv.1, hv.2⟩
