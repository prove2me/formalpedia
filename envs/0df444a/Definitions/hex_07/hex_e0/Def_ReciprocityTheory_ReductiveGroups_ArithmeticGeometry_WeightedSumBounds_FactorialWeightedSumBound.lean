-- Prove2me | Definitions.hex_07.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_FactorialWeightedSumBound
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_FactorialWeightedSumBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T17:07:35.32556+00:00
-- url     : https://prove2.me/theorems/07e0f658-acfc-5817-829b-0ae942aa5092
-- title:
--   Factorial Weighted Sum Bound
-- statement:
--   Definitions and structural lemmas for Factorial Weighted Sum Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/WeightedSumBounds/FactorialWeightedSumBound.lean

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.Sh
open MvPowerSeries ReciprocityTheory.PGsh
noncomputable section
def LowBStatement : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
    p.Prime → 3 ≤ p → v (p : C) = 1 → ∀ (d M : ℕ) (dp : Fin d → ℤ) (c : Fin d → ℕ → Fin d → C),
      (∀ a, -1 ≤ dp a) → (∀ a, c a 0 = Pi.single a 1) →
      (∀ a (n : ℕ) b, ((-(n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c a n b)) →
      (∀ a, 0 ≤ dp a → c a 1 = 0 ∧
        (∀ (n : ℕ) b, 1 ≤ n → ((1 - (n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c a n b)) ∧
        (∀ b, c a 2 b ≠ 0 → dp a - 1 ≤ dp b)) →
      ∀ (ρ : Fin M → ℝ), (∀ m, 0 ≤ ρ m) → ∀ z : Fin d → MvPowerSeries (Fin M) C,
        (∀ b (α : Fin M →₀ ℕ), Finsupp.degree α ≠ 1 → coeff α (z b) = 0) →
        (∀ b, OrdGe v ρ (z b) (radius p (dp b))) →
        ∃ t : Fin d → MvPowerSeries (Fin M) C, (∀ b, constantCoeff (t b) = 0) ∧
          (∀ b, lgSum p c t b = z b) ∧ (∀ b, OrdGe v ρ (t b) (radius p (dp b))) ∧
          ∀ f : MvPowerSeries (Fin d) C, MvIsInt v f → OrdGe v ρ (subst t f) 0
def FactorialWeightedSumBound : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (M : ℕ) (ρ : Fin M → ℝ)
    (g : MvPowerSeries (Fin M) C), OrdGe v ρ g 0 → ∀ (P : MvPolynomial (Fin M) ℤ) (B : ℝ),
      (∀ α ∈ P.support, (((B + ∑ m, ρ m * α m : ℝ)) : WithTop ℝ) ≤
          v ((∏ m, (α m).factorial : ℕ) : C)) →
      ((B : ℝ) : WithTop ℝ) ≤ v (∑ α ∈ P.support,
          ((P.coeff α : ℤ) : C) * ((∏ m, (α m).factorial : ℕ) : C) * coeff α g)
def FactorialMultiindexBound : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
    p.Prime → 3 ≤ p → v (p : C) = 1 → ∀ (i cr K ex : ℕ), cr ≤ i →
      ∀ α : Fin i × Fin i →₀ ℕ, Finsupp.degree α = i * ex →
        (∀ e : Fin i, ∑ c : Fin i, α (e, c) ≤ ex) →
        (∑ x : Fin i × Fin i, (if x.1.val < cr then radius p (-1) else radius p K) * α x ≤
            i * ex * radius p K + ex * cr * (radius p (-1) - radius p K)) ∧
        (((i * ex / ((p : ℝ) - 1) - (i : ℝ) ^ 2 * Real.logb p (ex + 1) : ℝ)) : WithTop ℝ) ≤
            v ((∏ x, (α x).factorial : ℕ) : C)
def RadiusExponentInequality : Prop :=
  ∀ (p i cr K ex : ℕ), 3 ≤ p → 1 ≤ ex → cr ≤ i → ex ≤ p ^ (2 * K + 1) →
    (K = 0 ∨ p ^ (2 * K - 1) < ex) →
    ((i : ℝ) - cr) * ex * p / ((p : ℝ) ^ 2 - 1) - (i : ℝ) ^ 2 * (Real.logb p ex + 1) ≤
        i * ex / ((p : ℝ) - 1) - (i : ℝ) ^ 2 * Real.logb p (ex + 1) - i * ex * radius p K
          - ex * cr * (radius p (-1) - radius p K) ∧
      (K : ℝ) + 1 ≤ 3 / 2 + Real.logb p ex / 2
end
end ReciprocityTheory.ChartRestriction.G.Sh


