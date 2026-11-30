-- Prove2me | Definitions.hex_05.hex_51.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_OmBStatement
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_OmBStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:20.087618+00:00
-- url     : https://prove2.me/theorems/0551de1d-cf0a-430a-aea7-9245dc2d07f2
-- title:
--   Om BStatement
-- statement:
--   Definitions and structural lemmas for Om BStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/WeightedSumBounds/OmBStatement.lean

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.Sh
open ReciprocityTheory.PGsh
noncomputable section
def OmAStatement : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
    p.Prime → 3 ≤ p → v (p : C) = 1 → ∀ (lg P : PowerSeries C) (Ω : C),
      PowerSeries.coeff 0 lg = 0 → PowerSeries.coeff 1 lg = 1 →
      (∀ z : C, z ^ (p ^ 2 - 1) = 1 → PowerSeries.rescale z lg = z • lg) →
      PsIsInt v P → PowerSeries.subst P lg = (p : C) • lg →
      PowerSeries.coeff 0 P = 0 → PowerSeries.coeff 1 P = p →
      (∀ n, 2 ≤ n → n < p ^ 2 → PowerSeries.coeff n P = 0) →
      v (PowerSeries.coeff (p ^ 2) P) = 0 →
      Ω ≠ 0 → PsIsInt v (expComp Ω lg) → v Ω ≤ ((1 / ((p : ℝ) - 1) : ℝ) : WithTop ℝ) →
        v Ω = ((p / ((p : ℝ) ^ 2 - 1) : ℝ) : WithTop ℝ)
def OmBStatement : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
    p.Prime → 5 ≤ p → v (p : C) = 1 → ∀ (lg P : PowerSeries C) (Ω π : C),
      v π = (((1 : ℝ) / 2 : ℝ) : WithTop ℝ) →
      PowerSeries.coeff 0 lg = 0 → PowerSeries.coeff 1 lg = 1 →
      (∀ z : C, z ^ (p - 1) = 1 → PowerSeries.rescale z lg = z • lg) →
      PsIsInt v P → PowerSeries.subst P lg = π • lg →
      PowerSeries.coeff 0 P = 0 → PowerSeries.coeff 1 P = π →
      (∀ n, 2 ≤ n → n < p → PowerSeries.coeff n P = 0) →
      v (PowerSeries.coeff p P) = 0 →
      Ω ≠ 0 → PsIsInt v (expComp Ω lg) → v Ω ≤ ((1 / ((p : ℝ) - 1) : ℝ) : WithTop ℝ) →
        v Ω = ((1 / (2 * ((p : ℝ) - 1)) : ℝ) : WithTop ℝ)
def OmCStatement : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
    p.Prime → v (p : C) = 1 → ∀ (lg : PowerSeries C) (Ω x₁ ζ : C),
      PowerSeries.coeff 0 lg = 0 → PowerSeries.coeff 1 lg = 1 →
      Ω ≠ 0 → PsIsInt v (expComp Ω lg) →
      v x₁ = ((1 / ((p : ℝ) - 1) : ℝ) : WithTop ℝ) → IsPrimitiveRoot ζ p →
      (∀ N : ℕ, 1 ≤ N → ((N / ((p : ℝ) - 1) : ℝ) : WithTop ℝ) ≤
        v (ζ - ∑ n ∈ Finset.range N, PowerSeries.coeff n (expComp Ω lg) * x₁ ^ n)) →
        v Ω = 0
def OmStatement : Prop := OmAStatement ∧ OmBStatement ∧ OmCStatement
end
end ReciprocityTheory.ChartRestriction.G.Sh


