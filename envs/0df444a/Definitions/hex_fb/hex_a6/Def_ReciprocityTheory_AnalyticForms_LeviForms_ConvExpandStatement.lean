-- Prove2me | Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
-- name    : ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:50:37.353554+00:00
-- url     : https://prove2.me/theorems/fba6e96a-1348-5eb5-b810-f0e02586a59d
-- title:
--   Conv Expand Statement
-- statement:
--   Definitions and structural lemmas for Conv Expand Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ConvExpandStatement.lean

import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
def ConvTailStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (A : FinHolAtlas e X) (Θ L : LocPot X) (s : X → X → ℂ) {n : ℕ}
    (m : Fin n → ℕ) (W : Fin n → Set X), IsPotential A Θ → IsPosPot A Θ → IsPotential A L →
    IsSection A L s → IsSNC A L s m W → (∀ y, logNormSec L s y ≤ 0) →
    ∀ (th : Fin e → LocPot X) (ph : Fin e → X → ℝ) (phT : Fin e → ℝ → X → ℝ) (C₅ C t₀ : ℝ),
      (∀ i, IsSingWeight A L s (th i) (ph i) C₅) →
      (∀ i, IsRegFamily A Θ L s (th i) (ph i) (phT i) C t₀) →
      (∀ i, IsRegFamilyC2 A s (ph i) (phT i)) →
      ∃ K : ℝ, ∀ R : ℝ, Real.exp 1 ≤ R →
        (∀ t, 0 < t → t ≤ t₀ →
          ∫⁻ y in (bdry s)ᶜ ∩ {y | R ≤ rW L s y}, ENNReal.ofReal (Real.log (rW L s y))
              ∂maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ) ≤
            ENNReal.ofReal (K * Real.log R ^ 2 / R)) ∧
        ∫⁻ y in (bdry s)ᶜ ∩ {y | R ≤ rW L s y}, ENNReal.ofReal (Real.log (rW L s y))
            ∂maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ) ≤
          ENNReal.ofReal (K * Real.log R ^ 2 / R)
def ConvDensStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (Θ : LocPot X)
    (s : X → X → ℂ) (th : Fin e → LocPot X) (ph : Fin e → X → ℝ) (phT : Fin e → ℝ → X → ℝ),
    IsClosed (bdry s) → IsPotential A Θ → (∀ i, IsPotential A (th i)) → (∀ i, A.SmoothOn (bdry s)ᶜ (ph i)) →
    (∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), ∀ i, A.Smooth (phT i t)) →
    (∀ i, IsRegFamilyC2 A s (ph i) (phT i)) →
      ∀ j, ∀ K ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (bdry s)ᶜ, IsCompact K →
        TendstoUniformlyOn (fun t => locDens A (fun i => th i + LocPot.ofFun (phT i t) + Θ) j)
          (locDens A (fun i => th i + LocPot.ofFun (ph i) + Θ) j) (nhdsWithin 0 (Set.Ioi 0)) K
def ConvExpandStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (Θ : LocPot X) (P : Fin e → LocPot X), IsPotential A Θ → (∀ i, IsPotential A (P i)) →
    ∀ g : X → ℝ, Continuous g →
      mInt A (fun i => P i + Θ.rsmul (-1)) g =
        ∑ S : Finset (Fin e), (-1 : ℝ) ^ (e - S.card) *
          mInt A (fun i => if i ∈ S then P i else Θ) g
end
end ReciprocityTheory.AnForm.P


