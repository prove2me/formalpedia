-- Prove2me | Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
-- name    : ReciprocityTheory_AnalyticForms_LeviForms_TailBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:37.358969+00:00
-- url     : https://prove2.me/theorems/102d6415-66d7-5398-8949-60823b09b3cb
-- title:
--   Tail Bound
-- statement:
--   Definitions and structural lemmas for Tail Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBound.lean

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_88.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundB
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
def TailTransferStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (V : Set X), IsOpen V →
    μ.restrict V = ν.restrict V → μ Set.univ = ν Set.univ → μ Vᶜ = ν Vᶜ
def TailChernBoundStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (Θ L : LocPot X), IsPotential A Θ → IsPosPot A Θ → IsPotential A L →
      ∃ C : ℝ, 0 ≤ C ∧ IsPsh A (Θ.rsmul C + L) ∧ IsPsh A (Θ.rsmul C + L.rsmul (-1))
def EnergyBoundStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (A : FinHolAtlas e X) (Θ : Fin e → LocPot X) (L : LocPot X) (s : X → X → ℂ)
    {n : ℕ} (m : Fin n → ℕ) (W : Fin n → Set X), (∀ i, IsPotential A (Θ i)) →
    (∀ i, IsPosPot A (Θ i)) → IsPotential A L → IsSection A L s → IsSNC A L s m W →
    (∀ y, logNormSec L s y ≤ 0) →
    ∃ C : ℝ, ∀ (M : ℝ) (v : Fin e → X → ℝ), 0 ≤ M → (∀ i, A.Smooth (v i)) →
      (∀ i, IsPsh A (Θ i + LocPot.ofFun (v i))) → (∀ i y, -M - 1 ≤ v i y ∧ v i y ≤ 0) →
        ∫⁻ y in (bdry s)ᶜ, ENNReal.ofReal (rW L s y)
            ∂maMeasure A (fun i => Θ i + LocPot.ofFun (v i)) ≤
          ENNReal.ofReal (C * (M + 1))
def TailShellsStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ) (K : ℝ), Measurable ρ → 0 ≤ K →
    (∀ R : ℝ, Real.exp 1 ≤ R → μ {y | R ≤ ρ y} ≤ ENNReal.ofReal (K * Real.log R / R)) →
      ∀ R : ℝ, Real.exp 1 ≤ R →
        ∫⁻ y in {y | R ≤ ρ y}, ENNReal.ofReal (Real.log (ρ y)) ∂μ ≤
          ENNReal.ofReal (16 * K * Real.log R ^ 2 / R)
end
end ReciprocityTheory.AnForm.P


