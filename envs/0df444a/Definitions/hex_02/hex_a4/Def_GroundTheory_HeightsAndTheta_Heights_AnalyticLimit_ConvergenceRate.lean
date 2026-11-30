-- Prove2me | Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:37:14.627447+00:00
-- url     : https://prove2.me/theorems/02a457da-ae9e-448b-8652-19eb9f4e31c3
-- title:
--   Convergence Rate
-- statement:
--   Definitions and structural lemmas for Convergence Rate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceRate.lean

import Mathlib
import Definitions.hex_f1.hex_f5.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Measure
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_5f.hex_1f.Thm_ReciprocityTheory_AnForm_M_integral_chartPartMeasure
import Theorems.hex_ce.hex_42.Thm_ReciprocityTheory_AnForm_M_isFiniteMeasure_chartPartMeasure
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable ChartPartition integralWith
  locDens chartPartMeasure integral_chartPartMeasure isFiniteMeasure_chartPartMeasure existsPartition
  locDensCont mIntegrableCont)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
def convRate (D : ℕ) (C t : ℝ) : ℝ :=
  C * (Real.log (ell t) / ell t + Real.log (ell t) ^ (D + 1) / ell t)
def ConvergenceRate.Statement : Prop :=
  ∀ (D : ℕ) (F : ℝ → ℝ) (C ℓ₀ : ℝ),
    (∀ t t', 0 < t' → t' ≤ t → ℓ₀ ≤ ell t → |F t - F t'| ≤ convRate D C t) →
    ∃ L : ℝ, Tendsto F (𝓝[>] 0) (𝓝 L) ∧
      ∀ t, 0 < t → ℓ₀ ≤ ell t → |F t - L| ≤ convRate D C t
section Signed
variable {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]
def tvMeasure (A : FinHolAtlas D X) (Φ : Fin D → LocPot X) : Measure X :=
  ∑ j, (chartPartMeasure A (existsPartition A).some Φ 1 j +
    chartPartMeasure A (existsPartition A).some Φ (-1) j)
structure TVBounds (A : FinHolAtlas D X) (Φ : Fin D → LocPot X) (Yo : Set X) (r : X → ℝ)
    (M CE : ℝ) : Prop where
  null : tvMeasure A Φ Yoᶜ = 0
  mass : (tvMeasure A Φ Yo).toReal ≤ M
  tailInt : ∀ R₀ : ℝ, Real.exp 1 ≤ R₀ →
    Integrable ((tail Yo r R₀).indicator fun x => Real.log (r x)) (tvMeasure A Φ)
  tailLog : ∀ R₀ : ℝ, Real.exp 1 ≤ R₀ →
    ∫ x, (tail Yo r R₀).indicator (fun x => Real.log (r x)) x ∂tvMeasure A Φ ≤
      CE * Real.log R₀ ^ (D + 1) / R₀
end Signed
def ConvergenceSigned.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (A : FinHolAtlas D X) (Φ : Fin D → LocPot X), (∀ i, IsPotential A (Φ i)) →
    ∀ (Yo : Set X) (r : X → ℝ) (M CE : ℝ), TVBounds A Φ Yo r M CE →
    ∀ f : X → ℝ, Measurable f → MIntegrable A Φ f →
    ∀ a K ℓ : ℝ, 0 ≤ a → 0 ≤ K → Real.exp 1 ≤ ℓ →
      (∀ x ∈ Yo, r x ≤ ℓ → |f x| ≤ a) → (∀ x ∈ Yo, ℓ < r x → |f x| ≤ K * Real.log (r x)) →
      |mInt A Φ f| ≤ a * M + K * (CE * Real.log ℓ ^ (D + 1) / ℓ)
section Inhabitants
open ReciprocityTheory.AnForm.M (p1 fsPot projLine_isSmoothPotential)
@[instance_reducible] def projectiveLineBorel : MeasurableSpace (OnePoint ℂ) := borel _
attribute [local instance] projectiveLineBorel
private theorem p2mCheckedProjectiveLineBorel : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
#print axioms p2mCheckedProjectiveLineBorel
attribute [local instance] p2mCheckedProjectiveLineBorel
end Inhabitants
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


