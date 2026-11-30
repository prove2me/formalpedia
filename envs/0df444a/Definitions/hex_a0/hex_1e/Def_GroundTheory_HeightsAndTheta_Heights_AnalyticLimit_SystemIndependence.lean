-- Prove2me | Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:26:40.843293+00:00
-- url     : https://prove2.me/theorems/a01e30c0-10f7-586c-8418-b470765ed49f
-- title:
--   System Independence
-- statement:
--   Definitions and structural lemmas for System Independence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_ae.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StProductBounds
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
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
namespace SystemIndependence
section Integrals
variable {D : ℕ} {X : Type} [TopologicalSpace X]
end Integrals
end SystemIndependence
def SystemIndependence.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas D X)
    (R R' : RegChartData A) (S : System R) (S' : System R') (g : X → ℝ) (B : ℝ),
    R'.Yo = R.Yo → A.Smooth g → (∀ x ∈ R.Yo, R.φ x = R'.φ x + g x) →
    (∀ x ∈ R.Yo, |R.r x - R'.r x| ≤ B) →
    ∀ (Om : KaehlerForm A) (C₁ : ℝ) (th : ℝ → Fin D → LocPot X) (u : ℝ → Fin D → X → ℝ),
    (∀ t, 0 < t → ∀ i, IsSmoothPotForm A R.Yo R.r Om C₁ (th t i) (u t i)) →
    Tendsto (fun t => mInt A (fun i => potForm (th t i) (u t i))
      (fun x => S.ph t x - S'.ph t x - g x)) (𝓝[>] 0) (𝓝 0)
section Inhabitant
open ReciprocityTheory.AnForm.M (p1)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (projLineChartData)
end Inhabitant
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


