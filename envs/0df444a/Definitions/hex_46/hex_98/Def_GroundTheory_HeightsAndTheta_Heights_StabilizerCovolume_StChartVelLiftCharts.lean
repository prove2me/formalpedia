-- Prove2me | Definitions.hex_46.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StChartVelLiftCharts
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StChartVelLiftCharts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:46:04.435882+00:00
-- url     : https://prove2.me/theorems/46987140-a679-5e42-b664-5c93f225e435
-- title:
--   St Chart Vel Lift Charts
-- statement:
--   Definitions and structural lemmas for St Chart Vel Lift Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/StChartVelLiftCharts.lean

import Mathlib
import Definitions.hex_40.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeMarginCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GroundTheory.Heights₂.Heights.LowerBoundFree
def ChartVelLiftCharts.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (M : XModel D)
    (C : GroundTheory.Heights₂.Heights.Regular.PotentialCharts M.atlas) (k : Fin C.N),
    ∀ y ∈ (C.chart k).target, ∀ v : Fin D.n → ℂ, v ≠ 0 →
      ∃ z ∈ mcPts (mCoordIdeal D.y), M.proj z = (C.chart k).symm y ∧ ∃ w,
        IsChartVel M (C.chart k) z w v ∧ IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal D.y) z w ∧
          ∀ c : K → ℂ, w ≠ torusSmul c z
section Inhabitants
end Inhabitants
end GroundTheory.Heights₂.Heights.NineStatements


