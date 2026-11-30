-- Prove2me | Definitions.hex_40.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeMarginCharts
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeMarginCharts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:36:29.126965+00:00
-- url     : https://prove2.me/theorems/4098c8b5-2658-5a3c-b6a3-09571e7cf731
-- title:
--   St APrime Margin Charts
-- statement:
--   Definitions and structural lemmas for St APrime Margin Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/StAPrimeMarginCharts.lean

import Mathlib
import Definitions.hex_6b.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcChartSemipos
import Definitions.hex_25.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarLeviChart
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
open ReciprocityTheory.AnForm (levi)
def APrimeMarginCharts.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (M : XModel D)
    (C : GroundTheory.Heights₂.Heights.Regular.PotentialCharts M.atlas),
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ mcPts (mCoordIdeal D.y), ∀ u, ∀ k : Fin C.N, M.proj z ∈ C.mid k →
      ∀ v : Fin D.n → ℂ, IsChartVel M (C.chart k) z u v →
        c * ‖v‖ ^ 2 ≤ levi (fun y => Real.log (D.A'.h y)) z u
section Inhabitants
end Inhabitants
end GroundTheory.Heights₂.Heights.NineStatements


