-- Prove2me | Definitions.hex_5d.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartMargin
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartMargin
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:36:54.465426+00:00
-- url     : https://prove2.me/theorems/5d74e86f-53b7-5fe6-9359-c2fe980dc508
-- title:
--   St APrime Chart Margin
-- statement:
--   Definitions and structural lemmas for St APrime Chart Margin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StAPrimeChartMargin.lean

import Mathlib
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
def APrimeChartMargin.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt),
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ mcPts (mCoordIdeal D.y), ∀ w, ∀ k : Fin X.S.R.N, X.M.proj z ∈ X.S.R.mid k →
      ∀ v : Fin D.n → ℂ, IsChartVel X.M (X.S.R.chart k) z w v →
        c * ‖v‖ ^ 2 ≤ levi (fun y => Real.log (D.A'.h y)) z w
section Inhabitants
end Inhabitants
end GroundTheory.Heights₂.Heights.LowerBoundFree


