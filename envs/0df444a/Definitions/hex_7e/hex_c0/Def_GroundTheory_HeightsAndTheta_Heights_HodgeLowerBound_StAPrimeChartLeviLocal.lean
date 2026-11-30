-- Prove2me | Definitions.hex_7e.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartLeviLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartLeviLocal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:55:24.692989+00:00
-- url     : https://prove2.me/theorems/7ec0914d-ea18-5d2d-866e-f3e63787f583
-- title:
--   St APrime Chart Levi Local
-- statement:
--   Definitions and structural lemmas for St APrime Chart Levi Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StAPrimeChartLeviLocal.lean

import Mathlib
import Definitions.hex_37.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartLevi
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
open scoped ContDiff
def APrimeChartLeviLocal.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (k : Fin X.S.R.N),
    ∀ y₀ ∈ (X.S.R.chart k).target, ∃ W : Set (Fin D.n → ℂ), IsOpen W ∧ y₀ ∈ W ∧
      ∃ f : (Fin D.n → ℂ) → ℝ, ContDiffOn ℝ ∞ f W ∧
        ∀ z ∈ mcPts (mCoordIdeal D.y), X.M.proj z ∈ (X.S.R.chart k).source →
          X.S.R.chart k (X.M.proj z) ∈ W → ∀ w v, IsChartVel X.M (X.S.R.chart k) z w v →
            levi (fun y => Real.log (D.A'.h y)) z w = levi f (X.S.R.chart k (X.M.proj z)) v
section Inhabitants
end Inhabitants
end GroundTheory.Heights₂.Heights.LowerBoundFree


