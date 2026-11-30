-- Prove2me | Definitions.hex_0a.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcLeviChart
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcLeviChart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:59.294952+00:00
-- url     : https://prove2.me/theorems/0aca2394-1e8b-5ed4-8c90-5dbcac6d9ad0
-- title:
--   St MUc Levi Chart
-- statement:
--   Definitions and structural lemmas for St MUc Levi Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/StMUcLeviChart.lean

import Mathlib
import Definitions.hex_6b.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcChartSemipos
import Definitions.hex_25.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarLeviChart
import Definitions.hex_9e.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcSmooth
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
def MUcLeviChart.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) (M : XModel D)
    (w : ((Σ k, ι k) → ℂ) → ℝ) (S : BoundedRegularisationSetting M D.Xo H.aMu w) (B p q : ℕ) (t : ℝ),
    M.atlas.Smooth (S.bregWeight t) →
    ∀ z ∈ mcPts (mCoordIdeal D.y), ∀ u, IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal D.y) z u →
    ∀ k : Fin S.B.N, M.proj z ∈ S.B.mid k →
      ∃ v : Fin D.n → ℂ, IsChartVel M (S.B.chart k) z u v ∧
        levi (fun y => Real.log ((MUc H S B p q t).h y)) z u =
          q * levi (S.B.chartFun (S.bregWeight t) k) (S.B.chart k (M.proj z)) v +
            p * levi (fun y => Real.log (D.A'.h y)) z u
section Inhabitants
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} {H : HodgeData D} {M : XModel D}
  {w : ((Σ k, ι k) → ℂ) → ℝ}
end Inhabitants
end GroundTheory.Heights₂.Heights.NineStatements


