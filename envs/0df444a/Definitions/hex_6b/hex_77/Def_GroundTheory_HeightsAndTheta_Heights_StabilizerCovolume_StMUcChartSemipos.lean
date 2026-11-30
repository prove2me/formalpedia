-- Prove2me | Definitions.hex_6b.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcChartSemipos
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcChartSemipos
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:35:07.23648+00:00
-- url     : https://prove2.me/theorems/6b771351-f921-52cc-a5c7-5e238717ef1a
-- title:
--   St MUc Chart Semipos
-- statement:
--   Definitions and structural lemmas for St MUc Chart Semipos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/StMUcChartSemipos.lean

import Mathlib
import Definitions.hex_ff.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUSemipositive
import Definitions.hex_81.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_BRegWeightLevi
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
def MUcChartSemipos.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) (M : XModel D)
    (w : ((Σ k, ι k) → ℂ) → ℝ) (S : BoundedRegularisationSetting M D.Xo H.aMu w),
    ∃ c : ℝ, 0 < c ∧ ∀ (B p q : ℕ) (t δ : ℝ),
      M.atlas.Smooth (S.bregWeight t) →
      (∀ k : Fin S.B.N, ∀ x ∈ S.B.mid k, ∀ v : Fin D.n → ℂ,
        -δ * ‖v‖ ^ 2 ≤ levi (S.B.chartFun (S.bregWeight t) k) (S.B.chart k x) v) →
      (q : ℝ) * δ ≤ p * c →
      IsSemipositiveH (mCoordIdeal D.y) (MUc H S B p q t)
section Inhabitants
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} {H : HodgeData D} {M : XModel D}
  {w : ((Σ k, ι k) → ℂ) → ℝ}
end Inhabitants
end GroundTheory.Heights₂.Heights.NineStatements


