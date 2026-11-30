-- Prove2me | Definitions.hex_96.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ContDiffAtSqrtQuotNormSq
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ContDiffAtSqrtQuotNormSq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:41:40.760686+00:00
-- url     : https://prove2.me/theorems/96e8d010-2999-58bc-a365-bb8e50b05fdc
-- title:
--   Cont Diff At Sqrt Quot Norm Sq
-- statement:
--   Definitions and structural lemmas for Cont Diff At Sqrt Quot Norm Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ContDiffAtSqrtQuotNormSq.lean

import Mathlib
import Definitions.hex_42.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuWeightChartSmooth
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Definitions.hex_25.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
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
open scoped Matrix ComplexOrder
namespace MuWeightChartSmooth
section Calculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {x : F}
end Calculus
section Chart
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
def datumValue {D : ComponentData II Ψ K ι Ω E} (H : HodgeData D) (c : (k : K) → ι k)
    (b : ∀ τ, Fin D.N → E τ) (u : Ω) (z : (Σ k, ι k) → ℂ) : ℝ :=
  ‖valAt D.y u z‖ * (∏ k, ‖z ⟨k, c k⟩‖ ^ H.aMu k) *
    ∏ τ, Real.sqrt (quotNormSq D.j_le_N (gramAt (D.h τ) (b τ) z))
end Chart
end MuWeightChartSmooth
end GroundTheory.Heights₂.Heights.LowerBoundFree


