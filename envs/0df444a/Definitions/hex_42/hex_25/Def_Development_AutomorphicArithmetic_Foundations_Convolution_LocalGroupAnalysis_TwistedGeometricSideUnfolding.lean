-- Prove2me | Definitions.hex_42.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_TwistedGeometricSideUnfolding
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_TwistedGeometricSideUnfolding
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:25:21.192498+00:00
-- url     : https://prove2.me/theorems/422562a2-ee17-501a-8ce1-5ad0ef14ddd6
-- title:
--   Twisted Geometric Side Unfolding
-- statement:
--   Definitions and structural lemmas for Twisted Geometric Side Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/TwistedGeometricSideUnfolding.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory.Automorphic GroundTheory.Automorphic.RightCosetSpace PositivityTheory.Rg.Tf.Loc
namespace UpperTheory.ConvolutionTheory.G.UnitaryOne
variable {X : Type} [Group X]
def twEquiv (Γ : Subgroup X) (θ : X →* X) (hθ : ∀ g ∈ Γ, θ g ∈ Γ) (g : Γ) : Γ ≃ Γ :=
  (Equiv.mulLeft g⁻¹).trans (Equiv.mulRight ⟨θ g, hθ _ g.2⟩)
variable [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
end UpperTheory.ConvolutionTheory.G.UnitaryOne


