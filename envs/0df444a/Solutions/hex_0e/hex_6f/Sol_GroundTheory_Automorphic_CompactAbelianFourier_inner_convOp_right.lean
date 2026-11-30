-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.inner_convOp_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:14:52.936339+00:00
-- url     : https://prove2.me/submissions/a1d3ee23-ad98-4e84-bbb0-35a3c7146fe7

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_e7.hex_6d.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convFun_apply
import Theorems.hex_ff.hex_31.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convOp_ae

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure]
variable (ψ : C(C, ℝ))
namespace GroundTheory.Automorphic.CompactAbelianFourier
theorem _root_.solution (f g : Lp ℂ 2 μ) :
    ⟪f, convOp μ ψ g⟫_ℂ = ∫ y, ∫ x, (ψ (y / x) : ℂ) * (conj (f y) * g x) ∂μ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [convOp_ae μ ψ g] with y hy
  rw [RCLike.inner_apply', hy, convFun_apply, ← integral_const_mul]
  congr 1
  funext x
  ring
end GroundTheory.Automorphic.CompactAbelianFourier
