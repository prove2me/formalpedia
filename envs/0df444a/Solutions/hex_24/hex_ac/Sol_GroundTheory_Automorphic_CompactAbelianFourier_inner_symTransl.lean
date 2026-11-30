-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.inner_symTransl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:39.076506+00:00
-- url     : https://prove2.me/submissions/3a5e01d4-9869-4d45-bafb-1f08ce69c655

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_8e.hex_bd.Thm_GroundTheory_Automorphic_CompactAbelianFourier_inner_transl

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
theorem _root_.solution (i : Bool × C) (f g : Lp ℂ 2 μ) :
    ⟪symTransl μ i f, g⟫_ℂ = ⟪f, symTransl μ i g⟫_ℂ := by
  obtain ⟨b, h⟩ := i
  cases b
  · simp only [symTransl, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_transl, inv_inv,
      Complex.conj_I]
    ring
  · simp only [symTransl, FunLike.coe_add, Pi.add_apply, inner_add_left, inner_add_right,
      inner_transl, inv_inv]
    ring
end GroundTheory.Automorphic.CompactAbelianFourier
