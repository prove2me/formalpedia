-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_map_diagUnipotentMul_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:35:20.55242+00:00
-- url     : https://prove2.me/submissions/dbd03f56-7356-4872-a869-9eecf42647ef

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_c7.hex_f8.Thm_GroundTheory_Automorphic_measurable_diagUnipotentMul
import Theorems.hex_37.hex_57.Thm_GroundTheory_Automorphic_isMulLeftInvariant_map_diagUnipotentMul
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution (μA : Measure (diagPosSubgroup n 𝕜))
    [μA.IsHaarMeasure] (μN : Measure (upperUnipotentSubgroup n 𝕜)) [μN.IsHaarMeasure]
    (μB : Measure (upperPosSubgroup n 𝕜)) [μB.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ map diagUnipotentMul (μA.prod μN) = c • μB := by
  haveI := isMulLeftInvariant_map_diagUnipotentMul μA μN
  haveI : IsFiniteMeasureOnCompacts (map diagUnipotentMul (μA.prod μN)) :=
    IsFiniteMeasureOnCompacts.map (μA.prod μN) diagUnipotentHomeomorph
  refine ⟨haarScalarFactor (map diagUnipotentMul (μA.prod μN)) μB, ?_,
    isMulLeftInvariant_eq_smul _ _⟩
  intro h0
  have h := isMulLeftInvariant_eq_smul (map diagUnipotentMul (μA.prod μN)) μB
  rw [h0, zero_smul] at h
  have hu := congrArg (fun ν : Measure (upperPosSubgroup n 𝕜) => ν univ) h
  simp only [map_apply measurable_diagUnipotentMul MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, prod_prod, Measure.coe_zero, Pi.zero_apply, mul_eq_zero] at hu
  rcases hu with hu | hu
  · exact IsOpenPosMeasure.open_pos (μ := μA) univ isOpen_univ univ_nonempty hu
  · exact IsOpenPosMeasure.open_pos (μ := μN) univ isOpen_univ univ_nonempty hu
end GroundTheory.Automorphic
