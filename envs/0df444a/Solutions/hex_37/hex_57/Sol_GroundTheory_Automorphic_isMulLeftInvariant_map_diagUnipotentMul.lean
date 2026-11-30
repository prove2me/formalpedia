-- Prove2me | solution 1 for GroundTheory.Automorphic.isMulLeftInvariant_map_diagUnipotentMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:19:00.923279+00:00
-- url     : https://prove2.me/submissions/a78fc826-160e-45aa-bb91-675d8597befa

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_c7.hex_f8.Thm_GroundTheory_Automorphic_measurable_diagUnipotentMul
import Theorems.hex_bc.hex_58.Thm_GroundTheory_Automorphic_continuous_diagConj_inv_left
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
    [μA.IsHaarMeasure] (μN : Measure (upperUnipotentSubgroup n 𝕜)) [μN.IsHaarMeasure] :
    (map diagUnipotentMul (μA.prod μN)).IsMulLeftInvariant := by
  constructor
  intro b
  obtain ⟨⟨a', u'⟩, rfl⟩ := diagUnipotentHomeomorph.surjective b
  let S : diagPosSubgroup n 𝕜 × upperUnipotentSubgroup n 𝕜 →
      diagPosSubgroup n 𝕜 × upperUnipotentSubgroup n 𝕜 :=
    fun p => (a' * p.1, diagConj p.1⁻¹ u' * p.2)
  have hS : Measurable S :=
    ((continuous_const.mul continuous_fst).prodMk
      (((continuous_diagConj_inv_left u').comp continuous_fst).mul continuous_snd)).measurable
  have e : (fun x => diagUnipotentHomeomorph (a', u') * x) ∘ diagUnipotentMul =
      diagUnipotentMul ∘ S := by
    funext p
    apply Subtype.ext
    simp only [Function.comp_apply, diagUnipotentHomeomorph_apply, Subgroup.coe_mul,
      coe_diagUnipotentMul, coe_diagConj, Subgroup.coe_inv, S]
    group
  have hP : map S (μA.prod μN) = μA.prod μN := by
    ext s hs
    rw [map_apply hS hs, prod_apply (hS hs), prod_apply hs]
    have e2 : ∀ a, Prod.mk a ⁻¹' (S ⁻¹' s) =
        (fun u => diagConj a⁻¹ u' * u) ⁻¹' (Prod.mk (a' * a) ⁻¹' s) := fun a => rfl
    simp_rw [e2, measure_preimage_mul]
    exact lintegral_mul_left_eq_self (fun a => μN (Prod.mk a ⁻¹' s)) a'
  rw [map_map (measurable_const_mul _) measurable_diagUnipotentMul, e,
    ← map_map measurable_diagUnipotentMul hS, hP]
end GroundTheory.Automorphic
