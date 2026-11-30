-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.typ_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:41:43.032677+00:00
-- url     : https://prove2.me/submissions/52dba1ef-7c23-47b4-90e6-7962ac293bd6

import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_b2.hex_d1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BaseFormAnisotropicOrthogonalSingle
import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (θ : InfF D) (V : HSp D) (τ : D.what₂.Tau) (S : SPar) (c : ℂ) (φ : GA D V → ℂ) (h : IsTypeAt θ V τ S φ) :
    IsTypeAt θ V τ S (c • φ) := by
  obtain ⟨H, i1, i2, σ, lam, ε, P, a1, a2, a3, a4, hx⟩ := h
  refine ⟨H, i1, i2, σ, lam, ε, P, a1, a2, a3, a4, fun x => ?_⟩
  obtain ⟨v, hv, ℓ, hl, ⟨S', C, hS, hb, hs, hB⟩, he⟩ := hx x
  refine ⟨v, hv, fun i => c • ℓ i, fun i => ?_, ⟨S', fun i => ‖c‖ * C i, hS, fun i w hw => ?_,
    fun S'' hS'' => ((hs S'' hS'').mul_left ‖c‖).congr fun i => by ring, hB⟩, fun g hg => ?_⟩
  · obtain ⟨S'', C', b1, b2⟩ := hl i
    refine ⟨S'', ‖c‖ * C', b1, fun w hw => ?_⟩
    rw [LinearMap.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (b2 w hw) (norm_nonneg _)
  · rw [LinearMap.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb i w hw) (norm_nonneg _)
  · exact (he g hg).mul_left c
end Formalism.L2.Fam.ThC
