-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_WeightedUnfolding_proof_01b7a7182ae4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:50:55.339131+00:00
-- url     : https://prove2.me/submissions/216b474e-aa51-42f2-abe6-faec3ea7eaad

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding
import Theorems.hex_ba.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_scaleSpace_h_279f0bf4c8c8
import Theorems.hex_de.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_wNorm_scale_598e8ba6564a
import Theorems.hex_2d.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_exists_scale_integral_fb2020fe7e8d
import Theorems.hex_08.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_gAct_realScale_929c5d07d303
import Theorems.hex_fe.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_realScaleMeas_apply_9cc6cc54b5ae
import Theorems.hex_fe.hex_23.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_mem_gammaVecInf_scale_3eece1895024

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace WeightedUnfolding
theorem _root_.solution (h₁ : WeightedUnfoldingIntegral.Statement) : WeightedUnfolding.Statement := by
  intro E _ _ _ N V M c hc L v₀ hL hv₀ hne hiso μ hμ
  obtain ⟨n, hn, hint⟩ := exists_scale_integral V L hL
  have hψ : ⇑(realScaleMeas V n hn) = ⇑(realScale V n hn) := funext (realScaleMeas_apply V n hn)
  have : μ.IsHaarMeasure := hμ
  have hμ' : (μ.map (realScaleMeas V n hn)).IsHaarMeasure := by
    rw [hψ]
    exact (realScale V n hn).isHaarMeasure_map μ (continuous_realScale V n hn)
      (continuous_realScale_symm V n hn)
  have hc' : ∀ w, 0 < c w / n := fun w => div_pos (hc w) (Nat.cast_pos.2 hn)
  have hiso' : (scaleSpace V n hn).h v₀ v₀ = 0 := by rw [scaleSpace_h, hiso, mul_zero]
  obtain ⟨s', hs'm, hs', hfin, hhom⟩ := h₁ E N (scaleSpace V n hn) (scaleMaj M n hn) (fun w => c w / n) hc'
    L v₀ hL hint hv₀ hne hiso' _ hμ'

  let e : gammaVecInf (scaleSpace V n hn) L v₀ → gammaVecInf V L v₀ := fun γ =>
    ⟨(realScale V n hn).symm γ, (mem_gammaVecInf_scale V n hn L v₀ _).2 (by
      rw [MulEquiv.apply_symm_apply]; exact γ.2)⟩
  have he : Function.Bijective e := by
    refine ⟨fun a b hab => Subtype.ext ((realScale V n hn).symm.injective (congrArg Subtype.val hab)),
      fun γ => ⟨⟨realScale V n hn γ, (mem_gammaVecInf_scale V n hn L v₀ _).1 γ.2⟩, ?_⟩⟩
    apply Subtype.ext
    exact (realScale V n hn).symm_apply_apply _
  have hfd : IsFundamentalDomain (gammaVecInf V L v₀) (realScaleMeas V n hn ⁻¹' s') μ := by
    refine hs'.preimage_of_equiv ((realScaleMeas V n hn).measurable.measurePreserving μ).quasiMeasurePreserving
      he ?_
    intro γ x
    change realScaleMeas V n hn (((realScale V n hn).symm γ : RealPts V) * x) =
      (γ : RealPts (scaleSpace V n hn)) * realScaleMeas V n hn x
    rw [hψ, map_mul, MulEquiv.apply_symm_apply]

  have hpt : ∀ (t : ℝ) (g : RealPts V),
      wBelowInd (scaleMaj M n hn) (fun w => c w / n) v₀ t (realScaleMeas V n hn g) = wBelowInd M c v₀ t g := by
    intro t g
    unfold wBelowInd
    rw [realScaleMeas_apply, ← map_inv, gAct_realScale, wNorm_scale]
  have hint_eq : ∀ t : ℝ, (∫⁻ g in realScaleMeas V n hn ⁻¹' s', wBelowInd M c v₀ t g ∂μ) =
      ∫⁻ g in s', wBelowInd (scaleMaj M n hn) (fun w => c w / n) v₀ t g ∂(μ.map (realScaleMeas V n hn)) := by
    intro t
    rw [MeasurableEquiv.restrict_map, lintegral_map_equiv]
    simp_rw [hpt]
  refine ⟨realScaleMeas V n hn ⁻¹' s', (realScaleMeas V n hn).measurable hs'm, hfd, ?_, fun t ht => ?_⟩
  · rw [hint_eq]
    exact hfin
  · rw [hint_eq, hint_eq, hhom t ht]
end WeightedUnfolding
end GroundTheory.Heights₂.Heights.NineStatements
