-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsFin.biInv_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:44:47.543761+00:00
-- url     : https://prove2.me/submissions/23860dd8-709d-4a05-b0c0-c6c6f8e4ee58

import Mathlib
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsConv
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Theorems.hex_d5.hex_ce.Thm_Formalism_L2_SG_Pf_AllRowsFin_conv_sum
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_9d.hex_23.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsFin
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsConv
variable {D : D7} (X : HidaSetting D)
variable {X} (hS : Function.Surjective (rhoX X))
include hS
namespace Formalism.L2.SG.Pf.AllRowsFin
theorem _root_.solution {f₁ f₂ : X.B.I.Gf → ℂ} (hf₁ : BiInv X f₁) (hf₂ : BiInv X f₂) :
    BiInv X (X.B.I.convF X.B.μf f₁ f₂) := by
  haveI := instFintypeQ hS
  refine ⟨fun x hx => ?_, fun x n hn => ?_, fun x n hn => ?_⟩
  · by_contra hxK
    apply hx
    rw [conv_sum X hf₁ hf₂]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => ?_)
    have : f₂ (((q.out : KSub X.B.I) : X.B.I.Gf)⁻¹ * x) = 0 := by
      by_contra h
      apply hxK
      have := K_mul X.B.I (q.out : KSub X.B.I).2 (hf₂.1 _ h)
      rwa [mul_inv_cancel_left] at this
    rw [this, mul_zero]
  · rw [conv_sum X hf₁ hf₂, conv_sum X hf₁ hf₂]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_assoc, hf₂.2.1 _ n hn]
  · rw [conv_sum X hf₁ hf₂, conv_sum X hf₁ hf₂]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    set c : X.B.I.Gf := ((q.out : KSub X.B.I) : X.B.I.Gf)
    have hc : c⁻¹ ∈ X.B.I.Kset := K_inv X.B.I (q.out : KSub X.B.I).2
    have hn' : c⁻¹ * n * c⁻¹⁻¹ ∈ X.B.I.Kg X.B.g := Kg_conj' X.B.I X.B.g hc hn
    have e : c⁻¹ * (n * x) = (c⁻¹ * n * c⁻¹⁻¹) * (c⁻¹ * x) := by group
    rw [e, hf₂.2.2 _ _ hn']
end Formalism.L2.SG.Pf.AllRowsFin
