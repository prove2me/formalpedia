-- Prove2me | solution 1 for GlobalTheory.Grow.RapidDec.modGrowth_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:48:31.438192+00:00
-- url     : https://prove2.me/submissions/940e99c8-01c8-4f94-982c-b2486a26bdd3

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_c8.hex_14.Thm_GlobalTheory_Grow_nonneg_of_growth
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_Grow_norm_le_quotHeight_pow
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
variable {X : Type} [NormedAddCommGroup X]
variable {V W}
variable (V)
variable {V}
namespace GlobalTheory.Grow
namespace RapidDec
theorem _root_.solution {f Φ : GA D V → ℂ} (h : RapidDec V Φ) (hf : ModGrowth V f)
    (hl : ∀ γ ∈ GQ V, ∀ g, f (γ * g) = f g) (hc : Continuous f) : RapidDec V (f * Φ) := by
  refine ⟨fun γ hγ g => by rw [Pi.mul_apply, h.left hγ, hl γ hγ, Pi.mul_apply], hc.mul h.continuous, fun N => ?_⟩
  obtain ⟨B, A, hB⟩ := hf
  obtain ⟨C, hC⟩ := h.decay (A + N)
  have hB0 := nonneg_of_growth hB
  refine ⟨B * 2 ^ A * C, fun g => ?_⟩
  calc ‖(f * Φ) g‖ * quotHeight V g ^ N = ‖f g‖ * (‖Φ g‖ * quotHeight V g ^ N) := by
        rw [Pi.mul_apply, norm_mul, mul_assoc]
    _ ≤ B * 2 ^ A * quotHeight V g ^ A * (‖Φ g‖ * quotHeight V g ^ N) :=
        mul_le_mul_of_nonneg_right (norm_le_quotHeight_pow hl hB g)
          (mul_nonneg (norm_nonneg _) (pow_pos (quotHeight_pos V g) N).le)
    _ = B * 2 ^ A * (‖Φ g‖ * quotHeight V g ^ (A + N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC g) (by positivity)
end RapidDec
end GlobalTheory.Grow
