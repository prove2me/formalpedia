-- Prove2me | solution 1 for GlobalTheory.Grow.ModGrowthExp.translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:37:49.546127+00:00
-- url     : https://prove2.me/submissions/2de03b0d-56d2-4076-8055-70c45fccd751

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_c8.hex_14.Thm_GlobalTheory_Grow_nonneg_of_growth
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
namespace GlobalTheory.Grow
namespace ModGrowthExp
theorem _root_.solution {f : GA D V → X} {A : ℕ} (h : ModGrowthExp V A f) (a b : GA D V) :
    ModGrowthExp V A fun g => f (a * g * b) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C * (height V a * height V b) ^ A, fun g => (hC _).trans ?_⟩
  rw [mul_assoc C, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_pos V _).le ?_ _) (nonneg_of_growth hC)
  calc height V (a * g * b) ≤ height V a * height V g * height V b :=
        (height_mul_le V _ _).trans (mul_le_mul_of_nonneg_right (height_mul_le V _ _) (height_pos V b).le)
    _ = _ := by ring
end ModGrowthExp
end GlobalTheory.Grow
