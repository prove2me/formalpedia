-- Prove2me | solution 2 for GlobalTheory.ZetaPartial.invSq_le_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:37:09.754566+00:00
-- url     : https://prove2.me/submissions/2c597f97-8af8-4e0f-90c0-866a13eb8147

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded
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
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ZetaPartial
open Formalism.L2.Host (aboveF)
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ZetaPartial
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) : invSq w ≤ 1 / 2 := by
  have hN : (1 : ℝ) < ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) := by exact_mod_cast one_lt_absNorm w
  have hN2 : (2 : ℝ) ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) := by
    have := one_lt_absNorm w
    exact_mod_cast this
  unfold invSq
  calc ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
    _ = ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN2
    _ = 1 / 2 := by norm_num
end GlobalTheory.ZetaPartial
