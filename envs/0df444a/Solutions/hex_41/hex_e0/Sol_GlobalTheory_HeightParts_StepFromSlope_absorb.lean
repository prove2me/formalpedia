-- Prove2me | solution 1 for GlobalTheory.HeightParts.StepFromSlope.absorb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:44:17.454079+00:00
-- url     : https://prove2.me/submissions/c7fb805a-38ce-4475-b84c-fde94f7f1e08

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bf.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSlopePointIntegrality
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightParts GlobalTheory.HeightParts.StepFromSlope
namespace GlobalTheory.HeightParts.StepFromSlope
theorem _root_.solution {k C₁ C₀ l : ℝ} (hk : 0 ≤ k) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hl : Real.log 2 ≤ l) :
    k * C₁ * (l + Real.log (1 + C₀)) + C₀ ≤
      (k * C₁ * (1 + Real.log (1 + C₀) / Real.log 2) + C₀ / Real.log 2) * l := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ Real.log (1 + C₀) := Real.log_nonneg (by linarith)
  have h1 : Real.log (1 + C₀) ≤ Real.log (1 + C₀) / Real.log 2 * l := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l2]; nlinarith
  have h2 : C₀ ≤ C₀ / Real.log 2 * l := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l2]; nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hk hC₁)
  nlinarith
end GlobalTheory.HeightParts.StepFromSlope
