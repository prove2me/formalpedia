-- Prove2me | solution 1 for GlobalTheory.ThetaTrCont.schwartz_shift_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:49:30.009459+00:00
-- url     : https://prove2.me/submissions/d3c2b12d-a204-42aa-a155-92f1eec6136e

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaTransformAdelicSchwartz
import Theorems.hex_71.hex_bf.Thm_GlobalTheory_ThetaTrCont_one_add_norm_le
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaTrCont
open GlobalTheory.WeilM
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ThetaTrCont
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : SchwartzMap V ℂ) (k : ℕ)
    {R : ℝ} (z a : V) (ha : ‖a‖ ≤ R) :
    ‖f (z + a)‖ ≤ (1 + R) ^ k * (2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) *
      ((1 + ‖z‖) ^ k)⁻¹ := by
  set C := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  have hf : (1 + ‖z + a‖) ^ k * ‖f (z + a)‖ ≤ C := by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f (z + a)
    rwa [norm_iteratedFDeriv_zero] at this
  have hpos : 0 < (1 + ‖z‖) ^ k := pow_pos (by positivity) k
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have h1 : (1 + ‖z‖) ^ k ≤ (1 + ‖z + a‖) ^ k * (1 + R) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ((one_add_norm_le z a).trans ?_) k
    gcongr
  calc ‖f (z + a)‖ * (1 + ‖z‖) ^ k ≤ ‖f (z + a)‖ * ((1 + ‖z + a‖) ^ k * (1 + R) ^ k) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (1 + ‖z + a‖) ^ k * ‖f (z + a)‖ * (1 + R) ^ k := by ring
    _ ≤ C * (1 + R) ^ k := mul_le_mul_of_nonneg_right hf (pow_nonneg (by linarith [norm_nonneg a]) k)
    _ = (1 + R) ^ k * C := by ring
end GlobalTheory.ThetaTrCont
