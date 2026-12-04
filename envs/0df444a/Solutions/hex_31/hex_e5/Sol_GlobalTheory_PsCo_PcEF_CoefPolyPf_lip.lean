-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.CoefPolyPf.lip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:47.653415+00:00
-- url     : https://prove2.me/submissions/41c1ecec-00ae-4946-9647-b167c0bb9d4d

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
import Theorems.hex_83.hex_05.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_integ
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcEF.CoefPolyPf
theorem _root_.solution (g : KG ε → ℂ) (hg : Continuous g) :
    Continuous (fun φ : C(KG ε, ℂ) => ∫ h, φ h * g h ∂(muK ε)) := by
  have hb : ∀ φ ψ : C(KG ε, ℂ), dist (∫ h, φ h * g h ∂(muK ε)) (∫ h, ψ h * g h ∂(muK ε)) ≤
      (∫ h, ‖g h‖ ∂(muK ε)) * dist φ ψ := by
    intro φ ψ
    rw [dist_eq_norm, ← integral_sub (f := fun h => φ h * g h) (g := fun h => ψ h * g h)
      (integ (φ.continuous.mul hg)) (integ (ψ.continuous.mul hg)), dist_eq_norm,
      mul_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integ hg.norm).const_mul _) (Filter.Eventually.of_forall fun h => ?_)
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (φ - ψ) h) (norm_nonneg _)
  have hC : 0 ≤ ∫ h, ‖g h‖ ∂(muK ε) := integral_nonneg fun _ => norm_nonneg _
  exact (LipschitzWith.of_dist_le_mul (K := ⟨_, hC⟩) hb).continuous
end GlobalTheory.PsCo.PcEF.CoefPolyPf
