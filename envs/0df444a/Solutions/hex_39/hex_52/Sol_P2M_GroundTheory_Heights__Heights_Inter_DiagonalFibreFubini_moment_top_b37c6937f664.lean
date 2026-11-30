-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_moment_top_b37c6937f664
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:38.684+00:00
-- url     : https://prove2.me/submissions/1ba977cf-3c38-4587-91cd-65077968cf59

import Mathlib
import Definitions.hex_b1.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StWWFibrePoly
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
import Theorems.hex_32.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_pderiv_top_4f3fd2bfb948
import Theorems.hex_c7.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_dotPoly_snd_39bcf3338c63
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_69.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_coeff_momentPoly_33f0fd0114bf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.DiagonalFibreFubini
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.DiagonalFibreFubini
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) :
    wwFibreMoment (fun _ => 1) (X 0 * X 1 ^ (2 * k - 1)) = -pushMomentPoly k := by
  have := FibreLocal.isProbabilityMeasure_sphere
  obtain ⟨N, hN⟩ : ∃ N, 2 * k - 1 = N + 1 := ⟨2 * k - 2, by omega⟩
  have hN2 : 2 * k - 2 = N := by omega
  have hc : ((N + 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    have h2 : ((N + 1 + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by rw [show N + 1 + 1 = 2 * k by omega]
    push_cast at h2 ⊢
    linarith
  rw [wwFibreMoment, hN, pderiv_top, pushMomentPoly, hN2]
  ext m
  rw [DiagFibreMoment.coeff_momentPoly, coeff_neg, coeff_smul, DiagFibreMoment.coeff_momentPoly]
  have hpt : ∀ p : S2 × S2,
      coeff m (aeval ![dotPoly (Prod.fst : S2 × S2 → S2), dotPoly Prod.snd]
        (C ((N + 1 : ℕ) : ℝ) * X 1 ^ N : MvPolynomial (Fin 2) ℝ)) p =
        ((N + 1 : ℕ) : ℝ) * coeff m (dotPoly (id : S2 → S2) ^ N) p.2 := by
    intro p
    rw [map_mul, aeval_C, map_pow, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, dotPoly_snd, ← map_pow,
      MvPolynomial.algebraMap_apply, coeff_C_mul, coeff_map]
    rfl
  simp_rw [hpt]
  have hsnd := integral_fun_snd (μ := sphereMeasure) (ν := sphereMeasure)
    (fun y : S2 => (1 : ℝ) * (((N + 1 : ℕ) : ℝ) * coeff m (dotPoly (id : S2 → S2) ^ N) y))
  rw [hsnd, probReal_univ, one_smul]
  simp only [one_mul, smul_eq_mul]
  rw [integral_const_mul, hc]
  ring
end GroundTheory.Heights₂.Heights.Inter.DiagonalFibreFubini
