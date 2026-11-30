-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.WD_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:29:18.411163+00:00
-- url     : https://prove2.me/submissions/962b215b-9914-4473-875e-8b0f39dc80c1

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_ed.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mu
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (β : ℂ) (n : ℤ) (l : Fin r)
namespace Formalism.FourierDecayAlt.P.Qx7
theorem _root_.solution (co : ℂ) (s s' : ℕ) (v : E) {c : Fin r → ℂ} (hc : c l ≠ 0) :
    WD l (fun x : Fin r → ℂ => (co * mu β n s s' (x l)) • v) c
      ((((β + n - s) * co) * mu β n s s' (c l)) • v) ((((β - s') * co) * mu β n s s' (c l)) • v) := by
  have h0 : HasFDerivAt (mu β n s s') (mu β n s s' (c l) • logD (β + n - s) (β - s') (c l)) (c l) := LD_mu β n s s' hc
  have h1 : HasFDerivAt (fun x : Fin r → ℂ => mu β n s s' (x l))
      ((mu β n s s' (c l) • logD (β + n - s) (β - s') (c l)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) l)) c :=
    HasFDerivAt.comp (g := mu β n s s') c h0
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) l).hasFDerivAt (x := c))
  have h2 := (h1.const_mul co).smul_const v
  have hs : (starRingEnd ℂ) (c l) ≠ 0 := (map_ne_zero _).2 hc
  refine ⟨_, h2, ?_, ?_⟩
  · simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, logD_apply, smul_eq_mul, smul_smul, ← sub_smul]
    congr 1
    simp only [star_one, Complex.star_def, Complex.conj_I]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  · simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, logD_apply, smul_eq_mul, smul_smul, ← add_smul]
    congr 1
    simp only [star_one, Complex.star_def, Complex.conj_I]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
end Formalism.FourierDecayAlt.P.Qx7
