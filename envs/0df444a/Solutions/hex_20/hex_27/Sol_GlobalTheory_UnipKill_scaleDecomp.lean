-- Prove2me | solution 1 for GlobalTheory.UnipKill.scaleDecomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:49:06.852247+00:00
-- url     : https://prove2.me/submissions/7a14cd0a-701a-4cb6-99b5-f1b9d738239b

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorIsIntegralStatement
import Definitions.hex_29.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIsIntegralIwasawaDecompositionStatement
import Definitions.hex_d1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumRankOneIntegralRescaling
import Theorems.hex_90.hex_13.Thm_Formalism_Q3_cc_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_80.hex_67.Thm_GlobalTheory_T_exists_common_denominator_isIntegral
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_fe.hex_25.Thm_GlobalTheory_UnipKill_cc_inv
import Theorems.hex_aa.hex_85.Thm_GlobalTheory_UnipKill_cc_mul
import Theorems.hex_80.hex_8b.Thm_GlobalTheory_UnipKill_cc_natCast
import Theorems.hex_9b.hex_94.Thm_GlobalTheory_UnipKill_cc_pow
import Theorems.hex_51.hex_bc.Thm_GlobalTheory_UnipKill_rk1_smul_left
import Theorems.hex_2b.hex_e0.Thm_GlobalTheory_UnipKill_rk1_smul_right
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_88.Thm_P2M_GlobalTheory_T_exists_nat_smul_mem_lattice__ec886608fa64
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_ce.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_cc_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast



set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill
namespace GlobalTheory.UnipKill
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N)
    (d : ℕ) (ξ : Fin d → Fin N → E) (t : Fin d → E), (∀ j, cc (t j) = t j) →
    ∃ (k : ℕ) (ξ' : Fin d → Fin N → E) (s : Fin d → E), 0 < k ∧ (∀ j, ξ' j ∈ X.Λ) ∧
      (∀ j, ∃ a : E, ξ' j = a • ξ j) ∧ (∀ j, cc (s j) = s j) ∧ (∀ j, IsIntegral ℤ (s j)) ∧
      (k : E) • (∑ j, (t j * X.κ0) • rk1 X.Gm (ξ j) (ξ j)) =
        ∑ j, (X.m * s j * X.κ0) • rk1 X.Gm (ξ' j) (ξ' j) := by
  intro E _ _ _ N X d ξ t ht
  choose a ha hmem using fun j => GlobalTheory.T.exists_nat_smul_mem_lattice' E N X (ξ j)
  obtain ⟨b, hb, hint⟩ := GlobalTheory.T.exists_common_denominator_isIntegral E d (fun j => t j / ((a j : ℕ) : E) ^ 2)
  have ha0 : ∀ j, ((a j : ℕ) : E) ≠ 0 := fun j => Nat.cast_ne_zero.2 (ha j).ne'
  refine ⟨X.m * b, fun j => ((a j : ℕ) : E) • ξ j, fun j => (b : E) * (t j / ((a j : ℕ) : E) ^ 2),
    Nat.mul_pos X.m_pos hb, hmem, fun j => ⟨_, rfl⟩, ?_, hint, ?_⟩
  · intro j
    rw [cc_mul, div_eq_mul_inv, cc_mul, cc_inv, cc_pow, cc_natCast, cc_natCast, ht, ← div_eq_mul_inv]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rk1_smul_left, rk1_smul_right, cc_natCast, smul_smul, smul_smul, smul_smul]
    congr 1
    have := ha0 j
    push_cast
    field_simp
end GlobalTheory.UnipKill
