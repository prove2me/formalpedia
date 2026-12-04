-- Prove2me | solution 1 for GlobalTheory.TorsionJets.jet_atU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:54:38.605425+00:00
-- url     : https://prove2.me/submissions/fd328f8a-c179-47e0-ae7b-0ac56093ad11

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_7d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstMulLogEqNSer
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
import Definitions.hex_9c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPadicWeierstrassModelAbscissaTwoTorsionLeOne
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
import Definitions.hex_7c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateThetaJetsDenominatorBound
import Theorems.hex_a5.hex_6d.Thm_GlobalTheory_TorsionJets_lamC_natCast
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_41.hex_df.Thm_GlobalTheory_EvenTheta_lamC_mul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_28.hex_cc.Thm_GlobalTheory_ThetaParam_constantCoeff_arg
import Theorems.hex_46.hex_11.Thm_GlobalTheory_ThetaParam_lamC_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.TorsionJets
open PowerSeries GlobalTheory.ThetaParam
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TorsionJets
theorem _root_.solution (g : GL3Theta.G1 p) (hOk : g.Ok) (G : ℂ → ℂ) (n : ℕ) (hG : iteratedDeriv n G 0 ∈ Qbar) :
    (n.factorial : ℂ_[p]) * coeff n (subst g.ex (g.atU G) : PowerSeries ℂ_[p]) =
      ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ^ n * lamC g.lam (iteratedDeriv n G 0) := by
  have hex : HasSubst g.ex := HasSubst.of_constantCoeff_zero' hOk.2.2.1
  have harg := HasSubst.of_constantCoeff_zero' (constantCoeff_arg g)
  have e : (subst g.ex (g.atU G) : PowerSeries ℂ_[p]) =
      rescale ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) (GL3Theta.ser1 g.lam G) := by
    rw [GL3Theta.G1.atU, subst_comp_subst_apply harg hex, rescale_eq_subst]
    congr 1
    rw [← Algebra.smul_def, subst_smul hex, hOk.2.2.2]
  have h : ((n.factorial : ℕ) : ℂ) ∈ Qbar := natCast_mem _ _
  have h0 : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [e, coeff_rescale, GL3Theta.ser1, coeff_mk, mul_left_comm, ← lamC_natCast g.lam,
    ← lamC_mul _ h (div_mem hG h), mul_div_cancel₀ _ h0]
end GlobalTheory.TorsionJets
