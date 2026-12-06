-- Prove2me | solution 1 for GlobalTheory.ThK.DetProdSatake.exists_norm_eq_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:38:37.589081+00:00
-- url     : https://prove2.me/submissions/f53ba53f-84c8-4ace-ae1c-f6f6b11889a0

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_e5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesIrreducibleStatement
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_d2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetShalikaExcludesRatioGap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_bf.hex_52.Thm_GlobalTheory_LGrp_nabs_eq_zpow
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_LocGL_exists_uniformizer
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_0a.hex_2a.Thm_GlobalTheory_Published_JacquetShalikaLocalBound_exists_uniformizer
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e6.hex_a2.Thm_GlobalTheory_SmGL_eq_unrChar
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DetProdSatake
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.DetProd ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ThK.DetProdSatake
theorem _root_.solution {χ : kˣ →* ℂˣ} (h : IsUnram χ) : ∃ s : ℝ, ∀ u : kˣ, ‖(χ u : ℂ)‖ = nabs k u ^ s := by
  obtain ⟨ϖ, hϖ⟩ := GlobalTheory.Published.JacquetShalikaLocalBound.exists_uniformizer (k := k)
  have hq : (1 : ℝ) < resCard k := by exact_mod_cast (Finite.one_lt_card : 1 < resCard k)
  have hq0 : (0 : ℝ) < resCard k := zero_lt_one.trans hq
  have ha : 0 < ‖(χ ϖ : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  refine ⟨-Real.logb (resCard k) ‖(χ ϖ : ℂ)‖, fun u => ?_⟩
  have e : χ u = χ ϖ ^ ord k u := DFunLike.congr_fun (eq_unrChar h hϖ) u
  rw [e, GlobalTheory.LGrp.nabs_eq_zpow, Units.val_zpow_eq_zpow_val, norm_zpow, ← Real.rpow_intCast (resCard k : ℝ),
    ← Real.rpow_mul hq0.le, Int.cast_neg, neg_mul_neg, mul_comm, Real.rpow_mul hq0.le,
    Real.rpow_logb hq0 hq.ne' ha, Real.rpow_intCast]
end GlobalTheory.ThK.DetProdSatake
