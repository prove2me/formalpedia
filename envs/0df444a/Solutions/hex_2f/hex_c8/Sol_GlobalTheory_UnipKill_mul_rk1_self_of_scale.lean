-- Prove2me | solution 1 for GlobalTheory.UnipKill.mul_rk1_self_of_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:32.029545+00:00
-- url     : https://prove2.me/submissions/79f12a14-c5ef-4a65-adef-5780630bbf71

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_50.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsometryConjTransvectionScale
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ce.hex_f8.Thm_GlobalTheory_HermModel_herm_smul_right
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_fe.hex_25.Thm_GlobalTheory_UnipKill_cc_inv
import Theorems.hex_26.hex_30.Thm_GlobalTheory_UnipKill_herm_smul_right
import Theorems.hex_f7.hex_4a.Thm_GlobalTheory_UnipKill_one_add_smul_vecMulVec_mulVec
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_27.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_right
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv



set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
open ReciprocityTheory.ChartRestriction.G.FD NumberField
namespace GlobalTheory.UnipKill
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
    (G g : Matrix (Fin N) (Fin N) E) (ξ : Fin N → E) (ε : E) (hg : IsIsom G g)
    (hξ : g.mulVec ξ = ε • ξ) (hc : cc ε = ε) (h0 : ε ≠ 0) :
    g * rk1 G ξ ξ = ε ^ 2 • (rk1 G ξ ξ * g) := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  have h1 : g.mulVec (ε⁻¹ • ξ) = ξ := by
    rw [Matrix.mulVec_smul, hξ, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h2 : herm G (g.mulVec x) ξ = ε⁻¹ * herm G x ξ := by
    have h3 := hg x (ε⁻¹ • ξ)
    rw [h1, herm_smul_right, cc_inv, hc] at h3
    exact h3
  rw [← Matrix.mulVec_mulVec, one_add_smul_vecMulVec_mulVec, Matrix.mulVec_smul, hξ, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, one_add_smul_vecMulVec_mulVec, h2, smul_smul, smul_smul]
  congr 1
  field_simp
end GlobalTheory.UnipKill
