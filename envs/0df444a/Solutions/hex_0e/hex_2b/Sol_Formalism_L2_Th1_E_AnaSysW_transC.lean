-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.transC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:38:23.810912+00:00
-- url     : https://prove2.me/submissions/9c7815a6-4485-440a-b7e6-e2c3cf4efcdb

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_d5.hex_e6.Thm_Formalism_L2_Th1_E_AnaSysW_flowC
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_16.hex_0b.Thm_Formalism_L2_Th1_A_expSpec
import Theorems.hex_3d.hex_f3.Thm_Formalism_L2_Th1_A_flowUniqueZ
import Theorems.hex_75.hex_19.Thm_Formalism_L2_Th1_A_plusFlow
import Theorems.hex_d2.hex_b2.Thm_Formalism_L2_Th1_A_plusZ
import Theorems.hex_4f.hex_26.Thm_Formalism_L2_Th1_B_Ph_constantCoeff_psubst
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_38.hex_6f.Thm_Formalism_L2_Th1_D_expSpec
import Theorems.hex_32.hex_66.Thm_Formalism_L2_Th1_E_AnaSys_flowC
import Theorems.hex_68.hex_ae.Thm_Formalism_L2_Th1_F_TaylorSigmaUniqueness_constantCoeff_taylor0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
open F.TaylorWp
variable (L : PeriodPair) (V : WeierstrassCurve ℂ) (t : ℂ)
variable {L V}
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (h2 : A.g₂ V = L.g₂) (h3 : A.g₃ V = L.g₃) (ht : t ∉ L.lattice) :
    (A.xPlus V (xf L V t 0) (yf L V t 0)).subst (A.expSer V) = F.taylor0 (xf L V t) := by
  have hfl := flowC t h2 h3 ht
  have heq : V.toAffine.Equation (xf L V t 0) (yf L V t 0) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    have h := L.derivWeierstrassP_sq (0 + t) (by simpa using ht)
    rw [← h2, ← h3] at h
    simp only [xf, yf, A.g₂, A.g₃, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h ⊢
    linear_combination h / 4
  have he0 : constantCoeff (A.expSer V) = 0 := (A.expSpec ℂ _).1
  have hf := (A.plusFlow ℂ V _ _ heq)
  refine (A.flowUniqueZ ℂ V _ _ _ _ (A.plusZ ℂ _ _ _ heq).1 hfl ?_ ?_).1
  · rw [B.Ph.constantCoeff_psubst he0, hf.2.1, F.TaylorSigmaUniqueness.constantCoeff_taylor0]
  · rw [B.Ph.constantCoeff_psubst he0, hf.2.2, F.TaylorSigmaUniqueness.constantCoeff_taylor0]
end Formalism.L2.Th1.E.AnaSysW
