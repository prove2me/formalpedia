-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.eW_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:42:24.331516+00:00
-- url     : https://prove2.me/submissions/182d5c90-55bc-4b75-a5ee-ec6a8f0bfd4b

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_8d.hex_90.Thm_Formalism_L2_Th1_E_TransW_gW_eq
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_01.hex_13.Thm_Formalism_L2_Th1_E_AnaSysW_cc_gW
import Theorems.hex_11.hex_ab.Thm_Formalism_L2_Th1_E_AnaSysW_fExp_cancel
import Theorems.hex_0c.hex_02.Thm_Formalism_L2_Th1_E_AnaSys_fExp_cancel
import Theorems.hex_da.hex_ba.Thm_Formalism_L2_Th1_E_analytic_point_eq_zero_iff
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open Formalism.L2.Th1.E.TransW
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
open Classical
namespace Formalism.L2.Th1.E.TransW
theorem _root_.solution (hS : AnalyticSysW) (hA : PtWAdd) (hU : Unif l L ι W) (P Q : ℂ) (hP : P ∉ L.lattice)
    (hQ : ptW l L ι W Q ≠ 0) :
    eW l L ι W (P + Q) * eW l L ι W (P - Q) =
      C (ι (opU L Q (sgStar L) 0) ^ 2) * (C (px W (ptW l L ι W Q)) - xT W (ptW l L ι W P)) *
        eW l L ι W P ^ 2 := by
  have hT := hS l L ι W hU (piW l L ι W hA hU) (fun _ => rfl)
  unfold IsTransSys at hT
  have key := hT.2.2 P Q hQ
  have hpi : ∀ t, piW l L ι W hA hU t = ptW l L ι W t := fun _ => rfl
  simp only [hpi] at key
  have hPz : ptW l L ι W P ≠ 0 := fun h => hP ((analytic_point_eq_zero_iff l L ι W hU P).1 h)
  have hx2 : x2 W (ptW l L ι W P) = X ^ 2 * xT W (ptW l L ι W P) := by
    rcases h : ptW l L ι W P with _ | ⟨x, y, hxy⟩
    · exact absurd h hPz
    · rfl
  rw [hx2, AnaSysW.cc_gW] at key
  simp only [gW_eq] at key
  have hE : fExp (phW l L ι W) ≠ 0 := by
    intro h0
    have h1 := AnaSysW.fExp_cancel (l := l) (L := L) (ι := ι) (W := W)
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hX : (X : PowerSeries ℂ_[l]) ^ 2 * fExp (phW l L ι W) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (pow_ne_zero _ hE)
  apply mul_left_cancel₀ hX
  linear_combination key
end Formalism.L2.Th1.E.TransW
