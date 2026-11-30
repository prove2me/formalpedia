-- Prove2me | solution 1 for Formalism.L2.Th1.E.v_integral_nonsingular_jet_norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:24:55.212445+00:00
-- url     : https://prove2.me/submissions/b07b0046-dfa8-4106-96f7-95a31a91b10e

import Definitions.hex_0d.hex_6b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementV
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Theorems.hex_14.hex_1c.Thm_Formalism_L2_Th1_E_VAux_phCurve_eq
import Theorems.hex_4b.hex_96.Thm_Formalism_L2_Th1_E_VAux_subst_lgF_eq
import Theorems.hex_9f.hex_27.Thm_Formalism_L2_Th1_E_VAux_intS_subst
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_Th1_B_fExp_add
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a4.hex_a0.Thm_Formalism_L2_Th1_D_EAux_cc_theta
import Theorems.hex_51.hex_58.Thm_Formalism_L2_Th1_D_Pair_cc_ps
import Theorems.hex_26.hex_80.Thm_Formalism_L2_Th1_D_Pair_ps_comp
import Theorems.hex_60.hex_7a.Thm_Formalism_L2_Th1_D_phCompare
import Theorems.hex_3e.hex_cf.Thm_Formalism_L2_Th1_E_AnaSys_cc_phL
import Theorems.hex_e3.hex_fe.Thm_Formalism_L2_Th1_E_Tor_cc_phL
import Theorems.hex_99.hex_a5.Thm_Formalism_L2_Th1_E_intRules
import Theorems.hex_b9.hex_00.Thm_Formalism_L2_Th1_E_th0Analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open VAux
namespace Formalism.L2.Th1.E
theorem _root_.solution : VIntegral := by
  intro l _ L ι hl2 hW ε hε hθ ω₀ hω hω2 s N hN hlN hNs
  have hp : l.Prime := Fact.out
  have hθ0 := Formalism.L2.Th1.D.EAux.cc_theta hp.two_le (ι L.g₂) (ι L.g₃) ε
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hθ0
  obtain ⟨hc, hI⟩ := Formalism.L2.Th1.D.phCompare ℂ_[l] l hp (ι L.g₂) (ι L.g₃) (ι (Formalism.L2.Th1.F.s2 L)) ε hε hθ
  rw [phCurve_eq] at hc hI
  have hcc : MvPowerSeries.constantCoeff
      (PowerSeries.subst (Formalism.L2.Th1.D.thetaS l (ι L.g₂) (ι L.g₃) ε) (phL l L ι) :
        MvPowerSeries Unit ℂ_[l]) = 0 :=
    Formalism.L2.Th1.D.Pair.cc_ps hθ0 (Tor.cc_phL l L ι)
  have e2 : Formalism.L2.Th1.B.fExp (Formalism.L2.Th1.D.phFF l (ι L.g₂) (ι L.g₃) (ι (Formalism.L2.Th1.F.s2 L)) ε) =
      Formalism.L2.Th1.B.fExp (Formalism.L2.Th1.D.phFF l (ι L.g₂) (ι L.g₃) (ι (Formalism.L2.Th1.F.s2 L)) ε -
        PowerSeries.subst (Formalism.L2.Th1.D.thetaS l (ι L.g₂) (ι L.g₃) ε) (phL l L ι)) *
      Formalism.L2.Th1.B.fExp
        (PowerSeries.subst (Formalism.L2.Th1.D.thetaS l (ι L.g₂) (ι L.g₃) ε) (phL l L ι)) := by
    rw [← Formalism.L2.Th1.B.fExp_add hc hcc, sub_add_cancel]
  have e3 : Formalism.L2.Th1.B.fExp
        (PowerSeries.subst (Formalism.L2.Th1.D.thetaS l (ι L.g₂) (ι L.g₃) ε) (phL l L ι)) =
      PowerSeries.subst (Formalism.L2.Th1.D.thetaS l (ι L.g₂) (ι L.g₃) ε)
        (Formalism.L2.Th1.B.fExp (phL l L ι)) :=
    Formalism.L2.Th1.D.Pair.ps_comp (τ := Unit) hθ0 (Tor.cc_phL l L ι) _
  rw [subst_lgF_eq, e2, e3, mul_assoc, ← PowerSeries.subst_mul hs]
  have hR := intRules ℂ_[l]
  refine hR.2.2.2.2.1 _ _ ((hR.2.2.2.2.2.2.2.2.2 _).2 hI) (intS_subst hθ0 hθ ?_)
  exact ((th0Analytic l L ι hl2 hW ω₀ hω hω2).2 s N hN hlN hNs).1
end Formalism.L2.Th1.E
