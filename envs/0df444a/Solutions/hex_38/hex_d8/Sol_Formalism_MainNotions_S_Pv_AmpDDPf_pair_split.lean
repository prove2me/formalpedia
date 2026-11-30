-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.pair_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T17:00:11.134895+00:00
-- url     : https://prove2.me/submissions/054a5fdf-6256-4043-bb7b-650231bdbd6b

import Definitions.hex_e6.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NormPiLeOne
import Definitions.hex_d1.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_IntegralRankOneProd
import Theorems.hex_4c.hex_5a.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_enorm_rankOne
import Theorems.hex_80.hex_dc.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_rankOne_smul
import Theorems.hex_ed.hex_da.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_integral_rankOne_prod
import Theorems.hex_16.hex_71.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_aesm_aVec
import Theorems.hex_f4.hex_03.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_rankOne_zero_right
import Theorems.hex_7a.hex_ee.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_rankOne_zero_left
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_b4.hex_1a.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_int_a_eq
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_e4.hex_0f.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_mono_0518e9098f47
import Theorems.hex_e0.hex_f9.Thm_PI_WBL_Eventually_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (L : LocBessel k r) [SFinite L.μW] [SFinite L.μW'] [SFinite L.μN]
    (hιW : MeasurePreserving (Formalism.FourierDecayAlt.P.B7.invM (k := k) (r := r)) L.μW L.μW)
    (hιW' : MeasurePreserving (Formalism.FourierDecayAlt.P.B7.invM (k := k) (r := r)) L.μW' L.μW')
    (hιN : MeasurePreserving (Formalism.FourierDecayAlt.P.B7.invM (k := k) (r := r)) L.μN L.μN)
    (hW1 : ∀ᵐ x ∂L.μW, Matrix.of x ∈ UWset k r L.z) (hW1' : ∀ᵐ x ∂L.μW', Matrix.of x ∈ UWset k r L.z')
    (hN1 : ∀ᵐ x ∂L.μN, Matrix.of x ∈ Nset k r)
    (w0 v v' : L.Hs) (ξ : L.Wp) (ξ' : L.Wq) (l : L.Hs → L.Wp) (l' : L.Hs → L.Wq)
    {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} {x : Mt k r}
    (hx : Matrix.of x ∈ UH (Hpk k r)) (hγx : γ * Matrix.of x ∈ UH (Hpk k r))
    (hbe : Formalism.FourierDecayAlt.ThreeDimData.be L.z L.c L.π L.σ L.μW L.μN (L.σ (γ * Matrix.of x) w0) v =
      (innerSL ℂ (l v)).smulRight (l (L.σ (γ * Matrix.of x) w0)))
    (hbe' : Formalism.FourierDecayAlt.ThreeDimData.be L.z' L.c L.π' L.σ L.μW' L.μN (L.σ (Matrix.of x) w0) v' =
      (innerSL ℂ (l' v')).smulRight (l' (L.σ (Matrix.of x) w0)))
    (hI : Integrable (fun p => Psi L w0 v v' ξ ξ' γ p x) (pairMeas L)) :
    ∫ p, Psi L w0 v v' ξ ξ' γ p x ∂(pairMeas L) =
      (⟪l v, ξ⟫_ℂ * ⟪ξ', l' v'⟫_ℂ) • (innerSL ℂ (l' (L.σ (Matrix.of x) w0))).smulRight (l (L.σ (γ * Matrix.of x) w0)) := by
  have hσ : PI.UpqRep.IsDSHpk k r L.ε L.lam L.σ := L.hσ
  set a := aVec L.z L.c L.π L.σ w0 v ξ (γ * Matrix.of x) with ha_def
  set b := aVec L.z' L.c L.π' L.σ w0 v' ξ' (Matrix.of x) with hb_def
  have hPsi : (fun p => Psi L w0 v v' ξ ξ' γ p x) = fun q : PairSp k r => (innerSL ℂ (b q.2)).smulRight (a q.1) := rfl
  have hpm : pairMeas L = (L.μW.prod L.μN).prod (L.μW'.prod L.μN) := rfl
  have haS : AEStronglyMeasurable a (L.μW.prod L.μN) := aesm_aVec hσ L.hz.2 L.hπ L.c w0 v ξ hγx hW1 hN1
  have hbS : AEStronglyMeasurable b (L.μW'.prod L.μN) := aesm_aVec hσ L.hz'.2 L.hπ' L.c w0 v' ξ' hx hW1' hN1
  have ha_eq := fun hA => int_a_eq hσ L.hz.1 L.hz.2 L.hπ L.c w0 v ξ hγx hιW hιN hW1 hN1 l hbe hA
  have hb_eq := fun hB => int_a_eq hσ L.hz'.1 L.hz'.2 L.hπ' L.c w0 v' ξ' hx hιW' hιN hW1' hN1 l' hbe' hB
  have hRHS : (⟪l v, ξ⟫_ℂ * ⟪ξ', l' v'⟫_ℂ) •
      (innerSL ℂ (l' (L.σ (Matrix.of x) w0))).smulRight (l (L.σ (γ * Matrix.of x) w0)) =
      (innerSL ℂ (⟪l' v', ξ'⟫_ℂ • l' (L.σ (Matrix.of x) w0))).smulRight (⟪l v, ξ⟫_ℂ • l (L.σ (γ * Matrix.of x) w0)) := by
    rw [rankOne_smul]
    congr 2
    rw [← starRingEnd_apply, inner_conj_symm]
  rw [hRHS, hPsi, hpm]
  rw [hpm, hPsi] at hI
  have hprod : ∫⁻ q : PairSp k r, ‖(innerSL ℂ (b q.2)).smulRight (a q.1)‖ₑ ∂((L.μW.prod L.μN).prod (L.μW'.prod L.μN)) =
      (∫⁻ p, ‖a p‖ₑ ∂(L.μW.prod L.μN)) * ∫⁻ p, ‖b p‖ₑ ∂(L.μW'.prod L.μN) := by
    simp_rw [enorm_rankOne, mul_comm (‖b _‖ₑ)]
    exact lintegral_prod_mul haS.enorm hbS.enorm
  have hfin : (∫⁻ p, ‖a p‖ₑ ∂(L.μW.prod L.μN)) * ∫⁻ p, ‖b p‖ₑ ∂(L.μW'.prod L.μN) < ⊤ := by
    rw [← hprod]; exact hI.2
  by_cases hA0 : ∫⁻ p, ‖a p‖ₑ ∂(L.μW.prod L.μN) = 0
  · have hz : ∀ᵐ p ∂(L.μW.prod L.μN), a p = 0 :=
      ((lintegral_eq_zero_iff' haS.enorm).mp hA0).mono fun p hp => enorm_eq_zero.mp hp
    have e := ha_eq (Or.inr hz)
    rw [integral_eq_zero_of_ae hz] at e
    rw [← e, rankOne_zero_right]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with q hq
    rw [hq, rankOne_zero_right]; rfl
  by_cases hB0 : ∫⁻ p, ‖b p‖ₑ ∂(L.μW'.prod L.μN) = 0
  · have hz : ∀ᵐ p ∂(L.μW'.prod L.μN), b p = 0 :=
      ((lintegral_eq_zero_iff' hbS.enorm).mp hB0).mono fun p hp => enorm_eq_zero.mp hp
    have e := hb_eq (Or.inr hz)
    rw [integral_eq_zero_of_ae hz] at e
    rw [← e, rankOne_zero_left]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with q hq
    rw [hq, rankOne_zero_left]; rfl
  have hAB := ENNReal.mul_lt_top_iff.mp hfin
  have hlt : (∫⁻ p, ‖a p‖ₑ ∂(L.μW.prod L.μN)) < ⊤ ∧ (∫⁻ p, ‖b p‖ₑ ∂(L.μW'.prod L.μN)) < ⊤ := by
    rcases hAB with h | h | h
    · exact h
    · exact absurd h hA0
    · exact absurd h hB0
  have haI : Integrable a (L.μW.prod L.μN) := ⟨haS, hlt.1⟩
  have hbI : Integrable b (L.μW'.prod L.μN) := ⟨hbS, hlt.2⟩
  rw [integral_rankOne_prod haI hbI hI, ha_eq (Or.inl haI), hb_eq (Or.inl hbI)]
end Formalism.MainNotions.S.Pv.AmpDDPf
