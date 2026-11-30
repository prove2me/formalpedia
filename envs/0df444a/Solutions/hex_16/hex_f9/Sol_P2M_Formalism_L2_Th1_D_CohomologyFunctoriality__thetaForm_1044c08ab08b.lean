-- Prove2me | solution 1 for P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__thetaForm_1044c08ab08b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:27:55.325748+00:00
-- url     : https://prove2.me/submissions/d8a05619-9dbc-4fe9-a505-4d383812bec8

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_1c.hex_08.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_ThetaInZIsThetaLog
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_c5.hex_6f.Def_Formalism_GaussJetBounds_ThmAEntryFull
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_ad.hex_63.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_ThetaLogIsSubst
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cf.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ThetaIntegerIsSSubstitution
import Theorems.hex_fe.hex_28.Thm_Formalism_L2_Th1_D_unramified_top
import Theorems.hex_71.hex_1e.Thm_Formalism_DworkPowerSeriesWeights_admissibleTransfer
import Theorems.hex_df.hex_4a.Thm_Formalism_DworkPowerSeriesWeights_generalized_log_inverse
import Theorems.hex_58.hex_3c.Thm_Formalism_DworkPowerSeriesWeights_logarithm_weight_comparison
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_cd.hex_6e.Thm_Formalism_L2_Th1_D_biextension_hypotheses_of_level_one
import Theorems.hex_ae.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qf21_degLE_sum__6ee0aca4d412
import Theorems.hex_3e.hex_6a.Thm_P2M_UpperTheory_Reformulated_B_Qf22_biHom_sum__dada144c4504
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus BHyp Unram entLog oneLog thetaZ thetaOne frameJet frameJetOne
  nablaO)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp OmOK lamF thetaLog sSub zLin)
open Formalism.L2.Th1.D.CohomologyFunctoriality₂
namespace Formalism.L2.Th1.D.CohomologyFunctoriality₂
theorem _root_.solution (l : ℕ) [Fact l.Prime] (K0 : Type) [NormedField K0] [IsUltrametricDist K0]
    [CharZero K0] (σ : K0 →+* K0) (hU : UnrOK K0 l σ) (j : K0 →+* ℂ_[l]) (hj : ∀ a, ‖j a‖ = ‖a‖)
    (F : MvPowerSeries (Fin 2) K0) (hF : IsLawOfLog l F) (be0 : MvPowerSeries (Fin 2) K0)
    (hF1 : F1 F be0) (hF2 : F2 l σ be0) (d N0 N1 : ℕ) [NeZero d] (hd2 : 2 ≤ d) (hde : Even d)
    (ι : Type) [Fintype ι] [DecidableEq ι] (om oms : ι → K0) (hO : OwOK d σ om oms)
    (hT : TrDual d σ om oms) (hζ : ∃ ζ : K0, IsPrimitiveRoot ζ (l ^ d - 1))
    (U0 Φ : MvPowerSeries (Bool × ι × Fin N0 × Fin N1) ℂ_[l]) (hU0 : Integral U0)
    (hΦ0 : MvPowerSeries.constantCoeff Φ = 0) (hΦ : Simeq Φ (sumE (MvPowerSeries.map j be0))) :
    ∃ (K1 : Subfield ℂ_[l]) (ζ : ℂ_[l]) (be : MvPowerSeries (ZMod d) ℂ_[l])
      (g : Formalism.DworkPowerSeriesWeights.ZV d N0 N1 → MvPowerSeries (Formalism.DworkPowerSeriesWeights.ZV d N0 N1) ℂ_[l])
      (U : MvPowerSeries (Formalism.DworkPowerSeriesWeights.ZV d N0 N1) ℂ_[l]),
      Unram l K1 ∧ IsPrimitiveRoot ζ (l ^ d - 1) ∧ BHyp l d K1 ζ be ∧
      (∀ y, MvPowerSeries.constantCoeff (g y) = 0) ∧
      (∀ y, MvPowerSeries.subst g (entLog (K := ℂ_[l]) l y) = MvPowerSeries.X y) ∧ Integral U ∧
      thetaInZ l j σ om oms (mvExp (-Φ) * U0) = thetaZ g U (-1) be := by
  obtain ⟨ζ, hζ⟩ := hζ
  obtain ⟨U, hUi, hUeq⟩ := b0 K0 ℂ_[l] l d N0 N1 σ j hU hj hd2 hde F hF be0 hF1 hF2 ι om oms hO hT
    ζ hζ U0 Φ hU0 hΦ0 hΦ
  obtain ⟨g, hg0, hg, -⟩ := Formalism.DworkPowerSeriesWeights.generalized_log_inverse.{0, 0} ℂ_[l] l hU.1
    (Formalism.DworkPowerSeriesWeights.ZV d N0 N1) (fun y => (y.1 - 2, y.2.1, y.2.2))
  have hg' : ∀ y, MvPowerSeries.subst g (entLog (K := ℂ_[l]) l y) = MvPowerSeries.X y := by
    intro y
    rw [(Formalism.DworkPowerSeriesWeights.logarithm_weight_comparison.{0} ℂ_[l] l d N0 N1).2.1 y]
    exact hg y
  obtain ⟨hT1, hT2, -, -⟩ := Formalism.DworkPowerSeriesWeights.admissibleTransfer K0 ℂ_[l] j hj l d N0 N1 ⊤ ζ
    (beMean l σ be0 om oms ζ)
  exact ⟨_, j ζ, _, g, U, hT1 (unramified_top K0 l σ hU), hζ.map_of_injective j.injective,
    hT2 (biextension_hypotheses_of_level_one K0 l d σ hU hd2 hde F hF be0 hF1 ι om oms hO ζ hζ), hg0, hg', hUi,
    hUeq g hg0 hg'⟩
end Formalism.L2.Th1.D.CohomologyFunctoriality₂
