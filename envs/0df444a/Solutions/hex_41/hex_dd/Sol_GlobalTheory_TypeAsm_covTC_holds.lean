-- Prove2me | solution 1 for GlobalTheory.TypeAsm.covTC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:30:30.301611+00:00
-- url     : https://prove2.me/submissions/cb257222-e286-4d1d-907c-a597af72c562

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_e6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdaptedNormalFormGivesRealNormalFormStatement
import Definitions.hex_46.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalFormStatement
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_42.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserCovolumeLeStatement
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Definitions.hex_1d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormStabilizerMeasureEqAnyNormalForm
import Definitions.hex_63.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundConjAndMeasure
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagToFrameOfNonzeroLevelIsotropicEq
import Definitions.hex_1e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPtsEqImage
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundImage
import Definitions.hex_af.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralStabiliserCovolumeLeIndexWeight
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_33.hex_98.Thm_GlobalTheory_Amp_StabHaar_normalFormStabilizerMeasure_eq_any_normalForm
import Theorems.hex_da.hex_2d.Thm_GlobalTheory_Amp_StabHaar_unit_of_GG
import Theorems.hex_eb.hex_49.Thm_GlobalTheory_CovFund_isFund_image
import Theorems.hex_cc.hex_42.Thm_GlobalTheory_DegVol_UnipConj_isFund_conj_and_measure
import Theorems.hex_60.hex_25.Thm_GlobalTheory_T_adaptedNormalForm_gives_real_normal_form
import Theorems.hex_a2.hex_1a.Thm_GlobalTheory_T_hermitian_stabiliser_covolume_le
import Theorems.hex_15.hex_aa.Thm_GlobalTheory_T_rowLattice_term_adaptedNormalForm
import Theorems.hex_a1.hex_dd.Thm_GlobalTheory_T_unitaryHostFieldArithmeticConditions
import Theorems.hex_98.hex_f0.Thm_GlobalTheory_TypeAsm_RatIsomReal_realPts_eq_image
import Theorems.hex_82.hex_4b.Thm_GlobalTheory_TypeAsm_gam_iff_nLam
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TypeAsm
theorem _root_.solution : CovTC := by
  intro D large₂ X Y u C hStd t N hAd μ K hμ hK
  obtain ⟨hCM, hPl, hvI, hv1, -, hcard, -, -, -, hnorm, hrk, hg2, -⟩ := GlobalTheory.T.unitaryHostFieldArithmeticConditions D large₂ hStd
  have hTerm := GlobalTheory.T.rowLattice_term_adaptedNormalForm D large₂ X Y u hStd t N hAd
  obtain ⟨β, n₁, g, n₂, hF⟩ := GlobalTheory.T.adaptedNormalForm_gives_real_normal_form D large₂ X Y u C hStd t N hAd
  have hι : Nonempty D.what₂.Tau := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace D.host.E) := inferInstance
    exact ⟨(hPl.2 w).choose⟩
  obtain ⟨τ0⟩ := id hι

  have hμeq : ∀ τ, μ τ = (GlobalTheory.Amp.lebR0 D.R.k D.R.rS N.j β).map (Formalism.QuantumDeterminants.conjM (n₂ τ)⁻¹) ∧
      SigmaFinite (GlobalTheory.Amp.lebR0 D.R.k D.R.rS N.j β) := fun τ => by
    obtain ⟨h1, h2, hinv, hFr⟩ := hF τ
    obtain ⟨-, -, -, -, ⟨c, hc⟩, -⟩ := hFr
    have hm := hμ τ
    rw [hinv] at hm
    exact GlobalTheory.Amp.StabHaar.normalFormStabilizerMeasure_eq_any_normalForm _ _ _ N.j_le _ _ _ _ _ β c _ h1 h2 hc hm
  haveI : SigmaFinite (GlobalTheory.Amp.lebR0 D.R.k D.R.rS N.j β) := (hμeq τ0).2

  have hrat := GlobalTheory.TypeAsm.gam_iff_nLam D large₂ X Y u hStd t N hAd
  have hGiso : ∀ n ∈ (N.Gam t.lam : Set ((VS D).V ≃ₗ[D.host.E] (VS D).V)), n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT :=
    fun n hn => ((hrat n).1 hn).1.1.1
  have hpts : GlobalTheory.DegVol.realPts (phiV C) (N.Gam t.lam : Set ((VS D).V ≃ₗ[D.host.E] (VS D).V)) = trI C '' ROinf t := by
    rw [GlobalTheory.TypeAsm.RatIsomReal.realPts_eq_image D X C _ hGiso]
    congr 1
    ext y
    constructor
    · rintro ⟨x, n, hx, rfl, hn⟩
      obtain ⟨h1, h2⟩ := (hrat n).1 hn
      exact ⟨x, n, hx, rfl, h1, h2⟩
    · rintro ⟨x, n, hx, rfl, h1, h2⟩
      exact ⟨x, n, hx, rfl, (hrat n).2 ⟨h1, h2⟩⟩
  have hfund0 := GlobalTheory.CovFund.isFund_image D X Y u C t K hK
  rw [← hpts] at hfund0
  have hRP : GlobalTheory.DegVol.RP D.R.k D.R.rS (fun τ => (gamT C t τ)⁻¹) =
      GlobalTheory.DegVol.RP D.R.k D.R.rS (fun τ => n₁ τ * g τ * n₂ τ) := by
    congr 1; funext τ; exact (hF τ).2.2.1
  rw [hRP] at hfund0

  have hunit : ∀ τ, n₁ τ ∈ Formalism.QuantumDeterminants.Nset D.R.k D.R.rS ∧ n₂ τ ∈ Formalism.QuantumDeterminants.Nset D.R.k D.R.rS ∧ IsUnit (g τ).det :=
    fun τ => ⟨(hF τ).1, (hF τ).2.1, GlobalTheory.Amp.StabHaar.unit_of_GG (hF τ).2.2.2.2.2.2.2.1.choose_spec.1⟩
  obtain ⟨hFund, hvol⟩ := GlobalTheory.DegVol.UnipConj.isFund_conj_and_measure D.host.E (VS D).V D.R.k D.R.rS D.what₂.Tau
    (phiV C) (N.Gam t.lam : Set ((VS D).V ≃ₗ[D.host.E] (VS D).V)) n₁ g n₂ (trI C '' K)
    (GlobalTheory.Amp.lebR0 D.R.k D.R.rS N.j β) inferInstance hunit hfund0
  have hF' : ∀ τ, GlobalTheory.DegVol.IsFrameOf N D.R.k (embS D τ) (2 * Formalism.HermitianLatticesTheory.vInv D.host.E) β
      (fun y => n₂ τ *ᵥ phiV C τ y) (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (g τ) := fun τ => by
    rw [hvI]; exact (hF τ).2.2.2
  have hle := GlobalTheory.T.hermitian_stabiliser_covolume_le D.host.E (VS D).V (HV D) hCM D.R.rS N D.R.k D.what₂.Tau (embS D) β
    (fun τ y => n₂ τ *ᵥ phiV C τ y) (fun τ => zB X (C.Qi τ) u τ) (fun τ => zB X (C.Qi τ) u τ) g hPl hrk hF'
    (by rw [hAd.1, hnorm, hvI, hcard]) (by rw [hvI]; exact hv1) (gS D) t.lam _ (by omega) hTerm hFund
  have hμpi : Measure.pi μ = Measure.pi fun τ => (GlobalTheory.Amp.lebR0 D.R.k D.R.rS N.j β).map (Formalism.QuantumDeterminants.conjM (n₂ τ)⁻¹) := by
    congr 1; funext τ; exact (hμeq τ).1
  rw [hμpi, hvol]
  refine hle.trans (le_of_eq ?_)
  rw [hvI, hcard]
  rfl
end GlobalTheory.TypeAsm
