-- Prove2me | solution 1 for GlobalTheory.SplitVacMove.exists_isLatRep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:42:39.928509+00:00
-- url     : https://prove2.me/submissions/ba4dc15a-5b4f-4bf3-a341-1977efc889e8

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_bd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLsB
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeilRepEqLatticeIntertwinerMulCharacter
import Definitions.hex_09.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergTranslateFixesThetaDeepLevel
import Definitions.hex_e5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslation
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaIntertwinerEqNormalisedAdelicSum
import Definitions.hex_2f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdelicWeilVacuumFixedAndTranslatesSpanStatement
import Definitions.hex_5d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdelicWeilRepresentationModelStatement
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_1b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualImageOrthonormalFrameLattice
import Definitions.hex_fd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuum
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDifferentLatticeProductHermitianIsSelfDualStatement
import Definitions.hex_a4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeOIffScaleMulFinitePartMemIdealLatticeStatement
import Definitions.hex_45.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartQuadraticPhaseEqCmThetaExpStatement
import Definitions.hex_07.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitSupportedEqIntertwinerMulHalfDetChStatement
import Definitions.hex_1e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartRationalTensorZeroAtPrimeIffPlaceIdemStatement
import Definitions.hex_28.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeIffNonSplitPlaceIdempotentStatement
import Definitions.hex_c3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartSurjective
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c5.hex_d1.Thm_GlobalTheory_FinWeilO_gamF_rhoF
import Theorems.hex_fb.hex_57.Thm_GlobalTheory_FinWeilO_idx_latF_ne_zero
import Theorems.hex_b7.hex_fa.Thm_GlobalTheory_FinWeilO_isHeis_opF
import Theorems.hex_17.hex_11.Thm_GlobalTheory_FinWeilO_selfDual_latF
import Theorems.hex_8f.hex_e8.Thm_GlobalTheory_FinWeilO_smooth_theta
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_LatVac_latO_selfDual_approx_sign
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9d.hex_c1.Thm_GlobalTheory_T_completedHomLattice_finitelyGenerated
import Theorems.hex_5b.hex_5c.Thm_GlobalTheory_T_completedHomLattice_multiple_mem_open_level
import Theorems.hex_89.hex_63.Thm_GlobalTheory_T_exists_weil_representation_of_lattice_vacua
import Theorems.hex_1c.hex_21.Thm_GlobalTheory_T_span_heisenberg_translates_of_lattice_vacua_eq_top
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitVacMove
open GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.BotClassDict GlobalTheory.SplitScalar
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.SplitVacMove
theorem _root_.solution {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S ΛS)
    (hT : IsSelfDualC T ΛT) {lam : ℕ →* ℂ} (hlam : GoodNorm (sgO D) lam) {w : 𝓞 D.host.E} (hw : w + sgO D w = 1) :
    ∃ Om, IsLatRep hψ.1 ΛS ΛT w lam Om := by
  have H := isHeis_opF hψ.1 S T hw
  have hA := selfDual_latF (GlobalTheory.LatVac.latO_selfDual_approx_sign D ψ S T ΛS ΛT hψ hS hT).1
  obtain ⟨hlev, hmov⟩ := GlobalTheory.T.completedHomLattice_multiple_mem_open_level D S T ΛS ΛT hS hT (GlobalTheory.T.completedHomLattice_finitelyGenerated D S T ΛS ΛT hS hT)
  have hspan := GlobalTheory.T.span_heisenberg_translates_of_lattice_vacua_eq_top H _ hA (smooth_theta hψ.1 hS hT hw hA hlev)
  have hidx : ∀ p, idx (latF S T ΛS ΛT) ((latF S T ΛS ΛT).map (rhoF S T p)) ≠ 0 := fun p => by
    obtain ⟨N, hN, h⟩ := hmov p.1 p.2
    refine idx_latF_ne_zero hS hT _ hN ?_
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  obtain ⟨Om, h1, h2⟩ := GlobalTheory.T.exists_weil_representation_of_lattice_vacua H lam hlam _ hA hspan (rhoF S T) gamF_rhoF hidx
  exact ⟨Om, hw, hA, hspan, hidx, h1, fun p => (h2 p).1, fun p => (h2 p).2⟩
end GlobalTheory.SplitVacMove
