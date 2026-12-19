-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Deg.siegelDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T06:56:04.679841+00:00
-- url     : https://prove2.me/submissions/48c6a44f-4e4a-4271-9fd4-1ebd056618e4

import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Definitions.hex_a2.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralCongruenceInvariantStatement
import Definitions.hex_48.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCoefficientCongruencePullbackStatement
import Definitions.hex_90.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypothesesPreservedByLinearPullbackStatement
import Definitions.hex_13.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingularHermitianCongruentBlockNormalFormStatement
import Definitions.hex_22.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqCoefficientNonrepresentedStatement
import Definitions.hex_98.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_SiegelWeilRankCoefficientStatement
import Definitions.hex_a2.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_SiegelDeg
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_45.hex_b6.Thm_Formalism_FourierDecayAlt_P_Jx10_pull
import Theorems.hex_ad.hex_36.Thm_Formalism_FourierDecayAlt_P_Jx9_pull
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_3e.hex_8c.Thm_Formalism_L2_SG_Pf_WFL_gramQ
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_f9.hex_5d.Thm_GlobalTheory_T_frame_integral_congruence_invariant
import Theorems.hex_34.hex_c5.Thm_GlobalTheory_T_frame_integral_eq_coefficient_nonrepresented
import Theorems.hex_82.hex_8e.Thm_GlobalTheory_T_hypotheses_preserved_by_linear_pullback
import Theorems.hex_89.hex_59.Thm_GlobalTheory_T_siegel_weil_rank_coefficient
import Theorems.hex_08.hex_91.Thm_GlobalTheory_T_singular_hermitian_congruent_block_normal_form
import Theorems.hex_94.hex_5d.Thm_GlobalTheory_T_whittaker_coefficient_congruence_pullback
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Deg
namespace GlobalTheory.CompanionTheory.WeilSiegel.Deg
theorem _root_.solution : PositivityTheory.GramSchwartzFunctions.BC.SiegelDeg := by
  intro D r V ψ θ μ lam ν φ hH β hβ
  obtain ⟨a, t, γ, ha, hγ, rfl⟩ := GlobalTheory.T.singular_hermitian_congruent_block_normal_form D r β hβ
  rw [GlobalTheory.T.frame_integral_congruence_invariant D V ν r φ γ a ha, ← GlobalTheory.T.whittaker_coefficient_congruence_pullback D r V ψ μ lam φ γ a ha hH.2.2.2.1 hH.2.2.2.2.1]
  have hH' := GlobalTheory.T.hypotheses_preserved_by_linear_pullback D r V ψ θ μ lam ν φ a ha hH
  by_cases hx : ∃ x : Matrix (Fin V.rank) (Fin r) D.host.E, x.rank = r ∧ gramQ V x = γ.1
  · exact GlobalTheory.T.siegel_weil_rank_coefficient D r V ψ θ μ lam ν (pull a φ) hH' t γ hγ hx
  · exact GlobalTheory.T.frame_integral_eq_coefficient_nonrepresented D r V ψ θ μ lam ν (pull a φ) hH' t γ hγ hx
end GlobalTheory.CompanionTheory.WeilSiegel.Deg
