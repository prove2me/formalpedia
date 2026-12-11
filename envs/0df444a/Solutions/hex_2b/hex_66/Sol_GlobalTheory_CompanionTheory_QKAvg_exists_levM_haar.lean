-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QKAvg.exists_levM_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:59:01.856023+00:00
-- url     : https://prove2.me/submissions/1d85997d-44d6-44a9-88af-441157c07f14

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_18.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModularCharacterAdelicGLEqOneStatement
import Definitions.hex_b3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantOfModular
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_aa.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightInvariantHaarLevi
import Theorems.hex_10.hex_9d.Thm_GlobalTheory_CompanionTheory_QKAvg_continuous_levEquiv
import Theorems.hex_ca.hex_cd.Thm_GlobalTheory_CompanionTheory_QKAvg_continuous_levEquiv_symm
import Theorems.hex_ff.hex_bb.Thm_GlobalTheory_CompanionTheory_QKAvg_exists_haar_of_prod
import Theorems.hex_56.hex_89.Thm_GlobalTheory_CompanionTheory_QKAvg_top_GL
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_f5.hex_4d.Thm_GlobalTheory_AdelicPointsUnimod_isMulRightInvariant_of_isHaarMeasure
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_52.hex_9f.Thm_GlobalTheory_T_modularCharacter_adelic_GL_eq_one
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_UpqUnimodular_isMulRightInvariant_of_isHaarMeasure
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.CompanionTheory.QKAvg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.QKAvg
theorem _root_.solution : ∀ (D : D7) (B W : HSp D) (t : ℕ) (d : HypDec B W t) [LocallyCompactSpace (levM d)],
    ∃ νM : Measure (levM d), νM.IsHaarMeasure ∧ νM.IsMulRightInvariant := by
  intro D B W t d _
  obtain ⟨g1, g2, g3, g4, g5, -, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D W
  obtain ⟨l1, l2, l3⟩ := GlobalTheory.CompanionTheory.QKAvg.top_GL D t
  exact GlobalTheory.CompanionTheory.QKAvg.exists_haar_of_prod (levEquiv d) (continuous_levEquiv d) (continuous_levEquiv_symm d)
    (GlobalTheory.AdelicPointsUnimod.isMulRightInvariant_of_isHaarMeasure D W) (GlobalTheory.T.modularCharacter_adelic_GL_eq_one D t)
end GlobalTheory.CompanionTheory.QKAvg
