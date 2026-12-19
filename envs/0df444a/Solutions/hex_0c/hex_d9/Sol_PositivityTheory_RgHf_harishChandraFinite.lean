-- Prove2me | solution 1 for PositivityTheory.RgHf.harishChandraFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:48:47.51968+00:00
-- url     : https://prove2.me/submissions/cddaf352-9c63-419b-a293-f280b97910b5

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_eb.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstTermEqZeroOfFrame
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_36.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IteratedDerivOneP
import Definitions.hex_71.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FormsSubsetFormsOnEmpty
import Definitions.hex_dd.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteOfCuspOfConstTerm
import Theorems.hex_16.hex_11.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCF_Rg_finite_of_cusp_of_constTerm_72f9edef4a58
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_27.Thm_GlobalTheory_CompanionTheory_HCCusp_cuspFinite
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_8d.hex_1a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_Rg_finite_constTerm_9cbc803d2ed4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂
open GlobalTheory.Published.AutFin
namespace GlobalTheory.CompanionTheory.Hypotheses₂
namespace _root_.PositivityTheory.RgHf
theorem _root_.solution : GlobalTheory.Published.HarishChandraFinite := by
  intro D θ hθ V U hU ε fr hfr W _ _ _ ρ hρ c
  exact HCF.Rg.finite_of_cusp_of_constTerm θ V U ε fr W ρ c (GlobalTheory.CompanionTheory.HCCusp.cuspFinite D θ hθ V U hU ε fr hfr W ρ hρ c)
    (ConstFin.Rg.finite_constTerm D θ hθ V U hU ε fr hfr W ρ hρ c)
end _root_.PositivityTheory.RgHf
end GlobalTheory.CompanionTheory.Hypotheses₂
