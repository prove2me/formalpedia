-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.absEig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:32:31.162804+00:00
-- url     : https://prove2.me/submissions/edbd1e65-383f-4513-bd12-f4624844f22b

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_a2.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_ExtremeU
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_79.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantHeckeOperatorsCommuteStatement
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4c.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_AbsEigB
import Theorems.hex_9b.hex_d9.Thm_PositivityTheory_Rg_BcB_F_Eig_InertBorelEigenvalueBounds_main_D
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_ee.hex_28.Thm_PositivityTheory_SphericalProduct_extremeU
import Theorems.hex_16.hex_04.Thm_PositivityTheory_SphericalProduct_iwahori_u


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG PositivityTheory.SphericalProduct
open scoped Classical
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig
namespace PositivityTheory.Rg.BcB.F.Eig
theorem _root_.solution : AbsEig := by
  intro L _ _ _ ϖ σ q n V _ _ ρ α hU hA hI hS
  obtain ⟨β, hW, hmono, hge, f, hf, hfe⟩ := extremeU L ϖ σ q n V ρ α hU hA hI hS
  refine ⟨β, hW, hmono, hge, ?_⟩
  obtain ⟨D, hDJ, hDN, hDNm, hDT⟩ := iwahori_u L ϖ σ q hU n
  rw [← hDJ]
  exact InertBorelEigenvalueBounds.main_D hU D hDJ hDN hDNm hDT ρ hA hS.1 β f hf hfe
end PositivityTheory.Rg.BcB.F.Eig
