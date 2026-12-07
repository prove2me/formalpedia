-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.pf_AdTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:05.171817+00:00
-- url     : https://prove2.me/submissions/1aaa284e-4d4e-453a-9bac-8a0bf581865b

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_fa.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceAdelicGLCmField
import Definitions.hex_d0.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PAdTop
import Theorems.hex_a1.hex_c6.Thm_PositivityTheory_Rg_BcB_CV_AdelicTopology_discrete_ratCent
import Theorems.hex_c2.hex_db.Thm_PositivityTheory_Rg_BcB_CV_AdelicTopology_countable_ratCent
import Theorems.hex_d8.hex_d3.Thm_GlobalTheory_CompanionTheory_KerTwFin_continuous_thetaA
import Theorems.hex_70.hex_d2.Thm_GlobalTheory_CompanionTheory_UnfoldCut_locallyCompact_GA
import Theorems.hex_0a.hex_65.Thm_GlobalTheory_CompanionTheory_UnfoldCut_secondCountable_GA
import Theorems.hex_37.hex_93.Thm_GlobalTheory_CompanionTheory_UnfoldCut_t2Space_adelicGL_cmField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB
namespace PositivityTheory.Rg.BcB.CV
theorem _root_.solution : PositivityTheory.Rg.BcB.DegBdd → PositivityTheory.Rg.BcB.D4.RatDisc → PositivityTheory.Rg.BcB.CV.AdTop := by
  intro hD _ E _ _ _ n
  have := GlobalTheory.CompanionTheory.UnfoldCut.t2Space_adelicGL_cmField (E := E) (n := n)
  refine ⟨GlobalTheory.CompanionTheory.UnfoldCut.locallyCompact_GA, inferInstance, GlobalTheory.CompanionTheory.UnfoldCut.secondCountable_GA,
    GlobalTheory.CompanionTheory.KerTwFin.continuous_thetaA, fun W => ?_, fun d => ?_⟩
  · let _ : MeasurableSpace (GA E n) := borel _
    have : BorelSpace (GA E n) := ⟨rfl⟩
    exact ((hD E n).2 W).measurable
  · have := PositivityTheory.Rg.BcB.CV.AdelicTopology.discrete_ratCent d
    exact ⟨Subgroup.isClosed_of_discrete, inferInstance, PositivityTheory.Rg.BcB.CV.AdelicTopology.countable_ratCent d⟩
end PositivityTheory.Rg.BcB.CV
