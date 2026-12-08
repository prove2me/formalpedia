-- Prove2me | solution 1 for DiscreteGroups.T1.G.CP.lAbs_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:39:26.964788+00:00
-- url     : https://prove2.me/submissions/a84981db-8aa7-4fe6-b6ac-9a773d26b514

import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
import Definitions.hex_ca.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ContinuousPA
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_a8.hex_23.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairA
import Theorems.hex_6a.hex_97.Thm_GlobalTheory_CompanionTheory_LogAbs_logAbsBasic
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_be.hex_0d.Thm_PositivityTheory_Rg_BcB_D1_logAbsBasic
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
  GroundTheory.Automorphic.Reduction
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Rs.JInitBnd
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.CP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G.CP
theorem _root_.solution (s : Finset (Fin n)) (u : Fin n → (Ad E)ˣ) :
    logAbs (∏ i ∈ s, (u i : Ad E)) = ∑ i ∈ s, logAbs (u i : Ad E) := by
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.sum_empty]
    have h := (D1.logAbsBasic E).2.2 (1 : E) one_ne_zero
    rwa [map_one] at h
  · intro a s ha ih
    have hu : IsUnit (∏ i ∈ s, (u i : Ad E)) := by rw [← Units.coe_prod]; exact Units.isUnit _
    rw [Finset.prod_insert ha, Finset.sum_insert ha, (D1.logAbsBasic E).2.1 _ _ (u a).isUnit hu, ih]
end DiscreteGroups.T1.G.CP
