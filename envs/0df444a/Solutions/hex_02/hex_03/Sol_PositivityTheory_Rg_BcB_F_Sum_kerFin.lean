-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Sum.kerFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:59:20.213349+00:00
-- url     : https://prove2.me/submissions/3ae4092d-7df3-4327-9b6d-1d40e45f65e3

import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_48.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelRowsColumnsSquareIntegrable
import Definitions.hex_c9.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_AdmissibleLeHolds
import Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_TopoThetaRCont
import Definitions.hex_f7.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
import Definitions.hex_cd.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_ConvTest
import Theorems.hex_e3.hex_bb.Thm_GlobalTheory_CompanionTheory_KernelBasic_kerBasic
import Theorems.hex_7c.hex_5f.Thm_PositivityTheory_Rg_BcB_E1_kerBasic
import Theorems.hex_23.hex_b1.Thm_PositivityTheory_Rg_BcB_E1_ratProper_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Sum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.Sum
theorem _root_.solution (D : Dom E a b) {φ : H E a b → ℂ} (hφ : IsTestH φ) (x y : H E a b) :
    (Function.support fun γ : ratH E a b => φ (x⁻¹ * (γ : H E a b) * y)).Finite :=
  (E1.kerBasic (E1.ctx E1.ratProper_holds D) φ hφ).1 x y
end PositivityTheory.Rg.BcB.F.Sum
