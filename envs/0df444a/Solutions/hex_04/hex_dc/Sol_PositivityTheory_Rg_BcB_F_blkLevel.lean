-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.blkLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:25.675089+00:00
-- url     : https://prove2.me/submissions/c61e11dd-74db-4e12-92ed-cd31f59eae05

import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_48.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelRowsColumnsSquareIntegrable
import Definitions.hex_c9.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_AdmissibleLeHolds
import Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_TopoThetaRCont
import Definitions.hex_f7.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
import Definitions.hex_cd.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_ConvTest
import Theorems.hex_f8.hex_7d.Thm_PositivityTheory_Rg_BcB_F_Sum_hfTop
import Theorems.hex_21.hex_f0.Thm_PositivityTheory_Rg_BcB_F_Sum_levLeft
import Theorems.hex_49.hex_2f.Thm_PositivityTheory_Rg_BcB_F_Sum_levRight
import Theorems.hex_31.hex_8c.Thm_PositivityTheory_Rg_BcB_F_Sum_adjMul
import Theorems.hex_f1.hex_fb.Thm_PositivityTheory_Rg_BcB_F_Sum_assoc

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
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution : BlockProductLevels := by
  intro E _ _ _ B ψ ψ' ψ'' h1 h2 h3
  haveI := B.hν
  haveI : BorelSpace (Hf E B.a B.b) := ⟨rfl⟩
  obtain ⟨_, _, _⟩ := Sum.hfTop E B.a B.b
  exact ⟨fun u hu x y g => Sum.levLeft B.ν ψ' hu x y g, fun u hu x y g => Sum.levRight B.ν ψ hu x y g,
    Sum.assoc B.ν h1 h2 h3, Sum.adjMul B.ν ψ ψ'⟩
end PositivityTheory.Rg.BcB.F
