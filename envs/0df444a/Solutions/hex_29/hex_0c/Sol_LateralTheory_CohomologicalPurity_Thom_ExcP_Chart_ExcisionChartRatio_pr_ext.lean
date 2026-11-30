-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.pr_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:11:10.212227+00:00
-- url     : https://prove2.me/submissions/57433354-abb6-4880-ab17-b3aa7a855ac1

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
import Theorems.hex_8b.hex_f6.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_ev_fst
import Theorems.hex_74.hex_c5.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_ev_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
theorem _root_.solution {X Y : Spc} (n : SimplexCategoryᵒᵖ) (U : Scheme.{0}ᵒᵖ) (w w' : ((X ⨯ Y).obj n).obj U)
    (h1 : ((prod.fst : X ⨯ Y ⟶ X).app n).app U w = ((prod.fst : X ⨯ Y ⟶ X).app n).app U w')
    (h2 : ((prod.snd : X ⨯ Y ⟶ Y).app n).app U w = ((prod.snd : X ⨯ Y ⟶ Y).app n).app U w') : w = w' := by
  apply (mono_iff_injective (preservesLimitIso (ev n U) (pair X Y)).hom).1 inferInstance
  apply Types.limit_ext
  rintro ⟨_ | _⟩
  · rw [ev_fst, ev_fst, h1]
  · rw [ev_snd, ev_snd, h2]
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
