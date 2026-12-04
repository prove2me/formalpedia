-- Prove2me | solution 1 for Formalism.L2.SG.KappaOffDiagonal.kppOffC_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:45:41.55225+00:00
-- url     : https://prove2.me/submissions/9dfcdcc2-195c-4443-bde5-c595ecfdf8c0

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KappaOffDiagonal
import Theorems.hex_90.hex_31.Thm_Formalism_L2_SG_KappaOffDiagonal_words_differ
import Theorems.hex_f9.hex_54.Thm_Formalism_L2_SG_KappaOffDiagonal_kppTermZero_of_cut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace Formalism.L2.SG.KappaOffDiagonal
theorem _root_.solution (hFold : FoldOKC) (hFE : FundExistsC) (hOI : OOIntAllC) (hV : LemmaVC)
    (hRR : RelRepC) (hCov : CovRepC) (hSch : SchurNFC) : Formalism.L2.SG.RowsConc.KppOffC := by
  intro Cg cb Cw cT CT C0
  refine ⟨0, 0, ?_⟩
  intro C' Cl _ _ D large₂ X Y u u' hH hT huu
  have hWu := hT.2.2.2.2.1
  have hFu := hFold D X Y u hT.1 hWu
  have hFu' := hFold D X Y u' hT.1 hWu
  exact kppTermZero_of_cut hRR hCov hSch hV Y (words_differ hH huu) (hFE D X Y u u')
    (hOI D X Y u u' hFu hFu' (hFE D X Y u u'))
end Formalism.L2.SG.KappaOffDiagonal
