-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.isTest2J_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:58:05.267762+00:00
-- url     : https://prove2.me/submissions/005035a5-1549-4e9a-9b40-d6bc3918a690

import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PSumH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution {φ : GA E a × GA E b → ℂ} {r r' : ℝ} (h : IsTest2J φ r) (hr : r ≤ r') : IsTest2J φ r' :=
  ⟨⟨h.cont, h.supp, fun g hg => ⟨(h.size g hg).1.trans hr, (h.size g hg).2.trans hr⟩, h.test₁, h.test₂⟩, h.level⟩
end PositivityTheory.Rg.BcB.CG
