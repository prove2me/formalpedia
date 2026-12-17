-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.RS.leafMod_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:57.643624+00:00
-- url     : https://prove2.me/submissions/2c67b11f-4d71-40fb-86b4-f32a9668ff35

import Definitions.hex_c3.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_LeafSeparation_PLeafIso
import Definitions.hex_b8.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_LeafSeparation_PSepOfIso
import Definitions.hex_ab.hex_ff.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_LeafSeparation_LeafModHolds
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_62.hex_37.Thm_PositivityTheory_Rg_BcB_F_RS_Leaf_leafIso_of
import Theorems.hex_f3.hex_d8.Thm_PositivityTheory_Rg_BcB_F_RS_Leaf_sepOfIso_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
namespace PositivityTheory.Rg.BcB.F.RS
theorem _root_.solution : LeafMod := by
  intro E _ _ _ N V w σ hV hσ
  exact Leaf.sepOfIso_of _ _ _ V σ (fun g x hx => hV.stable (.fin (GlobalTheory.CuspRep.locGL E N w g)) x hx) (Leaf.leafIso_of E N V w σ hV hσ)
end PositivityTheory.Rg.BcB.F.RS
