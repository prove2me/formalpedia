-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.sumFormOfLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:10:46.809897+00:00
-- url     : https://prove2.me/submissions/410b1d40-246f-4069-9376-5a929e0424a9

import Definitions.hex_ba.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermStep
import Definitions.hex_de.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCFinal
import Theorems.hex_f5.hex_5d.Thm_Formalism_FourierDecayAlt_P_PBC_sumFormConcrete_of
import Theorems.hex_76.hex_f0.Thm_Formalism_FourierDecayAlt_P_PBC_pbc_blockLatV
import Theorems.hex_55.hex_00.Thm_Formalism_FourierDecayAlt_P_PBC_pbc_lstdSum
import Theorems.hex_81.hex_81.Thm_Formalism_FourierDecayAlt_P_PBC_pbc_sizesSup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution : KB.SumFormOfLoc := by
  obtain ⟨Cs, hCs1, hCs⟩ := pbc_lstdSum
  obtain ⟨B, hB1, hSzAll⟩ := pbc_sizesSup Cs hCs1
  obtain ⟨A, hA1, hBLall⟩ := pbc_blockLatV
  refine ⟨max A B, le_max_of_le_left hA1, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ S X Λ hg1 hg2 hU hpos hG hI hW hXt hL hΛt hthr hGL
  exact sumFormConcrete_of S hg1 hg2 hU hpos hI X hW hXt Λ hL hΛt hthr hGL Cs hCs1
    (fun R g L hR hg hL => hCs S.f R g L hR hg hL) B hB1
    (fun b n hb hn => hSzAll E Wp Wq S hg1 hg2 hU b n hb hn fun v => hthr b n v hb hn) A hA1
    (fun b s hb hs => hBLall E Wp Wq S hg1 hg2 hU b s hb hs) (max A B) (le_max_left _ _) (le_max_right _ _)
end Formalism.FourierDecayAlt.P.PBC
