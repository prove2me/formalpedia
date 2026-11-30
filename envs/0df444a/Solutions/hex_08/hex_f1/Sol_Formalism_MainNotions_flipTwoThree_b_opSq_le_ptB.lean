-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_opSq_le_ptB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:25:29.854548+00:00
-- url     : https://prove2.me/submissions/b17fd584-48a5-4178-8de6-5a772625d88d

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_2a.hex_30.Thm_Formalism_MainNotions_flipTwoThree_b_ptB_nonneg
import Theorems.hex_47.hex_eb.Thm_Formalism_BasicNotions_opNormAt_sq_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (h6 : adm6 D) (u : D.what₂.Word) (hP : (D.fm u).PRat) (s : D.what₂.LL →+* ℂ) :
    opSq D ((D.fm u).lat D.R.m) (D.fm u).ptLat s ((D.fm u).PtL hP) ≤ ptB D u := by
  obtain ⟨h', hb⟩ := h6 u
  exact opNormAt_sq_le _ _ _ _ ((D.fm u).lat_good D.R.m).1 (InfinitePlace.mk s)
    (IsTotallyComplex.isComplex _) ((D.fm u).PtL hP) _ (b_ptB_nonneg D u) (hb (InfinitePlace.mk s))
end Formalism.MainNotions.flipTwoThree
