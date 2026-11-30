-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_wJ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:05.471776+00:00
-- url     : https://prove2.me/submissions/a9c1cec4-f5d9-41cd-a32a-803629b91fc9

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_33.hex_37.Thm_Formalism_MainNotions_flipTwoThree_b_nums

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
theorem _root_.solution {D : D7} {u : D.what₂.Word} {T g1 g2 : ℕ} {Cn x b L b' Sc eta : ℝ}
    (h : Nums D T g1 g2 Cn x b L b' Sc eta) (hw : Wts D u Cn x b b' Sc eta) (τ : D.what₂.Tau) (j : ℕ) (hj : j < D.R.m) :
    (wJ D u τ j : ℝ) ≤ 2 * b := by
  obtain ⟨hL1, hCn, hb4, hbb, hN, hsm, -, -⟩ := b_nums h
  have hSc : 1 ≤ Sc := h.2.2.2.2.2.2.1
  have hmt : (0 : ℝ) ≤ D.R.m * D.R.t := by positivity
  obtain ⟨-, -, -, -, h5, h6, -, -⟩ := hw τ
  by_cases ht : IsThick D τ
  · have := (h6 ht j hj).2
    linarith
  · have := h5 ht j hj
    linarith
end Formalism.MainNotions.flipTwoThree
