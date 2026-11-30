-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_nu_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:21:10.662316+00:00
-- url     : https://prove2.me/submissions/1212307e-c513-4a6c-afe7-5891336070b0

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_78.hex_ea.Thm_Formalism_MainNotions_flipTwoThree_b_nuN_cast
import Theorems.hex_4a.hex_ff.Thm_Formalism_MainNotions_flipTwoThree_b_wJ_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {D : D7} {u : D.what₂.Word} {Cn x b b' Sc eta : ℝ} (hw : Wts D u Cn x b b' Sc eta) (τ : D.what₂.Tau)
    {j : ℕ} (hj : j < D.R.m) (i : Fin (D.R.N j)) (hi : ¬ i.1 < D.R.k) :
    ((nuN D u τ j i : ℕ) : ℝ) ≤ eta := by
  rw [b_nuN_cast D u τ hj i]
  unfold lamLiftN
  rw [if_neg hi]
  have hb := D.R.blk_lt hj.le i hi
  have h1 := b_wJ_mono hw τ (Nat.zero_le _) hb
  have h2 := b_wJ_mono hw τ (show j ≤ D.R.m - 1 by omega) (by omega)
  have h3 := (hw τ).2.2.2.2.2.2.2
  have h1' : (wJ D u τ 0 : ℝ) ≤ (wJ D u τ ((i.1 - D.R.k) / (D.R.t + 1)) : ℝ) := by exact_mod_cast h1
  have h2' : (wJ D u τ j : ℝ) ≤ (wJ D u τ (D.R.m - 1) : ℝ) := by exact_mod_cast h2
  push_cast at h3 ⊢
  linarith
end Formalism.MainNotions.flipTwoThree
