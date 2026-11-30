-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.Th_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:18:55.736604+00:00
-- url     : https://prove2.me/submissions/b1061c86-5f3a-40f3-833b-6b7ddf335edc

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_08.hex_f6.Thm_Formalism_MainNotions_flipTwoThree_dens_le_of_sum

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
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) (X : KerData D u) (Cd : ℝ) (h5 : adm5 X Cd) (hS : ThetaSupremumBound D)
    (i : ℕ) (hi : i < D.R.m) (s) (L) (L') (hth : (D.fm u).thFree i s L L' = thetaLocalFactorAtIndex D u i s) (z) :
    dens D i s (X.Th i s L L') z ≤ Real.exp (Cd * D.R.f *
      ((D.R.m : ℝ) ^ 2 * D.R.N (i + 1) + (D.R.N i : ℝ) * D.R.N (i + 1)) *
      (Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1))) *
      ((4 : ℝ) ^ (D.R.f * D.R.N i * D.R.N (i + 1)) *
      (2 + 8 * ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) * D.host.v) ^ (D.R.f * D.R.N i * D.R.N (i + 1)) *
      thetaLocalFactorAtIndex D u i s ^ 2) := by
  obtain ⟨κ, n, c, x, hid, hb⟩ := h5 i hi s L L'
  have hM := fun z => hS i s (X.tor i s L L') (X.e0 i s L L') (X.initial_theta_admissible i hi s L L') z
  rw [← X.levelZeroComparison_norm i hi s L L', hth] at hM
  refine le_trans (dens_le_of_sum D i s _ _ κ n c x hid _ hM z) ?_
  refine mul_le_mul_of_nonneg_right hb ?_
  exact le_trans (by unfold dens; positivity) (hM 0)
end Formalism.MainNotions.flipTwoThree
