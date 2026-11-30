-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.sze_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:19:18.814471+00:00
-- url     : https://prove2.me/submissions/c84ca481-3bcf-45de-ac78-4ba53d1b50c6

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b5.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaBoundOnBoundary
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_ae.hex_35.Thm_Formalism_MainNotions_BridgeLemma_one_lt_b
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT : ℝ}
    (hh : LocalBesselAndTopKernel.hyp D large₂ C0 C' Cl Cg cb Cu cT CT) :
    (∀ (τ : D.what₂.Tau) (w : D.what₂.Word), ¬ IsTop D τ → uOne D w τ D.R.k = vOne D τ (D.R.k - 1) - 1 / 2) ∧
      1 ≤ D.host.v ∧ 25 ≤ gg D := by
  obtain ⟨hD, hH, -⟩ := hh
  unfold StandingNumericalData at hD
  obtain ⟨-, -, -, -, d5, -⟩ := hD
  unfold StandingHypotheses at hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, h14, -, -, -, -, h19, -⟩ := hH
  refine ⟨fun τ w => d5 w τ, h19, ?_⟩
  have hk : (5 : ℝ) ≤ D.R.k := by exact_mod_cast five_le_k D
  have hb := (one_lt_b large₂).le
  have hkb : (5 : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := by nlinarith
  have h5 : (5 : ℝ) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := by
    calc (5 : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := hkb
      _ = ((D.R.k : ℝ) * large₂.sc.b) ^ 1 := (pow_one _).symm
      _ ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  unfold gg
  have a1 : (5 : ℝ) ≤ D.host.g 0 := le_trans h5 h12
  have a2 : (5 : ℝ) ≤ D.host.g 1 := le_trans h5 h14
  nlinarith
end Formalism.MainNotions.BridgeLemma
