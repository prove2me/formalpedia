-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.loop_hypothesis_of_scale_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:32:05.983206+00:00
-- url     : https://prove2.me/submissions/dea192bf-a12d-430e-b8fd-d014bfbc8c81

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT : ℝ} (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (hm : Cl ≤ C' * (D.R.m : ℝ)) (hk3 : (3 : ℝ) ≤ (D.R.k : ℝ)) :
    Cl * ((D.R.m : ℝ) ^ 6 * large₂.sc.L) ≤ (D.R.k : ℝ) * Real.log (D.R.k : ℝ) := by
  obtain ⟨h1, h2, h3, _⟩ := hH
  have hC' : 0 < C' := by have := large₂.CGam_pos; linarith
  have hL : 0 ≤ large₂.sc.L := by
    unfold Scale.L; exact Real.rpow_nonneg (by have := large₂.sc.one_lt_alt; linarith) _
  have hm2 : (2 : ℝ) ≤ (D.R.m : ℝ) := by exact_mod_cast D.R.two_le_m
  have hf : (D.R.m : ℝ) ^ 4 ≤ (D.R.f : ℝ) := by exact_mod_cast h3
  have hlog : 1 ≤ Real.log (D.R.k : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hk0 : (0 : ℝ) ≤ (D.R.k : ℝ) := by linarith
  have s1 : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * Real.log (D.R.k : ℝ) := by nlinarith
  have hm6 : 0 ≤ (D.R.m : ℝ) ^ 6 * large₂.sc.L := by positivity
  have s2 : C' * (D.R.m : ℝ) ^ 5 * (D.R.m : ℝ) ^ 4 * large₂.sc.L ≤ C' * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L := by
    apply mul_le_mul_of_nonneg_right _ hL
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  have s3 : Cl * ((D.R.m : ℝ) ^ 6 * large₂.sc.L) ≤ C' * (D.R.m : ℝ) ^ 5 * (D.R.m : ℝ) ^ 4 * large₂.sc.L := by
    have e : C' * (D.R.m : ℝ) ^ 5 * (D.R.m : ℝ) ^ 4 * large₂.sc.L =
        (C' * (D.R.m : ℝ) * (D.R.m : ℝ) ^ 2) * ((D.R.m : ℝ) ^ 6 * large₂.sc.L) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hm6
    have hp : 0 ≤ C' * (D.R.m : ℝ) := by positivity
    have h4 : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith [h2]
end Formalism.MainNotions.BridgeLemma
