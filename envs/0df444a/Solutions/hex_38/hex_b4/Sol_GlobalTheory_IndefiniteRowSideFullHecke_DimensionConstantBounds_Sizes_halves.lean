-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.Sizes.halves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:11.750603+00:00
-- url     : https://prove2.me/submissions/5e4f80e1-c9e8-43e2-8af5-4757368d717f

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Theorems.hex_aa.hex_43.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_f_pos
import Theorems.hex_4e.hex_ef.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_logdE_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
open Formalism.BasicNotions Formalism.MainNotions.WeightFamilies NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
namespace Sizes
theorem _root_.solution {D : D7} {L : SizeData₂ D} {C : ℝ} (h : Sizes L C) :
    logdE D ≤ 4 * (D.R.f : ℝ) * L.sc.L ∧ |L.logDerivativeAtOne| ≤ 2 * L.sc.L := by
  have hf : (0 : ℝ) < D.R.f := by exact_mod_cast f_pos D
  have h1 := h.2.1
  have h2 : 0 ≤ logdE D / (2 * (D.R.f : ℝ)) := div_nonneg (logdE_nonneg D) (by positivity)
  have h3 := abs_nonneg L.logDerivativeAtOne
  refine ⟨?_, by linarith⟩
  have h4 : logdE D / (2 * (D.R.f : ℝ)) ≤ 2 * L.sc.L := by linarith
  rw [div_le_iff₀ (by positivity)] at h4
  linarith
end Sizes
end GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
