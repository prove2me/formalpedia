-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_rd_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:41:05.73818+00:00
-- url     : https://prove2.me/submissions/f466ae80-966c-465b-b2fb-9f46e3cbf3ca

import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Theorems.hex_4e.hex_71.Thm_Formalism_MainNotions_BridgeLemma_szf_finrankE
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) : (D.host.rdE ^ D.R.f) ^ 2 = |(NumberField.discr D.host.E : ℝ)| := by
  have hE := szf_finrankE D
  have hpos : 0 < Module.finrank ℚ D.host.E := Module.finrank_pos
  have hf : 0 < D.R.f := by omega
  have hx0 : (0 : ℝ) ≤ |(NumberField.discr D.host.E : ℝ)| := abs_nonneg _
  unfold Formalism.BasicNotions.Host.rdE
  rw [hE, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
  have hc : (1 : ℝ) / ((2 * D.R.f : ℕ) : ℝ) * ((D.R.f * 2 : ℕ) : ℝ) = 1 := by
    rw [mul_comm D.R.f 2]
    exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
  rw [hc, Real.rpow_one]
end Formalism.MainNotions.BridgeLemma
