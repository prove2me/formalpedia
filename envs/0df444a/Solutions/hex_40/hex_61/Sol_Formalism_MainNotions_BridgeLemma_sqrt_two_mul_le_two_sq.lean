-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.sqrt_two_mul_le_two_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:24.629984+00:00
-- url     : https://prove2.me/submissions/04ece0f6-8dfc-493d-82a4-1f81f6f42e73

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {n q : ℕ} (hn : 1 ≤ n) (hq2 : q ^ 2 ≤ n) : Real.sqrt (2 * (q : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : (q : ℝ) ≤ n := by
    have : q ≤ n := le_trans (Nat.le_self_pow (by norm_num) q) hq2
    exact_mod_cast this
  have h2 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hnR (by norm_num)
  calc 2 * (q : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by linarith
    _ ≤ (2 * (n : ℝ) ^ 2) ^ 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
        nlinarith
end Formalism.MainNotions.BridgeLemma
