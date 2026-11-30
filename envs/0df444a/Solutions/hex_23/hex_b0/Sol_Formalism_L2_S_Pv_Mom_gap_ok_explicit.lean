-- Prove2me | solution 1 for Formalism.L2.S.Pv.Mom.gap_ok_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:03:39.329817+00:00
-- url     : https://prove2.me/submissions/c581cb63-34f8-4822-bd17-5c869d6c2f9f

import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_97.hex_67.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NearParameterGap
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomTie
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
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
namespace Formalism.L2.S.Pv.Mom
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) : Formalism.FourierDecayAlt.ThreeDimData.GapOK k r (H0 k r) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hc : ((2 * r + 2 : ℕ) : ℝ) = 2 * ((r : ℝ) + 1) := by push_cast; ring
  have hcpos : (0 : ℝ) < 2 * ((r : ℝ) + 1) := by positivity
  have hsq : 0 < Real.sqrt (2 * ((r : ℝ) + 1)) := Real.sqrt_pos.mpr hcpos
  have hsq1 : 1 ≤ Real.sqrt (2 * ((r : ℝ) + 1)) := by
    rw [Real.one_le_sqrt]
    have := Nat.cast_nonneg (α := ℝ) r
    linarith
  have hrp : ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) =
      (2 * ((r : ℝ) + 1)) ^ 4 * Real.sqrt (2 * ((r : ℝ) + 1)) := by
    rw [hc, show (9 : ℝ) / 2 = ((4 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hcpos, Real.rpow_natCast,
      Real.sqrt_eq_rpow]
  have hH : H0 (j + 1) r = 250 * ((2 * ((r : ℝ) + 1)) ^ 4 * Real.sqrt (2 * ((r : ℝ) + 1))) *
      (3 * ((r : ℝ) + 1) * (2 * (r : ℝ) + (j : ℝ) + 2) ^ 2 + (2 * (r : ℝ) + (j : ℝ) + 2) ^ 3) := by
    unfold H0
    rw [hrp]
    push_cast
    ring
  have hA : Formalism.FourierDecayAlt.ThreeDimData.aOf r (H0 (j + 1) r) = 125 / 4 * (2 * ((r : ℝ) + 1)) ^ 4 *
      (3 * ((r : ℝ) + 1) * (2 * (r : ℝ) + (j : ℝ) + 2) ^ 2 + (2 * (r : ℝ) + (j : ℝ) + 2) ^ 3) := by
    rw [hH]
    unfold Formalism.FourierDecayAlt.ThreeDimData.aOf
    field_simp
    ring
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hH]
    have hX : 0 ≤ (2 * ((r : ℝ) + 1)) ^ 4 *
        (3 * ((r : ℝ) + 1) * (2 * (r : ℝ) + (j : ℝ) + 2) ^ 2 + (2 * (r : ℝ) + (j : ℝ) + 2) ^ 3) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsq1 hX
    have h2 : 120 * ((2 * r + (j + 1) + 1 : ℕ) : ℝ) ^ 3 ≤ 250 * ((2 * ((r : ℝ) + 1)) ^ 4 *
        (3 * ((r : ℝ) + 1) * (2 * (r : ℝ) + (j : ℝ) + 2) ^ 2 + (2 * (r : ℝ) + (j : ℝ) + 2) ^ 3)) := by
      rw [← sub_nonneg]
      push_cast
      ring_nf
      positivity
    nlinarith
  · rw [hA]
    unfold Formalism.FourierDecayAlt.ThreeDimData.Mexp Formalism.FourierDecayAlt.ThreeDimData.AS Formalism.FourierDecayAlt.ThreeDimData.AG Formalism.FourierDecayAlt.ThreeDimData.dN
    rw [← sub_nonneg]
    push_cast
    ring_nf
    positivity
  · rw [hA]
    unfold Formalism.FourierDecayAlt.ThreeDimData.AG
    rw [← sub_nonneg]
    push_cast
    ring_nf
    positivity
end Formalism.L2.S.Pv.Mom
