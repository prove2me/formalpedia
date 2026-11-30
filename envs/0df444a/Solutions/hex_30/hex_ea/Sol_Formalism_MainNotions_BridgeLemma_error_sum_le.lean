-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.error_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:30:16.48428+00:00
-- url     : https://prove2.me/submissions/32e45be5-82b4-431e-8f26-6d42726c5a3f

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Theorems.hex_b2.hex_49.Thm_Formalism_MainNotions_BridgeLemma_prime_ideal_norm_rpow_sum_le
import Theorems.hex_1a.hex_21.Thm_Formalism_MainNotions_BridgeLemma_finrank_base_field_eq_degree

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
open NumberField IsDedekindDomain Ideal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Ce : ℝ) (hCe : 0 ≤ Ce) (hk : (2 : ℝ) ≤ (D.R.k : ℝ) - 2 * D.R.rS - 3) :
    Formalism.MainNotions.S.eSum D Ce ≤ Ce * ((D.R.f : ℝ) * 2 ^ (2 - ((D.R.k : ℝ) - 2 * D.R.rS - 3))) := by
  unfold Formalism.MainNotions.S.eSum
  refine mul_le_mul_of_nonneg_left ?_ hCe
  have h := prime_ideal_norm_rpow_sum_le D.host.F ((D.R.k : ℝ) - 2 * D.R.rS - 3) hk
  rw [finrank_base_field_eq_degree D] at h
  exact h
end Formalism.MainNotions.BridgeLemma
