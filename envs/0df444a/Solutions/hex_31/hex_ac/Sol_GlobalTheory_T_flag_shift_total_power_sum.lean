-- Prove2me | solution 1 for GlobalTheory.T.flag_shift_total_power_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:33:29.619441+00:00
-- url     : https://prove2.me/submissions/611ae6ea-f596-48cb-96e6-caa6270fb83f

import Mathlib
import Definitions.hex_c3.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalPowerSum
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_b6.hex_63.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalPowerSumStatement
import Theorems.hex_4f.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Top_sh_tot_pk_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (τ σ : Ψ) (k : ℕ) (Q : RP Ψ N), 1 ≤ k → Sh j σ (pk τ k * Q) = (if σ = τ then k * degFl (pkLow j τ (k - 1) * Q) else 0) ∧ Tot σ (pk τ k * Q) = (if σ = τ ∧ k = 1 then N * degFl Q else 0) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.sh_tot_pk_mul | exact GlobalTheory.CompanionTheory.Ar.Top.sh_tot_pk_mul | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.sh_tot_pk_mul <;> assumption)
end _root_.GlobalTheory.T
