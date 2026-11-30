-- Prove2me | Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:12:24.326661+00:00
-- url     : https://prove2.me/theorems/0de988fc-8037-4159-b461-11f55241b192
-- title:
--   Power Sum Decomposition Homogeneous
-- statement:
--   Definitions and structural lemmas for Power Sum Decomposition Homogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSumDecompositionHomogeneous.lean

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly.CoinvTop
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
def pSumIdeal (ι : Type) [Fintype ι] (N : ℕ) : Ideal (Pol ι N) where
  carrier := {F | ∃ Q : ι → ℕ → Pol ι N, F = ∑ τ : ι, ∑ k ∈ Finset.Icc 1 N, pSum τ k * Q τ k}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨Q, rfl⟩ ⟨Q', rfl⟩
    exact ⟨Q + Q', by simp [mul_add, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨Q, rfl⟩
    refine ⟨fun τ k => c * Q τ k, ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun k _ => ?_
    ring
end GlobalTheory.FlagPoly.CoinvTop


