-- Prove2me | Definitions.hex_a2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffHasSumUntiltFrobeniusCombination
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffHasSumUntiltFrobeniusCombination
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:33:38.048835+00:00
-- url     : https://prove2.me/theorems/a210ad17-99c5-58b7-aa27-35265c6f7e68
-- title:
--   Exists Coeff Has Sum Untilt Frobenius Combination
-- statement:
--   Definitions and structural lemmas for Exists Coeff Has Sum Untilt Frobenius Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoeffHasSumUntiltFrobeniusCombination.lean

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_10.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobeniusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.PSer
theorem emod_toNat_lt (h : ℕ) (hh : 1 ≤ h) (k : ℤ) : (k % (h : ℤ)).toNat < h := by
  have h0 : (0 : ℤ) < h := by exact_mod_cast hh
  have := Int.emod_lt_of_pos k h0
  have := Int.emod_nonneg k h0.ne'
  omega
def reCoef (l : ℕ) [Fact l.Prime] (h : ℕ) (hh : 1 ≤ h) (μ : Fin h → ℂ_[l]) (k : ℤ) : ℂ_[l] :=
  (l : ℂ_[l]) ^ (-(k / (h : ℤ))) * μ ⟨(k % (h : ℤ)).toNat, emod_toNat_lt h hh k⟩
end GlobalTheory.PSer
end


