-- Prove2me | Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:59:34.753513+00:00
-- url     : https://prove2.me/theorems/5a9b6a7d-3024-421b-8c14-27c08d7d0a8f
-- title:
--   Factorial Truncated Log Additivity Defect Coeff Dvd
-- statement:
--   Definitions and structural lemmas for Factorial Truncated Log Additivity Defect Coeff Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FactorialTruncatedLogAdditivityDefectCoeffDvd.lean

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU MvPolynomial Finset
namespace GlobalTheory.LogUIntg
def Good (n : ℕ) (f : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ i j : ℕ, n ≤ i + j → ((n.factorial * ((n - 1) / 2).factorial : ℕ) : ℤ) ∣
    ((i.factorial * j.factorial : ℕ) : ℤ) * coeff (Finsupp.single 0 i + Finsupp.single 1 j) f
end GlobalTheory.LogUIntg


