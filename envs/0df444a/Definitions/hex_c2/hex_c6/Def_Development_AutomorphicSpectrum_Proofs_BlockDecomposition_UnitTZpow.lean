-- Prove2me | Definitions.hex_c2.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitTZpow
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitTZpow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:02:49.743748+00:00
-- url     : https://prove2.me/theorems/c2c64ea5-a641-54e7-801d-b3b7310c8af8
-- title:
--   Unit TZpow
-- statement:
--   Definitions and structural lemmas for Unit TZpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitTZpow.lean

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_f8.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorGeneratedLiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
noncomputable section
namespace GlobalTheory.CompanionTheory.PerfBC
def unitT (R : Type) [CommRing R] : (R[T;T⁻¹])ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp
end GlobalTheory.CompanionTheory.PerfBC


