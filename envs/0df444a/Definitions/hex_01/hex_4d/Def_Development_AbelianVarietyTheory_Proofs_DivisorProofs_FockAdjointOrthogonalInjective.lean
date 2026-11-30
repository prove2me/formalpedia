-- Prove2me | Definitions.hex_01.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjointOrthogonalInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjointOrthogonalInjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:08:46.590178+00:00
-- url     : https://prove2.me/theorems/014d058c-c0d9-5207-aa0e-2b5919371fd9
-- title:
--   Fock Adjoint Orthogonal Injective
-- statement:
--   Definitions and structural lemmas for Fock Adjoint Orthogonal Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAdjointOrthogonalInjective.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FockAdj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}
end GlobalTheory.FockAdj


