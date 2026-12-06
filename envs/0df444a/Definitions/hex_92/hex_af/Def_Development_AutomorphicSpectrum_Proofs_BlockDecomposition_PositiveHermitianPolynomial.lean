-- Prove2me | Definitions.hex_92.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveHermitianPolynomial
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveHermitianPolynomial
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:03:49.117347+00:00
-- url     : https://prove2.me/theorems/92af44ff-7b5f-505f-a9c8-567f73ebfa9a
-- title:
--   Positive Hermitian Polynomial
-- statement:
--   Definitions and structural lemmas for Positive Hermitian Polynomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveHermitianPolynomial.lean

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_e7.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjSelfReciprocalOfDvdEllipticPolynomial
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct ComplexOrder ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField
noncomputable section
namespace GlobalTheory.CompanionTheory.PosDefNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.CompanionTheory.PosDefNorm
end


