-- Prove2me | Definitions.hex_e6.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEigenSubDegreeEq
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEigenSubDegreeEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:49:56.761764+00:00
-- url     : https://prove2.me/theorems/e6221f41-dbb8-5051-be98-23eb443cc060
-- title:
--   Conjugate Eigen Sub Degree Eq
-- statement:
--   Definitions and structural lemmas for Conjugate Eigen Sub Degree Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ConjugateEigenSubDegreeEq.lean

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_29.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSplitInjectiveAndExists
import Definitions.hex_a1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactEigenSubDegreeStatement
import Definitions.hex_05.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenspaceFrobeniusTwistStatement
import Definitions.hex_5f.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualEigenSubDegreeTransposeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
namespace GlobalTheory.CompanionTheory.Ar.Crv.ConjEq
variable {K : Type} [Field K]
section Data
variable (C : ACurve K) {p : ℕ} {O : Type} [CommRing O] [StarRing O] {d : ℕ}
  (D : ConjData C p O d)
variable {k S : Type} [Field k] [Algebra k K] [Fintype S] (χ : S → (O →+* k))
end Data
end GlobalTheory.CompanionTheory.Ar.Crv.ConjEq


