-- Prove2me | Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SkewHermitianDiagonalizable
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SkewHermitianDiagonalizable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:35:51.593996+00:00
-- url     : https://prove2.me/theorems/e0de169e-a729-5dac-80cd-f755685de901
-- title:
--   Skew Hermitian Diagonalizable
-- statement:
--   Definitions and structural lemmas for Skew Hermitian Diagonalizable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SkewHermitianDiagonalizable.lean

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.CommAlg
end GlobalTheory.CompanionTheory.CommAlg


