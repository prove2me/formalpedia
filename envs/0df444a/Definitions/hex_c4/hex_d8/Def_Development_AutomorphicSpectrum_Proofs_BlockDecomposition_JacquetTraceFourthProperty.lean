-- Prove2me | Definitions.hex_c4.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetTraceFourthProperty
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetTraceFourthProperty
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:07:16.421531+00:00
-- url     : https://prove2.me/theorems/c4d87568-caa4-47dc-857e-7277cb64e616
-- title:
--   Jacquet Trace Fourth Property
-- statement:
--   Definitions and structural lemmas for Jacquet Trace Fourth Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetTraceFourthProperty.lean

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_03.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitDetKrylovMatrixOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.LeviDesc.Krylov
noncomputable section
namespace GlobalTheory.CompanionTheory.CharpolyConj
def compan {F : Type} [CommRing F] {r : ℕ} (P : F[X]) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun l j => if (j : ℕ) + 1 = r then -P.coeff l else if (l : ℕ) = (j : ℕ) + 1 then 1 else 0
end GlobalTheory.CompanionTheory.CharpolyConj


