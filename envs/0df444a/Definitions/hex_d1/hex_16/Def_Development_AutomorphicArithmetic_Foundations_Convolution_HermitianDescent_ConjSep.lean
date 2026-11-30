-- Prove2me | Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:24:16.71804+00:00
-- url     : https://prove2.me/theorems/d116de4c-b717-580e-9b31-e23c3284e8fd
-- title:
--   Conj Sep
-- statement:
--   Definitions and structural lemmas for Conj Sep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/ConjSep.lean

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_8c.hex_4b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGFree
import Definitions.hex_df.hex_86.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DvdOfAeval
import Definitions.hex_da.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
section
variable {R : Type} [CommRing R] {n : ℕ}
def kry (g : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (g ^ (j : ℕ) *ᵥ v) i
noncomputable def pol (c : Fin n → R) : R[X] := ∑ j : Fin n, monomial (j : ℕ) (c j)
end
section
variable {K : Type} [Field K] {n : ℕ}
end
end UpperTheory.ConvolutionTheory.D


