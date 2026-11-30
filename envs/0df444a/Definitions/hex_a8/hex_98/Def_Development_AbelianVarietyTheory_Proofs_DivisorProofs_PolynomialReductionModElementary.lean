-- Prove2me | Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementary
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:23:17.697277+00:00
-- url     : https://prove2.me/theorems/a898778d-11a1-43d8-ab95-12c40ef68475
-- title:
--   Polynomial Reduction Mod Elementary
-- statement:
--   Definitions and structural lemmas for Polynomial Reduction Mod Elementary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialReductionModElementary.lean

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.ArtinSpan
section General
open Polynomial
variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] {N : ℕ}
def artinSpan (R : Type*) [CommRing R] [Algebra R Q] (x : Fin N → Q) (j : ℕ) : Submodule R Q :=
  Submodule.span R {a | ∃ m : Fin N → ℕ, (∀ i, m i ≤ (i : ℕ)) ∧ (∀ i : Fin N, (i : ℕ) < j → m i = 0) ∧
    a = ∏ i, x i ^ m i}
end General
end GlobalTheory.ArtinSpan


