-- Prove2me | Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLaws
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLaws
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:15.361806+00:00
-- url     : https://prove2.me/theorems/dd32da89-4381-42db-af69-dd9a5b341363
-- title:
--   Two Var Poly Subst Matrix Basic Laws
-- statement:
--   Definitions and structural lemmas for Two Var Poly Subst Matrix Basic Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoVarPolySubstMatrixBasicLaws.lean

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
namespace GlobalTheory.KZ.SlPLaws
open MvPolynomial
variable {R : Type} [CommRing R]
end GlobalTheory.KZ.SlPLaws
namespace GlobalTheory.KZ
end GlobalTheory.KZ


