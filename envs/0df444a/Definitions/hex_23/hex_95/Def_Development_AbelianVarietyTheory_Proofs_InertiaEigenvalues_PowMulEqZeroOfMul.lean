-- Prove2me | Definitions.hex_23.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulEqZeroOfMul
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulEqZeroOfMul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:01:29.149346+00:00
-- url     : https://prove2.me/theorems/23957bf5-a20b-4b13-b2d9-a1e5cf51d08f
-- title:
--   Pow Mul Eq Zero Of Mul
-- statement:
--   Definitions and structural lemmas for Pow Mul Eq Zero Of Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMulEqZeroOfMul.lean

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_5f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2BoundedTwist
import Definitions.hex_aa.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPowMovesPadicRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
namespace GlobalTheory.UnramifiedH2Bound
open GlobalTheory.ShapeNeg GlobalTheory.CyclotomicH2Bound
end GlobalTheory.UnramifiedH2Bound


