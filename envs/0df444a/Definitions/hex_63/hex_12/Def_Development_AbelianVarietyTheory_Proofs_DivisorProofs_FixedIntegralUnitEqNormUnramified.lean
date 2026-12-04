-- Prove2me | Definitions.hex_63.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedIntegralUnitEqNormUnramified
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedIntegralUnitEqNormUnramified
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:06:11.285474+00:00
-- url     : https://prove2.me/theorems/63121a58-a6b5-50ae-98a3-247e629f8888
-- title:
--   Fixed Integral Unit Eq Norm Unramified
-- statement:
--   Definitions and structural lemmas for Fixed Integral Unit Eq Norm Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedIntegralUnitEqNormUnramified.lean

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_24.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMulStarEqOfNormOneUnramifiedQuadratic
import Definitions.hex_12.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocallyCompactOfComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
namespace GlobalTheory.UnitLemma
end GlobalTheory.UnitLemma


