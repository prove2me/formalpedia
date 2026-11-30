-- Prove2me | Definitions.hex_4b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEqOfValuedEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEqOfValuedEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:20:34.510333+00:00
-- url     : https://prove2.me/theorems/4b72783c-791d-598d-8aaa-503f34fc2c60
-- title:
--   Norm Eq Of Valued Eq
-- statement:
--   Definitions and structural lemmas for Norm Eq Of Valued Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEqOfValuedEq.lean

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GroundTheory.Global GroundTheory.Automorphic.GJMatrix GlobalTheory.HenQ
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc)
open scoped nonZeroDivisors
noncomputable section
namespace GlobalTheory.HenQ
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.HenQ


