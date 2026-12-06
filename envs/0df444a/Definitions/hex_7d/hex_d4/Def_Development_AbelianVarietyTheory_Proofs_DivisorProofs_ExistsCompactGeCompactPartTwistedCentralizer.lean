-- Prove2me | Definitions.hex_7d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactGeCompactPartTwistedCentralizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactGeCompactPartTwistedCentralizer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:13:50.398528+00:00
-- url     : https://prove2.me/theorems/7dd44a7d-48bf-50ef-8f77-43682e1fcd83
-- title:
--   Exists Compact Ge Compact Part Twisted Centralizer
-- statement:
--   Definitions and structural lemmas for Exists Compact Ge Compact Part Twisted Centralizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactGeCompactPartTwistedCentralizer.lean

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_aa.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralPropertiesStatement
import Definitions.hex_07.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsCompactClosureZpowersStatement
import Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedOfIsIntegralStatement
import Definitions.hex_22.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactGLBoundedEntriesCompletionFinitePlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
namespace GlobalTheory.CptTorus
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.CptTorus


