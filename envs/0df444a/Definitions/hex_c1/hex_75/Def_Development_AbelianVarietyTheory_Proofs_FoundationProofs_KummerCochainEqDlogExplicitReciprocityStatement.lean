-- Prove2me | Definitions.hex_c1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogExplicitReciprocityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogExplicitReciprocityStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T18:52:00.231512+00:00
-- url     : https://prove2.me/theorems/c1754bd4-f459-5965-aa25-ffdc35d58aa7
-- title:
--   Kummer Cochain Eq Dlog Explicit Reciprocity Statement
-- statement:
--   Definitions and structural lemmas for Kummer Cochain Eq Dlog Explicit Reciprocity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCochainEqDlogExplicitReciprocityStatement.lean

import Mathlib
import Definitions.hex_04.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogExplicitReciprocity
import Definitions.hex_92.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTLawAt
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ
open scoped Matrix


