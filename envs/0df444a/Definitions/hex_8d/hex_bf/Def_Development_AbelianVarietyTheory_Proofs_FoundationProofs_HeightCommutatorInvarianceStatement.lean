-- Prove2me | Definitions.hex_8d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightCommutatorInvarianceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightCommutatorInvarianceStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T10:16:05.549125+00:00
-- url     : https://prove2.me/theorems/8dbf46b7-3c61-5992-874b-b0ad4f7a8a52
-- title:
--   Height Commutator Invariance Statement
-- statement:
--   Definitions and structural lemmas for Height Commutator Invariance Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeightCommutatorInvarianceStatement.lean

import Mathlib
import Definitions.hex_03.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightCommutatorInvariance
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix


