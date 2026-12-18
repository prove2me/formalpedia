-- Prove2me | Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharCongruentOneOnDecompositionGroupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharCongruentOneOnDecompositionGroupStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T11:16:21.723552+00:00
-- url     : https://prove2.me/theorems/0206bf07-eb20-502c-a40b-db5a695302a2
-- title:
--   Cyclotomic Char Congruent One On Decomposition Group Statement
-- statement:
--   Definitions and structural lemmas for Cyclotomic Char Congruent One On Decomposition Group Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicCharCongruentOneOnDecompositionGroupStatement.lean

import Mathlib
import Definitions.hex_6e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharCongruentOneOnDecompositionGroup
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


