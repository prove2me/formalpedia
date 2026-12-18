-- Prove2me | Definitions.hex_4d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowClosureAtPrimeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowClosureAtPrimeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:58:25.434614+00:00
-- url     : https://prove2.me/theorems/4d6f2062-db78-5a48-ba05-5f086b53e9cf
-- title:
--   Row Closure At Prime Statement
-- statement:
--   Definitions and structural lemmas for Row Closure At Prime Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowClosureAtPrimeStatement.lean

import Mathlib
import Definitions.hex_7e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowClosureAtPrime
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink


