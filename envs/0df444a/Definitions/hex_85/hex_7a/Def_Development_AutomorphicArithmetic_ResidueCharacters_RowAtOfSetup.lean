-- Prove2me | Definitions.hex_85.hex_7a.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowAtOfSetup
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_RowAtOfSetup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T03:12:18.653815+00:00
-- url     : https://prove2.me/theorems/857a9d4f-fe3c-5525-a2a9-43156c33251b
-- title:
--   Row At Of Setup
-- statement:
--   Definitions and structural lemmas for Row At Of Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/RowAtOfSetup.lean

import Mathlib
import Definitions.hex_5a.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowDef
import Definitions.hex_a8.hex_47.Def_Development_AutomorphicArithmetic_ResidueCharacters_ConclusionSplitOfHub
import Definitions.hex_a5.hex_2e.Def_Development_AutomorphicArithmetic_ResidueCharacters_PlaceTypeConj
import Definitions.hex_0a.hex_b4.Def_Development_AutomorphicArithmetic_ResidueCharacters_LenUnitInvariantsLe
import Definitions.hex_4f.hex_19.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocAll
import Definitions.hex_7f.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumRow
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink


