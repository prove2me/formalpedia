-- Prove2me | Definitions.hex_26.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_StarS
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_StarS
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T03:16:06.003484+00:00
-- url     : https://prove2.me/theorems/2676099b-1a53-50ac-ac60-4e4a41586a37
-- title:
--   Star S
-- statement:
--   Definitions and structural lemmas for Star S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/StarS.lean

import Definitions.hex_85.hex_7a.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowAtOfSetup
import Definitions.hex_af.hex_b8.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink


