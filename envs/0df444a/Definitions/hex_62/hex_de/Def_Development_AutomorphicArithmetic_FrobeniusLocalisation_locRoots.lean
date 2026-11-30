-- Prove2me | Definitions.hex_62.hex_de.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_locRoots
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_locRoots
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:28:31.471715+00:00
-- url     : https://prove2.me/theorems/62dee9ba-e444-4578-9584-a1a54f003fcb
-- title:
--   loc Roots
-- statement:
--   Definitions and structural lemmas for loc Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/locRoots.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_4a.hex_2b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_locOnto
import Definitions.hex_4f.hex_ac.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_RootEqOfSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField Ideal Formalism.HC Formalism.FrobeniusOrbits
open scoped Pointwise
section
open Formalism.HC.Der Formalism.TwoAdicCyclotomicDecomposition
end


