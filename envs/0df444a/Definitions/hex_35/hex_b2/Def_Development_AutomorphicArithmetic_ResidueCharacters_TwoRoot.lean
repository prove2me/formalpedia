-- Prove2me | Definitions.hex_35.hex_b2.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwoRoot
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_TwoRoot
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:26:34.943859+00:00
-- url     : https://prove2.me/theorems/35b20d1b-d0d4-5c95-9da8-9c91e703f58a
-- title:
--   Two Root
-- statement:
--   Definitions and structural lemmas for Two Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwoRoot.lean

import Mathlib
import Definitions.hex_45.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimePlaceCmTypeConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory.SplitRowProbe GlobalTheory.SplitType
namespace UpperTheory.N.Two
variable (D : D7) (i : D.nd.Loc)
end UpperTheory.N.Two
end


