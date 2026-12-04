-- Prove2me | Definitions.hex_3a.hex_5a.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsPowLocKMulInfEqOneOfLevelLeTwo
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsPowLocKMulInfEqOneOfLevelLeTwo
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:17:14.926528+00:00
-- url     : https://prove2.me/theorems/3a5ac631-dd1e-52e6-99c5-99d833e3cc9f
-- title:
--   Exists Pow Loc KMul Inf Eq One Of Level Le Two
-- statement:
--   Definitions and structural lemmas for Exists Pow Loc KMul Inf Eq One Of Level Le Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsPowLocKMulInfEqOneOfLevelLeTwo.lean

import Mathlib
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
section
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation Formalism.L2.Host
variable {L : Type} [Field L] [NumberField L]
end


