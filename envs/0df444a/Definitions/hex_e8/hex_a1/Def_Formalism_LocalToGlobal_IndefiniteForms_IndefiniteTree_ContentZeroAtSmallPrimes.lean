-- Prove2me | Definitions.hex_e8.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ContentZeroAtSmallPrimes
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ContentZeroAtSmallPrimes
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:32:27.820777+00:00
-- url     : https://prove2.me/theorems/e8a13286-f3ef-405f-94cc-a415922c3048
-- title:
--   Content Zero At Small Primes
-- statement:
--   Definitions and structural lemmas for Content Zero At Small Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/ContentZeroAtSmallPrimes.lean

import Mathlib
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
namespace Formalism.L2.Indef.Tree.DepthCond
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
end Formalism.L2.Indef.Tree.DepthCond


