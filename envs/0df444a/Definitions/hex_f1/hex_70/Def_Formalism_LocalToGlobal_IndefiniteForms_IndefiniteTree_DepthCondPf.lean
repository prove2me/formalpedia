-- Prove2me | Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:03:23.297171+00:00
-- url     : https://prove2.me/theorems/f1707426-dd71-5ee4-8fc4-ab4a9bbe1d6f
-- title:
--   Depth Cond Pf
-- statement:
--   Definitions and structural lemmas for Depth Cond Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/DepthCondPf.lean

import Mathlib
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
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
open Formalism.L2.DIV Formalism.BasicNotions
section Record
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree
end Record
end Formalism.L2.Indef.Tree.DepthCond


