-- Prove2me | Definitions.hex_57.hex_0a.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AlgebraicApproximationValued
-- name    : Development_WeilBound_CoreStatements_CommonZeroEvaluation_AlgebraicApproximationValued
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:58:49.279421+00:00
-- url     : https://prove2.me/theorems/570a214b-3e8f-43ab-9668-b4fbaa11f138
-- title:
--   Algebraic Approximation Valued
-- statement:
--   Definitions and structural lemmas for Algebraic Approximation Valued, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AlgebraicApproximationValued.lean

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_dd.hex_71.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsRootAdicComplete
import Definitions.hex_fd.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsAlgebraicStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Pj
open Polynomial IsDedekindDomain


