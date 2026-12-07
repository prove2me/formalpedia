-- Prove2me | Definitions.hex_a0.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMeanOverEmbeddings
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMeanOverEmbeddings
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:11.68936+00:00
-- url     : https://prove2.me/theorems/a042a3bb-51c2-5bfe-a87f-467ca99630a2
-- title:
--   PClass Mean Over Embeddings
-- statement:
--   Definitions and structural lemmas for PClass Mean Over Embeddings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMeanOverEmbeddings.lean

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


