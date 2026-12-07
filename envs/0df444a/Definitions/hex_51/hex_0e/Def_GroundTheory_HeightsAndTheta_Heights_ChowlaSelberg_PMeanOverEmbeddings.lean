-- Prove2me | Definitions.hex_51.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:11:26.922866+00:00
-- url     : https://prove2.me/theorems/510e5d56-6a6a-51aa-bd83-d69334ac747a
-- title:
--   PMean Over Embeddings
-- statement:
--   Definitions and structural lemmas for PMean Over Embeddings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
import Definitions.hex_9b.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPeriodLatticeCM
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
open NumberField NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.Elliptic Module
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


