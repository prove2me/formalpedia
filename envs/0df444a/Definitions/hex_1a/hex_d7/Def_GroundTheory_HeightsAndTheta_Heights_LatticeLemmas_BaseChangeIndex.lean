-- Prove2me | Definitions.hex_1a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_BaseChangeIndex
-- name    : GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_BaseChangeIndex
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:57:04.190532+00:00
-- url     : https://prove2.me/theorems/1ad7ef2c-ca67-49cf-9677-cd80f728a4d2
-- title:
--   Base Change Index
-- statement:
--   Definitions and structural lemmas for Base Change Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/BaseChangeIndex.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField TensorProduct
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
end
end GroundTheory.Heights₂.Heights.LatticeLemmas


