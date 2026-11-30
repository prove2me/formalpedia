-- Prove2me | Definitions.hex_0e.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesGramChange
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesGramChange
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:11:58.702525+00:00
-- url     : https://prove2.me/theorems/0e0fc70d-c1ef-49be-9f82-6e4b09a08d2f
-- title:
--   PLines Gram Change
-- statement:
--   Definitions and structural lemmas for PLines Gram Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinesGramChange.lean

import Mathlib
import Definitions.hex_37.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open Matrix
namespace KLinesGramChange
noncomputable def colMatrix {K : Type*} [Field K] {n : ℕ} (σ : K →+* ℂ) {ι : Type*}
    (u : ι → Fin n → K) : Matrix (Fin n) ι ℂ :=
  Matrix.of fun j a => σ (u a j)
end KLinesGramChange
end GroundTheory.Heights₂.Heights


