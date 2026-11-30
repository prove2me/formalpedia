-- Prove2me | Definitions.hex_8e.hex_3e.Def_Development_EtaleCohomology_DivisorCycles_GradePf
-- name    : Development_EtaleCohomology_DivisorCycles_GradePf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:52.258129+00:00
-- url     : https://prove2.me/theorems/8e3e82bb-d4b2-59a2-837f-d4ea494774d8
-- title:
--   Grade Pf
-- statement:
--   Definitions and structural lemmas for Grade Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GradePf.lean

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
namespace LateralTheory.DivDb.GradePf
section
variable {C : Type} [Field C] {N n : ℕ}
noncomputable def adX (X : Mat C N) : Module.End C (Mat C N) :=
  LinearMap.mulLeft C X - LinearMap.mulRight C X
end
end LateralTheory.DivDb.GradePf
namespace LateralTheory.DivDb
open LateralTheory.DivDb.GradePf
end LateralTheory.DivDb


