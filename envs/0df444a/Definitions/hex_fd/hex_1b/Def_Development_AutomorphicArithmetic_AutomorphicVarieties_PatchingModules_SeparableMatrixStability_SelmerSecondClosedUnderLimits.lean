-- Prove2me | Definitions.hex_fd.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelmerSecondClosedUnderLimits
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelmerSecondClosedUnderLimits
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:24:34.535209+00:00
-- url     : https://prove2.me/theorems/fd1b18bd-19f3-4754-8be2-c6b860f877f5
-- title:
--   Selmer Second Closed Under Limits
-- statement:
--   Definitions and structural lemmas for Selmer Second Closed Under Limits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SelmerSecondClosedUnderLimits.lean

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa.SelmerClosedness
variable {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x : NP F n)
variable {x} (k : Kap x) (m : ℕ)
end UpperTheory.V.Pa.SelmerClosedness


