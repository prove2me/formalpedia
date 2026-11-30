-- Prove2me | Definitions.hex_45.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_AlgebraMapMemSecondOrder
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_AlgebraMapMemSecondOrder
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:59:39.917997+00:00
-- url     : https://prove2.me/theorems/45c304de-9e0c-40e6-8f2d-87c68e8f09d4
-- title:
--   Algebra Map Mem Second Order
-- statement:
--   Definitions and structural lemmas for Algebra Map Mem Second Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/AlgebraMapMemSecondOrder.lean

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa.SelmerFractionFieldBaseChange
variable {l : ℕ} [Fact l.Prime] {Fm : GFrame l} {n : ℕ} {x : NP Fm n} (k : Kap x) (F : Type) [CommRing F] [Algebra x.A F]
end UpperTheory.V.Pa.SelmerFractionFieldBaseChange


