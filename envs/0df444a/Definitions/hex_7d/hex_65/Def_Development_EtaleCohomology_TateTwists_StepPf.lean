-- Prove2me | Definitions.hex_7d.hex_65.Def_Development_EtaleCohomology_TateTwists_StepPf
-- name    : Development_EtaleCohomology_TateTwists_StepPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:55:27.957242+00:00
-- url     : https://prove2.me/theorems/7d65105a-4c6e-55c2-9dae-a4aceafdb1f9
-- title:
--   Step Pf
-- statement:
--   Definitions and structural lemmas for Step Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/StepPf.lean

import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
namespace LateralTheory.EtaleFoundations.StepPf
open LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R] {C J T : Cx R}
end LateralTheory.EtaleFoundations.StepPf


