-- Prove2me | Definitions.hex_e3.hex_b9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZornPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafZornPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:30:27.267235+00:00
-- url     : https://prove2.me/theorems/e3b9bfc1-8d60-5e78-bdf0-4a87d274cd84
-- title:
--   Leaf Zorn Pf
-- statement:
--   Definitions and structural lemmas for Leaf Zorn Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZornPf.lean

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.ZornPf
open LateralTheory.CohomologicalPurity.Cl
end LateralTheory.CohomologicalPurity.ZornPf


