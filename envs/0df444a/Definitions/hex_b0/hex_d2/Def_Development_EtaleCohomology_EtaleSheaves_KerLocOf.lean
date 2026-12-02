-- Prove2me | Definitions.hex_b0.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_KerLocOf
-- name    : Development_EtaleCohomology_EtaleSheaves_KerLocOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T16:35:18.352297+00:00
-- url     : https://prove2.me/theorems/b0d25df4-1fab-5bee-8727-7a1b1bfea84e
-- title:
--   Ker Loc Of
-- statement:
--   Definitions and structural lemmas for Ker Loc Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KerLocOf.lean

import Definitions.hex_a0.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_BijOfIso
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
import Definitions.hex_9b.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent_DescLocOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory.E.LeafGhostCut
namespace LateralTheory.E.KernelLocalization
end LateralTheory.E.KernelLocalization


