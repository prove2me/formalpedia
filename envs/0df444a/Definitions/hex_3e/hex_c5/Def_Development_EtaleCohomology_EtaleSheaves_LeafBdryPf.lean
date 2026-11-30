-- Prove2me | Definitions.hex_3e.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_LeafBdryPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafBdryPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:31:25.196172+00:00
-- url     : https://prove2.me/theorems/3ec58859-794d-5968-b3f7-ca7bc1a907b7
-- title:
--   Leaf Bdry Pf
-- statement:
--   Definitions and structural lemmas for Leaf Bdry Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBdryPf.lean

import Definitions.hex_e8.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Set Order TopologicalSpace Topology
namespace LateralTheory.E.LeafBdryPf
def univIC (Y : Type*) [TopologicalSpace Y] [IrreducibleSpace Y] : IrreducibleCloseds Y where
  carrier := univ
  isIrreducible' := IrreducibleSpace.isIrreducible_univ Y
  isClosed' := isClosed_univ
end LateralTheory.E.LeafBdryPf
end


