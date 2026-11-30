-- Prove2me | Definitions.hex_9d.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_LeafPtVPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafPtVPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T22:37:57.096794+00:00
-- url     : https://prove2.me/theorems/9dbd2536-8d18-5904-b59e-47495fd45865
-- title:
--   Leaf Pt VPf
-- statement:
--   Definitions and structural lemmas for Leaf Pt VPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtVPf.lean

import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex
namespace LateralTheory.E.LeafPtVPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling
  LateralTheory.E.SecondDegreeKilling.Comp LateralTheory.E.SecondDegreeKilling.Nbhd
end LateralTheory.E.LeafPtVPf


