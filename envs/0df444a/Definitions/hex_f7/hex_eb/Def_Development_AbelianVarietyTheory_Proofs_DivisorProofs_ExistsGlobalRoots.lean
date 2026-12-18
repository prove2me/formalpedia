-- Prove2me | Definitions.hex_f7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalRoots
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalRoots
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:32:52.867366+00:00
-- url     : https://prove2.me/theorems/f7eb4f95-0536-5bc7-828a-2a1631b4e3b3
-- title:
--   Exists Global Roots
-- statement:
--   Definitions and structural lemmas for Exists Global Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.CechPic
open GlobalTheory.GroupBplus (AffOp Kbar)
namespace GlobalTheory.ChainPts.SysB
section Ring
variable {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [hp : Fact p.Prime]
end Ring
end GlobalTheory.ChainPts.SysB
end


