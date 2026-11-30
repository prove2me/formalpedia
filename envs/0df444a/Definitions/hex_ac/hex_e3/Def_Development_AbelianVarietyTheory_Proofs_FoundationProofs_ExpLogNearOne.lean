-- Prove2me | Definitions.hex_ac.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpLogNearOne
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpLogNearOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T01:22:15.481944+00:00
-- url     : https://prove2.me/theorems/ace3dce3-3eaa-54ce-8f8d-d81b274a0966
-- title:
--   Exp Log Near One
-- statement:
--   Definitions and structural lemmas for Exp Log Near One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExpLogNearOne.lean

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open Filter Topology
namespace GlobalTheory.CartanInt.ExpLocal
attribute [local instance] GlobalTheory.CompactDualExists.sumNormedAddCommGroup
  GlobalTheory.CompactDualExists.sumNormedSpace
end GlobalTheory.CartanInt.ExpLocal


