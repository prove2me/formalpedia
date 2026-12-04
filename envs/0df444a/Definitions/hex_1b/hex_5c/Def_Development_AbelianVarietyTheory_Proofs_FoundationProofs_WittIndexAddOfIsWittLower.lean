-- Prove2me | Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIndexAddOfIsWittLower
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIndexAddOfIsWittLower
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:10:52.634008+00:00
-- url     : https://prove2.me/theorems/1b5c0c98-8d2a-51ba-99a2-c9684b684525
-- title:
--   Witt Index Add Of Is Witt Lower
-- statement:
--   Definitions and structural lemmas for Witt Index Add Of Is Witt Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIndexAddOfIsWittLower.lean

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp)
open Module
namespace GlobalTheory.Cusp.WittIdx
section Lin
variable {E : Type} [Field E] [NumberField E] [StarRing E] {V : Formalism.BasicNotions.HSpace E}
end Lin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Cusp.WittIdx


