-- Prove2me | Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
-- name    : Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:35:02.47511+00:00
-- url     : https://prove2.me/theorems/68e3a47e-f1c0-5328-b56d-1b356bf33222
-- title:
--   In Cell Mul Right Iff
-- statement:
--   Definitions and structural lemmas for In Cell Mul Right Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InCellMulRightIff.lean

import Mathlib
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
namespace DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {S : Subgroup (GL (Fin m) k)}
variable (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
include hS4
end DiscreteGroups.sglob.DzType


