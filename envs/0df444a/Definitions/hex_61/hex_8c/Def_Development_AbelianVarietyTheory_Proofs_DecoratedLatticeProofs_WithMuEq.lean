-- Prove2me | Definitions.hex_61.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WithMuEq
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WithMuEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T01:48:32.944248+00:00
-- url     : https://prove2.me/theorems/618cee7c-9b7f-5050-a6ec-9a7be37b5074
-- title:
--   With Mu Eq
-- statement:
--   Definitions and structural lemmas for With Mu Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WithMuEq.lean

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SeeSaw ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.SeeSaw.MuUnits
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.SeeSaw.MuUnits


