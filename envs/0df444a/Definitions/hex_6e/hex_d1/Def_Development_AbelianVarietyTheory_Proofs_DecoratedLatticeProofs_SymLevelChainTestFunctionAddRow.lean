-- Prove2me | Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelChainTestFunctionAddRow
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelChainTestFunctionAddRow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:48:53.974409+00:00
-- url     : https://prove2.me/theorems/6ed128dd-91c5-5cbd-9f41-131e7ee4629c
-- title:
--   Sym Level Chain Test Function Add Row
-- statement:
--   Definitions and structural lemmas for Sym Level Chain Test Function Add Row, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelChainTestFunctionAddRow.lean

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
namespace GlobalTheory.SymChain.RowShift
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {s κ : ℕ} (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t]
end GlobalTheory.SymChain.RowShift


