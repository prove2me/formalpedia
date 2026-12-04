-- Prove2me | Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T06:35:15.899368+00:00
-- url     : https://prove2.me/theorems/da903a28-580c-5c32-a828-9f340ab91e98
-- title:
--   Exists Gl Lat Cong Move
-- statement:
--   Definitions and structural lemmas for Exists Gl Lat Cong Move, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlLatCongMove.lean

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_cf.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OmAUnipFourierInv
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil ValuativeRel
open scoped Pointwise
namespace GlobalTheory.PrimFrameMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
end GlobalTheory.PrimFrameMove


