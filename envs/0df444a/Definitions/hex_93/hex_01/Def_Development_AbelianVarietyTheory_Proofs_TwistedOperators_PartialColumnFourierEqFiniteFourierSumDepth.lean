-- Prove2me | Definitions.hex_93.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierEqFiniteFourierSumDepth
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierEqFiniteFourierSumDepth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:44:05.171706+00:00
-- url     : https://prove2.me/theorems/930173dc-77bc-551c-9a27-de64f05006bb
-- title:
--   Partial Column Fourier Eq Finite Fourier Sum Depth
-- statement:
--   Definitions and structural lemmas for Partial Column Fourier Eq Finite Fourier Sum Depth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierEqFiniteFourierSumDepth.lean

import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.ColFourier
open scoped Pointwise
noncomputable section
namespace GlobalTheory.ColFourier
section Lemmas
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A C : Type} [Fintype A] [DecidableEq C]
end Lemmas
end GlobalTheory.ColFourier


