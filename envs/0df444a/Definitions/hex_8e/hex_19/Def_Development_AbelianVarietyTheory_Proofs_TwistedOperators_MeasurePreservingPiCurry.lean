-- Prove2me | Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:24:01.855663+00:00
-- url     : https://prove2.me/theorems/8e19cee8-bc23-534e-bd5b-0c044782f0ed
-- title:
--   Measure Preserving Pi Curry
-- statement:
--   Definitions and structural lemmas for Measure Preserving Pi Curry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasurePreservingPiCurry.lean

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip
open scoped Topology
noncomputable section
namespace GlobalTheory.ColFourier
section Curry
variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] {Y : (i : ι) → κ i → Type*}
  [∀ i j, MeasurableSpace (Y i j)]
end Curry
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A C : Type*} [Fintype A] [DecidableEq C]
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [Fintype A] in

def restrictCols (P : Finset C) (X : Matrix A C k) : Matrix A P k := Matrix.of fun i j => X i j
variable [MeasurableSpace k] [BorelSpace k]
end GlobalTheory.ColFourier
namespace GlobalTheory.ColFourier
variable {k : Type*} [Field k] [ValuativeRel k]
end GlobalTheory.ColFourier


