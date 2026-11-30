-- Prove2me | Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:34.914277+00:00
-- url     : https://prove2.me/theorems/f3931470-7f2e-5169-81af-2abfdd8a65bd
-- title:
--   Flat Coords Symplectic Pullback Form
-- statement:
--   Definitions and structural lemmas for Flat Coords Symplectic Pullback Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.SympFlatChange
abbrev pC {g : ℕ} (x : Fl g) : Fin g → ℂ := fun i => (x (Sum.inl i) : ℂ)
abbrev qC {g : ℕ} (x : Fl g) : Fin g → ℂ := fun i => (x (Sum.inr i) : ℂ)
end GlobalTheory.SympFlatChange
namespace GlobalTheory.SympFlatChange
end GlobalTheory.SympFlatChange
namespace GlobalTheory.SympFlatChange
end GlobalTheory.SympFlatChange


