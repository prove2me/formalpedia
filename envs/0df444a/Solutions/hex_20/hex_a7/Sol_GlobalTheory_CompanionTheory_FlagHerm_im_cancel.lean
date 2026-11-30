-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlagHerm.im_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:36:37.55918+00:00
-- url     : https://prove2.me/submissions/1309dfcb-1bfb-4617-81b7-f1ade33023ba

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
import Theorems.hex_5a.hex_fe.Thm_GlobalTheory_CompanionTheory_FlagHerm_im_mul
import Theorems.hex_f6.hex_7f.Thm_GlobalTheory_CompanionTheory_FlagHerm_im_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagHerm
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FlagHerm
theorem _root_.solution {a : Mat n} (ha : a ∈ GLs n) (U : Set (Fin n → ℂ)) : im a⁻¹ (im a U) = U := by
  rw [← im_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 ha), im_one]
end GlobalTheory.CompanionTheory.FlagHerm
