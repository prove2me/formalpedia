-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlagHerm.IsPr.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:56:02.196878+00:00
-- url     : https://prove2.me/submissions/5577932d-dc99-4d5d-a3d9-9ff86cb21d07

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
import Theorems.hex_be.hex_8d.Thm_GlobalTheory_CompanionTheory_FlagHerm_IsPr_mul_of_sub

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
namespace IsPr
theorem _root_.solution {P P' : Mat n} {U : Set (Fin n → ℂ)} (h : IsPr P U) (h' : IsPr P' U) : P = P' := by
  have h1 := h.mul_of_sub h' subset_rfl
  have h2 := h'.mul_of_sub h subset_rfl
  have h3 : P * P' = P := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, h.herm, h'.herm] at this
  rw [← h3, h2]
end IsPr
end GlobalTheory.CompanionTheory.FlagHerm
