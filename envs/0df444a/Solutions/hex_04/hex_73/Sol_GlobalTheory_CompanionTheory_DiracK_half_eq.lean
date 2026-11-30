-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiracK.half_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:06:39.861236+00:00
-- url     : https://prove2.me/submissions/cd637cad-93ac-4e0a-946b-fa8ef65419da

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] (g : Fin n → Fin n → A)
omit [Ring A] [Algebra ℂ A]
namespace GlobalTheory.CompanionTheory.DiracK
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] {x y : M} (h : x + x = y + y) : x = y := by
  rw [← two_smul ℂ x, ← two_smul ℂ y] at h
  exact smul_right_injective M (two_ne_zero' ℂ) h
end GlobalTheory.CompanionTheory.DiracK
