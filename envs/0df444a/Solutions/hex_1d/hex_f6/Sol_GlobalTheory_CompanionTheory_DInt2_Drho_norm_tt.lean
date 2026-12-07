-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.Drho.norm_tt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:40:06.806776+00:00
-- url     : https://prove2.me/submissions/b58288f8-9254-47fc-94dd-2a4f53321f4d

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_e8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.Drho
namespace GlobalTheory.CompanionTheory.DInt2.Drho
theorem _root_.solution (h : M22) (hΔ : 0 < (Matrix.of h).det) : ‖tt h‖ = uu h := by
  rw [tt, uu, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
end GlobalTheory.CompanionTheory.DInt2.Drho
