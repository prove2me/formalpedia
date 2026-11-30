-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.isDiag_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:14:18.085213+00:00
-- url     : https://prove2.me/submissions/338de51c-2d44-4438-b1c8-94661b315e2d

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
variable {R : Type} [CommRing R]
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution {X Y : Matrix (Fin 3) (Fin 3) R} (hX : X.IsDiag) (hY : Y.IsDiag) : (X * Y).IsDiag := by
  rw [← hX.diagonal_diag, ← hY.diagonal_diag, Matrix.diagonal_mul_diagonal]
  exact Matrix.isDiag_diagonal _
end UpperTheory.V.UnitaryThreeInertia.TorStep
