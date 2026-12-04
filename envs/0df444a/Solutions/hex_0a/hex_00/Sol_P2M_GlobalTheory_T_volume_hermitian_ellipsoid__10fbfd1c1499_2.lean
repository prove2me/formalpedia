-- Prove2me | solution 2 for P2M_GlobalTheory_T_volume_hermitian_ellipsoid__10fbfd1c1499
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:28.580606+00:00
-- url     : https://prove2.me/submissions/b81a3f29-84b0-4448-8eaf-123b3f1b3a97

import Mathlib
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeHermitianEllipsoid
import Mathlib
import Definitions.hex_7d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeHermitianEllipsoidStatement
import Theorems.hex_c4.hex_1f.Thm_GlobalTheory_volume_hermitian_ellipsoid


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (r : ℝ), Hm.PosDef → 0 < r → volume {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2} = ENNReal.ofReal (Real.pi ^ g * r ^ (2 * g) / (g.factorial * Hm.det.re)) := by
  first | exact @GlobalTheory.volume_hermitian_ellipsoid | exact GlobalTheory.volume_hermitian_ellipsoid | (intros; apply GlobalTheory.volume_hermitian_ellipsoid <;> assumption)
end _root_.GlobalTheory.T
