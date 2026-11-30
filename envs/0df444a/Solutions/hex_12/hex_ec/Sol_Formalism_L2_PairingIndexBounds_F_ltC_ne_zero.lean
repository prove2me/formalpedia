-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.F.ltC_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:37:52.509516+00:00
-- url     : https://prove2.me/submissions/540d3da8-f958-4379-b9fe-7edb55b806d2

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_a1.hex_e6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_LtCNeZero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.F
open Formalism.L2.G.Pend Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.PairingIndexBounds.F
theorem _root_.solution (g : Formalism.MainNotions.GL3Theta.G1 p) (hLT : LTIso g) : ltC g hLT ≠ 0 := by
  unfold ltC
  refine inv_ne_zero (mul_ne_zero (Units.ne_zero _) ?_)
  exact (Units.map (wToC p).toMonoidHom (epOf hLT)).ne_zero
end Formalism.L2.PairingIndexBounds.F
