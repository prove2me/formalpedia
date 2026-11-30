-- Prove2me | solution 1 for P2M_ReciprocityTheory_PGsh_DualPair_____9b8197f73975
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T09:20:45.816945+00:00
-- url     : https://prove2.me/submissions/748ebbe6-5822-4961-8d64-87b641435af1

import Definitions.hex_b5.hex_b3.Def_ReciprocityTheory_DualLattices_ModuliPointsState
import Definitions.hex_1c.hex_ec.Def_ReciprocityTheory_DualLattices_IsFibreSq
import Theorems.hex_9d.hex_9b.Thm_P2M_ReciprocityTheory_PGsh_DualPair___ker_0eced12ea04a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
open ReciprocityTheory.PGsh.DualPair
variable {R : LAlg R₀} (Dp : DualPair R)
namespace ReciprocityTheory.PGsh.DualPair
theorem _root_.solution : Dp.π.1 Dp.η = 0 := RingHom.mem_ker.mp Dp.η_ker
end ReciprocityTheory.PGsh.DualPair
