-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Abs.toA_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:48:03.938105+00:00
-- url     : https://prove2.me/submissions/8430cb4d-bd3b-40f6-a6c5-4abd226aae2c

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
import Theorems.hex_90.hex_fe.Thm_UpperTheory_V_UnitaryThreeInertia_Abs_mem_Fgr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Abs
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (W : WPres O ℤ R)
namespace UpperTheory.V.UnitaryThreeInertia.Abs
theorem _root_.solution {j : ℤ} {f : FA O W.wt} (hf : f ∈ Fgr O W.wt j) : (toA W f : R) ∈ W.part j :=
  ⟨ser f, mem_Fgr.1 hf, rfl⟩
end UpperTheory.V.UnitaryThreeInertia.Abs
