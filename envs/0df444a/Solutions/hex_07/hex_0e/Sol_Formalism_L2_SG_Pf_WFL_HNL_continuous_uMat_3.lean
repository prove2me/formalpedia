-- Prove2me | solution 3 for Formalism.L2.SG.Pf.WFL.HNL.continuous_uMat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:24:32.707938+00:00
-- url     : https://prove2.me/submissions/cfee60a8-434e-4f84-ba02-8d2aa020fa46

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Theorems.hex_75.hex_2a.Thm_Formalism_L2_SG_WuDecayPf_continuous_uMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WFL.HNL
variable {n r : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ}
theorem solution : Continuous fun g : Formalism.REAL.UJ ε => uMat g := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Formalism.REAL.UJ; try unfold uMat; first | fun_prop | continuity | measurability | simp_all | aesop)
