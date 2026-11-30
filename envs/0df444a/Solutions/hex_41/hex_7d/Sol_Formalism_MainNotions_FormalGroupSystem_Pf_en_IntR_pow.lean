-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.en_IntR_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:50.591227+00:00
-- url     : https://prove2.me/submissions/1d784f77-55a0-45b0-81e7-ce9fa3336530

import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_85.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelProductForm
import Theorems.hex_aa.hex_0c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_mul
import Theorems.hex_ac.hex_80.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {ι K : Type} [Field K] {R : Subring K}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {f : MvPowerSeries ι K} (hf : IntR R f) (k : ℕ) : IntR R (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact en_IntR_one
  | succ k ih => rw [pow_succ]; exact en_IntR_mul ih hf
end Formalism.MainNotions.FormalGroupSystem.Pf
