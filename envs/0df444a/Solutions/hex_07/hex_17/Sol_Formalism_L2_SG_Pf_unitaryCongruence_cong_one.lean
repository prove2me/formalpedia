-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.cong_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:00:22.616852+00:00
-- url     : https://prove2.me/submissions/a6bfede2-e2fe-4311-8b05-23de5e48b7bd

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_d7.hex_1b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 : Fin r → VA I) (z0 : VA I) (bw : Fin k → VA I)
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution : K2cong I g e0 z0 bw 1 := by
  unfold K2cong
  refine ⟨fun a => ?_, ?_, fun i => ?_⟩ <;>
  · show _ ∈ Mo I g _
    rw [fmat_one, sub_self, Matrix.zero_mulVec]
    exact zero_mem _
end Formalism.L2.SG.Pf.unitaryCongruence
