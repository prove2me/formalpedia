-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.e_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:44:50.205681+00:00
-- url     : https://prove2.me/submissions/82536bb1-68d9-42af-9f58-fd80fc223b5b

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_d9.hex_1a.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Mo_mono
import Theorems.hex_f8.hex_d6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_mL_Mo
import Theorems.hex_ab.hex_86.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_pres1
import Theorems.hex_90.hex_7d.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_lt_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset) (hcx : K2cong I g e0 z0 bw x) (a : Fin r) :
    ∀ v ∈ Mo I g (e0 '' {b | b.1 < a.1 + 1}),
      (I.fmat x - 1) *ᵥ v ∈ Mo I g (e0 '' {b | b.1 < a.1}) := by
  unfold Formalism.L2.SG.HidaSetting.K2cong at hcx
  refine pres1 I hx g _ _ ?_ (mL_Mo I)
  rintro _ ⟨b, hb, rfl⟩
  exact Mo_mono I ((Set.image_mono (lt_sub (Nat.lt_succ_iff.mp hb)) : e0 '' _ ⊆ e0 '' _)) (hcx.1 b)
end PI.UnitaryDimensionFormula.unitaryCongruence
