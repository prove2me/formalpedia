-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.b_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:44:47.406453+00:00
-- url     : https://prove2.me/submissions/a0f67fe4-6508-496a-88e8-10cd143a24c1

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_d9.hex_1a.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Mo_mono
import Theorems.hex_f8.hex_d6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_mL_Mo
import Theorems.hex_ab.hex_86.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_pres1
import Theorems.hex_90.hex_7d.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_lt_sub
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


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
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset) (hcx : K2cong I g e0 z0 bw x) (i : Fin k) :
    ∀ v ∈ Mo I g (Set.range e0 ∪ bw '' {j | j.1 < i.1 + 1}),
      (I.fmat x - 1) *ᵥ v ∈ Mo I g (Set.range e0 ∪ bw '' {j | j.1 < i.1}) := by
  unfold Formalism.L2.SG.HidaSetting.K2cong at hcx
  refine pres1 I hx g _ _ ?_ (mL_Mo I)
  rintro _ (⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
  · exact Mo_mono I ((Set.image_subset_range _ _).trans (fun _ h => Or.inl h)) (hcx.1 a)
  · exact Mo_mono I (fun _ h => Or.imp id (fun h' => (Set.image_mono (lt_sub (Nat.lt_succ_iff.mp hj)) : bw '' _ ⊆ bw '' _) h') h)
      (hcx.2.2 j)
end PI.UnitaryDimensionFormula.unitaryCongruence
