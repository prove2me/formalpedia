-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Ht.Sz.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:15:43.94705+00:00
-- url     : https://prove2.me/submissions/cc6111d8-2192-43a4-82dd-887ee72806fc

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
namespace PositivityTheory.ThKF0.Grow.Ht
namespace Sz
theorem _root_.solution {m m' : ℕ} {c c' : ℝ} {a a' : AF F} (h : Sz m c a) (h' : Sz m' c' a') : Sz (m * m') (c * c') (a * a') := by
  refine ⟨?_, fun v => ?_⟩
  · rw [map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul h.1 h'.1 (norm_nonneg _) ((norm_nonneg _).trans h.1))
  · rw [Nat.cast_mul, mul_mul_mul_comm, map_mul]
    exact mul_mem (h.2 v) (h'.2 v)
end Sz
end PositivityTheory.ThKF0.Grow.Ht
