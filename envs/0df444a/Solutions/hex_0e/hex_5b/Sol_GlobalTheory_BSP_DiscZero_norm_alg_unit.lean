-- Prove2me | solution 1 for GlobalTheory.BSP.DiscZero.norm_alg_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:48:30.547512+00:00
-- url     : https://prove2.me/submissions/fd682a6a-ccca-4a8e-84c8-6e2a1d339b21

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOneProperties
import Theorems.hex_31.hex_51.Thm_GlobalTheory_BSP_DiscZero_algebraMap_injective
import Theorems.hex_61.hex_9d.Thm_GlobalTheory_BSP_DiscZero_ball_lt_one
import Theorems.hex_ee.hex_61.Thm_CrisToDeRhamInjective_Bridge_alg_Bcris_injective_aux_algebraMap_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_8b.hex_31.Thm_Reformulated_AutPerF_Bst_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscZero
variable {l : ℕ} [hl : Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l]
local notation "𝕎k" => WittVector l k
local notation "Pk" => PreDisc l (0 : WittVector l k) 1
local notation "Dk" => Disc l (0 : WittVector l k) 1
local notation "sI" => IsLocalization.Away.invSelf (S := PreDisc l (0 : WittVector l k) 1) (l : WittVector l k)
namespace GlobalTheory.BSP.DiscZero
theorem _root_.solution (v : (𝕎k)ˣ) : ‖algebraMap (𝕎k) (Pk) v‖ = 1 := by
  refine le_antisymm (norm_algebraMap_le _) (not_lt.1 fun h => ?_)
  obtain ⟨r, hr1, hr2⟩ := exists_between h
  obtain ⟨w, hw⟩ := ball_lt_one hr2 (mem_ball_of_gauge_lt l (0 : 𝕎k) 1 hr1)
  have hv : (v : 𝕎k) = (l : 𝕎k) * w := algebraMap_injective hw
  exact (WittVector.irreducible l).not_isUnit (isUnit_of_mul_isUnit_left (hv ▸ v.isUnit))
end GlobalTheory.BSP.DiscZero
