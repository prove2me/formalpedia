-- Prove2me | solution 1 for GlobalTheory.HWL.Coord.norm_le_of_v_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:36:04.479491+00:00
-- url     : https://prove2.me/submissions/edc60184-de25-4b22-83fa-9d417ce94d09

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Theorems.hex_99.hex_26.Thm_GlobalTheory_HWL_Coord_v_eq_iff
import Theorems.hex_b7.hex_f6.Thm_GlobalTheory_HWL_Coord_le_v_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Coord
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.HWL.Coord
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) {x y : ℚ_[l]}
    (h : P.v LL (algebraMap ℚ_[l] ↥LL.1 x) ≤ P.v LL (algebraMap ℚ_[l] ↥LL.1 y)) : ‖y‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero, AddValuation.map_zero, top_le_iff, AddValuation.top_iff,
      map_eq_zero_iff _ (algebraMap ℚ_[l] ↥LL.1).injective] at h
    rw [h, norm_zero]
    exact norm_nonneg _
  · have h1 := Padic.norm_eq_zpow_neg_valuation hx
    rw [(v_eq_iff P LL x _).2 h1, le_v_iff] at h
    rwa [h1]
end GlobalTheory.HWL.Coord
