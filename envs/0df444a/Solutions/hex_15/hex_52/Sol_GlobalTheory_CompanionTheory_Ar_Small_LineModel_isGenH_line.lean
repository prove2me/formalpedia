-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.LineModel.isGenH_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:53:49.784772+00:00
-- url     : https://prove2.me/submissions/9bac0659-ee2f-49bc-bfca-5f67e6b8b747

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
import Theorems.hex_34.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_coord_le_fs
import Theorems.hex_f4.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isConjInvariantH_fs_e9afde28417e
import Theorems.hex_80.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isSemipositiveRel_fs_514db98cb097


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.LineModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel
open ProjLine
namespace GlobalTheory.CompanionTheory.Ar.Small.LineModel
theorem _root_.solution : IsGenH (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) fsLine1 1 where
  pos := one_pos
  semipos := ⟨⊥, bot_le, isSemipositiveRel_fs _ _⟩
  conj := isConjInvariantH_fs _
  mono := ⟨fun _ => 1, rfl, fun z _ μ hμ => by
    have h1 : ∑ p, μ p = 1 := by
      rw [Fintype.sum_sigma, Fintype.sum_unique]; exact hμ _
    rw [norm_prod, one_mul]
    calc ∏ p, ‖z p ^ μ p‖ ≤ ∏ p, fsLine1.h z ^ μ p :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ => by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (coord_le_fs z p) _
      _ = fsLine1.h z := by rw [Finset.prod_pow_eq_pow_sum, h1, pow_one]⟩
end GlobalTheory.CompanionTheory.Ar.Small.LineModel
