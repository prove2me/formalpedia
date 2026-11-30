-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_prod_one_sub_mul_prod_geomSeries_30fe39ac5687
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:05:27.800091+00:00
-- url     : https://prove2.me/submissions/fa844c9a-ffd5-4069-9e4e-d468fcd4bb7d

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_e6.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsSchur
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_JacobiTrudi
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PSchCompleteGenerating
import Theorems.hex_6c.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Schur_geomSeries_mul_1ea14b2a3afd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset
noncomputable section
open GroundTheory.Heights₂.Heights.RestTerms.SchCompleteGenerating
namespace GroundTheory.Heights₂.Heights.RestTerms.SchCompleteGenerating
theorem _root_.solution {N : ℕ} (y : Fin N → ℂ) :
    (∏ i : Fin N, (1 - PowerSeries.C (y i) * PowerSeries.X)) *
      ∏ i : Fin N, Schur.geomSeries (y i) = 1 := by
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => by rw [mul_comm, Schur.geomSeries_mul]
end GroundTheory.Heights₂.Heights.RestTerms.SchCompleteGenerating
