-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_prod_one_sub_mul_prod_geomSeries_30fe39ac5687
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:16:38.434536+00:00
-- url     : https://prove2.me/submissions/8b05068c-6383-495e-9b92-639ec419adc1

import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_JacobiTrudi
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PSchCompleteGenerating
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_e6.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsSchur
import Mathlib
import Mathlib.Tactic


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
theorem _root_.solution {N : ℕ} (y : Fin N → ℂ) :
    (∏ i : Fin N, (1 - PowerSeries.C (y i) * PowerSeries.X)) *
      ∏ i : Fin N, Schur.geomSeries (y i) = 1  := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have : Schur.geomSeries (y i) = PowerSeries.rescale (y i) (PowerSeries.mk 1) := by
    ext n
    simp [Schur.geomSeries, PowerSeries.coeff_rescale]
  rw [this]
  have h := congrArg (PowerSeries.rescale (y i)) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at h
  rw [mul_comm]; exact h



