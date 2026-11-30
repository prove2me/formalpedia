-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.chartNhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:49:43.858169+00:00
-- url     : https://prove2.me/submissions/655195c1-a1b8-4b78-af80-787a768d8fbf

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Theorems.hex_af.hex_75.Thm_Formalism_MainNotions_S_Gauge_isOpen_tOne
import Theorems.hex_d7.hex_38.Thm_Formalism_MainNotions_S_Gauge_one_mem_tOne
import Theorems.hex_14.hex_4c.Thm_Formalism_MainNotions_S_Gauge_logM_one
import Theorems.hex_f1.hex_49.Thm_Formalism_MainNotions_S_Gauge_expC_cM_logM
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) : ChartNhd ε := by
  intro s hs
  have hemb := (Formalism.REAL.isClosedEmbeddingMatrix n ε).1.isInducing
  rw [hemb.nhds_eq_comap]
  have h1 : (((1 : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1 := rfl
  rw [h1]
  refine ⟨tOne ε ∩ logM n ⁻¹' (cM ε ⁻¹' Metric.ball 0 s), Filter.inter_mem ((isOpen_tOne ε).mem_nhds (one_mem_tOne ε)) ?_, ?_⟩
  · have hc : ContinuousAt (logM n) 1 := (eX n).continuousAt_symm (one_mem_tOne ε).1
    apply hc.preimage_mem_nhds
    rw [logM_one]
    apply (cM ε).continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact Metric.ball_mem_nhds 0 hs
  · rintro g ⟨hg, hb⟩
    exact ⟨_, hb, expC_cM_logM hg⟩
end Formalism.MainNotions.S.Gauge
