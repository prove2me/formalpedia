-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.frame_mem_UW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:28:31.616153+00:00
-- url     : https://prove2.me/submissions/49d9426e-4a27-4d6f-8cad-1d3ccd779a69

import Definitions.hex_97.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SIntEquiv
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
import Definitions.hex_a5.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Central
import Definitions.hex_7b.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHC
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_31.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_BlockEmbeddingSkewHermitian
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_03.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_inv
import Theorems.hex_1b.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_mem_UW
import Theorems.hex_9a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_inv
import Theorems.hex_98.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_mul
import Theorems.hex_f8.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_MidM_mul
import Theorems.hex_66.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_colStd_iff
import Theorems.hex_83.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_fix_iff
import Theorems.hex_29.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_frame_mulVec
import Theorems.hex_af.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_det
import Theorems.hex_22.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_inv
import Theorems.hex_6c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N TransportGeo
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {g₀ : Mat k r} (hg : Formalism.MainNotions.S.IsFrameW k r z g₀)
    (hT : 0 < Tz k r z) {h : Matrix (Fin k) (Fin k) ℂ} (hh : h ∈ Matrix.unitaryGroup (Fin k) ℂ) :
    g₀ * Formalism.MainNotions.S.blockW k r h * g₀⁻¹ ∈ UWset k r z := by
  have hm := StandardBasisEmbedding.mem_UW (r := r) hh
  have hc := (colStd_iff g₀).mpr hg.2.1
  have hs : (((Real.sqrt (Tz k r z) : ℝ) : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hT).ne')
  exact ⟨uh_mul (uh_mul hg.1 hm.1) (uh_inv hg.1),
    (colStd_iff _).mp ((hc.mul ((colStd_iff _).mpr hm.2.1)).mul (hc.inv hg.1)),
    (fix_iff (uh_det hg.1) hs (frame_mulVec hg hT) _).mp hm.2.2⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
