-- Prove2me | solution 1 for GlobalTheory.CellRed.exists_setting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:18:01.985054+00:00
-- url     : https://prove2.me/submissions/d3acc5a5-fdb2-4776-ae63-b5de6517e2a6

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Theorems.hex_f6.hex_fc.Thm_Formalism_FourierDecayAlt_P_B2x3_haarG
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_e7.hex_8a.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_sectionExists
import Theorems.hex_41.hex_62.Thm_Formalism_FourierDecayAlt_P_character_exists_alt
import Theorems.hex_ef.hex_b5.Thm_Formalism_FourierDecayAlt_P_nilpotent_measure_is_haar
import Theorems.hex_46.hex_7e.Thm_Formalism_FourierDecayAlt_P_unitary_group_haar_exists
import Theorems.hex_40.hex_8d.Thm_Formalism_FourierDecayAlt_P_weyl_haar_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellRed
variable {k r : ℕ}
namespace GlobalTheory.CellRed
theorem _root_.solution (hk : 1 ≤ k) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z') : ∃ Bs : B.RealPlaceData k r ℂ ℂ, Bs.z = z ∧ Bs.z' = z' := by
  obtain ⟨μG, hμG⟩ := P.unitary_group_haar_exists k r
  obtain ⟨χ, hχ1, hχ2, hχ3⟩ := P.character_exists_alt
  obtain ⟨μW, hW⟩ := P.weyl_haar_exists k r z hz hT
  obtain ⟨μW', hW'⟩ := P.weyl_haar_exists k r z' hz' hT'
  obtain ⟨μs, hs⟩ := P.SettingConstruction.sectionExists k r z z' hk hz hz' hT hT'
  exact ⟨{ z := z, z' := z', π := fun _ => 1, π' := fun _ => 1, μG := μG, μW := μW, μN := D.muN k r, μW' := μW',
           μsec := μs, χ := χ, k_pos := hk, z_mem := hz, z'_mem := hz', T_pos := hT,
           T'_pos := hT', π_rep := ⟨rfl, fun _ _ _ _ => rfl⟩, π'_rep := ⟨rfl, fun _ _ _ _ => rfl⟩,
           π_unitary := fun _ _ _ => rfl, π'_unitary := fun _ _ _ => rfl, π_cont := continuousOn_const,
           π'_cont := continuousOn_const, haarG := hμG, haarW := hW, haarN := P.nilpotent_measure_is_haar k r, haarW' := hW',
           sec := hs, χ_smooth := hχ1, χ_supp := hχ2, χ_int := hχ3 }, rfl, rfl⟩
end GlobalTheory.CellRed
