-- Prove2me | solution 1 for GlobalTheory.PointFlag.exists_jump_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:10:55.894621+00:00
-- url     : https://prove2.me/submissions/7a7bbd65-96d5-4b70-800c-3a549fec15fc

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_ba.hex_e3.Thm_GlobalTheory_PointFlag_stepLt_le
import Theorems.hex_f3.hex_45.Thm_GlobalTheory_PointFlag_stepLe_le_stepLt
import Theorems.hex_36.hex_1a.Thm_GlobalTheory_PointFlag_isJump_of_large
import Theorems.hex_0e.hex_17.Thm_GlobalTheory_T_canonicalLatticeFiltration_size_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable (I : AutInst) (x : I.GA)
namespace GlobalTheory.PointFlag
theorem _root_.solution {t : ℝ} (ht : 0 < t) (h0 : stepLt I x t ≠ ⊥) :
    ∃ s, s < t ∧ IsJump I x s ∧ stepLe I x s = stepLt I x t := by
  have hle := (GlobalTheory.T.canonicalLatticeFiltration_size_properties I x t ht).2.2.2.2.2.1 h0
  have e : stepLe I x (largestSize (bas I) (frm I x) (stepLt I x t)) = stepLt I x t :=
    le_antisymm (stepLe_le_stepLt I x hle) (le_sSup ⟨stepLt_le I x t, h0, le_rfl⟩)
  exact ⟨_, hle, isJump_of_large I x (e.symm ▸ h0) (by rw [e]), e⟩
end GlobalTheory.PointFlag
