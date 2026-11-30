-- Prove2me | solution 1 for GlobalTheory.PointFlag.isJump_of_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:59:24.590491+00:00
-- url     : https://prove2.me/submissions/62ab3532-933a-46f0-921a-7c54e19f98bc

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_3a.hex_89.Thm_GlobalTheory_PointFlag_stepLe_le
import Theorems.hex_16.hex_7f.Thm_GlobalTheory_PointFlag_stepLt_le_stepLe
import Theorems.hex_f3.hex_b1.Thm_GlobalTheory_PointFlag_large_pos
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
theorem _root_.solution {s : ℝ} (h0 : stepLe I x s ≠ ⊥)
    (h : largestSize (bas I) (frm I x) (stepLe I x s) = s) : IsJump I x s := by
  have hs : 0 < s := h ▸ large_pos I x (stepLe_le I x s) h0
  refine ⟨hs, lt_of_le_of_ne (stepLt_le_stepLe I x s) fun e => ?_⟩
  have := (GlobalTheory.T.canonicalLatticeFiltration_size_properties I x s hs).2.2.2.2.2.1 (e ▸ h0)
  rw [e, h] at this
  exact lt_irrefl _ this
end GlobalTheory.PointFlag
