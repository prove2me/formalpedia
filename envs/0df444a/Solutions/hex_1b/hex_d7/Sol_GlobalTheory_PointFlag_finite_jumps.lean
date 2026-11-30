-- Prove2me | solution 1 for GlobalTheory.PointFlag.finite_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:41:06.3833+00:00
-- url     : https://prove2.me/submissions/3e4bc96c-20a9-4e7b-9a5d-20106de87124

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_f0.hex_82.Thm_GlobalTheory_PointFlag_rkK_lt
import Theorems.hex_f3.hex_45.Thm_GlobalTheory_PointFlag_stepLe_le_stepLt
import Theorems.hex_84.hex_67.Thm_GlobalTheory_PointFlag_IsJump_rkK_lt
import Theorems.hex_81.hex_42.Thm_GlobalTheory_PointFlag_rkK_mono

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
theorem _root_.solution : {t | IsJump I x t ∧ t < 1 / 2}.Finite := by
  refine Set.Finite.of_finite_image (f := fun t => rkK (stepLe I x t))
    ((Set.finite_Iic (Module.finrank I.E (Fin I.n → I.E))).subset ?_) (StrictMonoOn.injOn ?_)
  · rintro _ ⟨t, -, rfl⟩
    exact Submodule.finrank_le _
  · intro s _ t ht hst
    exact (rkK_mono I (stepLe_le_stepLt I x hst)).trans_lt (ht.1.rkK_lt I x)
end GlobalTheory.PointFlag
