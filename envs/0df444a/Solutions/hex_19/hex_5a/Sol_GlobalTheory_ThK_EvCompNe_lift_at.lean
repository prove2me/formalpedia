-- Prove2me | solution 1 for GlobalTheory.ThK.EvCompNe.lift_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:51:31.949412+00:00
-- url     : https://prove2.me/submissions/1ebf3bb5-604b-405d-8e27-e3989013963d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtension
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_2d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalZeroStatement
import Definitions.hex_d5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBIntermediateModelEvaluation
import Theorems.hex_1b.hex_0d.Thm_GlobalTheory_ArchUniq_Coord_lift_loc
import Theorems.hex_be.hex_a4.Thm_GlobalTheory_ArchUniq_Coord_loc_lift
import Theorems.hex_50.hex_96.Thm_GlobalTheory_ArchUniq_Coord_mul_realAd_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix SchwartzMap
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvCompNe
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.EvCompNe
theorem _root_.solution {κ : Type} (y : κ → mixedEmbedding.mixedSpace F) (u : AF F) (hu : evI F u = 0) :
    u • GlobalTheory.ArchUniq.liftV y = 0 := by
  have h1 : GlobalTheory.ArchUniq.liftV y = realAd F 1 • GlobalTheory.ArchUniq.liftV y := by
    conv_lhs => rw [← GlobalTheory.ArchUniq.Coord.loc_lift y]
    exact GlobalTheory.ArchUniq.Coord.lift_loc _
  rw [h1, smul_smul, GlobalTheory.ArchUniq.Coord.mul_realAd_eq_zero u hu, zero_smul]
end GlobalTheory.ThK.EvCompNe
