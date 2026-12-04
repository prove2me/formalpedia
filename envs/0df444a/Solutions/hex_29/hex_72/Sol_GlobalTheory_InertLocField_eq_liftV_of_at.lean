-- Prove2me | solution 1 for GlobalTheory.InertLocField.eq_liftV_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:25.818478+00:00
-- url     : https://prove2.me/submissions/5905856e-2d78-4d95-81f0-f09771cc33dd

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Theorems.hex_61.hex_c7.Thm_GlobalTheory_InertLocField_liftV_one_mul
import Theorems.hex_1f.hex_bb.Thm_GlobalTheory_InertLocField_evFin_one_sub
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertLocField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertLocField
theorem _root_.solution (v : Pl F) {a : AF F} (ha : At (evFin F v) a) :
    a = GlobalTheory.LatVac.liftV v (evFin F v a) := by
  have h := ha _ (evFin_one_sub v)
  rw [smul_eq_mul, sub_mul, one_mul, sub_eq_zero, liftV_one_mul] at h
  exact h
end GlobalTheory.InertLocField
