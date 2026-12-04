-- Prove2me | solution 1 for GlobalTheory.InertSph.Invert.mul_liftT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T19:07:05.158269+00:00
-- url     : https://prove2.me/submissions/2ddf11c2-2334-454b-92c1-a9bdcd8678e0

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Definitions.hex_ff.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversePreservingAdelicLatticeAtPlace
import Theorems.hex_87.hex_51.Thm_GlobalTheory_InertLocField_evT_liftT
import Theorems.hex_71.hex_ca.Thm_GlobalTheory_InertLocField_liftT_mul
import Theorems.hex_f5.hex_ed.Thm_GlobalTheory_InertLocField_liftV_one_smul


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
open GlobalTheory GlobalTheory.InertSph GlobalTheory.InertSph.Invert
open GlobalTheory.InertLocField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertSph.Invert
theorem _root_.solution (v : Pl F) (x : AE F E) (y : Fv F v ⊗[F] E) :
    x * liftT E v y = liftT E v (evT E v x * y) := by
  have h1 : liftT E v y = GlobalTheory.LatVac.liftV v 1 • liftT E v y := by
    rw [liftV_one_smul, evT_liftT]
  calc x * liftT E v y = GlobalTheory.LatVac.liftV v 1 • (x * liftT E v y) := by rw [← mul_smul_comm, ← h1]
    _ = (GlobalTheory.LatVac.liftV v 1 • x) * liftT E v y := by rw [smul_mul_assoc]
    _ = liftT E v (evT E v x * y) := by rw [liftV_one_smul, liftT_mul]
end GlobalTheory.InertSph.Invert
