-- Prove2me | solution 1 for GlobalTheory.InertBigCell.at_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:04:53.228696+00:00
-- url     : https://prove2.me/submissions/f7f89cd9-f23e-4604-bbed-f323c7fce489

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_62.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace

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
open GlobalTheory GlobalTheory.InertBigCell
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] {v : Pl F}
namespace GlobalTheory.InertBigCell
theorem _root_.solution {X : Matrix n n (AE F E)} (hX : At (evFin F v) X) (Q : Matrix n n (AE F E)) :
    At (evFin F v) (Q * X) := fun u hu => by rw [← Matrix.mul_smul, hX u hu, Matrix.mul_zero]
end GlobalTheory.InertBigCell
