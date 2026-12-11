-- Prove2me | solution 1 for GlobalTheory.ThetaOppParab.negOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:49:03.547928+00:00
-- url     : https://prove2.me/submissions/500bd5cf-f6ee-4390-b3c9-bd1aef1ac266

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_a3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumDoubledWeilFixedDiagonalStabilizerStatement
import Definitions.hex_e3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumDoubledWeilAntidiagonalInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaOppParab
variable {κ : Type}
variable (F : Type) [Field F] [NumberField F]
open scoped Classical
namespace GlobalTheory.ThetaOppParab
theorem _root_.solution (φ : (κ ⊕ κ → AF F) → ℂ) (x) : negOp F φ x = φ (negSnd x) := rfl
end GlobalTheory.ThetaOppParab
