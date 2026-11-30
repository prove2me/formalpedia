-- Prove2me | solution 1 for GlobalTheory.UCls.IdxK.fv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:27:12.508664+00:00
-- url     : https://prove2.me/submissions/0f65d487-2936-47ad-b22e-a2b24ae794f4

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_49.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensModNsmulOfFgNumberFieldStatement
import Definitions.hex_39.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModRepsCardLeStatement
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepsModKM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.IdxK
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.UCls.IdxK
theorem _root_.solution {n : ℕ} (x y : Fin n → E) : fv F (x + y) = fv F x + fv F y := by
  funext i; simp [fv, TensorProduct.tmul_add]
end GlobalTheory.UCls.IdxK
