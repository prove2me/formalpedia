-- Prove2me | solution 1 for GlobalTheory.RSJ.Model.secRow_mul_secInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:30:11.898145+00:00
-- url     : https://prove2.me/submissions/5b184c3d-5bf9-4a4e-8d29-ec68db084a4c

import Mathlib
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NegOneNotMemNatLat
import Theorems.hex_67.hex_a6.Thm_GlobalTheory_RSJ_Model_det_secRow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.RSJ GlobalTheory.RSJ.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.RSJ.Model
theorem _root_.solution {n : ℕ} (y : Fin (n + 1) → Cinf E) (hy : ∀ w, y (Fin.last n) w ≠ 0) :
    secRow y * (secInv y : Matrix (Fin (n + 1)) (Fin (n + 1)) (Cinf E)) = 1 := by
  have h : IsUnit (secRow y).det := by
    rw [det_secRow]; exact Pi.isUnit_iff.2 fun w => (hy w).isUnit
  rw [secInv, dif_pos h]
  exact (Matrix.nonsingInvUnit (secRow y) h).mul_inv
end GlobalTheory.RSJ.Model
