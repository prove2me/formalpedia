-- Prove2me | solution 1 for GlobalTheory.RSJ.Model.vecMul_secInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:32:43.457353+00:00
-- url     : https://prove2.me/submissions/6edabfb4-13ce-4549-8858-99c0b0bf5614

import Mathlib
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NegOneNotMemNatLat
import Theorems.hex_e3.hex_0d.Thm_GlobalTheory_RSJ_Model_eLast_vecMul_secRow
import Theorems.hex_32.hex_56.Thm_GlobalTheory_RSJ_Model_secRow_mul_secInv
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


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
    Matrix.vecMul y (secInv y : Matrix (Fin (n + 1)) (Fin (n + 1)) (Cinf E)) = eLast (Cinf E) (n + 1) := by
  conv_lhs => rw [← eLast_vecMul_secRow y]
  rw [eLast_vecMul_secRow y]
  conv_lhs => congr; rw [← eLast_vecMul_secRow y]
  rw [Matrix.vecMul_vecMul, secRow_mul_secInv y hy, Matrix.vecMul_one]
end GlobalTheory.RSJ.Model
