-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.dOp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:40:38.464046+00:00
-- url     : https://prove2.me/submissions/00c3bdfc-ca60-472f-a445-b5f35fd1775d

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_Count_Cartan_dOp_eq
import Theorems.hex_fa.hex_c4.Thm_GlobalTheory_Count_Cartan_norm_unitary_mul
import Theorems.hex_a0.hex_35.Thm_GlobalTheory_Count_Cartan_norm_mul_unitary
import Theorems.hex_59.hex_14.Thm_GlobalTheory_Count_Cartan_Jm_unitary
import Theorems.hex_85.hex_8e.Thm_GlobalTheory_Count_Cartan_inv_eq_of_inUJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}
namespace GlobalTheory.Count.Cartan
theorem _root_.solution {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    dOp g⁻¹ = dOp g := by
  rw [inv_eq_of_inUJ hg, dOp_eq, dOp_eq, norm_mul_unitary (Jm_unitary ε),
    norm_unitary_mul (Jm_unitary ε), Matrix.l2_opNorm_conjTranspose]
end GlobalTheory.Count.Cartan
