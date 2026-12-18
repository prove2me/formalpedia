-- Prove2me | solution 1 for GlobalTheory.SmallMat.Sm.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T10:25:16.832333+00:00
-- url     : https://prove2.me/submissions/6518e5fd-02c3-46d0-8038-e75370d532ed

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_f7.hex_d8.Thm_PI_VolStabS_TopoMuInv_smul_apply
import Theorems.hex_03.hex_9f.Thm_PI_VolStabW_TopoMuInv_smul_apply
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual
open scoped Matrix
open GlobalTheory GlobalTheory.SmallMat
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.SmallMat
namespace Sm
theorem _root_.solution {ε : ℝ} {M : Matrix (Fin 2) (Fin 2) (Qbar l)} (hM : Sm ε M) (a : Qbar l) : Sm (‖a‖ * ε) (a • M) :=
  fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hM i j) (norm_nonneg _)
end Sm
end GlobalTheory.SmallMat
