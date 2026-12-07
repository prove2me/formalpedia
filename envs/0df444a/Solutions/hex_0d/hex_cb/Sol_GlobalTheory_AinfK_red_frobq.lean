-- Prove2me | solution 1 for GlobalTheory.AinfK.red_frobq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:35:13.76671+00:00
-- url     : https://prove2.me/submissions/54200ed0-5928-408a-9df8-f5f490dd4fd3

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_93.hex_c2.Thm_GlobalTheory_AinfK_frobq_inA
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_AinfK_frobq_inO
import Theorems.hex_9e.hex_b3.Thm_GlobalTheory_BKReal_Fq_pow_card
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
namespace GlobalTheory.AinfK
theorem _root_.solution (x : AK K) : red K (frobq K x) = red K x ^ l ^ fK K :=
  induction_on x (fun a c => by
    rw [map_mul, frobq_inA, frobq_inO, map_mul, map_mul, red_inA, red_inA, coeff_iter, mul_pow, red_inO,
      ← map_pow (Fq.val l (fK K)), Fq.pow_card])
    fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, add_pow_char_pow]
end GlobalTheory.AinfK
