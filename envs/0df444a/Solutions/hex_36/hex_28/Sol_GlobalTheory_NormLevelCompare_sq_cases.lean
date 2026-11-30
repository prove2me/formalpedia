-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.sq_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:08.854182+00:00
-- url     : https://prove2.me/submissions/e87dac86-8223-49fc-9865-28a173d76b43

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution {d : ℕ} {z : ℂ} (hz : z ^ 2 = -(d : ℂ)) :
    z = Complex.I * (Real.sqrt d : ℂ) ∨ z = -(Complex.I * (Real.sqrt d : ℂ)) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [hz, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  simp
end GlobalTheory.NormLevelCompare
