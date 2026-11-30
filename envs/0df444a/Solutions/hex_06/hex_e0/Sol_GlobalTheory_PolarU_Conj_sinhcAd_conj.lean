-- Prove2me | solution 1 for GlobalTheory.PolarU.Conj.sinhcAd_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:48:40.801012+00:00
-- url     : https://prove2.me/submissions/773cf601-4d6e-4682-8a70-7a2f1825f879

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariant
import Theorems.hex_1f.hex_bf.Thm_GlobalTheory_PolarU_Conj_conj_pow_of_mul_eq_one
import Theorems.hex_5b.hex_c0.Thm_GlobalTheory_PolarU_Conj_conj_tsum_of_mul_eq_one
import Theorems.hex_0a.hex_eb.Thm_GlobalTheory_PolarU_Conj_kron_mul_eq_one
import Theorems.hex_5c.hex_87.Thm_GlobalTheory_PolarU_Conj_adMat_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.Conj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Kronecker
variable {p q : ℕ}
namespace GlobalTheory.PolarU.Conj
theorem _root_.solution {k k' : Mat p q} (h : k * k' = 1) (Y : Mat p q) :
    sinhcAd (k * Y * k') = (k ⊗ₖ k'ᵀ) * sinhcAd Y * (k' ⊗ₖ kᵀ) := by
  unfold sinhcAd
  rw [adMat_conj h, conj_tsum_of_mul_eq_one _ _ (kron_mul_eq_one h)]
  refine tsum_congr (fun j => ?_)
  rw [conj_pow_of_mul_eq_one _ _ _ (kron_mul_eq_one h), Matrix.mul_smul, Matrix.smul_mul]
end GlobalTheory.PolarU.Conj
