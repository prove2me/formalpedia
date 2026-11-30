-- Prove2me | solution 1 for GlobalTheory.LogUIntg.coeff_monomial_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:35.920504+00:00
-- url     : https://prove2.me/submissions/aeddaa87-4b9a-4bc1-82f3-6dc893049ae8

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd
import Theorems.hex_fb.hex_b3.Thm_GlobalTheory_LogUIntg_single_add_single_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU MvPolynomial Finset
open GlobalTheory GlobalTheory.LogUIntg
namespace GlobalTheory.LogUIntg
theorem _root_.solution (i j p q : ℕ) (c : ℤ) :
    coeff (Finsupp.single 0 i + Finsupp.single 1 j)
        (monomial (Finsupp.single (0 : Fin 2) p + Finsupp.single 1 q) c) =
      if p = i ∧ q = j then c else 0 := by
  rw [coeff_monomial]
  simp only [single_add_single_eq_iff]
end GlobalTheory.LogUIntg
