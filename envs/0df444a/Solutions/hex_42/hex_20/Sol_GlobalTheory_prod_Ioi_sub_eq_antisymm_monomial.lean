-- Prove2me | solution 1 for GlobalTheory.prod_Ioi_sub_eq_antisymm_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:47.458069+00:00
-- url     : https://prove2.me/submissions/c71c8d6c-f4af-409b-8107-179039a911b2

import Mathlib
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIoiSubEqAntisymmMonomial
import Theorems.hex_c5.hex_53.Thm_GlobalTheory_VandermondeAntisym_det_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory.VandermondeAntisym
namespace GlobalTheory
theorem _root_.solution : ∀ n : ℕ, (∏ i : Fin n, ∏ i' ∈ Finset.Ioi i, (MvPolynomial.X i' - MvPolynomial.X i) : MvPolynomial (Fin n) ℝ) = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) • rename σ (∏ i : Fin n, (-MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - (i : ℕ))) := by
  intro n
  rw [← det_eq, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Int.cast_smul_eq_zsmul ℝ, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp
end GlobalTheory
