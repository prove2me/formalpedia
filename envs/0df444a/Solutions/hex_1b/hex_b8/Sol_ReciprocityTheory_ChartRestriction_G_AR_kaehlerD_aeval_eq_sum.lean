-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.kaehlerD_aeval_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:59:18.674175+00:00
-- url     : https://prove2.me/submissions/2c33daf8-e4ae-48f4-80fd-7adae2f3ce4c

import Definitions.hex_b5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_DiffIndepStatement
import Definitions.hex_5a.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_TrdegPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR
open MvPolynomial
namespace ReciprocityTheory.ChartRestriction.G.AR
theorem _root_.solution {K : Type*} {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {D : ℕ}
    (x : Fin D → Ω) (P : MvPolynomial (Fin D) K) :
    KaehlerDifferential.D K Ω (aeval x P) =
      ∑ i, aeval x (pderiv i P) • KaehlerDifferential.D K Ω (x i) := by
  induction P using MvPolynomial.induction_on
  next a =>
    simp [Derivation.map_algebraMap]
  next p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  next p j hp =>
    have h1 : ∀ i, aeval x (pderiv i (p * X j)) =
        x j * aeval x (pderiv i p) + (if j = i then aeval x p else 0) := by
      intro i
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul, map_add,
        map_mul, map_mul, aeval_X]
      split_ifs <;> simp only [map_one, map_zero, mul_one, mul_zero, zero_add, add_zero]
      ring
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [h1, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, mul_smul, ← Finset.smul_sum]
    exact add_comm _ _
end ReciprocityTheory.ChartRestriction.G.AR
