-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.subst_natDegree_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:54:17.776653+00:00
-- url     : https://prove2.me/submissions/13de0627-11d4-479d-bf99-16cbca56a73e

import Definitions.hex_ba.hex_a0.Def_Lemmata_FirstBlockLemmaA_Imports
import Definitions.hex_69.hex_b4.Def_Lemmata_GeneralBFactMore_Imports
import Definitions.hex_7b.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodD
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial
noncomputable section
variable {k : Type*} [Field k]
theorem _root_.solution {r : ℕ} (lam : Fin r → k) (F : MvPolynomial (Fin (r + 1)) k) :
    (subst lam F).natDegree ≤ F.totalDegree  := by
  have key : ∀ i : Fin (r+1), (substFun lam i).natDegree ≤ 1 := by
    intro i
    unfold substFun
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Polynomial.natDegree_X_le]
    · simp only [Fin.cons_succ]
      exact Polynomial.natDegree_linear_le
  unfold subst
  conv_lhs => rw [F.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  have h0 : (algebraMap k (Polynomial (MvPolynomial (Fin r) k)) (F.coeff d)).natDegree = 0 := by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k), Polynomial.algebraMap_apply, Polynomial.natDegree_C]
  rw [h0, zero_add]
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd)
  refine Polynomial.natDegree_pow_le.trans ?_
  calc d i * (substFun lam i).natDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (key i)
    _ = d i := mul_one _
