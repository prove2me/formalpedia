-- Prove2me | solution 1 for Nikodym.LowerBound.totalDegree_Z_sub_X_pow_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:46.722282+00:00
-- url     : https://prove2.me/submissions/97a8d7ff-ca07-4666-a5a1-c9a68268feda

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Theorems.hex_f5.hex_fe.Thm_Nikodym_LowerBound_Z_eq_sum

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hg : ∀ i, (g i).Monic) (hdeg : ∀ i, (g i).natDegree = q)
    (hq : 1 ≤ q) (i : Fin d) : (Z g i - X i ^ q).totalDegree < q := by
  have hcoeff : (g i).coeff q = 1 := by
    rw [← hdeg i]
    exact (hg i).coeff_natDegree
  rw [Z_eq_sum hdeg i, sum_range_succ, hcoeff, one_smul, add_sub_cancel_right]
  refine (totalDegree_finsetSum _ _).trans_lt
    ((Finset.sup_lt_iff (by change 0 < q; omega)).mpr fun k hk ↦ ?_)
  rw [mem_range] at hk
  refine (totalDegree_smul_le _ _).trans_lt ?_
  rw [totalDegree_X_pow]
  exact hk
end Nikodym.LowerBound
