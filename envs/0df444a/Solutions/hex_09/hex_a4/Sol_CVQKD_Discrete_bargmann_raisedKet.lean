-- Prove2me | solution 1 for CVQKD.Discrete.bargmann_raisedKet
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:35.121303+00:00
-- url     : https://prove2.me/submissions/8a534ebc-4a55-46d5-8a77-56583da3c5fd

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Theorems.hex_02.hex_61.Thm_CVQKD_Discrete_bargmann_basis

noncomputable section

/-! Full one-mode vectors with Bargmann functions exp(tz) z^k / √(k!).
The power series is handled in the existing occupation Hilbert space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution (z t : ℂ) (k : ℕ) :
    bargmann z (raisedKet t k) = Complex.exp (t * z) * (z ^ k / (rootFac k : ℂ)) := by
  have h := (bargmann z).hasSum (oneModeBasis.hasSum_repr (raisedKet t k))
  simp only [HilbertBasis.repr_apply_apply, inner_raisedKet, map_smul, smul_eq_mul,
    bargmann_basis] at h
  apply h.unique
  have hzero : (∑ i ∈ Finset.range k, raiseCoeff t i k * (z ^ i / (rootFac i : ℂ))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [raiseCoeff, not_le.mpr (Finset.mem_range.mp hi)]
  have he := (NormedSpace.expSeries_div_hasSum_exp (t * z)).mul_right (z ^ k / (rootFac k : ℂ))
  rw [← Complex.exp_eq_exp_ℂ] at he
  have hm (n : ℕ) : raiseCoeff t (n + k) k * (z ^ (n + k) / (rootFac (n + k) : ℂ)) =
      (t * z) ^ n / n.factorial * (z ^ k / (rootFac k : ℂ)) := by
    rw [raiseCoeff, if_pos (Nat.le_add_left k n), Nat.add_sub_cancel, mul_pow, pow_add]
    field_simp [rootFac_ne (n + k), rootFac_ne k]
  have hh := (hasSum_nat_add_iff (f := fun i => raiseCoeff t i k *
    (z ^ i / (rootFac i : ℂ))) k).mp (by simp_rw [hm]; exact he)
  simpa only [hzero, add_zero] using hh
