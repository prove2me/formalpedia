-- Prove2me | solution 1 for DirichletBridge.countingSet_finite_of_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:49:03.607548+00:00
-- url     : https://prove2.me/submissions/b52e8f6a-941f-4dba-9b9b-fe68a454d5cd

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
namespace DirichletBridge
theorem _root_.solution (eig : ℕ → ℝ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hbound : ∀ j, 1 ≤ j → c * j < a * eig j) (E : ℝ) :
    (countingSet eig E).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (a * E / c)
  apply (Set.finite_Iio N).subset
  intro j hj
  have hj' := hbound j hj.1
  have hE := mul_le_mul_of_nonneg_left hj.2 ha.le
  have hreal : (j : ℝ) < a * E / c := by
    apply (lt_div_iff₀ hc).2
    nlinarith
  exact_mod_cast hreal.trans hN
end DirichletBridge
