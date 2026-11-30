-- Prove2me | solution 1 for DirichletBridge.growth_of_count_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:23.755259+00:00
-- url     : https://prove2.me/submissions/ac57434b-3e1d-4877-9b70-b9db5bb5dc71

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
theorem _root_.solution (eig : ℕ → ℝ) (hmono : Monotone eig)
    (hpos : ∀ j, 1 ≤ j → 0 < eig j)
    (hfin : ∀ E, (countingSet eig E).Finite)
    {a c : ℝ} (hc : 0 < c)
    (hcount : ∀ E, 0 < E → c * count eig E < a * E) :
    ∀ j, 1 ≤ j → c * j < a * eig j := by
  intro j hj
  have hsubset : Set.Icc 1 j ⊆ countingSet eig (eig j) := by
    intro i hi
    exact ⟨hi.1, hmono hi.2⟩
  have hjcount : j ≤ count eig (eig j) := by
    simpa [count] using Set.ncard_le_ncard hsubset (hfin (eig j))
  have hreal : (j : ℝ) ≤ count eig (eig j) := by exact_mod_cast hjcount
  exact (mul_le_mul_of_nonneg_left hreal hc.le).trans_lt (hcount (eig j) (hpos j hj))
end DirichletBridge
