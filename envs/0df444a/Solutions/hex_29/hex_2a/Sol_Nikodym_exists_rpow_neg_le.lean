-- Prove2me | solution 1 for Nikodym.exists_rpow_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:50:27.144636+00:00
-- url     : https://prove2.me/submissions/820af86d-ae1e-4875-9e8b-4395ea30dee2

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith

set_option autoImplicit true
open Nikodym
open Real
namespace Nikodym
theorem _root_.solution {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ q₁ : ℕ, ∀ q : ℝ, (q₁ : ℝ) ≤ q → q ^ (-(ε / 2)) ≤ c := by
  obtain ⟨q₁, hq₁⟩ := exists_nat_ge (max 1 (c⁻¹ ^ (2 / ε)))
  refine ⟨q₁, fun q hq ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := (le_max_left _ _).trans (hq₁.trans hq)
  have hqpos : 0 < q := zero_lt_one.trans_le hq1
  have hε2 : 0 < ε / 2 := half_pos hε
  have hbase : c⁻¹ ^ (2 / ε) ≤ q := (le_max_right 1 _).trans (hq₁.trans hq)
  rw [rpow_neg hqpos.le, inv_le_comm₀ (rpow_pos_of_pos hqpos _) hc]
  calc
    c⁻¹ = (c⁻¹ ^ (2 / ε)) ^ (ε / 2) := by
      rw [← rpow_mul (inv_nonneg.2 hc.le), show (2 / ε) * (ε / 2) = 1 by field_simp, rpow_one]
    _ ≤ q ^ (ε / 2) := rpow_le_rpow (by positivity) hbase hε2.le
end Nikodym
