-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ColF.phi_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:02:04.458333+00:00
-- url     : https://prove2.me/submissions/4f7f91c5-993a-438b-b907-ab876ab2cac0

import Mathlib.Tactic

theorem solution {σ : Type} (φ : (σ →₀ ℕ) →+ ℕ) (v : σ) (e : ℕ) :
    φ (Finsupp.single v e) = e * φ (Finsupp.single v 1) := by
  have : Finsupp.single v e = e • Finsupp.single v 1 := by
    rw [← Finsupp.smul_single_one]
  rw [this, map_nsmul, smul_eq_mul]
