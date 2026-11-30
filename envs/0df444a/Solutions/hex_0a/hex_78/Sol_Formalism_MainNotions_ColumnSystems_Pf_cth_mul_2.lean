-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.cth_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:24:20.583873+00:00
-- url     : https://prove2.me/submissions/908ccc1f-9721-4df5-b6d2-b57faabe0f15

import Definitions.hex_19.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TopOddNeEnd
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_6c.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CthMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {K : Type} [Field K] {σ : Type}

theorem solution (v : σ) (n : ℕ) (F G : MvPolynomial σ K) :
    cth v n (F * G) = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, cth v ab.1 F * cth v ab.2 G := by
  classical
  ext μ
  rw [coeff_cth, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, coeff_cth]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have h2 : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [← h2, Finsupp.add_apply, Nat.add_choose_eq, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  push_cast
  ring

