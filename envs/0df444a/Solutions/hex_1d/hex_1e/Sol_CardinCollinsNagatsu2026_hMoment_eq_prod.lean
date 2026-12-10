-- Prove2me | solution 1 for CardinCollinsNagatsu2026.hMoment_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-10T13:27:43.078975+00:00
-- url     : https://prove2.me/submissions/4f9766db-df63-40b0-86f7-6022c3545291

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

open Finset CardinCollinsNagatsu2026

theorem solution {N : ℕ} (E : Finset (Fin N × Fin N)) (ℓ : Fin N × Fin N → ℕ) :
    hMoment N E ℓ = ∏ e ∈ E, betaCoef N (ℓ e) := by
  classical
  let p : ℝ := 1 / (N : ℝ)
  let F (e : E) (b : Bool) : ℝ :=
    (if b then p else 1 - p) * ((if b then (1 : ℝ) else 0) - p) ^ (ℓ e)
  calc
    hMoment N E ℓ = ∑ x : E → Bool, ∏ e, F e (x e) := by
      simp only [hMoment, bernExp, F, p, Finset.prod_mul_distrib]
    _ = ∏ e : E, ∑ b : Bool, F e b := (Fintype.prod_sum F).symm
    _ = ∏ e : E, betaCoef N (ℓ e) := by
      apply Finset.prod_congr rfl
      intro e _
      simp [Fintype.sum_bool, F, p, betaCoef, neg_div]
    _ = ∏ e ∈ E, betaCoef N (ℓ e) := Finset.prod_coe_sort E (fun e => betaCoef N (ℓ e))
