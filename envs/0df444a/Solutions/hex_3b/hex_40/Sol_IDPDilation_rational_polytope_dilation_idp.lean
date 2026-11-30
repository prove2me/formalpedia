-- Prove2me | solution 1 for IDPDilation.rational_polytope_dilation_idp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:40:09.03026+00:00
-- url     : https://prove2.me/submissions/f1e84b5f-be72-49c5-b41c-3aebae98c4be

import Theorems.hex_e7.hex_01.Thm_IDPDilation_integral_polytope_dilation_idp

open scoped Pointwise

open FourBlockIP.FPT

theorem solution {n : ℕ} (V : Finset (Fin n → ℚ)) :
    ∃ M : ℕ, 0 < M ∧
      HasIDP ((M : ℝ) • convexHull ℝ ((fun v : Fin n → ℚ => fun j => ((v j : ℚ) : ℝ)) ''
        (V : Set (Fin n → ℚ)))) := by
  classical
  set castQ : (Fin n → ℚ) → (Fin n → ℝ) := fun v j => ((v j : ℚ) : ℝ) with hcastQ
  -- common denominator
  set D : ℕ := ∏ v ∈ V, ∏ j, (v j).den with hD
  have hDpos : 0 < D := Finset.prod_pos (fun v _ => Finset.prod_pos (fun j _ => (v j).den_pos))
  have hdvd : ∀ v ∈ V, ∀ j, (v j).den ∣ D := by
    intro v hv j
    exact (Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ j, (v j).den) hv)
  let wf : (Fin n → ℚ) → (Fin n → ℤ) := fun v j => (v j).num * ((D / (v j).den : ℕ) : ℤ)
  have hwf : ∀ v ∈ V, castVec (wf v) = (D : ℝ) • castQ v := by
    intro v hv
    funext j
    obtain ⟨t, ht⟩ := hdvd v hv j
    have hden : (v j).den ≠ 0 := (v j).den_nz
    have htd : D / (v j).den = t := by
      rw [ht, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hden)]
    simp only [castVec, wf, htd, hcastQ, Pi.smul_apply, smul_eq_mul]
    have hq : ((v j).num : ℚ) * (t : ℚ) = (D : ℚ) * v j := by
      rw [ht]; push_cast
      have := Rat.mul_den_eq_num (v j)
      rw [← this]; ring
    have hq' : ((((v j).num : ℚ) * (t : ℚ) : ℚ) : ℝ) = (((D : ℚ) * v j : ℚ) : ℝ) := by rw [hq]
    push_cast at hq' ⊢
    exact hq'
  set W : Finset (Fin n → ℤ) := V.image wf with hW
  have himg : castVec '' (W : Set (Fin n → ℤ)) = (D : ℝ) • (castQ '' (V : Set (Fin n → ℚ))) := by
    rw [hW, Finset.coe_image, Set.image_image, ← Set.image_smul, Set.image_image]
    ext x
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (hwf v hv).symm⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, hwf v hv⟩
  have hint : IntegralPolytope (convexHull ℝ (castVec '' (W : Set (Fin n → ℤ)))) := ⟨W, rfl⟩
  have hidp := IDPDilation.integral_polytope_dilation_idp _ hint (n + 1) (by omega)
  refine ⟨(n + 1) * D, Nat.mul_pos (Nat.succ_pos n) hDpos, ?_⟩
  rw [himg, convexHull_smul, smul_smul] at hidp
  push_cast at hidp ⊢
  exact hidp
