-- Prove2me | solution 1 for SandpileSharpHessianExt.w5_continuous_family_admissible
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:20:05.116365+00:00
-- url     : https://prove2.me/submissions/156950c9-aa50-4c8c-a009-592dcb3543d2

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution
    (K d : Int) (hK : 1 ≤ K) (hd_pos : 0 < d) (hd_hi : 3 * d < 2 * K) :
    let S := 8 * K
    let α := -5 * K
    let β := -4 * K - d
    let γ := -K - d
    let b1 := K
    let b2 := -d
    let g : Int × Int → Int := fun p => gW5 p.1 p.2
    -- All five other inequalities of P_2^{ext, alpha} hold strictly, while 3a+g+2b < -3S:
    (-S < α) ∧ (-S < 2 * γ) ∧ (-2 * S < α + γ + 2 * β) ∧ (0 < α + γ - 2 * β) ∧
    (-S < 3 * α + γ - 2 * β) ∧ (3 * α + γ + 2 * β < -3 * S) ∧
    -- Slope in [-1/2, 1/2]^2 and g(0,0) = 0:
    (-S ≤ 2 * b1) ∧ (2 * b1 ≤ S) ∧ (-S ≤ 2 * b2) ∧ (2 * b2 ≤ S) ∧ (g (0, 0) = 0) ∧
    -- Superharmonic on all 5 sites of |p|^2 <= 1:
    (discLap2D g (0, 0) ≤ 0 ∧ discLap2D g (1, 0) ≤ 0 ∧ discLap2D g (-1, 0) ≤ 0 ∧
     discLap2D g (0, 1) ≤ 0 ∧ discLap2D g (0, -1) ≤ 0) ∧
    -- Quadratic lower bound at all 13 sites of |p|^2 <= 4:
    (quadForm2D α β γ b1 b2 (0, 0) ≤ 2 * S * g (0, 0) ∧
     quadForm2D α β γ b1 b2 (1, 0) ≤ 2 * S * g (1, 0) ∧
     quadForm2D α β γ b1 b2 (-1, 0) ≤ 2 * S * g (-1, 0) ∧
     quadForm2D α β γ b1 b2 (0, 1) ≤ 2 * S * g (0, 1) ∧
     quadForm2D α β γ b1 b2 (0, -1) ≤ 2 * S * g (0, -1) ∧
     quadForm2D α β γ b1 b2 (1, -1) ≤ 2 * S * g (1, -1) ∧
     quadForm2D α β γ b1 b2 (-1, 1) ≤ 2 * S * g (-1, 1) ∧
     quadForm2D α β γ b1 b2 (1, 1) ≤ 2 * S * g (1, 1) ∧
     quadForm2D α β γ b1 b2 (-1, -1) ≤ 2 * S * g (-1, -1) ∧
     quadForm2D α β γ b1 b2 (2, 0) ≤ 2 * S * g (2, 0) ∧
     quadForm2D α β γ b1 b2 (-2, 0) ≤ 2 * S * g (-2, 0) ∧
     quadForm2D α β γ b1 b2 (0, 2) ≤ 2 * S * g (0, 2) ∧
     quadForm2D α β γ b1 b2 (0, -2) ≤ 2 * S * g (0, -2)) := by
  have v00 : gW5 0 0 = 0 := rfl
  have v10 : gW5 1 0 = 0 := rfl
  have vm10 : gW5 (-1) 0 = 0 := rfl
  have v01 : gW5 0 1 = 0 := rfl
  have v0m1 : gW5 0 (-1) = 0 := rfl
  have v1m1 : gW5 1 (-1) = 1 := rfl
  have vm11 : gW5 (-1) 1 = 0 := rfl
  have v11 : gW5 1 1 = 0 := rfl
  have vm1m1 : gW5 (-1) (-1) = -1 := rfl
  have v20 : gW5 2 0 = -1 := rfl
  have vm20 : gW5 (-2) 0 = -1 := rfl
  have v02 : gW5 0 2 = 0 := rfl
  have v0m2 : gW5 0 (-2) = 0 := rfl
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by decide,
          ⟨by decide, by decide, by decide, by decide, by decide⟩,
          ⟨by dsimp only [quadForm2D]; rw [v00]; omega,
           by dsimp only [quadForm2D]; rw [v10]; omega,
           by dsimp only [quadForm2D]; rw [vm10]; omega,
           by dsimp only [quadForm2D]; rw [v01]; omega,
           by dsimp only [quadForm2D]; rw [v0m1]; omega,
           by dsimp only [quadForm2D]; rw [v1m1]; omega,
           by dsimp only [quadForm2D]; rw [vm11]; omega,
           by dsimp only [quadForm2D]; rw [v11]; omega,
           by dsimp only [quadForm2D]; rw [vm1m1]; omega,
           by dsimp only [quadForm2D]; rw [v20]; omega,
           by dsimp only [quadForm2D]; rw [vm20]; omega,
           by dsimp only [quadForm2D]; rw [v02]; omega,
           by dsimp only [quadForm2D]; rw [v0m2]; omega⟩⟩
