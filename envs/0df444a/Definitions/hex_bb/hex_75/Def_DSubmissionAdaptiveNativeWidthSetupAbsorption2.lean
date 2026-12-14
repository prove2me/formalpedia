-- Prove2me | Definitions.hex_bb.hex_75.Def_DSubmissionAdaptiveNativeWidthSetupAbsorption2
-- name    : DSubmissionAdaptiveNativeWidthSetupAbsorption2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:35:46.454351+00:00
-- url     : https://prove2.me/theorems/bb75e501-99f4-5c47-93b5-b7e4645dc84b
-- title:
--   D module Submission.AdaptiveNative.WidthSetupAbsorption
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b7.hex_a6.Def_DSubmissionAdaptiveNativeWidthRectangleOrdinary2

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The middle-layer reserve pays polynomial overhead in width-only preparation -/
namespace AdaptiveDFT.WidthSetupAbsorption
open Filter LinearMiddleWidthPlanRAM
noncomputable section

theorem square_le_pow {j : ℕ} (h : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j, h using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith only [ih, Nat.mul_le_mul_right j hj, hj]

theorem reserve_ge {k : ℕ} (ht : 4 ≤ t k) : t k ≤ reserve k := by
  have h := Nat.four_pow_lt_mul_centralBinom (t k) ht
  have hp : 4^(t k)=(2^(t k))*(2^(t k)) := by rw [←mul_pow]; norm_num
  rw [hp,←middle_size] at h
  have ht2 : t k ≤ 2^(t k) := Nat.lt_two_pow_self.le
  have he : 2^(t k) ≤ B k := by
    by_contra! hc
    exact (not_lt_of_ge (Nat.mul_le_mul ht2 hc.le)) h
  exact Nat.le_of_not_gt fun hh =>
    (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hh).not_ge (he.trans (slots_fit k).1)

theorem polynomial_reserve (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, (k+2)^D ≤ slots k := by
  let M := 24*(D+1)
  filter_upwards [eventually_ge_atTop (2^(3*M))] with k hk
  let n := Nat.log 2 k
  let j := n/3
  have hN : 3*M ≤ n := Nat.le_log_of_pow_le (by decide) hk
  have hj : M ≤ j := by dsimp only [j]; omega
  have hj4 : 4 ≤ j := by dsimp only [M] at hj; omega
  have hq : 2^j+1 ≤ m k := le_max_right _ _
  have hh := twice_t k
  have hs := square_le_pow hj4
  have hT : 4 ≤ t k := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj4
    norm_num at this
    omega
  have hlog : k+2 ≤ 2^(n+2) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
    change k<2^(n+1) at h
    rw [show n+2=(n+1)+1 by omega,pow_succ]
    omega
  have hsmall : n+2 ≤ 4*j := by dsimp only [j] at *; omega
  have hD : 8*D ≤ j := by dsimp only [M] at hj; omega
  have hm := Nat.mul_le_mul hsmall (le_refl D)
  have hjD := Nat.mul_le_mul_left j hD
  have hpow : (n+2)*D ≤ t k := by nlinarith only [hm,hjD,hs,hq,hh]
  calc
    _ ≤ (2^(n+2))^D := Nat.pow_le_pow_left hlog _
    _ = 2^((n+2)*D) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (hpow.trans (reserve_ge hT))

theorem polynomial_volume (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, (k+2)^D*volume k ≤ 2^k := by
  filter_upwards [polynomial_reserve D,eventually_ge_atTop 10800] with k hk hlarge
  have hf := ((active_iff k).mp (active_large hlarge)).2
  have hfit : reserve k+labelBits k ≤ k := by
    by_contra! hn
    have hz := Nat.sub_eq_zero_of_le hn.le
    change 0<(k-(reserve k+labelBits k))/arity k at hf
    rw [hz] at hf
    simp at hf
  have hlo : low k ≤ k-(reserve k+labelBits k) := Nat.div_mul_le_self ..
  calc
    _ ≤ slots k*volume k := Nat.mul_le_mul_right _ hk
    _ = 2^(reserve k+low k) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end
end AdaptiveDFT.WidthSetupAbsorption


