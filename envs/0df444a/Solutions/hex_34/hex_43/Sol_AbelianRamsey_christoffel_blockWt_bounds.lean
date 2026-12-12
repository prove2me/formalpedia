-- Prove2me | solution 1 for AbelianRamsey.christoffel_blockWt_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:24:18.696309+00:00
-- url     : https://prove2.me/submissions/b9c49795-b6d3-4670-9428-739310551180

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (r p c i m : Nat) (hr : 1 ≤ r) :
    (m * p) / r ≤ blockWt (christoffelS r p c) i m ∧
    blockWt (christoffelS r p c) i m ≤ (m * p) / r + 1 := by
  unfold blockWt christoffelS
  have h0 : c / r ≤ (i * p + c) / r := Nat.div_le_div_right (Nat.le_add_left _ _)
  have h1 : (i * p + c) / r ≤ ((i + m) * p + c) / r :=
    Nat.div_le_div_right (by rw [Nat.add_mul]; omega)
  have hsub : ((i + m) * p + c) / r - c / r - ((i * p + c) / r - c / r) =
      ((i + m) * p + c) / r - (i * p + c) / r := by omega
  rw [hsub]
  have hrew : (i + m) * p + c = (i * p + c) + m * p := by rw [Nat.add_mul]; omega
  rw [hrew]
  clear h0 h1 hsub hrew
  have hq1 := Nat.div_add_mod (i * p + c) r
  have hq2 := Nat.div_add_mod (m * p) r
  have hq3 := Nat.div_add_mod (i * p + c + m * p) r
  have hm1 : (i * p + c) % r < r := Nat.mod_lt _ (by omega)
  have hm2 : (m * p) % r < r := Nat.mod_lt _ (by omega)
  have hm3 : (i * p + c + m * p) % r < r := Nat.mod_lt _ (by omega)
  have hsum : r * ((i * p + c + m * p) / r) + (i * p + c + m * p) % r =
      r * ((i * p + c) / r + (m * p) / r) + ((i * p + c) % r + (m * p) % r) := by
    rw [Nat.mul_add]; omega
  constructor
  · have hge : (i * p + c) / r + (m * p) / r ≤ (i * p + c + m * p) / r := by
      by_cases hlt : (i * p + c + m * p) / r < (i * p + c) / r + (m * p) / r
      · exfalso
        have hmul := Nat.mul_le_mul_left r (show (i * p + c + m * p) / r + 1 ≤ (i * p + c) / r + (m * p) / r by omega)
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · omega
    generalize (i * p + c + m * p) / r = A at hge ⊢
    generalize (i * p + c) / r = B at hge ⊢
    generalize (m * p) / r = C at hge ⊢
    omega
  · have hle : (i * p + c + m * p) / r ≤ (i * p + c) / r + (m * p) / r + 1 := by
      by_cases hgt : (i * p + c) / r + (m * p) / r + 1 < (i * p + c + m * p) / r
      · exfalso
        have hmul := Nat.mul_le_mul_left r (show ((i * p + c) / r + (m * p) / r) + 2 ≤ (i * p + c + m * p) / r by omega)
        rw [Nat.mul_add, Nat.mul_comm r 2] at hmul
        omega
      · omega
    generalize (i * p + c + m * p) / r = A at hle ⊢
    generalize (i * p + c) / r = B at hle ⊢
    generalize (m * p) / r = C at hle ⊢
    omega
