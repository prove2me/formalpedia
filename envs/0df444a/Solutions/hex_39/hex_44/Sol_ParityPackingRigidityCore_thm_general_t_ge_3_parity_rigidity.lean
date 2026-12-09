-- Prove2me | solution 1 for ParityPackingRigidityCore.thm_general_t_ge_3_parity_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:31:00.178985+00:00
-- url     : https://prove2.me/submissions/3a3a282b-5716-4062-b732-28cb1828b2e4

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ
import Theorems.hex_53.hex_d1.Thm_ParityPackingRigidityCore_thm_amgm_cube

open ParityPackingRigidityCore

theorem solution (t alpha E d w : Nat)
    (ht : 3 ≤ t)
    (hE : 2 * E ≤ 3 * alpha)
    (hd : d * d * d ≤ t * E)
    (hw : 3 * (w * (w - 1)) ≤ 4 * t * E * (d + 1) + 18 * E) :
    (t + 1) * w ≤ alpha + (t + 1) * (5 * (t * t) * ((t + 1) * (t + 1)) + 14 * (t + 1)) := by
  let tp1 := t + 1
  let X := 4 * t * E * d
  -- Step 1: Bound X^3 <= (144 * t^4 * tp1^4) * (3 * alpha^2 / 2)^2 in pure Nat (multiply by 4):
  -- Set A_c := 576 * t^4 * tp1^6, B_c := 3 * alpha^2 / 2? Better: work with 2 * X!
  -- (2 * X)^3 = 8 * (64 * t^3 * E^3 * d^3) = 512 * t^3 * E^3 * d^3 <= 32 * t^3 * (2*E)^3 * (2*d^3)
  -- Since 2*E <= 3*alpha and 2*d^3 <= 2*t*E <= 3*t*alpha:
  -- (2*X)^3 <= 32 * t^3 * (27 * alpha^3) * (3 * t * alpha) = 2592 * t^4 * alpha^4
  --         = (288 * t^4 * tp1^4) * (3 * alpha^2 / tp1^2)^2? Multiply by tp1^2 to stay in Nat!
  -- Set X' := 2 * tp1^2 * X = 8 * tp1^2 * t * E * d:
  -- (X')^3 = tp1^6 * (2*X)^3 <= (288 * t^4 * tp1^6) * (3 * alpha^2)^2!
  let X' := 2 * (tp1 * tp1) * X
  let Ac := 288 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1)))
  let Bc := 3 * (alpha * alpha)
  have h2d3 : 2 * (d * d * d) ≤ 3 * (t * alpha) := by
    have h1 : 2 * (d * d * d) ≤ 2 * (t * E) := Nat.mul_le_mul_left 2 hd
    have h2 : 2 * (t * E) = t * (2 * E) := Nat.mul_left_comm 2 t E
    have h3 : t * (2 * E) ≤ t * (3 * alpha) := Nat.mul_le_mul_left t hE
    have h4 : t * (3 * alpha) = 3 * (t * alpha) := Nat.mul_left_comm t 3 alpha
    omega
  have h2E3 : (2 * E) * (2 * E) * (2 * E) ≤ 27 * (alpha * alpha * alpha) := by
    have h1 : (2 * E) * (2 * E) * (2 * E) ≤ (3 * alpha) * (3 * alpha) * (3 * alpha) :=
      Nat.mul_le_mul (Nat.mul_le_mul hE hE) hE
    have h27 : (3 * alpha) * (3 * alpha) * (3 * alpha) = 27 * (alpha * alpha * alpha) := by
      have ha : (3 * alpha) * (3 * alpha) = 9 * (alpha * alpha) := by
        calc (3 * alpha) * (3 * alpha) = 3 * (alpha * (3 * alpha)) := Nat.mul_assoc 3 alpha (3 * alpha)
          _ = 3 * (3 * (alpha * alpha)) := by rw [Nat.mul_left_comm alpha 3 alpha]
          _ = 9 * (alpha * alpha) := by rw [← Nat.mul_assoc]
      rw [ha]
      calc 9 * (alpha * alpha) * (3 * alpha) = 9 * ((alpha * alpha) * (3 * alpha)) := Nat.mul_assoc _ _ _
        _ = 9 * (3 * (alpha * alpha * alpha)) := by rw [Nat.mul_left_comm (alpha * alpha) 3 alpha]
        _ = 27 * (alpha * alpha * alpha) := by rw [← Nat.mul_assoc]
    omega
  have h2X3 : (2 * X) * (2 * X) * (2 * X) ≤ 2592 * (t * t * (t * t)) * (alpha * alpha * (alpha * alpha)) := by
    have hmul : (2 * E) * (2 * E) * (2 * E) * (2 * (d * d * d)) ≤
        (27 * (alpha * alpha * alpha)) * (3 * (t * alpha)) := Nat.mul_le_mul h2E3 h2d3
    have hleft : (2 * X) * (2 * X) * (2 * X) = 32 * (t * t * t) * ((2 * E) * (2 * E) * (2 * E) * (2 * (d * d * d))) := by
      have hXeq : 2 * X = (4 * t) * ((2 * E) * d) := by
        change 2 * (4 * t * E * d) = (4 * t) * ((2 * E) * d)
        calc 2 * (4 * t * E * d) = (2 * (4 * t * E)) * d := (Nat.mul_assoc 2 (4 * t * E) d).symm
          _ = (4 * t * (2 * E)) * d := by rw [Nat.mul_left_comm 2 (4 * t) E]
          _ = (4 * t) * ((2 * E) * d) := Nat.mul_assoc (4 * t) (2 * E) d
      rw [hXeq]
      -- Rearrange ((4*t)*((2*E)*d))^3
      have ha : ∀ u v : Nat, (u * v) * (u * v) * (u * v) = (u * u * u) * (v * v * v) := by
        intro u v
        have h1 : (u * v) * (u * v) = (u * u) * (v * v) := by
          calc (u * v) * (u * v) = u * (v * (u * v)) := Nat.mul_assoc u v (u * v)
            _ = u * (u * (v * v)) := by rw [Nat.mul_left_comm v u v]
            _ = (u * u) * (v * v) := (Nat.mul_assoc u u (v * v)).symm
        rw [h1]
        calc (u * u) * (v * v) * (u * v) = (u * u) * ((v * v) * (u * v)) := Nat.mul_assoc _ _ _
          _ = (u * u) * (u * ((v * v) * v)) := by rw [Nat.mul_left_comm (v * v) u v]
          _ = (u * u * u) * (v * v * v) := (Nat.mul_assoc (u * u) u (v * v * v)).symm
      rw [ha (4 * t) ((2 * E) * d), ha (2 * E) d]
      have h64 : (4 * t) * (4 * t) * (4 * t) = 64 * (t * t * t) := by
        rw [ha 4 t]
      rw [h64]
      calc 64 * (t * t * t) * ((2 * E) * (2 * E) * (2 * E) * (d * d * d))
          = 32 * (t * t * t) * (2 * ((2 * E) * (2 * E) * (2 * E) * (d * d * d))) := by
              have h2 : 64 * (t * t * t) = (32 * (t * t * t)) * 2 := by omega
              rw [h2, Nat.mul_assoc]
        _ = 32 * (t * t * t) * ((2 * E) * (2 * E) * (2 * E) * (2 * (d * d * d))) := by
              rw [Nat.mul_left_comm 2 ((2 * E) * (2 * E) * (2 * E)) (d * d * d)]
    have hright : 32 * (t * t * t) * ((27 * (alpha * alpha * alpha)) * (3 * (t * alpha))) =
        2592 * (t * t * (t * t)) * (alpha * alpha * (alpha * alpha)) := by
      have ha : (27 * (alpha * alpha * alpha)) * (3 * (t * alpha)) =
          81 * t * (alpha * alpha * (alpha * alpha)) := by
        calc (27 * (alpha * alpha * alpha)) * (3 * (t * alpha))
            = 27 * (3 * ((alpha * alpha * alpha) * (t * alpha))) := by
                rw [Nat.mul_assoc 27, Nat.mul_left_comm (alpha * alpha * alpha) 3 (t * alpha)]
          _ = 81 * (t * ((alpha * alpha * alpha) * alpha)) := by
                rw [← Nat.mul_assoc 27 3, Nat.mul_left_comm (alpha * alpha * alpha) t alpha]
          _ = 81 * t * (alpha * alpha * (alpha * alpha)) := by
                rw [← Nat.mul_assoc 81 t, Nat.mul_assoc (alpha * alpha) alpha alpha]
      rw [ha]
      calc 32 * (t * t * t) * (81 * t * (alpha * alpha * (alpha * alpha)))
          = (32 * (t * t * t) * (81 * t)) * (alpha * alpha * (alpha * alpha)) := (Nat.mul_assoc _ _ _).symm
        _ = 2592 * (t * t * (t * t)) * (alpha * alpha * (alpha * alpha)) := by
              have hb : 32 * (t * t * t) * (81 * t) = 2592 * (t * t * (t * t)) := by
                calc 32 * (t * t * t) * (81 * t)
                    = 32 * (81 * ((t * t * t) * t)) := by
                        rw [Nat.mul_assoc 32, Nat.mul_left_comm (t * t * t) 81 t]
                  _ = 2592 * (t * t * (t * t)) := by
                        rw [← Nat.mul_assoc 32 81, Nat.mul_assoc (t * t) t t]
              rw [hb]
    rw [hleft, ← hright]
    exact Nat.mul_le_mul_left (32 * (t * t * t)) hmul
  have hX'3 : X' * X' * X' ≤ Ac * (Bc * Bc) := by
    have ha : ∀ u v : Nat, (u * v) * (u * v) * (u * v) = (u * u * u) * (v * v * v) := by
      intro u v
      have h1 : (u * v) * (u * v) = (u * u) * (v * v) := by
        calc (u * v) * (u * v) = u * (v * (u * v)) := Nat.mul_assoc u v (u * v)
          _ = u * (u * (v * v)) := by rw [Nat.mul_left_comm v u v]
          _ = (u * u) * (v * v) := (Nat.mul_assoc u u (v * v)).symm
      rw [h1]
      calc (u * u) * (v * v) * (u * v) = (u * u) * ((v * v) * (u * v)) := Nat.mul_assoc _ _ _
        _ = (u * u) * (u * ((v * v) * v)) := by rw [Nat.mul_left_comm (v * v) u v]
        _ = (u * u * u) * (v * v * v) := (Nat.mul_assoc (u * u) u (v * v * v)).symm
    have hX'eq : X' = (tp1 * tp1) * (2 * X) := by
      change 2 * (tp1 * tp1) * X = (tp1 * tp1) * (2 * X)
      rw [Nat.mul_comm 2 (tp1 * tp1), Nat.mul_assoc]
    rw [hX'eq, ha (tp1 * tp1) (2 * X)]
    have hmul := Nat.mul_le_mul_left ((tp1 * tp1) * (tp1 * tp1) * (tp1 * tp1)) h2X3
    have hR : (tp1 * tp1) * (tp1 * tp1) * (tp1 * tp1) *
        (2592 * (t * t * (t * t)) * (alpha * alpha * (alpha * alpha))) = Ac * (Bc * Bc) := by
      have hBc2 : Bc * Bc = 9 * (alpha * alpha * (alpha * alpha)) := by
        change (3 * (alpha * alpha)) * (3 * (alpha * alpha)) = _
        calc (3 * (alpha * alpha)) * (3 * (alpha * alpha))
            = 3 * ((alpha * alpha) * (3 * (alpha * alpha))) := Nat.mul_assoc _ _ _
          _ = 3 * (3 * ((alpha * alpha) * (alpha * alpha))) := by
                rw [Nat.mul_left_comm (alpha * alpha) 3 (alpha * alpha)]
          _ = 9 * (alpha * alpha * (alpha * alpha)) := by rw [← Nat.mul_assoc]
      have htp6 : (tp1 * tp1) * (tp1 * tp1) * (tp1 * tp1) =
          tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1)) := Nat.mul_assoc (tp1 * tp1) (tp1 * tp1) (tp1 * tp1)
      rw [hBc2, htp6]
      change tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1)) *
          (2592 * (t * t * (t * t)) * (alpha * alpha * (alpha * alpha))) =
        288 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) *
          (9 * (alpha * alpha * (alpha * alpha)))
      have h2592 : 2592 * (t * t * (t * t)) = (288 * (t * t * (t * t))) * 9 := by
        have : 2592 = 288 * 9 := by decide
        rw [this, Nat.mul_assoc, Nat.mul_comm 9 (t * t * (t * t)), ← Nat.mul_assoc]
      rw [h2592]
      let T4 := 288 * (t * t * (t * t))
      let P6 := tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))
      let A4 := alpha * alpha * (alpha * alpha)
      change P6 * (T4 * 9 * A4) = T4 * P6 * (9 * A4)
      calc P6 * (T4 * 9 * A4) = P6 * (T4 * (9 * A4)) := by rw [Nat.mul_assoc T4 9 A4]
        _ = T4 * (P6 * (9 * A4)) := Nat.mul_left_comm P6 T4 (9 * A4)
        _ = T4 * P6 * (9 * A4) := (Nat.mul_assoc T4 P6 (9 * A4)).symm
    rw [← hR]
    exact hmul
  have hAM := thm_amgm_cube X' Ac Bc hX'3
  -- From 3 * X' <= Ac + 2 * Bc, i.e., 6 * tp1^2 * X <= 288 * t^4 * tp1^6 + 6 * alpha^2,
  -- divide by 6: tp1^2 * X <= 48 * t^4 * tp1^6 + alpha^2!
  have hXbound : (tp1 * tp1) * X ≤ 48 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) + alpha * alpha := by
    have h6 : 6 * ((tp1 * tp1) * X) ≤
        6 * (48 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) + alpha * alpha) := by
      have hl : 3 * X' = 6 * ((tp1 * tp1) * X) := by
        change 3 * (2 * (tp1 * tp1) * X) = 6 * ((tp1 * tp1) * X)
        rw [Nat.mul_assoc 2 (tp1 * tp1) X, ← Nat.mul_assoc 3 2 ((tp1 * tp1) * X)]
      have hr : Ac + 2 * Bc =
          6 * (48 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) + alpha * alpha) := by
        let M := 48 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1)))
        have ha : Ac = 6 * M := by
          change 288 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) =
                 6 * (48 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))))
          have h288 : 288 = 6 * 48 := rfl
          rw [h288, Nat.mul_assoc 6 48 (t * t * (t * t)),
              Nat.mul_assoc 6 (48 * (t * t * (t * t))) (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1)))]
        have hb : 2 * Bc = 6 * (alpha * alpha) := by
          change 2 * (3 * (alpha * alpha)) = 6 * (alpha * alpha)
          rw [← Nat.mul_assoc 2 3 (alpha * alpha)]
        change Ac + 2 * Bc = 6 * (M + alpha * alpha)
        rw [ha, hb, ← Nat.mul_add 6 M (alpha * alpha)]
      omega
    omega
  -- Step 2: Bound linear term tp1^2 * (4*t*E + 18*E) <= alpha^2 + (3*t + 14)^2 * tp1^4
  have hlin : (tp1 * tp1) * (4 * t * E + 18 * E) ≤ alpha * alpha + (3 * t + 14) * (3 * t + 14) * (tp1 * tp1 * (tp1 * tp1)) := by
    have hElin : 4 * t * E + 18 * E ≤ (6 * t + 27) * alpha := by
      have ha : 4 * t * E = (2 * t) * (2 * E) := by
        calc 4 * t * E = (2 * t) * 2 * E := by
              have : 4 * t = (2 * t) * 2 := by omega
              rw [this]
          _ = (2 * t) * (2 * E) := Nat.mul_assoc (2 * t) 2 E
      have hb : 18 * E = 9 * (2 * E) := by omega
      have h1 : (2 * t) * (2 * E) ≤ (2 * t) * (3 * alpha) := Nat.mul_le_mul_left (2 * t) hE
      have h2 : (2 * t) * (3 * alpha) = (6 * t) * alpha := by
        calc (2 * t) * (3 * alpha) = 2 * (t * (3 * alpha)) := Nat.mul_assoc 2 t (3 * alpha)
          _ = 2 * (3 * (t * alpha)) := by rw [Nat.mul_left_comm t 3 alpha]
          _ = (6 * t) * alpha := by rw [← Nat.mul_assoc 2 3, ← Nat.mul_assoc 6 t]
      rw [Nat.add_mul]
      omega
    have h1 : (tp1 * tp1) * (4 * t * E + 18 * E) ≤ (tp1 * tp1) * ((6 * t + 27) * alpha) :=
      Nat.mul_le_mul_left (tp1 * tp1) hElin
    have h2 : (tp1 * tp1) * ((6 * t + 27) * alpha) ≤ 2 * (alpha * ((3 * t + 14) * (tp1 * tp1))) := by
      have hle : 6 * t + 27 ≤ 2 * (3 * t + 14) := by omega
      have hm := Nat.mul_le_mul_right alpha hle
      have hm2 := Nat.mul_le_mul_left (tp1 * tp1) hm
      have hr : (tp1 * tp1) * (2 * (3 * t + 14) * alpha) = 2 * (alpha * ((3 * t + 14) * (tp1 * tp1))) := by
        calc (tp1 * tp1) * (2 * (3 * t + 14) * alpha)
            = 2 * ((tp1 * tp1) * ((3 * t + 14) * alpha)) := by
                rw [Nat.mul_assoc 2 (3 * t + 14) alpha, Nat.mul_left_comm (tp1 * tp1) 2]
          _ = 2 * (alpha * ((3 * t + 14) * (tp1 * tp1))) := by
                rw [Nat.mul_comm (3 * t + 14) alpha, Nat.mul_left_comm (tp1 * tp1) alpha (3 * t + 14),
                    Nat.mul_comm (tp1 * tp1) (3 * t + 14)]
      omega
    -- Elementary 2 * u * v <= u^2 + v^2
    have h2uv : 2 * (alpha * ((3 * t + 14) * (tp1 * tp1))) ≤
        alpha * alpha + ((3 * t + 14) * (tp1 * tp1)) * ((3 * t + 14) * (tp1 * tp1)) := by
      let u := alpha
      let v := (3 * t + 14) * (tp1 * tp1)
      change 2 * (u * v) ≤ u * u + v * v
      by_cases huv : u ≤ v
      · have hd : ∃ k, v = u + k := ⟨v - u, by omega⟩
        rcases hd with ⟨k, hvk⟩
        rw [hvk, Nat.mul_add u u k, Nat.add_mul u k (u + k), Nat.mul_add u u k, Nat.mul_add k u k]
        have hc : k * u = u * k := Nat.mul_comm k u
        omega
      · have hd : ∃ k, u = v + k := ⟨u - v, by omega⟩
        rcases hd with ⟨k, huk⟩
        rw [huk, Nat.add_mul v k v, Nat.add_mul v k (v + k), Nat.mul_add v v k, Nat.mul_add k v k]
        have hc : k * v = v * k := Nat.mul_comm k v
        omega
    have hsqv : ((3 * t + 14) * (tp1 * tp1)) * ((3 * t + 14) * (tp1 * tp1)) =
        (3 * t + 14) * (3 * t + 14) * (tp1 * tp1 * (tp1 * tp1)) := by
      calc ((3 * t + 14) * (tp1 * tp1)) * ((3 * t + 14) * (tp1 * tp1))
          = (3 * t + 14) * ((tp1 * tp1) * ((3 * t + 14) * (tp1 * tp1))) := Nat.mul_assoc _ _ _
        _ = (3 * t + 14) * ((3 * t + 14) * ((tp1 * tp1) * (tp1 * tp1))) := by
              rw [Nat.mul_left_comm (tp1 * tp1) (3 * t + 14) (tp1 * tp1)]
        _ = (3 * t + 14) * (3 * t + 14) * (tp1 * tp1 * (tp1 * tp1)) := (Nat.mul_assoc _ _ _).symm
    omega
  -- Step 3: Combine into (tp1 * w)^2 <= (alpha + tp1 * C)^2 where C = 5 * t^2 * tp1^2 + 14 * tp1
  let C := 5 * (t * t) * (tp1 * tp1) + 14 * tp1
  have h3w : 2 * (w * w) ≤ 3 * (w * (w - 1)) + 3 := by
    by_cases hw0 : w ≤ 2
    · have hc : w = 0 ∨ w = 1 ∨ w = 2 := by omega
      rcases hc with rfl | rfl | rfl <;> decide
    · have hge : 3 ≤ w := by omega
      have hmul : 3 * w ≤ w * w := Nat.mul_le_mul_right w hge
      have hww : w * (w - 1) + w = w * w := by
        have h1 : (w - 1) + 1 = w := by omega
        calc w * (w - 1) + w = w * ((w - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = w * w := by rw [h1]
      omega
  have hw_exp : 4 * t * E * (d + 1) + 18 * E = X + (4 * t * E + 18 * E) := by
    change 4 * t * E * (d + 1) + 18 * E = 4 * t * E * d + (4 * t * E + 18 * E)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h2tw2 : 2 * ((tp1 * w) * (tp1 * w)) ≤
      2 * (alpha * alpha) +
      48 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) +
      (3 * t + 14) * (3 * t + 14) * (tp1 * tp1 * (tp1 * tp1)) +
      3 * (tp1 * tp1) := by
    have hmul1 : (tp1 * tp1) * (2 * (w * w)) ≤ (tp1 * tp1) * (3 * (w * (w - 1)) + 3) :=
      Nat.mul_le_mul_left (tp1 * tp1) h3w
    have hmul2 : (tp1 * tp1) * (3 * (w * (w - 1))) ≤ (tp1 * tp1) * (X + (4 * t * E + 18 * E)) := by
      rw [← hw_exp]
      exact Nat.mul_le_mul_left (tp1 * tp1) hw
    have hL : (tp1 * tp1) * (2 * (w * w)) = 2 * ((tp1 * w) * (tp1 * w)) := by
      have hsq : (tp1 * w) * (tp1 * w) = (tp1 * tp1) * (w * w) := by
        calc (tp1 * w) * (tp1 * w) = tp1 * (w * (tp1 * w)) := Nat.mul_assoc tp1 w (tp1 * w)
          _ = tp1 * (tp1 * (w * w)) := by rw [Nat.mul_left_comm w tp1 w]
          _ = (tp1 * tp1) * (w * w) := (Nat.mul_assoc tp1 tp1 (w * w)).symm
      rw [hsq, Nat.mul_left_comm (tp1 * tp1) 2 (w * w)]
    rw [Nat.mul_add (tp1 * tp1) (3 * (w * (w - 1))) 3] at hmul1
    rw [Nat.mul_add (tp1 * tp1) X (4 * t * E + 18 * E)] at hmul2
    have h3t : (tp1 * tp1) * 3 = 3 * (tp1 * tp1) := Nat.mul_comm _ _
    omega
  -- Show 2 * (tp1 * C)^2 >= 48 * t^4 * tp1^6 + (3*t + 14)^2 * tp1^4 + 3 * tp1^2
  have hC2 : 48 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) +
      (3 * t + 14) * (3 * t + 14) * (tp1 * tp1 * (tp1 * tp1)) + 3 * (tp1 * tp1) ≤
      2 * ((tp1 * C) * (tp1 * C)) := by
    have hCexp : (tp1 * C) * (tp1 * C) =
        25 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) +
        140 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1)) +
        196 * (tp1 * tp1 * (tp1 * tp1)) := by
      have htpC : tp1 * C = 5 * (t * t) * (tp1 * tp1 * tp1) + 14 * (tp1 * tp1) := by
        change tp1 * (5 * (t * t) * (tp1 * tp1) + 14 * tp1) = _
        rw [Nat.mul_add]
        have ha : tp1 * (5 * (t * t) * (tp1 * tp1)) = 5 * (t * t) * (tp1 * tp1 * tp1) := by
          rw [Nat.mul_comm tp1, Nat.mul_assoc (5 * (t * t)) (tp1 * tp1) tp1]
        have hb : tp1 * (14 * tp1) = 14 * (tp1 * tp1) := Nat.mul_left_comm tp1 14 tp1
        rw [ha, hb]
      let U := 5 * (t * t) * (tp1 * tp1 * tp1)
      let V := 14 * (tp1 * tp1)
      have hsqUV : (U + V) * (U + V) = U * U + U * V + (V * U + V * V) := by
        rw [Nat.add_mul U V (U + V), Nat.mul_add U U V, Nat.mul_add V U V]
      rw [htpC]
      change (U + V) * (U + V) = _
      rw [hsqUV]
      have p1 : U * U =
          25 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) := by
        let u := 5 * (t * t)
        let v := tp1 * tp1 * tp1
        have h1 : (u * v) * (u * v) = (u * u) * (v * v) := by
          calc (u * v) * (u * v) = u * (v * (u * v)) := Nat.mul_assoc u v (u * v)
            _ = u * (u * (v * v)) := by rw [Nat.mul_left_comm v u v]
            _ = (u * u) * (v * v) := (Nat.mul_assoc u u (v * v)).symm
        have hu2 : u * u = 25 * (t * t * (t * t)) := by
          change (5 * (t * t)) * (5 * (t * t)) = _
          calc (5 * (t * t)) * (5 * (t * t)) = 5 * ((t * t) * (5 * (t * t))) := Nat.mul_assoc _ _ _
            _ = 5 * (5 * ((t * t) * (t * t))) := by rw [Nat.mul_left_comm (t * t) 5 (t * t)]
            _ = 25 * (t * t * (t * t)) := (Nat.mul_assoc 5 5 (t * t * (t * t))).symm
        have hv2 : v * v = tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1)) := by
          change (tp1 * tp1 * tp1) * (tp1 * tp1 * tp1) = _
          rw [Nat.mul_assoc (tp1 * tp1) tp1 (tp1 * tp1 * tp1),
              ← Nat.mul_assoc tp1 (tp1 * tp1) tp1,
              Nat.mul_comm tp1 (tp1 * tp1),
              Nat.mul_assoc (tp1 * tp1) tp1 tp1]
        change (u * v) * (u * v) = _
        rw [h1, hu2, hv2]
      have p2 : U * V =
          70 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1)) := by
        have hv5 : (tp1 * tp1 * tp1) * (tp1 * tp1) = tp1 * tp1 * (tp1 * tp1 * tp1) := by
          rw [Nat.mul_assoc (tp1 * tp1) tp1 (tp1 * tp1), Nat.mul_comm tp1 (tp1 * tp1)]
        change (5 * (t * t) * (tp1 * tp1 * tp1)) * (14 * (tp1 * tp1)) = _
        calc (5 * (t * t) * (tp1 * tp1 * tp1)) * (14 * (tp1 * tp1))
            = (5 * (t * t)) * (14 * ((tp1 * tp1 * tp1) * (tp1 * tp1))) := by
                rw [Nat.mul_assoc (5 * (t * t)), Nat.mul_left_comm (tp1 * tp1 * tp1) 14 (tp1 * tp1)]
          _ = 70 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1)) := by
                rw [hv5, ← Nat.mul_assoc (5 * (t * t)) 14, Nat.mul_comm (5 * (t * t)) 14,
                    ← Nat.mul_assoc 14 5 (t * t)]
      have p3 : V * U =
          70 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1)) := by
        rw [Nat.mul_comm V U, p2]
      have p4 : V * V = 196 * (tp1 * tp1 * (tp1 * tp1)) := by
        change (14 * (tp1 * tp1)) * (14 * (tp1 * tp1)) = _
        calc (14 * (tp1 * tp1)) * (14 * (tp1 * tp1))
            = 14 * ((tp1 * tp1) * (14 * (tp1 * tp1))) := Nat.mul_assoc _ _ _
          _ = 14 * (14 * ((tp1 * tp1) * (tp1 * tp1))) := by
                rw [Nat.mul_left_comm (tp1 * tp1) 14 (tp1 * tp1)]
          _ = 196 * (tp1 * tp1 * (tp1 * tp1)) := (Nat.mul_assoc 14 14 (tp1 * tp1 * (tp1 * tp1))).symm
      have h140 : 70 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1)) +
          70 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1)) =
          140 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1)) := by
        rw [← Nat.add_mul (70 * (t * t)) (70 * (t * t)), ← Nat.add_mul 70 70 (t * t)]
      rw [p1, p2, p3, p4]
      omega
    -- Compare each term directly using t >= 3 => tp1 >= 4:
    -- (3*t + 14)^2 = 9*t^2 + 84*t + 196 <= 280 * t^2 * tp1 + 392 - 3!
    have htp1_ge4 : 4 ≤ tp1 := by omega
    have hterm1 : (3 * t + 14) * (3 * t + 14) + 3 ≤ 280 * (t * t) * tp1 + 392 := by
      have h1 : (3 * t + 14) * (3 * t + 14) = 9 * (t * t) + 84 * t + 196 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h9 : (3 * t) * (3 * t) = 9 * (t * t) := by
          calc (3 * t) * (3 * t) = 3 * (t * (3 * t)) := Nat.mul_assoc 3 t (3 * t)
            _ = 3 * (3 * (t * t)) := by rw [Nat.mul_left_comm t 3 t]
            _ = 9 * (t * t) := by rw [← Nat.mul_assoc]
        omega
      have ht2 : 3 * t ≤ t * t := Nat.mul_le_mul_right t ht
      have htp_t2 : 4 * (t * t) ≤ (t * t) * tp1 := by
        rw [Nat.mul_comm 4 (t * t)]
        exact Nat.mul_le_mul_left (t * t) htp1_ge4
      have h280 : 280 * (t * t) * tp1 = 280 * ((t * t) * tp1) := Nat.mul_assoc 280 (t * t) tp1
      omega
    have hmul_tp4 := Nat.mul_le_mul_right (tp1 * tp1 * (tp1 * tp1)) hterm1
    have h3le : 3 * (tp1 * tp1) ≤ 3 * (tp1 * tp1 * (tp1 * tp1)) := by
      have h1 : 1 ≤ tp1 * tp1 := by
        have := Nat.mul_pos (by omega : 0 < tp1) (by omega : 0 < tp1)
        omega
      have h2 := Nat.mul_le_mul_left (tp1 * tp1) h1
      rw [Nat.mul_one] at h2
      exact Nat.mul_le_mul_left 3 h2
    have h280eq : (280 * (t * t) * tp1) * (tp1 * tp1 * (tp1 * tp1)) =
        280 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1)) := by
      calc (280 * (t * t) * tp1) * (tp1 * tp1 * (tp1 * tp1))
          = 280 * (t * t) * (tp1 * (tp1 * tp1 * (tp1 * tp1))) := Nat.mul_assoc _ _ _
        _ = 280 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1)) := by
              have : tp1 * (tp1 * tp1 * (tp1 * tp1)) = tp1 * tp1 * (tp1 * tp1 * tp1) := by
                rw [← Nat.mul_assoc tp1 (tp1 * tp1) (tp1 * tp1),
                    Nat.mul_comm tp1 (tp1 * tp1),
                    Nat.mul_assoc (tp1 * tp1) tp1 (tp1 * tp1),
                    Nat.mul_comm tp1 (tp1 * tp1)]
              rw [this]
    rw [hCexp]
    rw [Nat.add_mul ((3 * t + 14) * (3 * t + 14)) 3 (tp1 * tp1 * (tp1 * tp1)),
        Nat.add_mul (280 * (t * t) * tp1) 392 (tp1 * tp1 * (tp1 * tp1)),
        h280eq] at hmul_tp4
    have h48_50 : 48 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) ≤
        2 * (25 * (t * t * (t * t)) * (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1)))) := by
      have h1 : 48 * (t * t * (t * t)) ≤ 2 * (25 * (t * t * (t * t))) := by
        rw [← Nat.mul_assoc 2 25 (t * t * (t * t))]
        exact Nat.mul_le_mul_right (t * t * (t * t)) (by decide : 48 ≤ 50)
      have h2 := Nat.mul_le_mul_right (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1))) h1
      rwa [Nat.mul_assoc 2 (25 * (t * t * (t * t))) (tp1 * tp1 * (tp1 * tp1 * (tp1 * tp1)))] at h2
    have h2_140 : 280 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1)) =
        2 * (140 * (t * t) * (tp1 * tp1 * (tp1 * tp1 * tp1))) := by
      rw [← Nat.mul_assoc 2 (140 * (t * t)), ← Nat.mul_assoc 2 140 (t * t)]
    omega
  have hsq_final : (tp1 * w) * (tp1 * w) ≤ (alpha + tp1 * C) * (alpha + tp1 * C) := by
    have hexp_R : (alpha + tp1 * C) * (alpha + tp1 * C) =
        alpha * alpha + 2 * (alpha * (tp1 * C)) + (tp1 * C) * (tp1 * C) := by
      rw [Nat.add_mul alpha (tp1 * C) (alpha + tp1 * C),
          Nat.mul_add alpha alpha (tp1 * C),
          Nat.mul_add (tp1 * C) alpha (tp1 * C)]
      have hc : (tp1 * C) * alpha = alpha * (tp1 * C) := Nat.mul_comm _ _
      omega
    rw [hexp_R]
    omega
  -- Square monotonicity in Nat: x^2 <= y^2 => x <= y
  by_cases hle : tp1 * w ≤ alpha + tp1 * C
  · exact hle
  · exfalso
    have hgt : alpha + tp1 * C + 1 ≤ tp1 * w := by omega
    have hm : (alpha + tp1 * C + 1) * (alpha + tp1 * C + 1) ≤ (tp1 * w) * (tp1 * w) :=
      Nat.mul_le_mul hgt hgt
    have hs : (alpha + tp1 * C) * (alpha + tp1 * C) < (alpha + tp1 * C + 1) * (alpha + tp1 * C + 1) := by
      let S := alpha + tp1 * C
      change S * S < (S + 1) * (S + 1)
      rw [Nat.add_mul S 1 (S + 1), Nat.mul_add S S 1, Nat.one_mul, Nat.mul_one]
      omega
    omega
