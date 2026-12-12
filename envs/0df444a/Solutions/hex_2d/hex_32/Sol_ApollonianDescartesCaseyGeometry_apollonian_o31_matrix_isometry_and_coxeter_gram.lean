-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.apollonian_o31_matrix_isometry_and_coxeter_gram
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:14:11.430319+00:00
-- url     : https://prove2.me/submissions/c3f5b6b4-d0a0-42dc-a6ab-8b1bdea6035e

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution
    (u1 u2 u3 u4 v1 v2 v3 v4 : Int) (x : Nat → Int) (N i : Nat) :
    let qv1 := v1 - v2 - v3 - v4;
    let qv2 := -v1 + v2 - v3 - v4;
    let qv3 := -v1 - v2 + v3 - v4;
    let qv4 := -v1 - v2 - v3 + v4;
    let bQD := fun a1 a2 a3 a4 b1 b2 b3 b4 : Int =>
      2 * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) - (a1 + a2 + a3 + a4) * (b1 + b2 + b3 + b4);
    (qv1 - qv2 - qv3 - qv4 = 4 * v1 ∧
     -qv1 + qv2 - qv3 - qv4 = 4 * v2 ∧
     -qv1 - qv2 + qv3 - qv4 = 4 * v3 ∧
     -qv1 - qv2 - qv3 + qv4 = 4 * v4) ∧
    (bQD (2 * (u2 + u3 + u4) - u1) u2 u3 u4 (2 * (v2 + v3 + v4) - v1) v2 v3 v4 = bQD u1 u2 u3 u4 v1 v2 v3 v4 ∧
     bQD u1 (2 * (u1 + u3 + u4) - u2) u3 u4 v1 (2 * (v1 + v3 + v4) - v2) v3 v4 = bQD u1 u2 u3 u4 v1 v2 v3 v4 ∧
     bQD u1 u2 (2 * (u1 + u2 + u4) - u3) u4 v1 v2 (2 * (v1 + v2 + v4) - v3) v4 = bQD u1 u2 u3 u4 v1 v2 v3 v4 ∧
     bQD u1 u2 u3 (2 * (u1 + u2 + u3) - u4) v1 v2 v3 (2 * (v1 + v2 + v3) - v4) = bQD u1 u2 u3 u4 v1 v2 v3 v4) ∧
    (descartesQ2 (2 * (v2 + v3 + v4) - v1) v2 v3 v4 = descartesQ2 v1 v2 v3 v4 ∧
     descartesQ2 v1 (2 * (v1 + v3 + v4) - v2) v3 v4 = descartesQ2 v1 v2 v3 v4 ∧
     descartesQ2 v1 v2 (2 * (v1 + v2 + v4) - v3) v4 = descartesQ2 v1 v2 v3 v4 ∧
     descartesQ2 v1 v2 v3 (2 * (v1 + v2 + v3) - v4) = descartesQ2 v1 v2 v3 v4) ∧
    (let G := fun (u : Nat → Int) (k : Nat) => 2 * u k - sum1 u N;
     let Gadj := fun (u : Nat → Int) (k : Nat) => ((N : Int) - 2) * u k - sum1 u N;
     Gadj (G x) i = 2 * ((N : Int) - 2) * x i ∧
     G (Gadj x) i = 2 * ((N : Int) - 2) * x i) := by
  dsimp only [descartesQ2]
  have hsum_lin : ∀ (α β : Int) (u : Nat → Int) (m : Nat),
      sum1 (fun k => α * u k - β) m = α * sum1 u m - (m : Int) * β := by
    intro α β u m
    induction m with
    | zero => simp [sum1]
    | succ r ihr =>
      rw [sum1, sum1, ihr]
      have hc : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [hc]; grind
  refine ⟨⟨by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind⟩, ?_⟩
  have h1 := hsum_lin 2 (sum1 x N) x N
  have h2 := hsum_lin ((N : Int) - 2) (sum1 x N) x N
  constructor
  · rw [h1]; grind
  · rw [h2]; grind
