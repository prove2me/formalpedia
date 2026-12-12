-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.all_d_sphere_inversion_distance_and_cross_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:15:01.271937+00:00
-- url     : https://prove2.me/submissions/1f1f04e4-3d87-4254-a01b-a9ec39b1a6bd

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution
    (x y : Nat → Int) (R : Int) (d : Nat) :
    let nx := sum1 (fun i => x i ^ 2) d;
    let ny := sum1 (fun i => y i ^ 2) d;
    sum1 (fun i => (R ^ 2 * ny * x i - R ^ 2 * nx * y i) ^ 2) d
      = R ^ 4 * nx * ny * sum1 (fun i => (x i - y i) ^ 2) d := by
  dsimp only
  have hexp : ∀ (A B : Int) (m : Nat),
      sum1 (fun i => (A * x i - B * y i) ^ 2) m
        = A ^ 2 * sum1 (fun i => x i ^ 2) m - 2 * A * B * sum1 (fun i => x i * y i) m
          + B ^ 2 * sum1 (fun i => y i ^ 2) m := by
    intro A B m
    induction m with
    | zero => simp [sum1]
    | succ r ihr => rw [sum1, sum1, sum1, sum1, ihr]; grind
  have h1 := hexp (R ^ 2 * sum1 (fun i => y i ^ 2) d) (R ^ 2 * sum1 (fun i => x i ^ 2) d) d
  have h2 := hexp 1 1 d
  have h2' : sum1 (fun i => (x i - y i) ^ 2) d
      = sum1 (fun i => x i ^ 2) d - 2 * sum1 (fun i => x i * y i) d + sum1 (fun i => y i ^ 2) d := by
    have hcongr : ∀ m : Nat, sum1 (fun i => (1 * x i - 1 * y i) ^ 2) m = sum1 (fun i => (x i - y i) ^ 2) m := by
      intro m
      induction m with
      | zero => rfl
      | succ r ihr => rw [sum1, sum1, ihr]; grind
    rw [← hcongr d, h2]; grind
  rw [h1, h2']; grind
