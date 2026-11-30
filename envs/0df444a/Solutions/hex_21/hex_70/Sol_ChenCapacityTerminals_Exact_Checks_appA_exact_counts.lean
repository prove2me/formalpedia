-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Checks.appA_exact_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:43:45.530146+00:00
-- url     : https://prove2.me/submissions/66202df2-19ee-49f5-a696-0776ad4cdeb6

import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

open Finset

theorem solution :
    ∀ j ∈ range 5,
      -- d = 512, 1024, 2048, 4096, 8192 and the parameters of Proposition A.1
      let d := 512 * 2 ^ j
      let n := d ^ 2
      let k := d / 4
      let b := d - 1
      let c := 64
      let F := n - (k * b + 1 + c + 18 * d)
      let W := (range 64).sum fun i => d + (2 * i + 1)
      let A := b * W - c
      let lam := k * A
      let e := lam / (16 * d) + 1
      -- |S| = k b = (n - √n)/4, fillers ≥ 2n/3, private supporters fit, d/4 forced probes
      4 * (k * b) = n - d ∧ 2 * n ≤ 3 * F ∧ (d / 64) * (16 * d) ≤ F ∧ 16 * (d / 64) = d / 4 ∧
      -- uniqueness: proper unions pay b² W > k A, supporters pay 16 d e > λ
      lam < b ^ 2 * W ∧ lam < 16 * d * e ∧
      -- tails are light: b (d + 127) < A/32 and e ≤ A/32; the cluster mass is below 67 d
      32 * (b * (d + 127)) < A ∧ 32 * e ≤ A ∧ (c + 2) * b + c < 67 * d := by
  decide
