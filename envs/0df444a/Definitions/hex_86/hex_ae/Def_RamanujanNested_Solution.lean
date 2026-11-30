-- Prove2me | Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
-- name    : RamanujanNested_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:08:08.126664+00:00
-- url     : https://prove2.me/theorems/86ae42e0-9391-55c9-a549-657074907393
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Flaman55 (Flaman55/RamanujanNestedRadicals; see pinned Apache-2.0 LICENSE and source headers)'s pinned Convergence and exact values of Ramanujan-type nested radicals development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable def Submission.rollUp (a : ℕ → ℝ) (T : ℝ) : ℕ → ℝ
  | 0 => T
  | (n + 1) => Real.sqrt (1 + a 1 * Submission.rollUp (fun k => a (k + 1)) T n)
@[expose] public noncomputable def Submission.truncRadical (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  Submission.rollUp a 1 N
@[expose] public noncomputable def Submission.classicalCoeff (N : ℝ) (k : ℕ) : ℝ :=
  N + (k : ℝ) - 2
@[expose] public noncomputable def Submission.rollUpN (n : ℕ) (a : ℕ → ℝ) (T : ℝ) : ℕ → ℝ
  | 0 => T
  | (k + 1) => (1 + a 1 * Submission.rollUpN n (fun j => a (j + 1)) T k) ^ (1 / (n : ℝ))
@[expose] public noncomputable def Submission.altSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, x ^ i * (-1 : ℝ) ^ (n - 1 - i)
@[expose] public noncomputable def Submission.altCoeffR (n : ℕ) (N : ℝ) (k : ℕ) : ℝ :=
  Submission.altSum n (N + (k : ℝ) - 1)
@[expose] public noncomputable def Submission.rollUpNS (n : ℕ) (a : ℕ → ℝ) (T : ℝ) : ℕ → ℝ
  | 0 => T
  | (k + 1) => ((-1 : ℝ) ^ n + a 1 * Submission.rollUpNS n (fun j => a (j + 1)) T k) ^
      (1 / (n : ℝ))
@[expose] public noncomputable def Submission.truncRadicalNS (n : ℕ) (N : ℝ) (d : ℕ) : ℝ :=
  Submission.rollUpNS n (Submission.altCoeffR n N) 1 d


