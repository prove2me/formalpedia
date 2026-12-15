-- Prove2me | solution 1 for Young.Hybrid.youngBound_youngNorm
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:26.501431+00:00
-- url     : https://prove2.me/submissions/e58c94df-748a-42ca-94f2-d1967b56d50a

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The norm `Δ(Q, k, T, N)` as a number

`youngNorm Θ Q k T N` is the least `D ≥ 0` with `YoungBound Θ Q k T N D`. It exists for
`Q, T, N ≥ 1`, `k ≥ 1` by the trivial bound, and is attained (`youngBound_youngNorm`). The
monotonicity lemmas of Young's Section 2 compare `Δ` with itself, so they need it as a number.
-/

open Finset

namespace Young.Hybrid

variable {Θ : ThetaSel} {Q T N D D' : ℝ} {k : ℕ}

















end Young.Hybrid



open Finset
open Young
open Young.Hybrid
variable {Θ : ThetaSel} {Q T N D D' : ℝ} {k : ℕ}

theorem solution (h : ∃ D, 0 ≤ D ∧ YoungBound Θ Q k T N D) :
    YoungBound Θ Q k T N (youngNorm Θ Q k T N) := by
  intro α
  set S := ∑ p ∈ pairs N, ‖α p‖ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : youngNorm Θ Q k T N < youngNorm Θ Q k T N + ε / (S + 1) := by
    have : 0 < ε / (S + 1) := by positivity
    linarith
  obtain ⟨D, ⟨hD0, hD⟩, hDlt⟩ := exists_lt_of_csInf_lt (s := {D | 0 ≤ D ∧ YoungBound Θ Q k T N D}) h hlt
  calc youngSum Θ Q k T N α ≤ D * S := hD α
    _ ≤ (youngNorm Θ Q k T N + ε / (S + 1)) * S := mul_le_mul_of_nonneg_right hDlt.le hS
    _ = youngNorm Θ Q k T N * S + ε * (S / (S + 1)) := by field_simp
    _ < youngNorm Θ Q k T N * S + ε := by
        have : S / (S + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith
