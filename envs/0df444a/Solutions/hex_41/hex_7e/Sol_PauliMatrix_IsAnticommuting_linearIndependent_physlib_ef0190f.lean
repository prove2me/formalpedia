-- Prove2me | solution 1 for PauliMatrix.IsAnticommuting.linearIndependent_physlib_ef0190f
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:55:28.299135+00:00
-- url     : https://prove2.me/submissions/0124c24c-c82d-45e6-aec7-a79383fd92a6

import Definitions.hex_39.hex_d5.Def_PhyslibAlpha_Relativity_PauliMatrices_Anticommuting
import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_49.hex_02.Thm_PauliMatrix_IsAnticommuting_trace_eq_zero
import Theorems.hex_87.hex_1a.Thm_PauliMatrix_IsAnticommuting_trace_mul



/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/

/-!

# Three anticommuting matrices are the most `2 × 2` can hold

## i. Overview

A family `τ` of `2 × 2` complex matrices is anticommuting when `τ_a τ_b + τ_b τ_a = 2 δ_ab 1`:
each `τ_a` squares to `1` and two different ones anticommute. Conjugating `τ_a` by another
member reverses its sign, so every member is traceless, and the trace pairs the members with
each other and with `1` orthonormally. Together with `1` they are linearly independent in the
four dimensional space of `2 × 2` matrices, so such a family has at most three members. The
Pauli matrices `σ1, σ2, σ3` attain the bound: they are a maximal anticommuting family, one for
each axis of space.

## ii. Key results

- `IsAnticommuting` : the relation `τ_a τ_b + τ_b τ_a = 2 δ_ab 1`.
- `IsAnticommuting.trace_mul`, `IsAnticommuting.trace_eq_zero` : the trace pairing.
- `IsAnticommuting.linearIndependent` : the members together with `1` are independent.
- `IsAnticommuting.card_le_three` : an anticommuting family has at most three members.
- `isAnticommuting_pauliMatrix` : the Pauli matrices are anticommuting.
- `isGreatest_card_isAnticommuting` : the largest anticommuting family has three members.

## iii. Table of contents

- A. Anticommuting families
- B. At most three members
- C. The Pauli matrices attain the bound

## iv. References

* W. Pauli, *Zur Quantenmechanik des magnetischen Elektrons*, Z. Phys. 43 (1927) 601–623.

-/

open PauliMatrix

open Matrix

/-!

## A. Anticommuting families

-/

open PauliMatrix.IsAnticommuting

variable {ι : Type*} [DecidableEq ι] {τ : ι → Matrix (Fin 2) (Fin 2) ℂ} (hτ : IsAnticommuting τ)

include hτ

/-!

## B. At most three members

-/

theorem solution [Fintype ι] [Nontrivial ι] :
    LinearIndependent ℂ (fun o : Option ι => o.elim (1 : Matrix (Fin 2) (Fin 2) ℂ) τ) := by
  have htr (a : ι) : (τ a).trace = 0 := by
    obtain ⟨b, hb⟩ := exists_ne a
    exact hτ.trace_eq_zero hb
  let v : Option ι → Matrix (Fin 2) (Fin 2) ℂ := fun o => o.elim 1 τ
  have hpair (b x : Option ι) : (v b * v x).trace = if b = x then 2 else 0 := by
    cases b <;> cases x <;> simp [v, htr, hτ.trace_mul]
  refine Fintype.linearIndependent_iff.mpr fun c hc b => ?_
  have h := congrArg (fun M => (v b * M).trace) hc
  rw [Finset.mul_sum, trace_sum, mul_zero, trace_zero] at h
  change ∑ i, (v b * c i • v i).trace = 0 at h
  simp_rw [mul_smul_comm, trace_smul, hpair, smul_eq_mul, mul_ite, mul_zero] at h
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)] at h
  simpa using h
