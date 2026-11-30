-- Prove2me | solution 1 for OlevskiiGram.activeEndpointWithNewActiveConstraint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:03:58.765562+00:00
-- url     : https://prove2.me/submissions/dfb69109-933a-4f63-b8e8-6fef7f1162a5

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Theorems.hex_73.hex_02.Thm_OlevskiiGram_activeConstraint_stays_active_along_annihilating_direction
import Theorems.hex_7f.hex_ba.Thm_OlevskiiGram_exists_constraint_not_annihilated_of_span
import Theorems.hex_6c.hex_8d.Thm_OlevskiiGram_endpointTimeBound_pos
import Theorems.hex_61.hex_dc.Thm_OlevskiiGram_abs_add_mul_le_one_of_le_endpointTimeBound
import Theorems.hex_0d.hex_76.Thm_OlevskiiGram_abs_add_endpointTimeBound_mul_eq_one

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (x₀ : n → ℝ) :
    activeConstraintSpan a x₀ ≠ ⊤ →
    (h : n → ℝ) →
    h ≠ 0 →
    (∀ j, |realDot x₀ (a j)| = 1 → realDot h (a j) = 0) →
    (δ : ℝ) →
    0 < δ →
    (∀ t : ℝ, |t| ≤ δ → x₀ + t • h ∈ constraintPolytope a) →
    ∃ (xPlus xMinus : n → ℝ) (c d : ℝ) (jNew : ι),
      xPlus ∈ constraintPolytope a ∧
      xMinus ∈ constraintPolytope a ∧
      0 < c ∧
      0 < d ∧
      c + d = 1 ∧
      x₀ = c • xPlus + d • xMinus ∧
      (∀ j, |realDot x₀ (a j)| = 1 → |realDot xPlus (a j)| = 1) ∧
      |realDot x₀ (a jNew)| ≠ 1 ∧
      |realDot xPlus (a jNew)| = 1 := by
  classical
  intro hproper h hhne hhortho δ hδpos hlocal
  have hx₀ : x₀ ∈ constraintPolytope a := by
    simpa using hlocal 0 (by simpa using le_of_lt hδpos)
  let activeDerivativeSet : Finset ι :=
    (Finset.univ : Finset ι).filter fun j => realDot h (a j) ≠ 0
  have hactiveDerivativeSet_nonempty : activeDerivativeSet.Nonempty := by
    rcases exists_constraint_not_annihilated_of_span a hspan hhne with ⟨j, hj⟩
    exact ⟨j, by simp [activeDerivativeSet, hj]⟩
  let u : ι → ℝ := fun j => realDot x₀ (a j)
  let v : ι → ℝ := fun j => realDot h (a j)
  let scalarBound : ι → ℝ := fun j => endpointTimeBound (u j) (v j)
  rcases Finset.exists_min_image activeDerivativeSet scalarBound
      hactiveDerivativeSet_nonempty with
    ⟨jNew, hjNew_mem, hjNew_min⟩
  have hjNew_v_ne : v jNew ≠ 0 := by
    simpa [activeDerivativeSet, v] using hjNew_mem
  have inactive_of_mem_activeDerivativeSet :
      ∀ {j : ι}, j ∈ activeDerivativeSet → |realDot x₀ (a j)| ≠ 1 := by
    intro j hjmem hjactive
    have hvne : realDot h (a j) ≠ 0 := by
      simpa [activeDerivativeSet] using hjmem
    exact hvne (hhortho j hjactive)
  have hjNew_inactive : |realDot x₀ (a jNew)| ≠ 1 :=
    inactive_of_mem_activeDerivativeSet hjNew_mem
  have strict_of_mem_activeDerivativeSet :
      ∀ {j : ι}, j ∈ activeDerivativeSet → |u j| < 1 := by
    intro j hjmem
    exact lt_of_le_of_ne (by simpa [u] using hx₀ j)
      (by simpa [u] using inactive_of_mem_activeDerivativeSet hjmem)
  let τ : ℝ := scalarBound jNew
  have hτpos : 0 < τ := by
    exact endpointTimeBound_pos
      (strict_of_mem_activeDerivativeSet hjNew_mem) hjNew_v_ne
  let σ : ℝ := δ / 2
  have hσpos : 0 < σ := by
    positivity
  let xPlus : n → ℝ := x₀ + τ • h
  let xMinus : n → ℝ := x₀ + (-σ) • h
  have hxPlus : xPlus ∈ constraintPolytope a := by
    intro j
    by_cases hvj : v j = 0
    · have hdot : realDot xPlus (a j) = realDot x₀ (a j) := by
        simp [xPlus, v, realDot_add, realDot_smul, hvj]
      simpa [hdot] using hx₀ j
    · have hjmem : j ∈ activeDerivativeSet := by
        simp [activeDerivativeSet, v, hvj]
      have hτle : τ ≤ scalarBound j := hjNew_min j hjmem
      have huj : |u j| ≤ 1 := by
        simpa [u] using hx₀ j
      have hscalar :
          |u j + τ * v j| ≤ 1 :=
        abs_add_mul_le_one_of_le_endpointTimeBound huj hτpos.le hτle
      have hdot :
          realDot xPlus (a j) = u j + τ * v j := by
        simp [xPlus, u, v, realDot_add, realDot_smul]
      simpa [hdot] using hscalar
  have hσ_le : |-σ| ≤ δ := by
    have hσnonneg : 0 ≤ σ := le_of_lt hσpos
    rw [abs_of_nonpos (neg_nonpos.mpr hσnonneg)]
    dsimp [σ]
    linarith
  have hxMinus : xMinus ∈ constraintPolytope a := by
    simpa [xMinus, σ] using hlocal (-σ) hσ_le
  let c : ℝ := σ / (τ + σ)
  let d : ℝ := τ / (τ + σ)
  have hsumpos : 0 < τ + σ := add_pos hτpos hσpos
  have hcpos : 0 < c := div_pos hσpos hsumpos
  have hdpos : 0 < d := div_pos hτpos hsumpos
  have hcd : c + d = 1 := by
    change σ / (τ + σ) + τ / (τ + σ) = 1
    field_simp [ne_of_gt hsumpos]
    ring
  have hcomb : x₀ = c • xPlus + d • xMinus := by
    ext i
    change x₀ i =
      σ / (τ + σ) * (x₀ i + τ * h i) +
        τ / (τ + σ) * (x₀ i + -σ * h i)
    field_simp [ne_of_gt hsumpos]
    ring
  have hold : ∀ j, |realDot x₀ (a j)| = 1 → |realDot xPlus (a j)| = 1 := by
    intro j hj
    simpa [xPlus] using
      activeConstraint_stays_active_along_annihilating_direction a x₀ h hhortho hj τ
  have hjNew_active : |realDot xPlus (a jNew)| = 1 := by
    have hdot :
        realDot xPlus (a jNew) = u jNew + τ * v jNew := by
      simp [xPlus, u, v, realDot_add, realDot_smul]
    simpa [hdot, τ, scalarBound] using
      abs_add_endpointTimeBound_mul_eq_one hjNew_v_ne
  exact ⟨xPlus, xMinus, c, d, jNew, hxPlus, hxMinus, hcpos, hdpos, hcd,
    hcomb, hold, hjNew_inactive, hjNew_active⟩
end OlevskiiGram
