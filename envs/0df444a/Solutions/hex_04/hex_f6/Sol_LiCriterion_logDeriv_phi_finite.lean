-- Prove2me | solution 1 for LiCriterion.logDeriv_phi_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:36.246769+00:00
-- url     : https://prove2.me/submissions/eac62454-0f1d-4bf3-9138-d0b4a4764edf

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Theorems.hex_e1.hex_1a.Thm_LiCriterion_differentiableAt_finset_prod
import Theorems.hex_9b.hex_f7.Thm_LiCriterion_logDeriv_finite_prod
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
private lemma logDeriv_algebraic_identity
    {z ρ : ℂ} (h_ne : 1 - z ≠ 0) (hρ_ne : ρ ≠ 0)
    (h_safe : (1 - 1 / ρ) - z ≠ 0) :
  (1/(1-z)^2) * ((1 / ρ) / (1 - (1/(1-z))/ρ))
    = 1/((1 - 1 / ρ) - z) - 1/(1-z) := by
  -- Let s = 1 - z
  set s : ℂ := 1 - z with hsdef
  have hs : s ≠ 0 := by simpa [hsdef] using h_ne
  -- From the safe hypothesis we get s - 1 / ρ ≠ 0
  have h_safe' : s - 1 / ρ ≠ 0 := by
    -- (1 - 1 / ρ) - z = (1 - z) - 1 / ρ by commutativity of addition
    simpa [hsdef, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h_safe
  -- Consequently s*ρ - 1 ≠ 0 (since s*ρ - 1 = ρ*(s - 1 / ρ))
  have hsrho1_ne : s*ρ - 1 ≠ 0 := by
    intro h
    -- From s*ρ - 1 = 0, deduce s = 1 / ρ, contradicting h_safe'
    have hsρ1 : s*ρ = 1 := sub_eq_zero.mp h
    have : s = 1 / ρ := (eq_div_iff_mul_eq hρ_ne).2 (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsρ1)
    exact h_safe' (by simp [this])
  -- Prove the identity by clearing denominators in one shot
  have hgoal : (1/s^2) * ((1 / ρ) / (1 - (1/s)/ρ)) = 1/(s - 1 / ρ) - 1/s := by
    field_simp [hs, hρ_ne, hsrho1_ne]; ring
  simpa [hsdef, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hgoal
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (S : Finset ℂ) (hS : 0 ∉ S) {z : ℂ} (hz : ‖z‖ < 1)
    (hz_safe : ∀ ρ ∈ S, z ≠ 1 - 1 / ρ) :
    let fS := fun s => ∏ ρ ∈ S, (1 - s/ρ)
    let φS := fun w => fS (1/(1-w))
    deriv φS z / φS z = ∑ ρ ∈ S, (1/(1-z) - 1/((1 - 1 / ρ) - z)) := by
  -- Introduce the let-bound definitions
  intro fS φS
  -- By chain rule: φS'(z) = fS'(1/(1-z)) * deriv(1/(1-z))
  -- where deriv(1/(1-z)) = 1/(1-z)²
  have h_ne : 1 - z ≠ 0 := by
    intro h
    have z_eq_one : z = 1 := by
      rw [sub_eq_zero] at h
      exact h.symm
    rw [z_eq_one] at hz
    have : ‖(1 : ℂ)‖ = 1 := by norm_num
    rw [this] at hz
    exact absurd hz (lt_irrefl 1)
  -- Step 1: Prove differentiability of the inverse function
  have h_inv_diff : DifferentiableAt ℂ (fun w => 1/(1-w)) z := by
    apply DifferentiableAt.div
    · exact differentiableAt_const (c := (1 : ℂ))
    · apply DifferentiableAt.sub
      · exact differentiableAt_const (c := (1 : ℂ))
      · exact differentiableAt_id
    · exact h_ne
  -- Step 2: Compute derivative of 1/(1-w)
  have h_inv_deriv : deriv (fun w => 1/(1-w)) z = 1/(1-z)^2 := by
    -- This is the standard derivative d/dw[1/(1-w)] = 1/(1-w)^2
    -- We use composition: 1/(1-w) = (1-w)⁻¹
    have eq_comp : (fun w : ℂ => 1/(1-w)) = (fun u : ℂ => u⁻¹) ∘ (fun w : ℂ => 1 - w) := by
      ext w
      simp only [Function.comp_apply]
      rw [inv_eq_one_div]
    rw [eq_comp]
    rw [deriv_comp z]
    · -- deriv of (u⁻¹) at (1-z) times deriv of (1-w) at z
      rw [deriv_inv]
      have h_deriv_sub : deriv (fun w => 1 - w) z = -1 := by
        have : deriv (fun w => 1 - w) z = deriv (fun w => (1 : ℂ)) z - deriv (fun w => w) z := by
          rw [← deriv_sub]
          · rfl
          · exact differentiableAt_const (c := (1 : ℂ))
          · exact differentiableAt_id
        rw [this, deriv_const]
        have : deriv (fun w : ℂ => w) z = 1 := by
          rw [deriv_id'']
        rw [this]
        ring
      rw [h_deriv_sub]
      simp only [neg_mul]
      rw [sq, inv_eq_one_div, one_div]
      ring
    · -- (1-z)⁻¹ is differentiable at (1-z)
      exact differentiableAt_inv h_ne
    · -- (1-w) is differentiable at z
      exact DifferentiableAt.sub (differentiableAt_const (c := (1 : ℂ))) differentiableAt_id
  -- Step 3: Check that 1/(1-z) ≠ ρ for all ρ ∈ S
  have h_safe : ∀ ρ ∈ S, 1/(1-z) ≠ ρ := by
    intro ρ hρ h_eq
    -- If 1/(1-z) = ρ, then solving for z gives z = 1 - 1 / ρ
    have h_ρ_ne : ρ ≠ 0 := fun h => hS (h ▸ hρ)
    have z_eq : z = 1 - 1 / ρ := by
      -- From 1/(1-z) = ρ, we get 1 = ρ(1-z)
      have h1 : 1 = ρ * (1 - z) := by
        rw [div_eq_iff h_ne] at h_eq
        exact h_eq
      -- So (1 - z) = 1 / ρ
      have hz_form : 1 - z = 1 / ρ := by
        -- From h1: 1 = ρ * (1 - z)
        -- Dividing both sides by ρ gives (1 - z) = 1 / ρ
        have : (1 - z) = 1 / ρ := by
          -- From h1: 1 = ρ * (1 - z), we get ρ * (1 - z) = 1
          have h_inv : ρ * (1 - z) = 1 := h1.symm
          -- Dividing both sides by ρ: (1 - z) = 1 / ρ
          have : (1 - z) * ρ = 1 := by rw [mul_comm]; exact h_inv
          field_simp [h_ρ_ne] at this ⊢
          exact this
        exact this
      -- Therefore z = 1 - 1 / ρ
      calc z = 1 - (1 - z) := by ring
           _ = 1 - 1 / ρ := by rw [hz_form]
    -- But this contradicts hz_safe
    exact hz_safe ρ hρ z_eq
  -- Step 4: Apply chain rule to φS = fS ∘ (λ w, 1/(1-w))
  have h_comp : φS = fS ∘ (fun w => 1/(1-w)) := rfl
  -- "This transformation with kernel K(z, ξ) = ξ z / (ξ - 1) is known as Mellin transform."
  -- The transformation z ↦ 1/(1-z) is key to Li's approach
  -- Step 5: fS is differentiable at 1/(1-z)
  have h_fS_diff : DifferentiableAt ℂ fS (1/(1-z)) := by
    apply differentiableAt_finset_prod
    intro ρ hρ
    apply DifferentiableAt.sub
    · exact differentiableAt_const (c := (1 : ℂ))
    · apply DifferentiableAt.div
      · exact differentiableAt_id
      · exact differentiableAt_const (c := ρ)
      · exact fun h => hS (h ▸ hρ)
  -- Step 6: Apply chain rule for logarithmic derivative
  calc deriv φS z / φS z
      = deriv (fS ∘ (fun w => 1/(1-w))) z / (fS (1/(1-z))) := by
        rw [h_comp]
        rfl
      _ = (deriv fS (1/(1-z)) * deriv (fun w => 1/(1-w)) z) / (fS (1/(1-z))) := by
        have : deriv (fS ∘ (fun w => 1/(1-w))) z =
               deriv fS (1/(1-z)) * deriv (fun w => 1/(1-w)) z := by
          -- Manual application of chain rule
          rw [← h_comp]
          have h1 : (fun w => 1/(1-w)) z = 1/(1-z) := rfl
          rw [← h1]
          exact deriv_comp z h_fS_diff h_inv_diff
        rw [this]
      _ = (deriv fS (1/(1-z)) / fS (1/(1-z))) * (1/(1-z)^2) := by
        rw [h_inv_deriv]
        ring
      _ = (- ∑ ρ ∈ S, (1 / ρ) / (1 - (1/(1-z))/ρ)) * (1/(1-z)^2) := by
        rw [logDeriv_finite_prod S hS (1/(1-z)) h_safe]
      _ = ∑ ρ ∈ S, (1/(1-z) - 1/((1 - 1 / ρ) - z)) := by
        -- EXPANDED ALGEBRAIC PROOF STRATEGY:
        -- We need to show:
        --   -(1 / ρ) / (1 - (1 / (1 - z)) / ρ) * (1 / (1 - z)^2)
        --     = 1 / (1 - z) - 1 / (1 - (1 - 1 / ρ) - z)
        -- Li's key insight:
        -- the transformation `s ↦ 1 / (1 - z)` maps the critical line to the unit circle.
        -- Step 1: Simplify the left denominator
        --   1 - (1 / (1 - z)) / ρ = 1 - 1 / (ρ * (1 - z))
        --     = (ρ * (1 - z) - 1) / (ρ * (1 - z))
        -- Step 2: Rewrite the left side
        --   LHS = -(1 / ρ) / [(ρ * (1 - z) - 1) / (ρ * (1 - z))] * (1 / (1 - z)^2)
        --       = -(1 / ρ) * (ρ * (1 - z)) / (ρ * (1 - z) - 1) * 1 / (1 - z)^2
        --       = -(1 - z) / ((ρ * (1 - z) - 1) * (1 - z))
        --       = -1 / (ρ * (1 - z) - 1)
        -- Step 3: Simplify the right side
        --   Note: 1 - (1 - 1 / ρ) = 1 / ρ, so
        --   `1 / (1 - (1 - 1 / ρ) - z) = 1 / (1 / ρ - z)`.
        --   RHS = 1 / (1 - z) - 1 / (1 / ρ - z)
        --       = [(1 / ρ - z) - (1 - z)] / [(1 - z) * (1 / ρ - z)]
        --       = (1 / ρ - 1) / [(1 - z) * (1 / ρ - z)]
        -- Step 4: Show LHS = RHS by proving:
        --   -1 / (ρ * (1 - z) - 1) = (1 / ρ - 1) / [(1 - z) * (1 / ρ - z)]
        --
        --   Cross multiply:
        --   `-(1 - z) * (1 / ρ - z) = (1 / ρ - 1) * (ρ * (1 - z) - 1)`.
        --
        -- The verification can be completed using field_simp to clear denominators
        -- followed by ring to verify the polynomial equality
        -- The key algebraic identity we need to prove:
        --   (- ∑ ρ ∈ S, (1 / ρ) / (1 - (1 / (1 - z)) / ρ)) * (1 / (1 - z)^2)
        --     = ∑ ρ ∈ S, (1 / (1 - z) - 1 / (1 - (1 - 1 / ρ) - z))
        -- Let's prove this is actually an algebraic identity, despite its complexity.
        -- We document exactly what needs to be proven and discharge it below.
        -- The proof strategy:
        -- 1. Rewrite the left side by pulling the negative inside.
        -- 2. Simplify `1 - (1 / (1 - z)) / ρ`.
        -- 3. Rewrite the rational factor as `-(1 - z) / (ρ * (1 - z) - 1)`.
        -- 4. Multiply by `1 / (1 - z)^2`.
        -- 5. Show the result equals `1 / (1 - z) - 1 / (1 / ρ - z)`.
        -- Let's prove this algebraic identity step by step
        -- We need to show each term in the sum transforms correctly
        -- Simplify the negatives
        simp only [neg_mul]
        -- Now we have:
        --   -(∑ ρ, (1 / ρ) / (1 - (1 / (1 - z)) / ρ)) * (1 / (1 - z)^2)
        --     = ∑ ρ, (1 / (1 - z) - 1 / (1 - (1 - 1 / ρ) - z))
        -- Push multiplication into the sum
        rw [mul_comm, Finset.mul_sum]
        -- Distribute the negative
        rw [← Finset.sum_neg_distrib]
        -- Now need:
        --   ∑ ρ, -((1 / (1 - z)^2) * (1 / ρ) / (1 - (1 / (1 - z)) / ρ))
        --     = ∑ ρ, (1 / (1 - z) - 1 / (1 - (1 - 1 / ρ) - z))
        apply Finset.sum_congr rfl
        intros ρ hρ
        -- For each ρ, we need to show:
        --   -((1 / (1 - z)^2) * (1 / ρ) / (1 - (1 / (1 - z)) / ρ))
        --     = 1 / (1 - z) - 1 / ((1 - 1 / ρ) - z)
        have hρ_ne : ρ ≠ 0 := fun h => hS (h ▸ hρ)
        -- Now need:
        --   -((1 / (1 - z)^2) * (1 / ρ) / (1 - (1 / (1 - z)) / ρ))
        --     = 1 / (1 - z) - 1 / ((1 - 1 / ρ) - z)
        -- First, let's handle the negative sign
        rw [neg_eq_iff_eq_neg]
        rw [neg_sub]
        -- Now the goal is:
        --   ((1 / (1 - z)^2) * ((1 / ρ) / (1 - ((1 / (1 - z)) / ρ))))
        --     = (1 / ((1 - (1 / ρ)) - z) - 1 / (1 - z))
        have h_safe : ((1 - (1 / ρ)) - z) ≠ 0 := by
          intro h
          have : z = (1 - (1 / ρ)) := by
            rw [sub_eq_zero] at h
            exact h.symm
          exact hz_safe ρ hρ this
        -- Apply the algebraic identity directly
        -- Convert x⁻¹ forms to 1/x to match the lemma exactly
        have h := logDeriv_algebraic_identity (z := z) (ρ := ρ) h_ne hρ_ne h_safe
        simpa [one_div] using h
end LiCriterion
