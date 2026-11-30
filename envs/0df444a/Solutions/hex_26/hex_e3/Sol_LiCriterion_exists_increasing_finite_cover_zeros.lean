-- Prove2me | solution 1 for LiCriterion.exists_increasing_finite_cover_zeros
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:05.482338+00:00
-- url     : https://prove2.me/submissions/3a4ca984-e346-4e7b-ba52-c78ac89b150e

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
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution :
    ∃ (T : ℕ → Finset NontrivialZero),
      Monotone T ∧ (⋃ n, (T n : Set NontrivialZero)) = Set.univ := by
  classical
  -- NontrivialZero is countable, so we can enumerate it
  have : Countable NontrivialZero := inferInstance
  -- Use the fact that countable types can be put in bijection with a subset of ℕ
  -- This gives us a way to build increasing finite approximations
  by_cases h : Nonempty NontrivialZero
  · -- If nonempty, enumerate the countable set and take finite prefixes
    have := h
    -- Get a default element
    obtain ⟨default⟩ := h
    -- The type NontrivialZero is countable
    have : Countable NontrivialZero := inferInstance
    -- The set of all NontrivialZero (Set.univ) is countable
    let s_countable : (Set.univ : Set NontrivialZero).Countable := Set.to_countable _
    -- Enumerate the set
    let enum := Set.enumerateCountable s_countable default
    -- Define T n as the image of the first n natural numbers under the enumeration
    use fun n => Finset.image (fun k => enum k) (Finset.range n)
    constructor
    · -- Monotonicity: T n ⊆ T m when n ≤ m
      intro n m hnm
      apply Finset.image_subset_image
      exact Finset.range_mono hnm
    · -- Union equals univ
      ext x
      simp only [Set.mem_iUnion, Finset.coe_image, Finset.coe_range, Set.mem_univ, iff_true]
      -- x is in the range of the enumeration since enum covers all of Set.univ
      have : x ∈ Set.range enum := by
        have subset := Set.subset_range_enumerate s_countable default
        exact subset (Set.mem_univ x)
      obtain ⟨k, hk⟩ := this
      use k + 1
      simp only [Set.mem_image]
      exact ⟨k, Nat.lt_succ_self k, hk⟩
  · -- If empty, use empty finsets
    use fun _ => ∅
    constructor
    · intro n m _
      exact Finset.empty_subset _
    · -- Show that the union of empty sets equals Set.univ when NontrivialZero is empty
      simp only [Finset.coe_empty, Set.iUnion_empty]
      -- Set.univ is empty when the type is empty
      rw [not_nonempty_iff] at h
      simp [Set.eq_empty_of_isEmpty]
end LiCriterion
