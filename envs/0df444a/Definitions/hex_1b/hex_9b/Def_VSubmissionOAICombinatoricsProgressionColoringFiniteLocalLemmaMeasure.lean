-- Prove2me | Definitions.hex_1b.hex_9b.Def_VSubmissionOAICombinatoricsProgressionColoringFiniteLocalLemmaMeasure
-- name    : VSubmissionOAICombinatoricsProgressionColoringFiniteLocalLemmaMeasure
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T07:51:15.615652+00:00
-- url     : https://prove2.me/theorems/1b9b9a56-3a8b-571c-b76b-bf40d1e3de2e
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.FiniteLocalLemmaMeasure
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.FiniteLocalLemmaMeasure` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib

namespace OAI

open scoped BigOperators

universe uOmega

namespace QuantitativeVanDerWaerden.FiniteLocalLemma

/-- A probability on the finite sample space `Ω`, with the event identities
needed by the finite local lemma. -/
structure Probability (Ω : Type uOmega) [Fintype Ω] [DecidableEq Ω] where
  mass : Finset Ω → ℝ
  nonneg : ∀ A, 0 ≤ mass A
  univ : mass Finset.univ = 1
  mono : ∀ {A B}, A ⊆ B → mass A ≤ mass B
  split : ∀ A B, mass (A \ B) + mass (A ∩ B) = mass A

namespace Probability

variable {Ω : Type uOmega} [Fintype Ω] [DecidableEq Ω]

@[simp]
theorem mass_empty (P : Probability Ω) : P.mass ∅ = 0 := by
  have h : P.mass ∅ + P.mass ∅ = P.mass ∅ := by
    simpa using P.split ∅ ∅
  exact add_left_cancel (h.trans (add_zero _).symm)

/-- The probability whose mass at each point is its prescribed weight. -/
noncomputable def ofWeights (weight : Ω → ℝ)
    (weight_nonneg : ∀ ω, 0 ≤ weight ω)
    (weight_sum : ∑ ω, weight ω = 1) : Probability Ω where
  mass A := ∑ ω ∈ A, weight ω
  nonneg A := Finset.sum_nonneg fun ω _ => weight_nonneg ω
  univ := weight_sum
  mono := by
    intro A B hAB
    exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun ω _ _ => weight_nonneg ω
  split A B := by
    exact (add_comm _ _).trans (Finset.sum_inter_add_sum_sdiff A B weight)

@[simp]
theorem ofWeights_mass (weight : Ω → ℝ)
    (weight_nonneg : ∀ ω, 0 ≤ weight ω)
    (weight_sum : ∑ ω, weight ω = 1) (A : Finset Ω) :
    (ofWeights weight weight_nonneg weight_sum).mass A = ∑ ω ∈ A, weight ω := rfl

end Probability

end QuantitativeVanDerWaerden.FiniteLocalLemma

end OAI


