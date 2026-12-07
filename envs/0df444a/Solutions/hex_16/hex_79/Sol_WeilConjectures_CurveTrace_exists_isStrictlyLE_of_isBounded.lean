-- Prove2me | solution 1 for WeilConjectures.CurveTrace.exists_isStrictlyLE_of_isBounded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.044649+00:00
-- url     : https://prove2.me/submissions/a9ec6989-7ffa-4446-8a8a-0d71c68f66a5

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
set_option autoImplicit false

section

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

theorem _root_.solution {C : CochainComplex (ModuleCat R) ℤ} (hC : WeilConjectures.CurveTrace.IsBounded C) :
    ∃ d : ℤ, C.IsStrictlyLE d := by
  obtain ⟨S, hS⟩ := hC
  by_cases hne : S.Nonempty
  · refine ⟨S.max' hne, ?_⟩
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have hnot : i ∉ S := fun his ↦
      lt_irrefl i ((Finset.max'_lt_iff (H := hne)).1 hi i his)
    exact (ModuleCat.isZero_iff_subsingleton).2 (hS i hnot)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, ?_⟩
    rw [CochainComplex.isStrictlyLE_iff]
    intro i _
    exact (ModuleCat.isZero_iff_subsingleton).2 (hS i (by simp [hne]))

end WeilConjectures.CurveTrace

end

end
