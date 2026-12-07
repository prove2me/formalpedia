-- Prove2me | solution 1 for FiniteEnergyPlane.exists_det_ne_zero_of_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-07T17:56:02.55996+00:00
-- url     : https://prove2.me/submissions/406492e3-ea99-4d74-9008-5c1f712d7bc5

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas



namespace FiniteEnergyPlane

/-- From a family of vectors spanning `Fin n → K` one can pick `n` members forming a matrix with
nonzero determinant. -/
theorem exists_det_ne_zero_of_span_eq_top_aux {ι K : Type*} [Field K] {n : ℕ}
    (g : ι → Fin n → K) (hg : Submodule.span K (Set.range g) = ⊤) :
    ∃ e : Fin n → ι, (Matrix.of fun i j => g (e i) j).det ≠ 0 := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range g)
  rw [hg] at hspan
  let B := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan])
  let σ : b ≃ Fin n := B.indexEquiv (Pi.basisFun K (Fin n))
  refine ⟨fun i => (hb (σ.symm i).2).choose, ?_⟩
  have hrow : (Matrix.of fun i j => g ((hb (σ.symm i).2).choose) j).row
      = ((↑) : b → Fin n → K) ∘ σ.symm := by
    funext i
    exact (hb (σ.symm i).2).choose_spec
  have hli' : LinearIndependent K
      (Matrix.of fun i j => g ((hb (σ.symm i).2).choose) j).row := by
    rw [hrow]; exact hli.comp σ.symm σ.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hli')).ne_zero

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {ι K : Type*} [Field K] {n : ℕ}
    (g : ι → Fin n → K) (hg : Submodule.span K (Set.range g) = ⊤) :
    ∃ e : Fin n → ι, (Matrix.of fun i j => g (e i) j).det ≠ 0 :=
  exists_det_ne_zero_of_span_eq_top_aux g hg
