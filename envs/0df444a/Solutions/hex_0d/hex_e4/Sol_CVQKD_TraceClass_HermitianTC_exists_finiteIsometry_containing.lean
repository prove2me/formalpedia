-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.exists_finiteIsometry_containing
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:55.513581+00:00
-- url     : https://prove2.me/submissions/287e6ef6-6a41-41db-b37a-9d4b536fb2e3

import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section

/-! The Hermitian trace norm is exactly the supremum of the ordinary matrix
trace norms of all finite orthonormal compressions. The ambient Hilbert space
is arbitrary and complete; no finite-dimensional or separability assumption is
made. The proof uses finite square-root-column approximation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
omit [CompleteSpace H]

theorem solution (s : Finset H) :
    ∃ (m : ℕ) (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H),
      ∀ x ∈ s, ∃ y, J y = x := by
  classical
  let V := Submodule.span ℂ (s : Set H)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ s.finite_toSet
  let b := stdOrthonormalBasis ℂ V
  let J := V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨Module.finrank ℂ V, J, ?_⟩
  intro x hx
  let v : V := ⟨x, Submodule.subset_span hx⟩
  refine ⟨b.repr v, ?_⟩
  change (b.repr.symm (b.repr v) : H) = x
  rw [b.repr.symm_apply_apply]
