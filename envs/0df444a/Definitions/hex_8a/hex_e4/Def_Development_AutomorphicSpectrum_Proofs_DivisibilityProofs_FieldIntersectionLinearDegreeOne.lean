-- Prove2me | Definitions.hex_8a.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:08.877778+00:00
-- url     : https://prove2.me/theorems/8ae47694-a594-5b4a-8ef1-23ca495670f4
-- title:
--   Field Intersection Linear Degree One
-- statement:
--   Definitions and structural lemmas for Field Intersection Linear Degree One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
section Forms
variable {σ : Type*} [Fintype σ] {F : Type*} [Field F]
def linForm : (σ → F) →ₗ[F] MvPolynomial σ F :=
  Fintype.linearCombination F (fun p => (X p : MvPolynomial σ F))
theorem linForm_apply (c : σ → F) : linForm c = ∑ p, c p • (X p : MvPolynomial σ F) := by
  simp [linForm, Fintype.linearCombination_apply]
def lin (U : Submodule F (σ → F)) : Ideal (MvPolynomial σ F) :=
  Ideal.span (linForm '' (U : Set (σ → F)))
theorem linForm_mem {U : Submodule F (σ → F)} {c : σ → F} (h : c ∈ U) : linForm c ∈ lin U :=
  Ideal.subset_span ⟨c, h, rfl⟩
variable [DecidableEq σ]
theorem linForm_single (p : σ) : linForm (Pi.single p (1 : F)) = (X p : MvPolynomial σ F) := by
  rw [linForm_apply, Finset.sum_eq_single p]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp
theorem eq_sum_single (c : σ → F) : c = ∑ p, c p • (Pi.single p (1 : F) : σ → F) := by
  ext q
  simp [Finset.sum_apply, Pi.single_apply]
end Forms
section Quot
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {F : Type*} [Field F]
  (U : Submodule F (σ → F))
def qb : Module.Basis (Fin (Module.finrank F ((σ → F) ⧸ U))) F ((σ → F) ⧸ U) :=
  Module.finBasis F _
def toY : MvPolynomial σ F →ₐ[F] MvPolynomial (Fin (Module.finrank F ((σ → F) ⧸ U))) F :=
  aeval fun p => linForm ((qb U).equivFun (U.mkQ (Pi.single p 1)))
theorem toY_linForm (c : σ → F) : toY U (linForm c) = linForm ((qb U).equivFun (U.mkQ c)) := by
  rw [linForm_apply c, map_sum]
  conv_rhs => rw [eq_sum_single c]
  simp only [map_sum, map_smul, toY, aeval_X]
theorem toY_kill : ∀ a ∈ lin U, toY U a = 0 := by
  intro a ha
  have : lin U ≤ RingHom.ker (toY U) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    change toY U _ = 0
    have h0 : U.mkQ c = 0 := by simpa using hc
    rw [toY_linForm, h0]
    simp
  exact this ha
def sec (t : Fin (Module.finrank F ((σ → F) ⧸ U))) : σ → F :=
  Function.surjInv (Submodule.mkQ_surjective U) (qb U t)
theorem mkQ_sec (t : Fin (Module.finrank F ((σ → F) ⧸ U))) : U.mkQ (sec U t) = qb U t :=
  Function.surjInv_eq _ _
def fromY : MvPolynomial (Fin (Module.finrank F ((σ → F) ⧸ U))) F →ₐ[F] MvPolynomial σ F ⧸ lin U :=
  aeval fun t => Ideal.Quotient.mkₐ F (lin U) (linForm (sec U t))
theorem fromY_linForm (w : Fin (Module.finrank F ((σ → F) ⧸ U)) → F) :
    fromY U (linForm w) = Ideal.Quotient.mkₐ F (lin U) (linForm (∑ t, w t • sec U t)) := by
  rw [linForm_apply w, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [map_smul, fromY, aeval_X]
def quotEquiv :
    (MvPolynomial σ F ⧸ lin U) ≃ₐ[F] MvPolynomial (Fin (Module.finrank F ((σ → F) ⧸ U))) F :=
  AlgEquiv.ofAlgHom (Ideal.Quotient.liftₐ (lin U) (toY U) (toY_kill U)) (fromY U)
    (by
      apply MvPolynomial.algHom_ext
      intro t
      rw [AlgHom.comp_apply, fromY, aeval_X, AlgHom.id_apply]
      change toY U (linForm (sec U t)) = X t
      have h : (qb U).equivFun (qb U t) = Pi.single t 1 := by
        ext j
        simp [Module.Basis.equivFun_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [toY_linForm, mkQ_sec, h, linForm_single])
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro p
      change fromY U (toY U (X p)) = Ideal.Quotient.mk (lin U) (X p)
      rw [show toY U (X p) = linForm ((qb U).equivFun (U.mkQ (Pi.single p 1))) by simp [toY],
        fromY_linForm]
      change Ideal.Quotient.mk (lin U) _ = _
      rw [Ideal.Quotient.eq, ← linForm_single (F := F) p, ← map_sub]
      refine linForm_mem ((Submodule.Quotient.eq U).1 ?_)
      change U.mkQ _ = U.mkQ _
      rw [map_sum]
      simp only [map_smul, mkQ_sec]
      exact (qb U).sum_equivFun _)
instance lin_isPrime : (lin U).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact (quotEquiv U).toRingEquiv.toMulEquiv.isDomain
end Quot
section Block
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
end Block
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
  GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg


