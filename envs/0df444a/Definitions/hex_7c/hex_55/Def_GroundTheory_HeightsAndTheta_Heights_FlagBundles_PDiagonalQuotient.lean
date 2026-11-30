-- Prove2me | Definitions.hex_7c.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PDiagonalQuotient
-- name    : GroundTheory_HeightsAndTheta_Heights_FlagBundles_PDiagonalQuotient
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:14.291623+00:00
-- url     : https://prove2.me/theorems/7c557398-9952-4f00-901c-c07815da47fa
-- title:
--   PDiagonal Quotient
-- statement:
--   Definitions and structural lemmas for PDiagonal Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PDiagonalQuotient.lean

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial LaurentPolynomial
namespace DiagonalQuotient
variable (R : Type) [CommRing R]
noncomputable def diagEval : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval fun _ => Polynomial.X
noncomputable def diagToPoly : (MvPolynomial (Fin 2) R ⧸ diagonalIdeal R) →ₐ[R] Polynomial R :=
  Ideal.Quotient.liftₐ (diagonalIdeal R) (diagEval R) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [diagEval])
noncomputable def polyToDiag : Polynomial R →ₐ[R] (MvPolynomial (Fin 2) R ⧸ diagonalIdeal R) :=
  Polynomial.aeval (Ideal.Quotient.mk (diagonalIdeal R) (X 0))
lemma mk_X_one_eq : Ideal.Quotient.mk (diagonalIdeal R) (X 1) =
    Ideal.Quotient.mk (diagonalIdeal R) (X 0) := by
  rw [Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton'.2 ⟨-1, by ring⟩
@[simp] lemma diagToPoly_mk (p : MvPolynomial (Fin 2) R) :
    diagToPoly R (Ideal.Quotient.mk _ p) = diagEval R p := rfl
@[simp] lemma diagEval_X (i : Fin 2) : diagEval R (X i) = Polynomial.X := by
  simp [diagEval]
noncomputable def diagEquiv : (MvPolynomial (Fin 2) R ⧸ diagonalIdeal R) ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom (diagToPoly R) (polyToDiag R)
    (by
      apply Polynomial.algHom_ext
      simp [polyToDiag])
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [polyToDiag]
      · simp [polyToDiag, mk_X_one_eq])
noncomputable def mixedEval : MvPolynomial (Fin 2) R →ₐ[R] LaurentPolynomial R :=
  MvPolynomial.aeval ![T 1, T (-1)]
noncomputable def mixedToLaurent :
    (MvPolynomial (Fin 2) R ⧸ mixedDiagonalIdeal R) →ₐ[R] LaurentPolynomial R :=
  Ideal.Quotient.liftₐ (mixedDiagonalIdeal R) (mixedEval R) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have : (T 1 : LaurentPolynomial R) * T (-1) = 1 := by rw [← T_add]; simp
    simp [mixedEval, this])
noncomputable def mixedUnit : (MvPolynomial (Fin 2) R ⧸ mixedDiagonalIdeal R)ˣ where
  val := Ideal.Quotient.mk _ (X 0)
  inv := Ideal.Quotient.mk _ (X 1)
  val_inv := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (mixedDiagonalIdeal R)), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton'.2 ⟨-1, by ring⟩
  inv_val := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (mixedDiagonalIdeal R)), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton'.2 ⟨-1, by ring⟩
@[simp] lemma mixedToLaurent_mk (p : MvPolynomial (Fin 2) R) :
    mixedToLaurent R (Ideal.Quotient.mk _ p) = mixedEval R p := rfl
@[simp] lemma mixedEval_X_zero : mixedEval R (X 0) = T 1 := by simp [mixedEval]
@[simp] lemma mixedEval_X_one : mixedEval R (X 1) = T (-1) := by simp [mixedEval]
@[simp] lemma mixedUnit_val : ((mixedUnit R : (MvPolynomial (Fin 2) R ⧸ mixedDiagonalIdeal R)ˣ) :
    MvPolynomial (Fin 2) R ⧸ mixedDiagonalIdeal R) = Ideal.Quotient.mk _ (X 0) := rfl
@[simp] lemma mixedUnit_inv_val : (((mixedUnit R)⁻¹ : (MvPolynomial (Fin 2) R ⧸ mixedDiagonalIdeal R)ˣ) :
    MvPolynomial (Fin 2) R ⧸ mixedDiagonalIdeal R) = Ideal.Quotient.mk _ (X 1) := rfl
noncomputable def laurentToMixed :
    LaurentPolynomial R →ₐ[R] (MvPolynomial (Fin 2) R ⧸ mixedDiagonalIdeal R) :=
  { LaurentPolynomial.eval₂ (algebraMap R _) (mixedUnit R) with
    commutes' := fun r => by
      show LaurentPolynomial.eval₂ _ _ (algebraMap R (LaurentPolynomial R) r) = _
      rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.eval₂_C] }
@[simp] lemma laurentToMixed_alt (n : ℤ) :
    laurentToMixed R (T n) = ((mixedUnit R ^ n : (MvPolynomial (Fin 2) R ⧸ mixedDiagonalIdeal R)ˣ) :
      MvPolynomial (Fin 2) R ⧸ mixedDiagonalIdeal R) :=
  LaurentPolynomial.eval₂_T _ _ n
@[simp] lemma laurentToMixed_C (a : R) :
    laurentToMixed R (LaurentPolynomial.C a) = algebraMap R _ a := by
  rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]
noncomputable def mixedEquiv :
    (MvPolynomial (Fin 2) R ⧸ mixedDiagonalIdeal R) ≃ₐ[R] LaurentPolynomial R :=
  AlgEquiv.ofAlgHom (mixedToLaurent R) (laurentToMixed R)
    (by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
      apply Polynomial.ringHom_ext
      · intro a
        simp [algebraMap_eq_toLaurent]
      · simp [algebraMap_eq_toLaurent])
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp
      · simp)
end DiagonalQuotient
end GroundTheory.Heights₂.Heights.FlagBundles


