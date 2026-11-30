-- Prove2me | Definitions.hex_00.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointObjectsTransportAlongConjugationOverFractio
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointObjectsTransportAlongConjugationOverFractio
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:59:35.44281+00:00
-- url     : https://prove2.me/theorems/00ccf199-50d4-4aa4-8df8-3a978b44bf1c
-- title:
--   Point Objects Transport Along Conjugation Over Fractio
-- statement:
--   Definitions and structural lemmas for Point Objects Transport Along Conjugation Over Fractio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_df.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
noncomputable section
namespace GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field
section General
variable {A K : Type} [CommRing A] [CommRing K] {n : ℕ}
def Cj (f : A →+* K) (P : GL (Fin n) K) (a a' : Matrix (Fin n) (Fin n) A) : Prop :=
  (P : Matrix (Fin n) (Fin n) K) * a.map f = a'.map f * (P : Matrix (Fin n) (Fin n) K)
variable {f : A →+* K} {P : GL (Fin n) K} {a a' b b' : Matrix (Fin n) (Fin n) A}
theorem Cj.eq_conj (h : Cj f P a a') :
    a'.map f = (P : Matrix (Fin n) (Fin n) K) * a.map f * ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  rw [show (P : Matrix (Fin n) (Fin n) K) * a.map f = _ from h, mul_assoc, Units.mul_inv, mul_one]
theorem Cj.inv_mul (h : Cj f P a a') :
    ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * a'.map f =
      a.map f * ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  rw [h.eq_conj, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
theorem Cj.det (hf : Function.Injective f) (h : Cj f P a a') : a'.det = a.det := by
  apply hf
  rw [RingHom.map_det, RingHom.map_det]
  have h1 := congrArg Matrix.det h
  unfold Cj at h
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at h1
  exact ((Matrix.isUnits_det_units P).mul_left_injective h1).symm
def glEquiv (P : GL (Fin n) K) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin (P : Matrix (Fin n) (Fin n) K))
    (Matrix.mulVecLin ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (by rw [← Matrix.mulVecLin_mul, Units.mul_inv, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one])
variable {r t : ℕ}
def Act (f : A →+* K) (e : (Fin n → K) ≃ₗ[K] ((Fin r → K) × (Fin t → K))) (M : Matrix (Fin n) (Fin n) A)
    (B : Matrix (Fin r) (Fin r) A) (d : Fin t → A) : Prop :=
  ∀ u, e ((M.map f).mulVec u) = ((B.map f).mulVec (e u).1, fun c => f (d c) * (e u).2 c)
def newE (P : GL (Fin n) K) (Q : GL (Fin r) K) (e : (Fin n → K) ≃ₗ[K] ((Fin r → K) × (Fin t → K))) :
    (Fin n → K) ≃ₗ[K] ((Fin r → K) × (Fin t → K)) :=
  ((glEquiv P⁻¹).trans e).trans ((glEquiv Q).prodCongr (LinearEquiv.refl K _))
variable {e : (Fin n → K) ≃ₗ[K] ((Fin r → K) × (Fin t → K))}
end General
section Record
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
end Record
end GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field
end


