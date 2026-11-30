-- Prove2me | Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:06:46.507911+00:00
-- url     : https://prove2.me/theorems/60291f36-6f59-473d-a077-ec49d64b3bb4
-- title:
--   Is Excision Nbhd Away
-- statement:
--   Definitions and structural lemmas for Is Excision Nbhd Away, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsExcisionNbhdAway.lean

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
namespace LieTangent
section Dual
variable {R R' : Type} [CommRing R] [CommRing R']
@[simp] theorem dualMap_fst (φ : R →+* R') (a : DualNumber R) : (dualMap φ a).fst = φ a.fst := by
  simp [dualMap]
@[simp] theorem dualMap_snd (φ : R →+* R') (a : DualNumber R) : (dualMap φ a).snd = φ a.snd := by
  simp [dualMap]
@[simp] theorem epsMul_fst (c : R) (a : DualNumber R) : (epsMul c a).fst = a.fst := by
  simp [epsMul]
@[simp] theorem epsMul_snd (c : R) (a : DualNumber R) : (epsMul c a).snd = c * a.snd := by
  simp [epsMul]
theorem spec_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem spec_dual_alg (φ : R →+* R') :
    Spec.map (CommRingCat.ofHom (dualMap φ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R' (DualNumber R'))) ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [spec_comp, spec_comp]
  congr 2
  ext a <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
theorem spec_eps_alg (c : R) :
    Spec.map (CommRingCat.ofHom (epsMul c)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))) := by
  rw [spec_comp]
  congr 2
  ext a <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
variable {S : Scheme.{0}} {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
def epsBase (φ : R →+* R') (h : Spec.map (CommRingCat.ofHom φ) ≫ x = x') : epsAt x' ⟶ epsAt x :=
  Over.homMk (Spec.map (CommRingCat.ofHom (dualMap φ))) (by
    change _ ≫ _ ≫ x = _ ≫ x'
    rw [← Category.assoc, spec_dual_alg, Category.assoc, h])
def epsScale (x : Spec (CommRingCat.of R) ⟶ S) (c : R) : epsAt x ⟶ epsAt x :=
  Over.homMk (Spec.map (CommRingCat.ofHom (epsMul c))) (by
    change _ ≫ _ ≫ x = _ ≫ x
    rw [← Category.assoc, spec_eps_alg])
def epsZero (x : Spec (CommRingCat.of R) ⟶ S) : Over.mk x ⟶ epsAt x :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)) (by
    change _ ≫ _ ≫ x = x
    rw [← Category.assoc, spec_comp]
    have : (TrivSqZeroExt.fstHom R R R).toRingHom.comp (algebraMap R (DualNumber R)) = RingHom.id R := by
      ext a; simp
    rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
variable {G : Over S} [GrpObj G]
end Dual
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
theorem spec_genMap (ξ : Spec (CommRingCat.of Ω) ⟶ X) (p : Cpt ξ) :
    Spec.map (CommRingCat.ofHom (genMap ξ p)) ≫ X.fromSpecStalk p.1 = ξ := by
  change Spec.map (X.presheaf.stalkSpecializes p.2 ≫ Scheme.stalkClosedPointTo ξ) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := CommRingCat.of Ω) ξ
theorem spec_centre {R : Type} [CommRing R] [IsLocalRing R] (z : Spec (CommRingCat.of R) ⟶ X) :
    Spec.map (CommRingCat.ofHom (R := X.presheaf.stalk (centre z)) (Scheme.stalkClosedPointTo z).hom) ≫
      X.fromSpecStalk (centre z) = z :=
  Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := CommRingCat.of R) z
end LieTangent
open LieTangent
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
namespace LieModel
variable (M : LieModel G ξ E)
variable {M}
variable {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
end LieModel
namespace LieTangent
open LieInh
variable {R : Type} [CommRing R] [IsLocalRing R]
theorem centre_specializes {R' : Type} [CommRing R'] [IsLocalRing R'] (φ : R →+* R')
    (z : Spec (CommRingCat.of R) ⟶ X) : centre (Spec.map (CommRingCat.ofHom φ) ≫ z) ⤳ centre z :=
  (IsLocalRing.specializes_closedPoint (R := R) _).map z.continuous
end LieTangent
end GlobalTheory.CompanionTheory.Ar


