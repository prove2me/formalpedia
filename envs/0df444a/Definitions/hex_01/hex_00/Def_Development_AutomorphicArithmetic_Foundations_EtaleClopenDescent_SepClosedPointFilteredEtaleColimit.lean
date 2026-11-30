-- Prove2me | Definitions.hex_01.hex_00.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SepClosedPointFilteredEtaleColimit
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SepClosedPointFilteredEtaleColimit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T21:54:12.322811+00:00
-- url     : https://prove2.me/theorems/010024e2-eb65-544c-b6dd-1d4f2d96123b
-- title:
--   Sep Closed Point Filtered Etale Colimit
-- statement:
--   Definitions and structural lemmas for Sep Closed Point Filtered Etale Colimit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/SepClosedPointFilteredEtaleColimit.lean

import Mathlib
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_a0.hex_51.Thm_LateralTheory_E_LeafDegCut_Cov_all
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
namespace UpperTheory.Cb.FilteredPoints
structure Pt (R Ω : Type) [CommRing R] [Field Ω] [Algebra R Ω] where
  n : ℕ
  I : Ideal (MvPolynomial (Fin n) R)
  et : Algebra.Etale R (MvPolynomial (Fin n) R ⧸ I)
  ψ : (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] Ω
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]
abbrev Pt.A (X : Pt R Ω) : Type := MvPolynomial (Fin X.n) R ⧸ X.I
instance (X : Pt R Ω) : Algebra.Etale R X.A := X.et
theorem exists_pt (E : Type) [CommRing E] [Algebra R E] [Algebra.Etale R E] (ψ : E →ₐ[R] Ω) :
    ∃ (X : Pt R Ω) (e : E ≃ₐ[R] X.A), ∀ x, X.ψ (e x) = ψ x := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType R E)
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  have het : Algebra.Etale R (MvPolynomial (Fin n) R ⧸ RingHom.ker f) :=
    Algebra.Etale.of_equiv e.symm
  refine ⟨⟨n, RingHom.ker f, het, ψ.comp e.toAlgHom⟩, e.symm, fun x => ?_⟩
  simp
instance : SmallCategory (Pt R Ω) where
  Hom X Y := {f : X.A →ₐ[R] Y.A // ∀ x, Y.ψ (f x) = X.ψ x}
  id X := ⟨AlgHom.id R _, fun _ => rfl⟩
  comp f g := ⟨g.1.comp f.1, fun x => by simp [g.2, f.2]⟩
  id_comp _ := Subtype.ext (AlgHom.ext fun _ => rfl)
  comp_id _ := Subtype.ext (AlgHom.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (AlgHom.ext fun _ => rfl)
theorem upper (X Y : Pt R Ω) : ∃ (Z : Pt R Ω) (_ : X ⟶ Z) (_ : Y ⟶ Z), True := by
  have h1 : Algebra.Etale X.A (X.A ⊗[R] Y.A) := Algebra.Etale.baseChange R Y.A X.A
  have h2 : Algebra.Etale R (X.A ⊗[R] Y.A) := Algebra.Etale.comp R X.A _
  obtain ⟨Z, e, he⟩ := exists_pt (X.A ⊗[R] Y.A)
    (Algebra.TensorProduct.lift X.ψ Y.ψ (fun _ _ => Commute.all _ _))
  refine ⟨Z, ⟨e.toAlgHom.comp Algebra.TensorProduct.includeLeft, fun x => ?_⟩,
    ⟨e.toAlgHom.comp Algebra.TensorProduct.includeRight, fun x => ?_⟩, trivial⟩
  · simp [he]
  · simp [he]
theorem coeq {X Y : Pt R Ω} (f g : X ⟶ Y) : ∃ (Z : Pt R Ω) (h : Y ⟶ Z), f ≫ h = g ≫ h := by
  obtain ⟨t, ht, ht1⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := X.A)).1
    inferInstance
  let L : X.A ⊗[R] X.A →ₐ[R] Y.A := Algebra.TensorProduct.lift f.1 g.1 (fun _ _ => Commute.all _ _)
  have hcomp : Y.ψ.comp L = X.ψ.comp (Algebra.TensorProduct.lmul' R) := by
    apply Algebra.TensorProduct.ext
    · ext x; simp [L, f.2]
    · ext x; simp [L, g.2]
  have hs : Y.ψ (L t) = 1 := by
    have := congrArg (fun φ => φ t) hcomp
    simpa [ht1] using this
  have hs' : ∀ x, (g.1 x - f.1 x) * L t = 0 := fun x => by
    have := congrArg L (ht x)
    simpa [L, map_mul, map_sub] using this
  let B := Localization.Away (L t)
  have h1 : Algebra.Etale Y.A B := Algebra.Etale.of_isLocalizationAway (L t)
  have h2 : Algebra.Etale R B := Algebra.Etale.comp R Y.A B
  let ψB : B →ₐ[R] Ω := IsLocalization.Away.liftAlgHom (L t) (f := Y.ψ) (by rw [hs]; exact isUnit_one)
  have hψB : ∀ y, ψB (algebraMap Y.A B y) = Y.ψ y := fun y => by
    simp [ψB]
  obtain ⟨Z, e, he⟩ := exists_pt B ψB
  refine ⟨Z, ⟨e.toAlgHom.comp (IsScalarTower.toAlgHom R Y.A B), fun y => ?_⟩, ?_⟩
  · simp [he, hψB]
  · apply Subtype.ext
    apply AlgHom.ext
    intro x
    have hu : IsUnit (algebraMap Y.A B (L t)) := IsLocalization.Away.algebraMap_isUnit (L t)
    have h0 : algebraMap Y.A B (g.1 x - f.1 x) = 0 := by
      apply hu.mul_left_injective
      simp only [zero_mul, ← map_mul, hs' x, map_zero]
    have h3 : algebraMap Y.A B (f.1 x) = algebraMap Y.A B (g.1 x) := by
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
    show e (algebraMap Y.A B (f.1 x)) = e (algebraMap Y.A B (g.1 x))
    rw [h3]
instance : IsFilteredOrEmpty (Pt R Ω) := ⟨upper, fun _ _ => coeq⟩
instance : IsFiltered (Pt R Ω) where
  nonempty := by
    obtain ⟨X, -, -⟩ := exists_pt (R := R) (Ω := Ω) R (Algebra.ofId R Ω)
    exact ⟨X⟩
def D : Pt R Ω ⥤ CommRingCat.{0} where
  obj X := CommRingCat.of X.A
  map f := CommRingCat.ofHom f.1.toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl
def tc : Cocone (D (R := R) (Ω := Ω)) where
  pt := CommRingCat.of Ω
  ι :=
    { app := fun X => CommRingCat.ofHom X.ψ.toRingHom
      naturality := fun X Y f => by
        ext x
        exact f.2 x }
end UpperTheory.Cb.FilteredPoints


