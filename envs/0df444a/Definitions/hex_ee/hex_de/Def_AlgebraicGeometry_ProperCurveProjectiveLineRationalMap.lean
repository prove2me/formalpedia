-- Prove2me | Definitions.hex_ee.hex_de.Def_AlgebraicGeometry_ProperCurveProjectiveLineRationalMap
-- name    : AlgebraicGeometry_ProperCurveProjectiveLineRationalMap
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-02T23:43:22.313385+00:00
-- url     : https://prove2.me/theorems/eedeac3f-7307-5eec-a153-dac4f9788d9a
-- title:
--   Rational functions as morphisms to the projective line
-- statement:
--   A nonconstant function on a regular proper curve extends to a finite surjective morphism to the projective line with the prescribed generic value.
-- source:
--   Stacks Project, Theorem 59.68.1 and Section 33.44, https://stacks.math.columbia.edu/tag/03RH.

import Definitions.hex_d0.hex_3d.Def_AlgebraicGeometry_EtaleCohomologyRestrictionComposition
import Definitions.hex_bb.hex_ea.Def_AlgebraicGeometry_EtaleDivisorChartNaturality
import Definitions.hex_58.hex_f3.Def_AlgebraicGeometry_EtaleDivisorSequence
import Definitions.hex_7a.hex_83.Def_AlgebraicGeometry_EtaleFieldUnitsGalois
import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Definitions.hex_45.hex_56.Def_AlgebraicGeometry_EtaleTwoAffineFilteredCohomology
import Definitions.hex_6c.hex_1b.Def_AlgebraicGeometry_PrincipalDivisorScalarExtension
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Theorems.hex_b6.hex_eb.Thm_AlgebraicGeometry_Scheme_exists_etale_H_zero_preimage_of_filtered_coefficients
import Theorems.hex_a0.hex_58.Thm_AlgebraicGeometry_Scheme_finite_of_isClosed_of_ne_univ_of_forall_isClosed_singleton
import Theorems.hex_2f.hex_95.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_ringKrullDim_stalk_eq_of_isClosed
import Theorems.hex_de.hex_78.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le
import Theorems.hex_55.hex_a9.Thm_AlgebraicGeometry_toENat_trdeg_residueField_eq_topologicalKrullDim_closure

noncomputable section

section

set_option synthInstance.maxHeartbeats 240000

set_option maxHeartbeats 750000

set_option linter.style.haveILetI false

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace PhilipponCoefficientIdeal

variable {A : CommRingCat.{u}} {X Y : Scheme.{u}}

def coefficient (g : X ⟶ Spec A) : A ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso A).inv ≫ g.appTop

theorem coefficient_factor (g : X ⟶ Spec A) :
    X.toSpecΓ ≫ Spec.map (coefficient g) = g := by
  rw [coefficient, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem coefficient_germ (g : X ⟶ Spec A) (x : X) :
    coefficient g ≫ X.presheaf.germ ⊤ x trivial = Spec.preimage (X.fromSpecStalk x ≫ g) := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, ← Scheme.fromSpecStalk_toSpecΓ,
    Category.assoc, coefficient_factor]

theorem coefficient_comp (f : Y ⟶ X) (g : X ⟶ Spec A) :
    coefficient g ≫ f.appTop = coefficient (f ≫ g) := by
  simp only [coefficient, Scheme.Hom.comp_appTop, Category.assoc]

def ideal (g : X ⟶ Spec A) (J : Ideal A) : X.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (J.map (coefficient g).hom)

theorem ideal_stalk (g : X ⟶ Spec A) (J : Ideal A)
    (U : X.affineOpens) (x : X) (hx : x ∈ (U : X.Opens)) :
    Ideal.map (X.presheaf.germ U x hx).hom ((ideal g J).ideal U) =
      Ideal.map (Spec.preimage (X.fromSpecStalk x ≫ g)).hom J := by
  rw [ideal, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_map]
  change Ideal.map ((coefficient g ≫ X.presheaf.map (homOfLE le_top).op ≫
    X.presheaf.germ U x hx).hom) J = _
  rw [X.presheaf.germ_res', coefficient_germ]

end PhilipponCoefficientIdeal
end

end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace PhilipponAlterationProjection

lemma projective_space_irreducible (K : Type u) [Field K] (n : ℕ) :
    IrreducibleSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
  have hprime : (⊥ : HomogeneousIdeal 𝒜).toIdeal.IsPrime := by
    change (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)).IsPrime
    infer_instance
  have hrel : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ ⊥ := by
    intro h
    have hX : (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial _ K) ∈
        HomogeneousIdeal.irrelevant 𝒜 :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 1)
        (ProjSpace.X_mem_one K n 0)
    have hz : (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial _ K) = 0 := by
      change MvPolynomial.X 0 ∈ (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K))
      exact h hX
    exact MvPolynomial.X_ne_zero _ hz
  let η : ProjectiveSpectrum 𝒜 := ⟨⊥, hprime, hrel⟩
  have hη : IsGenericPoint η (Set.univ : Set (ProjectiveSpectrum 𝒜)) := by
    apply Set.eq_univ_of_forall
    intro y
    exact (ProjectiveSpectrum.le_iff_mem_closure 𝒜 η y).mp (show
      η.asHomogeneousIdeal ≤ y.asHomogeneousIdeal from bot_le)
  exact (irreducibleSpace_def _).mpr hη.isIrreducible

/-- The proper extension of a dominant affine map through an affine projective chart is surjective. -/
lemma projective_projection_surjective_of_dense_affine_chart
    (K : Type u) [Field K] (n : ℕ) (ι : Type u) {U G : Scheme.{u}}
    (f : U ⟶ Spec (.of (MvPolynomial ι K))) [IsDominant f]
    (e : Spec (.of (MvPolynomial ι K)) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))
    [IsOpenImmersion e]
    (q : G ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))
    [IsProper q] (t : U ⟶ G) (htq : t ≫ q = f ≫ e) : Surjective q := by
  letI := projective_space_irreducible K n
  haveI : IsDominant e :=
    ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace e e.isOpenEmbedding.isOpenMap⟩
  haveI : IsDominant (t ≫ q) := by rw [htq]; infer_instance
  haveI : IsDominant q := IsDominant.of_comp t q
  infer_instance

end PhilipponAlterationProjection
end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace PhilipponAlterationProjection

lemma projective_space_integral (K : Type u) [Field K] (r : ℕ) :
    IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)) := by
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
  letI : IrreducibleSpace P := projective_space_irreducible K r
  haveI (x : P) : _root_.IsReduced (P.presheaf.stalk x) := by
    let L := HomogeneousLocalization.AtPrime
      (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) x.asHomogeneousIdeal.toIdeal
    letI : _root_.IsReduced L := isReduced_of_injective
      (algebraMap L (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
      (HomogeneousLocalization.val_injective x.asHomogeneousIdeal.toIdeal.primeCompl)
    let e := (Proj.stalkIso (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) x).commRingCatIsoToRingEquiv
    exact isReduced_of_injective e e.injective
  letI : IsReduced P := isReduced_of_isReduced_stalk P
  exact isIntegral_of_irreducibleSpace_of_isReduced P

/-- A dominant projective-space projection has an actual integral fibre over its generic point. -/
lemma exists_integral_genericFiber_of_projective_projection
    (K : Type u) [Field K] (r : ℕ) {G : Scheme.{u}} [IsIntegral G] [IsLocallyNoetherian G]
    (q : G ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)) [IsDominant q] :
    ∃ η : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K),
      IsGenericPoint η Set.univ ∧ IsIntegral (q.fiber η) := by
  letI := projective_space_integral K r
  exact ⟨genericPoint _, genericPoint_spec _, isIntegral_genericFiber q⟩

/-- The generic fibre of a normal proper dominant projective-space projection is an actual
integral normal proper scheme over the generic-point residue field. -/
lemma exists_normal_proper_genericFiber_of_projective_projection
    (K : Type u) [Field K] (r : ℕ) {G : Scheme.{u}} [IsIntegral G] [IsLocallyNoetherian G]
    (q : G ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K))
    [IsDominant q] [IsProper q]
    (hnormal : ∀ g : G, IsIntegrallyClosed (G.presheaf.stalk g)) :
    ∃ η : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K),
      IsGenericPoint η Set.univ ∧ IsIntegral (q.fiber η) ∧
      (∀ z : q.fiber η, IsIntegrallyClosed ((q.fiber η).presheaf.stalk z)) ∧
      IsProper (q.fiberToSpecResidueField η) ∧
      ∀ z : q.fiber η, IsIso ((q.fiberι η).stalkMap z) := by
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
  letI : IsIntegral P := projective_space_integral K r
  let η := genericPoint P
  have hp : IsProper (q.fiberToSpecResidueField η) :=
    MorphismProperty.pullback_snd q (P.fromSpecResidueField η) (inferInstance : IsProper q)
  exact ⟨η, genericPoint_spec P, isIntegral_genericFiber q,
    integrallyClosed_stalk_genericFiber q hnormal, hp, isIso_stalkMap_genericFiber q⟩

end PhilipponAlterationProjection
end


section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace PhilipponProjectiveLineCharts
variable (R : Type u) [CommRing R] (i : Fin 2)

abbrev grading := MvPolynomial.homogeneousSubmodule (Fin 2) R
abbrev chartRing := Away (grading R) (MvPolynomial.X i)

noncomputable def specialize :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 1) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = i then 1 else MvPolynomial.X (0 : Fin 1))

lemma specialize_X_self : specialize R i (MvPolynomial.X i) = 1 := by
  simp [specialize]

lemma specialize_unit : IsUnit (specialize R i (MvPolynomial.X i)) :=
  isUnit_iff_exists_inv.mpr ⟨1, by rw [specialize_X_self]; simp⟩

noncomputable def fromAway : chartRing R i →+* MvPolynomial (Fin 1) R :=
  (Localization.awayLift (specialize R i) (MvPolynomial.X i)
    (specialize_unit R i)).comp
    (algebraMap (chartRing R i) (Localization.Away (MvPolynomial.X i :
      MvPolynomial (Fin 2) R)))

lemma fromAway_coeff (r : R) :
    fromAway R i (algebraMap R (chartRing R i) r) = MvPolynomial.C r := by
  change Localization.awayLift (specialize R i) _ (specialize_unit R i)
    ((algebraMap R (chartRing R i) r).val) = _
  rw [ProjSpace.val_algebraMap]
  simp only [Localization.awayLift, IsLocalization.Away.lift_eq]
  simp [specialize]

lemma fromAway_ratio (j : Fin 2) :
    fromAway R i (ProjSpace.ratio R 1 i j) = specialize R i (MvPolynomial.X j) := by
  change Localization.awayLift (specialize R i) _ (specialize_unit R i) (ProjSpace.ratio R 1 i j).val = _
  rw [ProjSpace.ratio, Away.val_mk]
  simpa only [one_pow, mul_one] using
    Localization.awayLift_mk (specialize R i) (MvPolynomial.X i)
      (MvPolynomial.X j) 1 (by rw [specialize_X_self]; simp) 1

noncomputable def fromAwayAlg : chartRing R i →ₐ[R] MvPolynomial (Fin 1) R where
  __ := fromAway R i
  commutes' := fromAway_coeff R i

lemma fromAwayAlg_apply (x : chartRing R i) : fromAwayAlg R i x = fromAway R i x := rfl

noncomputable def toAwayAlg : MvPolynomial (Fin 1) R →ₐ[R] chartRing R i :=
  MvPolynomial.aeval (fun _ : Fin 1 => ProjSpace.ratio R 1 i i.rev)

lemma toAwayAlg_X (j : Fin 1) : toAwayAlg R i (MvPolynomial.X j) = ProjSpace.ratio R 1 i i.rev :=
  MvPolynomial.aeval_X _ _

lemma from_to : (fromAwayAlg R i).comp (toAwayAlg R i) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, toAwayAlg_X, fromAwayAlg_apply, fromAway_ratio, AlgHom.id_apply]
  fin_cases i <;> fin_cases j <;> simp [specialize]

lemma to_from : (toAwayAlg R i).comp (fromAwayAlg R i) = AlgHom.id R _ := by
  apply AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio R 1 i)
  rintro _ ⟨j, rfl⟩
  change toAwayAlg R i (fromAway R i (ProjSpace.ratio R 1 i j)) = ProjSpace.ratio R 1 i j
  rw [fromAway_ratio]
  fin_cases i <;> fin_cases j <;>
    simp [specialize, toAwayAlg, ProjSpace.ratio_self]

noncomputable def equiv : chartRing R i ≃ₐ[R] MvPolynomial (Fin 1) R :=
  AlgEquiv.ofAlgHom (fromAwayAlg R i) (toAwayAlg R i) (from_to R i) (to_from R i)

/-- The standard affine-space chart in projective space. -/
noncomputable def embedding : Spec (.of (MvPolynomial (Fin 1) R)) ⟶ Proj (grading R) :=
  Spec.map (CommRingCat.ofHom (equiv R i).toRingEquiv.toRingHom) ≫
    Proj.awayι (grading R) (MvPolynomial.X i)
      (ProjSpace.X_mem_one R 1 i) one_pos

instance embedding_isOpenImmersion : IsOpenImmersion (embedding R i) := by
  haveI : IsIso (CommRingCat.ofHom (equiv R i).toRingEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (equiv R i).bijective
  unfold embedding
  infer_instance

lemma embedding_over : embedding R i ≫ ProjSpace.π R 1 =
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 1) R)) := by
  rw [embedding, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (equiv R i).commutes r

end PhilipponProjectiveLineCharts
end


section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 3000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace PhilipponProjectiveLineTransition
open PhilipponProjectiveLineCharts
variable {R : Type u} [CommRing R]

lemma chart_ring_ext {A : Type*} [CommRing A] (i : Fin 2)
    {f g : chartRing R i →+* A}
    (hR : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (ht : f (ProjSpace.ratio R 1 i i.rev) = g (ProjSpace.ratio R 1 i i.rev)) : f = g := by
  have hpre : f.comp (equiv R i).symm.toRingHom = g.comp (equiv R i).symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change f ((equiv R i).symm (algebraMap R _ r)) =
        g ((equiv R i).symm (algebraMap R _ r))
      rw [(equiv R i).symm.commutes]
      exact hR r
    · intro j
      change f (toAwayAlg R i (MvPolynomial.X j)) = g (toAwayAlg R i (MvPolynomial.X j))
      rw [toAwayAlg_X]
      exact ht
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := (equiv R i).symm.surjective x
  exact RingHom.congr_fun hpre p

abbrev productRing (R : Type u) [CommRing R] :=
  Away (grading R) (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)

def restrict₀ (R : Type u) [CommRing R] : chartRing R 0 →+* productRing R :=
  awayMap (grading R) (ProjSpace.X_mem_one R 1 1) rfl

def restrict₁ (R : Type u) [CommRing R] : chartRing R 1 →+* productRing R :=
  awayMap (grading R) (ProjSpace.X_mem_one R 1 0) (mul_comm _ _)

def restrict (i : Fin 2) : chartRing R i →+* productRing R :=
  Fin.cases (restrict₀ R) (Fin.cases (restrict₁ R) (fun j => Fin.elim0 j)) i

variable {A : Type u} [CommRing A] [Algebra R A]

def evalPair (z : A) : MvPolynomial (Fin 2) R →+* A :=
  MvPolynomial.eval₂Hom (algebraMap R A) ![1, z]

@[simp] lemma evalPair_C (z : A) (r : R) : evalPair (R := R) z (MvPolynomial.C r) = algebraMap R A r :=
  MvPolynomial.eval₂Hom_C _ _ _
@[simp] lemma evalPair_X₀ (z : A) : evalPair (R := R) z (MvPolynomial.X 0) = 1 := by simp [evalPair]
@[simp] lemma evalPair_X₁ (z : A) : evalPair (R := R) z (MvPolynomial.X 1) = z := by simp [evalPair]

lemma evalPair_unit (z w : A) (h : z * w = 1) :
    IsUnit (evalPair (R := R) z (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨w, by simpa using h⟩

def productEval (z w : A) (h : z * w = 1) : productRing R →+* A :=
  (Localization.awayLift (evalPair (R := R) z) (MvPolynomial.X 0 * MvPolynomial.X 1)
    (evalPair_unit (R := R) z w h)).comp
    (algebraMap (productRing R) (Localization.Away (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)))

def chartEval (i : Fin 2) (z : A) : chartRing R i →+* A :=
  (MvPolynomial.aeval (fun _ : Fin 1 => z)).toRingHom.comp (fromAway R i)

lemma chartEval_coeff (i : Fin 2) (z : A) (r : R) :
    chartEval (R := R) i z (algebraMap R _ r) = algebraMap R A r := by
  change MvPolynomial.aeval (fun _ : Fin 1 => z) (fromAway R i (algebraMap R _ r)) = _
  rw [fromAway_coeff, MvPolynomial.aeval_C]

lemma chartEval_ratio (i : Fin 2) (z : A) :
    chartEval (R := R) i z (ProjSpace.ratio R 1 i i.rev) = z := by
  change MvPolynomial.aeval (fun _ : Fin 1 => z) (fromAway R i (ProjSpace.ratio R 1 i i.rev)) = _
  rw [fromAway_ratio]
  fin_cases i <;> simp [specialize]

lemma productEval_restrict_coeff (z w : A) (h : z * w = 1) (i : Fin 2) (r : R) :
    productEval (R := R) z w h (restrict i (algebraMap R (chartRing R i) r)) = algebraMap R A r := by
  fin_cases i
  · change productEval (R := R) z w h (awayMap (grading R) (ProjSpace.X_mem_one R 1 1) rfl
      (fromZeroRingHom (grading R) _ ((ProjSpace.grad0Equiv R 1) r))) = _
    rw [awayMap_fromZeroRingHom]
    change Localization.awayLift (evalPair (R := R) z) _ (evalPair_unit (R := R) z w h)
      (algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.C r)) = _
    rw [IsLocalization.Away.lift_eq, evalPair_C]
  · change productEval (R := R) z w h (awayMap (grading R) (ProjSpace.X_mem_one R 1 0) (mul_comm _ _)
      (fromZeroRingHom (grading R) _ ((ProjSpace.grad0Equiv R 1) r))) = _
    rw [awayMap_fromZeroRingHom]
    change Localization.awayLift (evalPair (R := R) z) _ (evalPair_unit (R := R) z w h)
      (algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.C r)) = _
    rw [IsLocalization.Away.lift_eq, evalPair_C]

lemma productEval_restrict₀_ratio (z w : A) (h : z * w = 1) :
    productEval (R := R) z w h (restrict₀ R (ProjSpace.ratio R 1 0 1)) = z := by
  change Localization.awayLift (evalPair (R := R) z) _ (evalPair_unit (R := R) z w h)
    (awayMap (grading R) (ProjSpace.X_mem_one R 1 1) rfl (ProjSpace.ratio R 1 0 1)).val = _
  rw [ProjSpace.ratio, awayMap_mk, Away.val_mk]
  rw [Localization.awayLift_mk (evalPair (R := R) z) _ _ w (by simpa using h) 1]
  simp [evalPair]
  linear_combination z * h

lemma productEval_restrict₁_ratio (z w : A) (h : z * w = 1) :
    productEval (R := R) z w h (restrict₁ R (ProjSpace.ratio R 1 1 0)) = w := by
  change Localization.awayLift (evalPair (R := R) z) _ (evalPair_unit (R := R) z w h)
    (awayMap (grading R) (ProjSpace.X_mem_one R 1 0) (mul_comm _ _) (ProjSpace.ratio R 1 1 0)).val = _
  rw [ProjSpace.ratio, awayMap_mk, Away.val_mk]
  rw [Localization.awayLift_mk (evalPair (R := R) z) _ _ w (by simpa using h) 1]
  simp [evalPair]

lemma productEval_comp_restrict₀ (z w : A) (h : z * w = 1) :
    (productEval (R := R) z w h).comp (restrict₀ R) = chartEval (R := R) 0 z := by
  apply chart_ring_ext (R := R) 0
  · intro r
    exact (productEval_restrict_coeff (R := R) z w h 0 r).trans (chartEval_coeff (R := R) 0 z r).symm
  · exact (productEval_restrict₀_ratio (R := R) z w h).trans (chartEval_ratio (R := R) 0 z).symm

lemma productEval_comp_restrict₁ (z w : A) (h : z * w = 1) :
    (productEval (R := R) z w h).comp (restrict₁ R) = chartEval (R := R) 1 w := by
  apply chart_ring_ext (R := R) 1
  · intro r
    exact (productEval_restrict_coeff (R := R) z w h 1 r).trans (chartEval_coeff (R := R) 1 w r).symm
  · exact (productEval_restrict₁_ratio (R := R) z w h).trans (chartEval_ratio (R := R) 1 w).symm

def point (i : Fin 2) (z : A) : Spec (.of A) ⟶ Proj (grading R) :=
  Spec.map (CommRingCat.ofHom (chartEval (R := R) i z)) ≫
    Proj.awayι (grading R) (MvPolynomial.X i) (ProjSpace.X_mem_one R 1 i) one_pos

lemma point_zero_eq_point_one (z w : A) (h : z * w = 1) : point (R := R) 0 z = point (R := R) 1 w := by
  dsimp only [point]
  rw [← productEval_comp_restrict₀ (R := R) z w h, ← productEval_comp_restrict₁ (R := R) z w h,
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc]
  congr 1
  change Spec.map (CommRingCat.ofHom
      (awayMap (grading R) (ProjSpace.X_mem_one R 1 1) rfl)) ≫ _ =
    Spec.map (CommRingCat.ofHom
      (awayMap (grading R) (ProjSpace.X_mem_one R 1 0) (mul_comm _ _))) ≫ _
  rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

end PhilipponProjectiveLineTransition
end

end


section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 3000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace PhilipponProjectiveLinePoints
open PhilipponProjectiveLineCharts PhilipponProjectiveLineTransition
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

def evalChart (ρ : R →+* A) (i : Fin 2) (z : A) : chartRing R i →+* A :=
  letI := ρ.toAlgebra
  chartEval i z

def point (ρ : R →+* A) (i : Fin 2) (z : A) : Spec (.of A) ⟶ Proj (grading R) :=
  Spec.map (CommRingCat.ofHom (evalChart ρ i z)) ≫
    Proj.awayι (grading R) (MvPolynomial.X i) (ProjSpace.X_mem_one R 1 i) one_pos

lemma evalChart_coeff (ρ : R →+* A) (i : Fin 2) (z : A) (r : R) :
    evalChart ρ i z (algebraMap R _ r) = ρ r := by
  letI := ρ.toAlgebra
  exact chartEval_coeff i z r

lemma evalChart_ratio (ρ : R →+* A) (i : Fin 2) (z : A) :
    evalChart ρ i z (ProjSpace.ratio R 1 i i.rev) = z := by
  letI := ρ.toAlgebra
  exact chartEval_ratio i z

lemma point_over (ρ : R →+* A) (i : Fin 2) (z : A) :
    point ρ i z ≫ ProjSpace.π R 1 = Spec.map (CommRingCat.ofHom ρ) := by
  rw [point, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun r => evalChart_coeff ρ i z r)

lemma point_naturality (ρ : R →+* A) (σ : R →+* B) (f : A →+* B)
    (hf : f.comp ρ = σ) (i : Fin 2) (z : A) :
    Spec.map (CommRingCat.ofHom f) ≫ point ρ i z = point σ i (f z) := by
  have h : f.comp (evalChart ρ i z) = evalChart σ i (f z) := by
    apply chart_ring_ext (R := R) i
    · intro r
      change f (evalChart ρ i z (algebraMap R _ r)) = _
      rw [evalChart_coeff, evalChart_coeff]
      exact RingHom.congr_fun hf r
    · change f (evalChart ρ i z (ProjSpace.ratio R 1 i i.rev)) = _
      rw [evalChart_ratio, evalChart_ratio]
  rw [point, point, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

lemma point_zero_eq_point_one (ρ : R →+* A) (z w : A) (h : z * w = 1) :
    point ρ 0 z = point ρ 1 w := by
  letI := ρ.toAlgebra
  exact PhilipponProjectiveLineTransition.point_zero_eq_point_one z w h

lemma point_preimage_basicOpen (ρ : R →+* A) (i j : Fin 2) (z : A) :
    point ρ i z ⁻¹ᵁ Proj.basicOpen (grading R) (MvPolynomial.X j) =
      PrimeSpectrum.basicOpen (if j = i then 1 else z) := by
  rw [point, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen
    (grading R) (ProjSpace.X_mem_one R 1 i) one_pos (ProjSpace.X_mem_one R 1 j) one_pos]
  have he : Away.isLocalizationElem (ProjSpace.X_mem_one R 1 i) (ProjSpace.X_mem_one R 1 j) =
      ProjSpace.ratio R 1 i j := by
    apply HomogeneousLocalization.val_injective
    simp [Away.isLocalizationElem, ProjSpace.ratio, Away.val_mk]
  rw [he]
  ext x
  change evalChart ρ i z (ProjSpace.ratio R 1 i j) ∉ x.asIdeal ↔ _
  have hvalue : evalChart ρ i z (ProjSpace.ratio R 1 i j) = if j = i then 1 else z := by
    fin_cases i <;> fin_cases j
    · simp [ProjSpace.ratio_self]
    · exact evalChart_ratio ρ 0 z
    · exact evalChart_ratio ρ 1 z
    · simp [ProjSpace.ratio_self]
  rw [hvalue]
  rfl

variable {K : Type u} [Field K]

/-- The field-valued point with linear form `X - bY`, or with form `Y` at infinity. -/
def normalizedPoint (ρ : R →+* K) : Option K → (Spec (.of K) ⟶ Proj (grading R))
  | none => point ρ 1 0
  | some b => point ρ 0 (-b)

lemma normalizedPoint_of_chart (ρ : R →+* K) (i : Fin 2) (z : K) :
    ∃ b, normalizedPoint ρ b = point ρ i z := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · exact ⟨some (-z), by simp only [normalizedPoint, neg_neg]⟩
  · by_cases hz : z = 0
    · exact ⟨none, by rw [hz]; rfl⟩
    · exact ⟨some (-z⁻¹), by
        simpa only [normalizedPoint, neg_neg] using
          point_zero_eq_point_one ρ z⁻¹ z (inv_mul_cancel₀ hz)⟩

lemma exists_normalizedPoint (ρ : R →+* K) (s : Spec (.of K) ⟶ Proj (grading R))
    (hs : s ≫ ProjSpace.π R 1 = Spec.map (CommRingCat.ofHom ρ)) :
    ∃ b, normalizedPoint ρ b = s := by
  have hcover : s default ∈ (⨆ i : Fin 2, Proj.basicOpen (grading R) (MvPolynomial.X i) :
      (Proj (grading R)).Opens) := by
    rw [Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X R 1)]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hcover
  let chart := Proj.awayι (grading R) (MvPolynomial.X i) (ProjSpace.X_mem_one R 1 i) one_pos
  have hrange : Set.range s ⊆ Set.range chart := by
    rintro _ ⟨x, rfl⟩
    have hx : x = default := Subsingleton.elim _ _
    rw [hx]
    change s default ∈ chart.opensRange
    rwa [Proj.opensRange_awayι]
  let lift := IsOpenImmersion.lift chart s hrange
  have hfac : lift ≫ chart = s := IsOpenImmersion.lift_fac _ _ _
  let φ := Spec.preimage lift
  let z := φ.hom (ProjSpace.ratio R 1 i i.rev)
  have hring : φ.hom = evalChart ρ i z := by
    apply chart_ring_ext (R := R) i
    · intro r
      have hbase := congrArg (fun f => f ≫ ProjSpace.π R 1) hfac
      rw [Category.assoc, hs] at hbase
      change lift ≫ (chart ≫ ProjSpace.π R 1) = _ at hbase
      rw [show chart ≫ ProjSpace.π R 1 = _ from ProjSpace.awayι_comp_π R 1 i,
        ← Spec.map_preimage lift, ← Spec.map_comp] at hbase
      have he := Spec.map_injective hbase
      rw [evalChart_coeff]
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) r
    · exact (evalChart_ratio ρ i z).symm
  have hpoint : point ρ i z = s := by
    change Spec.map (CommRingCat.ofHom (evalChart ρ i z)) ≫ chart = s
    have he : CommRingCat.ofHom (evalChart ρ i z) = φ := CommRingCat.hom_ext hring.symm
    rw [he, Spec.map_preimage lift, hfac]
  obtain ⟨b, hb⟩ := normalizedPoint_of_chart ρ i z
  exact ⟨b, hb.trans hpoint⟩

end PhilipponProjectiveLinePoints
end

end


section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

namespace PhilipponProperCurveMap

lemma closed_of_ne_generic {X : Type*} [TopologicalSpace X] [T0Space X]
    [QuasiSober X] [IrreducibleSpace X] (hdim : topologicalKrullDim X ≤ 1)
    (x : X) (hx : x ≠ genericPoint X) : IsClosed ({x} : Set X) := by
  let Z : TopologicalSpace.IrreducibleCloseds X :=
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  let T : TopologicalSpace.IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hmin : IsMin Z := by
    rcases Order.krullDim_le_one_iff.mp hdim Z with h | h
    · exact h
    · have heq : Z = T := le_antisymm (fun _ _ => trivial) (h (fun _ _ => trivial))
      apply False.elim
      apply hx
      apply (isGenericPoint_closure (x := x)).eq
      rw [show closure {x} = Set.univ from congrArg
        (fun a : TopologicalSpace.IrreducibleCloseds X => (a : Set X)) heq]
      exact genericPoint_spec X
  have hcl : closure ({x} : Set X) = {x} := by
    apply Set.Subset.antisymm ?_ subset_closure
    intro y hy
    let Y : TopologicalSpace.IrreducibleCloseds X :=
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hYZ : Y ≤ Z := closure_minimal (Set.singleton_subset_iff.mpr hy) isClosed_closure
    have hZY : Z ≤ Y := hmin hYZ
    have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
    have hyx : y ⤳ x := specializes_iff_mem_closure.mpr
      (hZY (subset_closure (Set.mem_singleton x)))
    exact Set.mem_singleton_iff.mpr ((hxy.antisymm hyx).eq.symm)
  exact closure_eq_iff_isClosed.mp hcl

/-- Over any field, a rational section is determined by its image point. -/
lemma rational_point_ext {K : Type u} [Field K] {Y : Scheme.{u}}
    (y : Y ⟶ Spec (.of K)) (p q : Spec (.of K) ⟶ Y)
    (hp : p ≫ y = 𝟙 _) (hq : q ≫ y = 𝟙 _)
    (heq : p (IsLocalRing.closedPoint K) = q (IsLocalRing.closedPoint K)) : p = q := by
  let x := p (IsLocalRing.closedPoint K)
  let m : Y.residueField x ⟶ .of K :=
    Y.descResidueField (Scheme.stalkClosedPointTo p)
  let n : Y.residueField x ⟶ .of K :=
    (Y.residueFieldCongr heq).hom ≫ Y.descResidueField (Scheme.stalkClosedPointTo q)
  have hm : Spec.map m ≫ Y.fromSpecResidueField x = p :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y p
  have hn : Spec.map n ≫ Y.fromSpecResidueField x = q := by
    simp only [n, Spec.map_comp, Category.assoc]
    rw [Scheme.residueFieldCongr_fromSpecResidueField]
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y q
  let r : CommRingCat.of K ⟶ Y.residueField x :=
    Spec.preimage (Y.fromSpecResidueField x ≫ y)
  have hrm : r ≫ m = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hm, hp, Spec.map_id]
  have hrn : r ≫ n = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hn, hq, Spec.map_id]
  have hr : Function.Surjective r := by
    intro z
    refine ⟨m z, m.hom.injective ?_⟩
    exact congrArg (fun t : CommRingCat.of K ⟶ CommRingCat.of K => t (m z)) hrm
  have hmn : m = n := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨a, rfl⟩ := hr z
    exact (congrArg (fun t : CommRingCat.of K ⟶ CommRingCat.of K => t a) hrm).trans
      (congrArg (fun t : CommRingCat.of K ⟶ CommRingCat.of K => t a) hrn).symm
  rw [← hm, ← hn, hmn]

lemma closed_off_generic_of_finite {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [IsFinite g] [Surjective g]
    (hY : ∀ y : Y, y ≠ genericPoint Y → IsClosed ({y} : Set Y)) :
    ∀ x : X, x ≠ genericPoint X → IsClosed ({x} : Set X) := by
  have hg : g (genericPoint X) = genericPoint Y := by
    apply IsGenericPoint.eq ?_ (genericPoint_spec Y)
    simpa [Set.image_univ, Set.range_eq_univ.mpr g.surjective] using
      (genericPoint_spec X).image g.continuous
  intro x hx
  have hgx : g x ≠ genericPoint Y := by
    intro heq
    have he := (g.isDiscrete_preimage_singleton (genericPoint Y)).eq_of_specializes
      (genericPoint_specializes x) (by change g (genericPoint X) = genericPoint Y; exact hg)
      (by change g x = genericPoint Y; exact heq)
    exact hx he.symm
  have hc := hY (g x) hgx
  have hcl : closure ({x} : Set X) = {x} := by
    apply Set.Subset.antisymm ?_ subset_closure
    intro z hz
    have hxz : x ⤳ z := specializes_iff_mem_closure.mpr hz
    have hgz : g z = g x := (hxz.map g.continuous).mem_closed hc (Set.mem_singleton _)
    have he := (g.isDiscrete_preimage_singleton (g x)).eq_of_specializes hxz
      (by change g x = g x; rfl) (by change g z = g x; exact hgz)
    exact Set.mem_singleton_iff.mpr he.symm
  exact closure_eq_iff_isClosed.mp hcl

lemma finite_of_nonconstant {K : Type u} [Field K] {D Y : Scheme.{u}}
    (d : D ⟶ Spec (.of K)) [IsIntegral D] [IsProper d]
    [SmoothOfRelativeDimension 1 d] (y : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType y] [IsSeparated y]
    (f : D ⟶ Y) (hf : f ≫ y = d) (hn : ¬ (Set.range f).Subsingleton) : IsFinite f := by
  let : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
  let : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace d
  let : AlgebraicGeometry.IsNoetherian D := ⟨⟩
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace y
  have : IsProper (f ≫ y) := by rw [hf]; infer_instance
  have : IsProper f := IsProper.of_comp f y
  have hdim := SmoothOfRelativeDimension.topologicalKrullDim_le d 1
  have hD := closed_of_ne_generic hdim
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsFinite)
  intro z
  obtain ⟨v, hvz, hv⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty z |>.mono subset_closure) isClosed_closure.isLocallyClosed
  have hzv : z ⤳ v := specializes_iff_mem_closure.mpr hvz
  have hpre : IsClosed (f ⁻¹' {v}) := hv.preimage f.continuous
  have hne : f ⁻¹' {v} ≠ Set.univ := by
    intro heq
    apply hn
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have ha : f a = v := by
      have : a ∈ f ⁻¹' {v} := heq.symm ▸ Set.mem_univ a
      exact this
    have hb : f b = v := by
      have : b ∈ f ⁻¹' {v} := heq.symm ▸ Set.mem_univ b
      exact this
    exact ha.trans hb.symm
  have hfin := Scheme.finite_of_isClosed_of_ne_univ_of_forall_isClosed_singleton hD
    (f ⁻¹' {v}) hpre hne
  obtain ⟨V, hvV, hV⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f v hfin
  exact ⟨V, hzv.mem_open V.isOpen hvV, hV⟩

lemma surjective_of_nonconstant {D Y : Scheme.{u}} [IsIntegral D] [JacobsonSpace D]
    [IsIntegral Y] [NoetherianSpace Y] (f : D ⟶ Y) [IsProper f]
    (hY : ∀ y : Y, y ≠ genericPoint Y → IsClosed ({y} : Set Y))
    (hn : ¬ (Set.range f).Subsingleton) : Surjective f := by
  constructor
  apply Set.range_eq_univ.mp
  by_contra hne
  have hc : IsClosed (Set.range f) := by
    simpa only [Set.image_univ] using f.isClosedMap _ isClosed_univ
  have hfin := Scheme.finite_of_isClosed_of_ne_univ_of_forall_isClosed_singleton hY
    (Set.range f) hc hne
  have hsub := subsingleton_image_closure_of_finite_of_isPreirreducible
    (f := fun x => f x) isClosed_univ.isLocallyClosed
    (IrreducibleSpace.isIrreducible_univ D).isPreirreducible f.continuous f.isClosedMap
    (by simpa only [Set.image_univ] using hfin)
  exact hn (by simpa using hsub)

end PhilipponProperCurveMap
end

end


section
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u

namespace PhilipponIntegralMultisection

lemma reduced_vanishing_subscheme {X : Scheme.{u}} (S : TopologicalSpace.Closeds X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal S).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal S
  have hred (U : X.affineOpens) : AlgebraicGeometry.IsReduced
      (Spec (.of (Γ(X, U) ⧸ I.ideal U))) := by
    have hrad : (I.ideal U).IsRadical := by
      change (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (S : Set X))).IsRadical
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    have : _root_.IsReduced (Γ(X, U) ⧸ I.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp hrad
    infer_instance
  letI (U : I.subschemeCover.openCover.I₀) :
      AlgebraicGeometry.IsReduced (I.subschemeCover.openCover.X U) := hred U
  exact IsReduced.of_openCover _ I.subschemeCover.openCover

lemma integral_reduced_closure {X : Scheme.{u}} (x : X) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure ({x} : Set X), isClosed_closure⟩ : TopologicalSpace.Closeds X)).subscheme := by
  let S : TopologicalSpace.Closeds X := ⟨closure {x}, isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal S
  have : AlgebraicGeometry.IsReduced I.subscheme := reduced_vanishing_subscheme S
  have : IrreducibleSpace I.subscheme := by
    change IrreducibleSpace (I.support : Set X)
    have hsupport : (I.support : Set X) = closure ({x} : Set X) := by
      simp [I, S]
    rw [hsupport]
    exact Subtype.irreducibleSpace isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

lemma isIso_residueFieldMap_of_isPreimmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsPreimmersion f] (x : X) : IsIso (f.residueFieldMap x) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(f.residueFieldMap x).hom.injective, ?_⟩
  intro z
  obtain ⟨a, ha⟩ := X.residue_surjective x z
  obtain ⟨b, hb⟩ := f.stalkMap_surjective x a
  refine ⟨Y.residue (f x) b, ?_⟩
  have h := congrArg (fun t : Y.presheaf.stalk (f x) ⟶ X.residueField x => t b)
    (Scheme.residue_residueFieldMap f x)
  simpa [hb, ha] using h

abbrev residueAlgebra {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (x : X) : Algebra K (X.residueField x) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ x trivial ≫ X.residue x).hom.toAlgebra

lemma preimage_residue_comp {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (x : X) :
    Spec.preimage (X.fromSpecResidueField x ≫ f) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ x trivial ≫ X.residue x := by
  apply Spec.map_injective
  rw [Spec.map_preimage]
  apply ext_of_isAffine
  simp only [Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop,
    Scheme.fromSpecStalk_appTop]
  have ht : (Spec.map (Scheme.ΓSpecIso (.of K)).inv).appTop =
      (Scheme.ΓSpecIso Γ(Spec (.of K), ⊤)).inv := by
    apply (cancel_epi (Scheme.ΓSpecIso (.of K)).inv).mp
    exact (Scheme.ΓSpecIso_inv_naturality (Scheme.ΓSpecIso (.of K)).inv).symm
  simp
  simp only [Scheme.Hom.appTop] at ht ⊢
  rw [ht]

lemma finite_residue_of_closed {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] (x : X)
    (hx : IsClosed ({x} : Set X)) :
    letI := residueAlgebra f x
    Module.Finite K (X.residueField x) := by
  letI := residueAlgebra f x
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have h := (IsFinite.SpecMap_iff
    (Spec.preimage (X.fromSpecResidueField x ≫ f))).mp
      (show IsFinite (Spec.map (Spec.preimage (X.fromSpecResidueField x ≫ f))) by
        simpa using (inferInstance : IsFinite (X.fromSpecResidueField x ≫ f)))
  rw [preimage_residue_comp] at h
  exact h

lemma residue_tower {K : Type u} [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of K)) (x : X) :
    letI := residueAlgebra g (f x)
    letI := residueAlgebra (f ≫ g) x
    letI := (f.residueFieldMap x).hom.toAlgebra
    IsScalarTower K (Y.residueField (f x)) (X.residueField x) := by
  letI := residueAlgebra g (f x)
  letI := residueAlgebra (f ≫ g) x
  letI := (f.residueFieldMap x).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  simp only [RingHom.algebraMap_toAlgebra]
  have h := congrArg Spec.preimage
    (congrArg (fun a => a ≫ g)
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x))
  simp only [Category.assoc, Spec.preimage_comp, Spec.preimage_map,
    preimage_residue_comp] at h
  exact congrArg CommRingCat.Hom.hom h.symm

lemma residue_base_tower {K F : Type u} [Field K] [Field F] [Algebra K F]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) (x : X) :
    letI := residueAlgebra s x
    letI := residueAlgebra (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) x
    IsScalarTower K F (X.residueField x) := by
  letI := residueAlgebra s x
  letI := residueAlgebra (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) x
  apply IsScalarTower.of_algebraMap_eq'
  simp only [RingHom.algebraMap_toAlgebra]
  have h := Spec.preimage_comp (X.fromSpecResidueField x ≫ s)
    (Spec.map (CommRingCat.ofHom (algebraMap K F)))
  rw [Spec.preimage_map] at h
  simp only [Category.assoc, preimage_residue_comp] at h
  exact congrArg CommRingCat.Hom.hom h

lemma generic_trdeg_le_one {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) [IsIntegral C] [LocallyOfFiniteType c]
    (hdim : topologicalKrullDim C ≤ 1) :
    letI := residueAlgebra c (genericPoint C)
    Algebra.trdeg K (C.residueField (genericPoint C)) ≤ 1 := by
  letI := residueAlgebra c (genericPoint C)
  have h := toENat_trdeg_residueField_eq_topologicalKrullDim_closure c (genericPoint C)
  have h' : Cardinal.toENat (Algebra.trdeg K (C.residueField (genericPoint C))) ≤ 1 := by
    exact_mod_cast h.le.trans ((topologicalKrullDim_subspace_le C _).trans hdim)
  exact Cardinal.toENat_le_one.mp h'

lemma dimension_closure_of_closed_generic_fiber {K : Type u} [Field K]
    {C Z : Scheme.{u}} (c : C ⟶ Spec (.of K)) [IsIntegral C]
    [LocallyOfFiniteType c] (hdim : topologicalKrullDim C ≤ 1)
    (p : Z ⟶ C) [LocallyOfFiniteType p]
    (q : p.fiber (genericPoint C))
    (hq : IsClosed ({q} : Set (p.fiber (genericPoint C)))) :
    topologicalKrullDim (closure ({p.fiberι (genericPoint C) q} : Set Z)) ≤ 1 := by
  let η := genericPoint C
  let F := C.residueField η
  let Y := p.fiber η
  let s : Y ⟶ Spec F := p.fiberToSpecResidueField η
  let t : Y ⟶ Z := p.fiberι η
  let E := Y.residueField q
  let z := t q
  let L := Z.residueField z
  letI : Algebra K F := residueAlgebra c η
  letI : Algebra F E := residueAlgebra s q
  letI : Algebra K E := residueAlgebra (t ≫ (p ≫ c)) q
  letI : Algebra K L := residueAlgebra (p ≫ c) z
  letI : Algebra L E := (t.residueFieldMap q).hom.toAlgebra
  letI : IsScalarTower K L E := residue_tower t (p ≫ c) q
  have hbase : t ≫ (p ≫ c) = s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    change p.fiberι η ≫ (p ≫ c) =
      p.fiberToSpecResidueField η ≫ Spec.map
        ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop ≫
          C.presheaf.germ ⊤ η trivial ≫ C.residue η)
    rw [← preimage_residue_comp, Spec.map_preimage, ← Category.assoc, p.fiber_fac]
    exact Category.assoc _ _ _
  letI : IsScalarTower K F E := by
    have h := residue_base_tower (K := K) (F := F) s q
    rw [← hbase] at h
    exact h
  letI : LocallyOfFiniteType s := inferInstanceAs (LocallyOfFiniteType (pullback.snd p _))
  letI : Module.Finite F E := finite_residue_of_closed s q hq
  have hF : Algebra.trdeg K F ≤ 1 := generic_trdeg_le_one c hdim
  have hE : Algebra.trdeg K E ≤ 1 := by
    rw [← trdeg_add_eq K F (A := E),
      show Algebra.trdeg F E = 0 from trdeg_eq_zero, add_zero]
    exact hF
  have hL : Algebra.trdeg K L ≤ 1 := by
    apply le_trans ?_ hE
    rw [← trdeg_add_eq K L (A := E)]
    exact le_self_add
  have h := toENat_trdeg_residueField_eq_topologicalKrullDim_closure (p ≫ c) z
  rw [← h]
  exact_mod_cast (Cardinal.toENat_le_one.mpr hL)

lemma finite_of_dimension_le_one {K : Type u} [Field K] {D Y : Scheme.{u}}
    (d : D ⟶ Spec (.of K)) [IsIntegral D] [IsProper d]
    (hdim : topologicalKrullDim D ≤ 1) (y : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType y] [IsSeparated y]
    (f : D ⟶ Y) (hf : f ≫ y = d) (hn : ¬ (Set.range f).Subsingleton) : IsFinite f := by
  let : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
  let : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace d
  let : AlgebraicGeometry.IsNoetherian D := ⟨⟩
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace y
  have : IsProper (f ≫ y) := by rw [hf]; infer_instance
  have : IsProper f := IsProper.of_comp f y
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsFinite)
  intro z
  obtain ⟨v, hvz, hv⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty z |>.mono subset_closure) isClosed_closure.isLocallyClosed
  have hzv : z ⤳ v := specializes_iff_mem_closure.mpr hvz
  have hpre : IsClosed (f ⁻¹' {v}) := hv.preimage f.continuous
  have hne : f ⁻¹' {v} ≠ Set.univ := by
    intro heq
    apply hn
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have ha : f a = v := by
      have : a ∈ f ⁻¹' {v} := heq.symm ▸ Set.mem_univ a
      exact this
    have hb : f b = v := by
      have : b ∈ f ⁻¹' {v} := heq.symm ▸ Set.mem_univ b
      exact this
    exact ha.trans hb.symm
  have hfin := PhilipponCurvePrincipalDivisor.finite_of_isClosed_ne_univ hdim hpre hne
  obtain ⟨V, hvV, hV⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f v hfin
  exact ⟨V, hzv.mem_open V.isOpen hvV, hV⟩

lemma not_subsingleton_smooth_curve
    {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) [IsIntegral C] [SmoothOfRelativeDimension 1 c] :
    ¬ Subsingleton C := by
  intro h
  let := h
  have hx : IsClosed ({genericPoint C} : Set C) := by
    have : ({genericPoint C} : Set C) = Set.univ :=
      Set.eq_univ_iff_forall.mpr (fun x => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))
    rw [this]
    exact isClosed_univ
  have hdim := SmoothOfRelativeDimension.ringKrullDim_stalk_eq_of_isClosed K c 1
    (genericPoint C) hx
  have hzero : ringKrullDim (C.presheaf.stalk (genericPoint C)) = 0 :=
    ringKrullDim_eq_zero_of_field C.functionField
  exact zero_ne_one (hzero.symm.trans hdim)

end PhilipponIntegralMultisection

theorem PhilipponIntegralMultisection.exists_integral_finite_multisection
    (K : Type u) [Field K] {C Z : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) [IsIntegral C] [IsProper c]
    [SmoothOfRelativeDimension 1 c] (p : Z ⟶ C) [IsProper p] [Surjective p] :
    ∃ (W : Scheme.{u}) (i : W ⟶ Z),
      IsIntegral W ∧ IsClosedImmersion i ∧ IsFinite (i ≫ p) ∧ Surjective (i ≫ p) := by
  classical
  let η := genericPoint C
  obtain ⟨z₀, hz₀⟩ := p.surjective η
  let q₀ : p.fiber η := (p.fiberHomeo η).symm ⟨z₀, hz₀⟩
  obtain ⟨q, _, hq⟩ := nonempty_inter_closedPoints
    (Z := (Set.univ : Set (p.fiber η))) ⟨q₀, trivial⟩ isClosed_univ.isLocallyClosed
  let z := p.fiberι η q
  let S : TopologicalSpace.Closeds Z := ⟨closure {z}, isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal S
  let W := I.subscheme
  let i : W ⟶ Z := I.subschemeι
  let g := i ≫ p
  have hsupport : (I.support : Set Z) = closure ({z} : Set Z) := by simp [I, S]
  letI : IsIntegral W := PhilipponIntegralMultisection.integral_reduced_closure z
  have hdim : topologicalKrullDim W ≤ 1 := by
    change topologicalKrullDim (I.support : Set Z) ≤ 1
    rw [hsupport]
    exact PhilipponIntegralMultisection.dimension_closure_of_closed_generic_fiber
      c (SmoothOfRelativeDimension.topologicalKrullDim_le c 1) p q hq
  let wz : W := ⟨z, by
    change z ∈ (I.support : Set Z)
    rw [hsupport]
    exact subset_closure (Set.mem_singleton z)⟩
  have hgen : g wz = η := by
    change p (p.fiberι η q) = η
    exact (p.fiberHomeo η q).property
  letI : Surjective g := by
    constructor
    have hc : IsClosed (Set.range g) := by
      simpa only [Set.image_univ] using g.isClosedMap _ isClosed_univ
    have hall : Set.univ ⊆ Set.range g := by
      rw [← genericPoint_spec C]
      exact closure_minimal (Set.singleton_subset_iff.mpr ⟨wz, hgen⟩) hc
    exact fun x => hall (Set.mem_univ x)
  have hn : ¬ (Set.range g).Subsingleton := by
    intro hs
    apply PhilipponIntegralMultisection.not_subsingleton_smooth_curve c
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := g.surjective x
    obtain ⟨b, rfl⟩ := g.surjective y
    exact hs (Set.mem_range_self a) (Set.mem_range_self b)
  have hfinite := PhilipponIntegralMultisection.finite_of_dimension_le_one
    (g ≫ c) hdim c g rfl hn
  exact ⟨W, i, inferInstance, inferInstance, hfinite, inferInstance⟩
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace PhilipponRegularCurveRationalMap

universe u

variable {X Y S : Scheme.{u}} [IsIntegral X]

private theorem fromFunctionField_of_stalk {x : X} (r : X ⟶ S) (s : Y ⟶ S)
    [LocallyOfFiniteType s] (g : Spec (X.presheaf.stalk x) ⟶ Y)
    (hg : g ≫ s = X.fromSpecStalk x ≫ r) :
    (Scheme.PartialMap.ofFromSpecStalk r s g hg).fromFunctionField =
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ g := by
  let q := Scheme.PartialMap.ofFromSpecStalk r s g hg
  have hx : x ∈ q.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk r s g hg
  have hn : genericPoint X ∈ q.domain := (genericPoint_specializes x).mem_open q.domain.2 hx
  have hq : q.fromSpecStalkOfMem hx = g :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk r s g hg
  let j := Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))
  calc
    q.fromFunctionField = j ≫ q.fromSpecStalkOfMem hx := by
      change q.fromSpecStalkOfMem hn = j ≫ q.fromSpecStalkOfMem hx
      simp only [Scheme.PartialMap.fromSpecStalkOfMem, ← Category.assoc]
      apply congrArg (· ≫ q.hom)
      apply (cancel_mono q.domain.ι).mp
      simp [j]
    _ = j ≫ g := congrArg (j ≫ ·) hq

/-- A generic map into a proper scheme extends when all local rings of the
integral source are valuation rings. -/
theorem exists_extension [S.IsSeparated] [Y.IsSeparated]
    (r : X ⟶ S) (s : Y ⟶ S) [IsProper s]
    (hval : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (g : Spec X.functionField ⟶ Y) (hg : g ≫ s = X.fromSpecStalk (genericPoint X) ≫ r) :
    ∃ f : X ⟶ Y, f ≫ s = r ∧ X.fromSpecStalk (genericPoint X) ≫ f = g := by
  let : X.Over S := ⟨r⟩
  let : Y.Over S := ⟨s⟩
  let e := Scheme.RationalMap.equivFunctionField r s
  let q : X.RationalMap Y := (e ⟨g, hg⟩).val
  have hq : q.fromFunctionField = g :=
    Scheme.RationalMap.fromFunctionField_ofFunctionField r s g hg
  let : q.IsOver S := (Scheme.RationalMap.isOver_iff (S := S)).mpr (e ⟨g, hg⟩).property
  have hproper : ValuativeCriterion s := by
    have hs : IsProper s := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hs
    exact hs.1.1.1
  have hdom : q.domain = ⊤ := by
    apply top_unique
    intro x _
    let : ValuationRing (X.presheaf.stalk x) := hval x
    let d : ValuativeCommSq s :=
      { R := X.presheaf.stalk x
        K := X.functionField
        i₁ := g
        i₂ := X.fromSpecStalk x ≫ r
        commSq := ⟨by
          change g ≫ s = Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
            X.fromSpecStalk x ≫ r
          rwa [Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]⟩ }
    let : d.commSq.HasLift := hproper.existence d
    have hbottom : d.commSq.lift ≫ s = X.fromSpecStalk x ≫ r := d.commSq.fac_right
    let p := Scheme.PartialMap.ofFromSpecStalk r s d.commSq.lift hbottom
    refine Scheme.RationalMap.mem_domain.mpr
      ⟨p, Scheme.PartialMap.mem_domain_ofFromSpecStalk r s _ hbottom, ?_⟩
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [hq, Scheme.RationalMap.fromFunctionField_toRationalMap,
      fromFunctionField_of_stalk r s _ hbottom]
    exact d.commSq.fac_left
  let p := q.toPartialMap
  let i := X.isoOfEq (show p.domain = ⊤ from hdom)
  let f := X.topIso.inv ≫ i.inv ≫ p.hom
  have he : p = f.toPartialMap := by
    apply Scheme.PartialMap.ext _ _ hdom
    change p.hom = i.hom ≫ X.topIso.hom ≫ X.topIso.inv ≫ i.inv ≫ p.hom
    simp
  refine ⟨f, ?_, ?_⟩
  · have hp : p.hom ≫ s = p.domain.ι ≫ r := by
      exact (Scheme.Hom.isOver_iff (S := S)).mp (inferInstance : p.IsOver S)
    dsimp only [f]
    have hi : i.inv ≫ p.domain.ι = (⊤ : X.Opens).ι := by simp [i]
    rw [Category.assoc, Category.assoc, hp, ← Category.assoc i.inv, hi,
      ← Category.assoc, X.toIso_inv_ι, Category.id_comp]
  · have hf : f.toRationalMap = q := by
      change f.toPartialMap.toRationalMap = q
      rw [← he]
      exact q.toRationalMap_toPartialMap
    simpa using (congrArg Scheme.RationalMap.fromFunctionField hf).trans hq

private theorem valuationRing_stalk (K : Type u) [Field K] (r : X ⟶ Spec (.of K))
    [Smooth r] (hr : topologicalKrullDim X ≤ 1) (x : X) :
    ValuationRing (X.presheaf.stalk x) := by
  by_cases hx : x = genericPoint X
  · subst x
    exact inferInstanceAs (ValuationRing X.functionField)
  · let : IsDiscreteValuationRing (X.presheaf.stalk x) :=
      PhilipponCurvePrincipalDivisor.discreteValuationRing_of_regular hr x hx
        (PhilipponSmoothSchemeRegular.stalk K r x)
    infer_instance

private theorem flat_of_dominant [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (hval : ∀ y : Y, ValuationRing (Y.presheaf.stalk y)) : Flat f := by
  apply (Flat.iff_flat_stalkMap f).mpr
  intro x
  let R := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let i : R →+* B := (f.stalkMap x).hom
  let : ValuationRing R := hval (f x)
  let : Algebra R B := i.toAlgebra
  have hi : Function.Injective i := by
    intro a b hab
    apply IsFractionRing.injective R Y.functionField
    apply (PhilipponCurvePrincipalDivisor.pullbackFunctionField f).injective
    rw [PhilipponCurvePrincipalDivisor.pullbackFunctionField_algebraMap f x,
      PhilipponCurvePrincipalDivisor.pullbackFunctionField_algebraMap f x]
    exact congrArg (algebraMap B X.functionField) hab
  change Module.Flat R B
  apply Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
  apply Submodule.isTorsionFree_iff_torsion_eq_bot.mp
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a b h
  change i a * b = 0 at h
  exact (mul_eq_zero.mp h).imp (fun ha => hi (ha.trans i.map_zero.symm)) id

/-- A dominant map at the generic point extends to a finite flat morphism
between smooth proper integral curves over a field. -/
theorem exists_finite_flat_extension (K : Type u) [Field K] [IsIntegral Y]
    (r : X ⟶ Spec (.of K)) [Smooth r] [IsProper r] (hr : topologicalKrullDim X ≤ 1)
    (s : Y ⟶ Spec (.of K)) [Smooth s] [IsProper s] (hs : topologicalKrullDim Y ≤ 1)
    (hY : ¬ Subsingleton Y) (g : Spec X.functionField ⟶ Y) [IsDominant g]
    (hg : g ≫ s = X.fromSpecStalk (genericPoint X) ≫ r) :
    ∃ f : X ⟶ Y, f ≫ s = r ∧ X.fromSpecStalk (genericPoint X) ≫ f = g ∧
      IsFinite f ∧ Flat f := by
  let : Y.IsSeparated := ⟨by
    rw [← terminal.comp_from s]
    infer_instance⟩
  obtain ⟨f, hf, he⟩ := exists_extension r s (valuationRing_stalk K r hr) g hg
  let : IsDominant f := ⟨g.denseRange.mono (by
    rw [← he]
    rintro _ ⟨x, rfl⟩
    exact ⟨X.fromSpecStalk (genericPoint X) x, rfl⟩)⟩
  have : IsProper (f ≫ s) := hf.symm ▸ (inferInstance : IsProper r)
  let : IsProper f := IsProper.of_comp f s
  have hsurj := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have hrange : ¬ (Set.range f).Subsingleton := by
    intro h
    apply hY
    rw [Set.range_eq_univ.mpr hsurj.surj] at h
    exact Set.subsingleton_univ_iff.mp h
  exact ⟨f, hf, he, PhilipponIntegralMultisection.finite_of_dimension_le_one r hr s f hf hrange,
    flat_of_dominant f (valuationRing_stalk K s hs)⟩

end PhilipponRegularCurveRationalMap
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory TopologicalSpace
open PhilipponProjectiveLineCharts (grading chartRing embedding)
attribute [local instance] MvPolynomial.gradedAlgebra

namespace PhilipponCurveToProjectiveLine

universe u

variable (K : Type u) [Field K]

noncomputable abbrev projectiveLine := Proj (grading K)

private theorem smooth_projection : Smooth (ProjSpace.π K 1) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (ProjSpace.affineOpenCover K 1).openCover]
  intro i
  rw [ProjSpace.affineOpenCover_f]
  let e := Spec.map (CommRingCat.ofHom
    (PhilipponProjectiveLineCharts.equiv K i).toRingEquiv.toRingHom)
  let : IsIso (CommRingCat.ofHom (PhilipponProjectiveLineCharts.equiv K i).toRingEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (PhilipponProjectiveLineCharts.equiv K i).bijective
  let : IsIso e := inferInstanceAs (IsIso (Spec.map _))
  apply (MorphismProperty.cancel_left_of_respectsIso @Smooth e _).mp
  change Smooth (e ≫ _ ≫ ProjSpace.π K 1)
  rw [← Category.assoc, ← show embedding K i = e ≫ _ from rfl,
    PhilipponProjectiveLineCharts.embedding_over]
  let : Algebra.Smooth K (MvPolynomial (Fin 1) K) := ⟨inferInstance, inferInstance⟩
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)

private theorem affineLine_dimension :
    topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin 1) K)) = 1 := by
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field K]
  simp

private theorem dimension_le_one : topologicalKrullDim (projectiveLine K) ≤ 1 := by
  rw [PhilipponIntegralDimension.dimension_eq_iSup_stalk]
  refine iSup_le fun x => ?_
  let U := (ProjSpace.affineOpenCover K 1).openCover
  obtain ⟨z, hz⟩ := U.covers x
  let i := U.idx x
  let C := Spec (.of (chartRing K i))
  let f : C ⟶ projectiveLine K := U.f i
  have he : f z = x := hz
  have hd : topologicalKrullDim C = 1 := by
    change topologicalKrullDim (PrimeSpectrum (chartRing K i)) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      ringKrullDim_eq_of_ringEquiv (PhilipponProjectiveLineCharts.equiv K i).toRingEquiv,
      ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact affineLine_dimension K
  rw [← he]
  exact (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap z)).commRingCatIsoToRingEquiv).le.trans
    ((PhilipponIntegralDimension.stalk_dimension_le z).trans_eq hd)

private theorem projectiveLine_not_subsingleton : ¬ Subsingleton (projectiveLine K) := by
  intro h
  let a := PhilipponProjectiveLinePoints.point (RingHom.id K) 0 0
  let b := PhilipponProjectiveLinePoints.point (RingHom.id K) 1 0
  let x : (Spec (.of K)) := IsLocalRing.closedPoint K
  let U := Proj.basicOpen (grading K) (MvPolynomial.X 0)
  have ha : a x ∈ U := by
    change x ∈ a ⁻¹ᵁ U
    dsimp only [a, U]
    rw [PhilipponProjectiveLinePoints.point_preimage_basicOpen]
    simp
  have hb : b x ∉ U := by
    change x ∉ b ⁻¹ᵁ U
    dsimp only [b, U]
    rw [PhilipponProjectiveLinePoints.point_preimage_basicOpen]
    simp
  exact hb (h.elim (a x) (b x) ▸ ha)

/-- Evaluation in the affine coordinate gives the specified point of the projective line. -/
theorem coordinate_point {L : Type u} [Field L] [Algebra K L] (i : Fin 2) (z : L) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun _ : Fin 1 => z)).toRingHom) ≫
        embedding K i = PhilipponProjectiveLinePoints.point (algebraMap K L) i z := by
  simp only [embedding, ← Category.assoc, ← Spec.map_comp, PhilipponProjectiveLinePoints.point]
  congr 1

variable {X : Scheme.{u}} [IsIntegral X] [Algebra K X.functionField]

/-- Over an algebraically closed ground field, an algebraic rational
function is constant and has zero order at every point. -/
theorem order_eq_zero_of_isAlgebraic [IsAlgClosed K] [IsLocallyNoetherian X]
    (r : X ⟶ Spec (.of K))
    (hbase : Spec.map (CommRingCat.ofHom (algebraMap K X.functionField)) =
      X.fromSpecStalk (genericPoint X) ≫ r)
    {z : X.functionField} (hz : IsAlgebraic K z) : X.ord z = 0 := by
  by_cases hn : z = 0
  · rw [hn, X.ord_zero]
  let F := IntermediateField.adjoin K ({z} : Set X.functionField)
  let : Algebra.IsAlgebraic K F := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  have hbot : F = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic F
  have hzF : z ∈ F := IntermediateField.subset_adjoin K _ (Set.mem_singleton z)
  rw [hbot] at hzF
  obtain ⟨c, hc⟩ : ∃ c : K, algebraMap K X.functionField c = z := hzF
  have hc' : c ≠ 0 := fun h => hn (hc.symm.trans (h ▸ map_zero _))
  let C := PhilipponCoefficientIdeal.coefficient r
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have he : C ≫ X.germToFunctionField ⊤ = CommRingCat.ofHom (algebraMap K X.functionField) := by
    refine (PhilipponCoefficientIdeal.coefficient_germ r (genericPoint X)).trans ?_
    apply Spec.map_injective
    rw [Spec.map_preimage, hbase]
  have hg : X.germToFunctionField ⊤ (C c) = z :=
    (congrArg (fun k : CommRingCat.of K ⟶ X.functionField => k c) he).trans hc
  rw [← hg]
  exact funext fun x => X.ord_of_isUnit ((isUnit_iff_ne_zero.mpr hc').map C.hom)
    (show x ∈ (⊤ : X.Opens) from trivial)

/-- A transcendental rational function gives a finite flat map to the
projective line, with its prescribed value on the generic point. -/
theorem exists_finite_flat_morphism (r : X ⟶ Spec (.of K)) [Smooth r] [IsProper r]
    (hr : topologicalKrullDim X ≤ 1)
    (hbase : Spec.map (CommRingCat.ofHom (algebraMap K X.functionField)) =
      X.fromSpecStalk (genericPoint X) ≫ r)
    (z : X.functionField) (hz : Transcendental K z) :
    ∃ f : X ⟶ projectiveLine K, f ≫ ProjSpace.π K 1 = r ∧
      X.fromSpecStalk (genericPoint X) ≫ f =
        Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun _ : Fin 1 => z)).toRingHom) ≫
          embedding K 0 ∧
      X.fromSpecStalk (genericPoint X) ≫ f =
        Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun _ : Fin 1 => z⁻¹)).toRingHom) ≫
          embedding K 1 ∧ IsFinite f ∧ Flat f := by
  let F := MvPolynomial.aeval (R := K) (fun _ : Fin 1 => z)
  let p := Spec.map (CommRingCat.ofHom F.toRingHom)
  let g := p ≫ embedding K 0
  have hi : Function.Injective F := algebraicIndependent_iff_injective_aeval.mp
    ((algebraicIndependent_unique_type_iff (R := K)).mpr hz)
  let : IsDominant p := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    ((RingHom.injective_iff_ker_eq_bot _).mp hi ▸ bot_le)⟩
  let : IsIntegral (projectiveLine K) := PhilipponAlterationProjection.projective_space_integral K 1
  let : IsDominant (embedding K 0) :=
    ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace _ (embedding K 0).isOpenMap⟩
  let : IsDominant g := inferInstanceAs (IsDominant (p ≫ embedding K 0))
  let : Smooth (ProjSpace.π K 1) := smooth_projection K
  have hg : g ≫ ProjSpace.π K 1 = X.fromSpecStalk (genericPoint X) ≫ r := by
    change (Spec.map (CommRingCat.ofHom F.toRingHom) ≫ embedding K 0) ≫ ProjSpace.π K 1 = _
    rw [← hbase, Category.assoc, PhilipponProjectiveLineCharts.embedding_over, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => MvPolynomial.aeval_C _ a
  obtain ⟨f, hf, he, hfin, hflat⟩ :=
    PhilipponRegularCurveRationalMap.exists_finite_flat_extension K r hr _
      (dimension_le_one K) (projectiveLine_not_subsingleton K) g hg
  have hn : z ≠ 0 := fun h => hz (h.symm ▸ (isAlgebraic_zero : IsAlgebraic K (0 : X.functionField)))
  refine ⟨f, hf, he, ?_, hfin, hflat⟩
  rw [he, show g = Spec.map (CommRingCat.ofHom F.toRingHom) ≫ embedding K 0 from rfl,
    coordinate_point K 0 z, coordinate_point K 1 z⁻¹]
  exact PhilipponProjectiveLinePoints.point_zero_eq_point_one (algebraMap K X.functionField)
    z z⁻¹ (mul_inv_cancel₀ hn)

end PhilipponCurveToProjectiveLine
end


end


