-- Prove2me | solution 1 for WeilConjectures.Etale.chartDatum_point_trace_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:06:09.481025+00:00
-- url     : https://prove2.me/submissions/53c7e648-759c-42be-9238-a4641a57d242

import Mathlib
import Definitions.hex_31.hex_e0.Def_WeilConjectures_Etale_ChartDatum_RecOnHeavy
import Theorems.hex_eb.hex_83.Thm_WeilConjectures_Etale_locallyProjective_of_finite_source
import Theorems.hex_4f.hex_42.Thm_WeilConjectures_Etale_pushforwardIso_unit_const
import Theorems.hex_8c.hex_f2.Thm_WeilConjectures_Etale_relativeChartAt_zero_unit

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartDatum_point_trace_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private theorem map_isIso' {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {X Y : 𝒞} (f : X ⟶ Y)
    (h : IsIso f) : IsIso (F.map f) := inferInstance

private theorem app_isIso' {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {F G : 𝒞 ⥤ 𝒟} (α : F ⟶ G)
    (h : IsIso α) (X : 𝒞) : IsIso (α.app X) := inferInstance

private theorem isIso_of_comp_eq_id' {𝒞 : Type*} [Category 𝒞] {X Y : 𝒞} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : f ≫ g = 𝟙 X) (hg : IsIso g) : IsIso f := by
  have : IsIso (f ≫ g) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right f g

private theorem isIso_of_comp_eq_iso {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f ≫ g = h) (hg : IsIso g) (hh : IsIso h) : IsIso f := by
  have : IsIso (f ≫ g) := by rw [e]; infer_instance
  exact IsIso.of_isIso_comp_right f g

private theorem isIso_affineZero (K : Type) [Field K] :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K)))) := by
  have hb : Function.Bijective (algebraMap K (MvPolynomial (Fin 0) K)) := by
    have : ⇑(algebraMap K (MvPolynomial (Fin 0) K)) = ⇑(MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm := by
      funext r
      have h := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.commutes r
      rw [Algebra.algebraMap_self, RingHom.id_apply] at h
      exact h.symm
    rw [this]
    exact (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.bijective
  have : IsIso (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hb
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in

/-- In dimension zero, a chart datum at a point has bijective base trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {U P W : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) (ι : W ⟶ U) [IsOpenImmersion ι] [IsIso (ι ≫ j ≫ p)] :
    ∃ D : ChartDatum K 0 j p ι, ∀ ν : ℕ, IsIso (chartBaseTrace ℓ hℓ 0 j p hp ι D ν) := by
  have hπ := isIso_affineZero K

  have hsub : Subsingleton W := ⟨fun x y => (asIso (ι ≫ j ≫ p)).hom.homeomorph.injective (Subsingleton.elim _ _)⟩
  have hnoeth : TopologicalSpace.NoetherianSpace W :=
    (TopologicalSpace.noetherianSpace_iff_of_homeomorph (asIso (ι ≫ j ≫ p)).hom.homeomorph).mpr
      (inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum K)))

  have hu : ((ι ≫ j ≫ p) ≫ inv (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) = ι ≫ j ≫ p := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hfin : IsFinite (((ι ≫ j ≫ p) ≫ inv (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K)))) := by
    rw [hu]; infer_instance
  have hlp : LocallyProjective K ((ι ≫ j ≫ p) ≫ inv (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))) :=
    locallyProjective_of_finite_source K _ (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))
  let D : ChartDatum K 0 j p ι :=
    { u := (ι ≫ j ≫ p) ≫ inv (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))
      hu := hu
      a := { P := W, j := 𝟙 W, p := (ι ≫ j ≫ p) ≫ inv (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))
             fac := Category.id_comp _ }
      ha := hlp
      noeth := hnoeth }
  refine ⟨D, fun ν => ?_⟩

  have hci : IsClosedImmersion (canonicalModel j p ι).j :=
    isClosedImmersion_of_comp_eq_id (p ≫ inv (ι ≫ j ≫ p)) (ι ≫ j)
      (by rw [← Category.assoc, Category.assoc ι j p, IsIso.hom_inv_id])
  have hcp : IsIso ((canonicalModel j p ι).j ≫ (canonicalModel j p ι).p) := by
    change IsIso ((ι ≫ j) ≫ p)
    rw [Category.assoc]
    infer_instance
  have : TopologicalSpace.NoetherianSpace W := D.noeth

  have hunit : ∀ μ : ℕ, IsIso ((smallEtalePullbackPushforwardAdjunction
      ((canonicalModel j p ι).j ≫ (canonicalModel j p ι).p)).unit.app ((CurveTr.Dsh ℓ (Spec (.of K))).obj μ)) :=
    fun μ => isIso_of_comp_eq_id' _ _
      (pushforwardIso_unit_const (asIso ((canonicalModel j p ι).j ≫ (canonicalModel j p ι).p)).symm
        ((CurveTr.Lseq ℓ).obj μ)) (by repeat' (first | exact inferInstance | refine IsIso.comp_isIso' ?_ ?_ | refine map_isIso' _ _ ?_ | refine app_isIso' _ ?_ _))

  have hR : ∀ μ : ℕ, IsIso ((relativeChartAt ℓ hℓ K 0 D.u D.a D.ha (relativePolynomialModel K K 0)
      (relativePolynomialModel_locallyProjective K K 0) D.hu (canonicalModel j p ι) hp).app μ) :=
    fun μ => isIso_of_comp_eq_iso _ _ _
      (relativeChartAt_zero_unit ℓ hℓ D.u D.a D.ha (relativePolynomialModel K K 0)
        (relativePolynomialModel_locallyProjective K K 0) D.hu (canonicalModel j p ι) hp μ) (by repeat' (first | exact inferInstance | refine IsIso.comp_isIso' ?_ ?_ | refine map_isIso' _ _ ?_ | refine app_isIso' _ ?_ _))
        (by repeat' (first | exact inferInstance | refine IsIso.comp_isIso' ?_ ?_ | refine map_isIso' _ _ ?_ | refine app_isIso' _ ?_ _))
  have : IsIso (relativeChartAt ℓ hℓ K 0 D.u D.a D.ha (relativePolynomialModel K K 0)
      (relativePolynomialModel_locallyProjective K K 0) D.hu (canonicalModel j p ι) hp) :=
    NatIso.isIso_of_isIso_app _
  have hL : IsIso (chartBaseLevels ℓ hℓ 0 j p hp ι D) := by
    simp only [chartBaseLevels, modelTraceLevels]
    repeat' (first | exact inferInstance | refine IsIso.comp_isIso' ?_ ?_ | refine map_isIso' _ _ ?_ | refine app_isIso' _ ?_ _)
  simp only [chartBaseTrace]
  repeat' (first | exact inferInstance | refine IsIso.comp_isIso' ?_ ?_ | refine map_isIso' _ _ ?_ | refine app_isIso' _ ?_ _)

end WeilConjectures.Etale
end

end
