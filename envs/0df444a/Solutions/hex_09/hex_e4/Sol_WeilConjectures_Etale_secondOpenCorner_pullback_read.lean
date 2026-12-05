-- Prove2me | solution 1 for WeilConjectures.Etale.secondOpenCorner_pullback_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T08:24:12.065572+00:00
-- url     : https://prove2.me/submissions/21df57d1-8b05-4a84-a1f0-0edcf998e997

import Mathlib
import Theorems.hex_d7.hex_22.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_le
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app
import Theorems.hex_5b.hex_11.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_congr_u
import Theorems.hex_94.hex_37.Thm_WeilConjectures_Etale_higherShriekBaseChange_naturality
import Theorems.hex_b3.hex_6d.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_baseChange
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_4a.hex_b3.Thm_WeilConjectures_Etale_lerayShriekCorner_outerIdentity_theta
import Theorems.hex_ab.hex_fe.Thm_WeilConjectures_Etale_openCounitLevels_baseChange
import Theorems.hex_fd.hex_95.Thm_WeilConjectures_Etale_openCounitLevels_id_read
import Theorems.hex_c4.hex_79.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.secondOpenCorner_pullback_read`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem ab1 {𝒞 : Type*} [Category* 𝒞] {A2 A3 A4 A5 B1 B2 C1 : 𝒞} {σRT : A2 ⟶ A3} {σκ : A3 ⟶ A4}
    {c : A4 ⟶ A5} {bk0 : A3 ⟶ B1} {rc : B1 ⟶ B2} {k1 : B2 ⟶ A5} {bkR : A2 ⟶ C1} {rvT : C1 ⟶ B1}
    (h3 : σκ ≫ c = bk0 ≫ rc ≫ k1) (h2 : σRT ≫ bk0 = bkR ≫ rvT) : σRT ≫ σκ ≫ c = bkR ≫ rvT ≫ rc ≫ k1 := by
  rw [h3, reassoc_of% h2]

private theorem ab2 {𝒞 : Type*} [Category* 𝒞] {A2 A5 B1 B2 C1 C2 : 𝒞} {X : A2 ⟶ A5} {bkR : A2 ⟶ C1}
    {rvT : C1 ⟶ B1} {rc : B1 ⟶ B2} {k1 : B2 ⟶ A5} {rbir : C1 ⟶ C2} {rT : C2 ⟶ B2}
    (s : X = bkR ≫ rvT ≫ rc ≫ k1) (h4 : rvT ≫ rc = rbir ≫ rT) : X = bkR ≫ rbir ≫ rT ≫ k1 := by
  rw [s, reassoc_of% h4]

private theorem ab3 {𝒞 : Type*} [Category* 𝒞] {A1 A2 A5 B2 C1 C2 D1 : 𝒞} {X : A2 ⟶ A5} {σE : A1 ⟶ A2}
    {bkR : A2 ⟶ C1} {rbir : C1 ⟶ C2} {rT : C2 ⟶ B2} {k1 : B2 ⟶ A5} {bjp : A1 ⟶ D1} {e' : D1 ⟶ C2}
    (s : X = bkR ≫ rbir ≫ rT ≫ k1) (h1 : σE ≫ bkR ≫ rbir = bjp ≫ e') : σE ≫ X = bjp ≫ e' ≫ rT ≫ k1 := by
  rw [s, reassoc_of% h1]

private theorem ab5 {𝒞 : Type*} [Category* 𝒞] {A1 A5 B2 C2 D1 D0 : 𝒞} {Y : A1 ⟶ A5} {bjp : A1 ⟶ D1}
    {e' : D1 ⟶ C2} {rT : C2 ⟶ B2} {k : B2 ⟶ A5} {e0 : D1 ⟶ D0} {Tν : D0 ⟶ A5}
    (s : Y = bjp ≫ e' ≫ rT ≫ k) (hB : e' ≫ rT ≫ k = e0 ≫ Tν) : Y = bjp ≫ e0 ≫ Tν := by
  rw [s, hB]

private theorem ab6 {𝒞 : Type*} [Category* 𝒞] {A0 A1 A5 D1 D0 : 𝒞} {σeqh : A0 ⟶ A1} {Y : A1 ⟶ A5}
    {bjp : A1 ⟶ D1} {e0 : D1 ⟶ D0} {Tν : D0 ⟶ A5} {β : A0 ⟶ D0}
    (s : Y = bjp ≫ e0 ≫ Tν) (hd : σeqh ≫ bjp ≫ e0 = β) : σeqh ≫ Y = β ≫ Tν := by
  rw [s, ← reassoc_of% hd]

private theorem oz_eq {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j]
    [IsFinite p] (A : SmallEtaleAbelianSheaf U) :
    (openFiniteModelZeroIso j p (2 * 0) rfl).hom.app A =
      ((openFiniteModelHigherZeroIso j p).hom.app A : (RfShriek.higher j p (2 * 0)).obj A ⟶ _) := by
  simp only [openFiniteModelZeroIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom]
  exact Category.id_comp _

private theorem rj_deg (ℓ : ℕ) [Fact ℓ.Prime] {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U}
    {v : Y' ⟶ Y} (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (m n : ℕ) (H : m = n) (ν : ℕ)
    (H' : (CurveTr.Dsh ℓ U' ⋙ RfShriek.higher j' p' n).obj ν = (RfShriek.higher j' p' m).obj ((CurveTr.Dsh ℓ U').obj ν)) :
    (smallEtalePullback v).map ((eqToHom (congrArg (fun n ↦ CurveTr.Dsh ℓ U ⋙ RfShriek.higher j p n) H)).app ν) ≫
      (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP n).app ν ≫ eqToHom H' =
    (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP m).app ν := by
  subst H
  simp

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Restriction to an open copy of the second open corner -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A' : Type} [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A']
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (e : ℕ)
    (χ : A' →ₐ[K] B)
    (σ : Spec (.of B) ⟶ Spec (.of A')) [IsOpenImmersion σ]
    (hσ : Spec.map (CommRingCat.ofHom χ.toRingHom) = σ)
    (σ' : Spec (.of (MvPolynomial (Fin e) B)) ⟶ Spec (.of (MvPolynomial (Fin e) A'))) [IsOpenImmersion σ']
    (hσ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) χ.toRingHom)) = σ')
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) B)))]
    [IsLocallyNoetherian (Spec (.of A'))]
    (w : Spec (.of A') ⟶ Spec (.of K))
    (hS : IsUnit (ℓ : Γ(Spec (.of A'), ⊤)))
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p) [LocallyOfFiniteType (C'.p ≫ w)]
    [LocallyOfFiniteType (𝟙 (Spec (.of A')) ≫ w)]
    (C'σ : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin e) B)))))
    (hC'σ : LocallyProjective K C'σ.p) {vσ : C'σ.P ⟶ C'.P}
    (hJσ : IsPullback σ' C'σ.j C'.j vσ) (hPσ : IsPullback vσ C'σ.p C'.p σ)
    (hJ' : IsPullback (𝟙 _) C'σ.j (σ' ≫ C'.j) vσ)
    (hσ1 : LocallyProjective K (𝟙 (Spec (.of A'))))
    (h₄ : (σ' ≫ C'.j) ≫ C'.p = ((C'σ.j ≫ C'σ.p) ≫ σ) ≫ 𝟙 (Spec (.of A')))
    (he₂ : ∀ s : Spec (.of A'), topologicalKrullDim ↥((σ ≫ 𝟙 (Spec (.of A'))).base ⁻¹' {s}) ≤ (0 : ℕ))
    [∀ x, ((lerayShriekAb C'σ.j C'σ.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ν : ℕ) :
    (smallEtalePullback σ).map
        ((eqToHom (congrArg (fun n ↦ CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙
              RfShriek.higher (σ' ≫ C'.j) C'.p n) (by omega : 2 * e = 2 * (0 + e))) ≫
            (lerayShriekCorner w (σ' ≫ C'.j) C'.p σ (𝟙 (Spec (.of A'))) C'σ.j C'σ.p hC' hσ1 hC'σ h₄ 0 e ℓ
              he₂ hS (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))))
              (constantLevelComplex_isLevel ℓ (Spec (.of (MvPolynomial (Fin e) B))))
              (fun x b => constantLevelShriek_isPrimary ℓ C'σ.j C'σ.p x b)).hom).app ν ≫
          (RfShriek.higher σ (𝟙 (Spec (.of A'))) (2 * 0)).map
            ((relativeAffineSpaceTop ℓ hℓ B e C'σ hC'σ).hom.app ν) ≫
          (openCounitLevels ℓ σ).app ν) ≫
        (constIso σ ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ (σ' ≫ C'.j) C'.p C'σ.j C'σ.p hJ' hPσ (2 * e)).app ν ≫
        (relativeAffineSpaceTop ℓ hℓ B e C'σ hC'σ).hom.app ν := by
  set vY : Spec (.of B) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (AlgHom.id K B).toRingHom)
  set T := relativeAffineSpaceTop ℓ hℓ B e C'σ hC'σ
  set L := (CurveTr.Lseq ℓ).obj ν
  haveI : LocallyOfFiniteType w := by rw [← Category.id_comp w]; infer_instance
  haveI : LocallyOfFiniteType (C'σ.p ≫ σ ≫ w) := inferInstance
  haveI : LocallyOfFiniteType (𝟙 (Spec (.of B)) ≫ σ ≫ w) := inferInstance
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  haveI : IsLocallyNoetherian (Spec (.of B)) := inferInstance
  haveI : TopologicalSpace.NoetherianSpace (Spec (.of B)) := inferInstance
  haveI : IsProper (𝟙 (Spec (.of B))) := IsProper.instOfIsFinite _
  have hq' : LocallyProjective K (𝟙 (Spec (.of B))) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (σ ≫ w) (𝟙 _)
  have hvY : vY = 𝟙 _ :=
    (congrArg Spec.map (CommRingCat.ofHom_id (R := B))).trans (Spec.map_id _)
  have h' : C'σ.j ≫ C'σ.p = ((C'σ.j ≫ C'σ.p) ≫ 𝟙 (Spec (.of B))) ≫ 𝟙 (Spec (.of B)) := by simp
  have hK : IsPullback vY (𝟙 (Spec (.of B))) σ σ := by rw [hvY]; exact IsKernelPair.id_of_mono σ
  have hQ : IsPullback σ (𝟙 (Spec (.of B))) (𝟙 (Spec (.of A'))) σ := IsPullback.id_vert σ
  have hI : IsPullback (𝟙 (Spec (.of (MvPolynomial (Fin e) B)))) C'σ.j C'σ.j (𝟙 C'σ.P) := IsPullback.id_horiz C'σ.j
  have hR : IsPullback (𝟙 C'σ.P) C'σ.p C'σ.p vY := by rw [hvY]; exact IsPullback.id_horiz C'σ.p
  have hu7 : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (AlgHom.id K B).toRingHom)) = 𝟙 (Spec (.of (MvPolynomial (Fin e) B))) := by
    have : MvPolynomial.map (σ := Fin e) (AlgHom.id K B).toRingHom = RingHom.id _ := RingHom.ext MvPolynomial.map_id
    rw [this]
    exact (congrArg Spec.map CommRingCat.ofHom_id).trans (Spec.map_id _)
  have hJ7 : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (AlgHom.id K B).toRingHom)))
      C'σ.j C'σ.j (𝟙 C'σ.P) := by rw [hu7]; exact IsPullback.id_horiz C'σ.j
  have hd' : ∀ s : Spec (.of B), topologicalKrullDim ↥((𝟙 (Spec (.of B)) ≫ 𝟙 (Spec (.of B))).base ⁻¹' {s}) ≤ (0 : ℕ) := by
    intro s
    have hdis := (𝟙 (Spec (.of B)) ≫ 𝟙 (Spec (.of B))).isDiscrete_preimage_singleton s
    have : DiscreteTopology ↥((𝟙 (Spec (.of B)) ≫ 𝟙 (Spec (.of B))).base ⁻¹' {s}) :=
      isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  haveI : SmoothOfRelativeDimension e (C'σ.j ≫ C'σ.p) := C'σ.fac.symm ▸ relativePolynomial_smooth B e
  have he : ∀ y : Spec (.of B), topologicalKrullDim ↥((C'σ.j ≫ C'σ.p).base ⁻¹' {y}) ≤ e := fun y =>
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C'σ.j ≫ C'σ.p) e y
  have hY : IsUnit (ℓ : Γ(Spec (.of B), ⊤)) := by
    have := hS.map σ.appTop.hom
    rwa [map_natCast] at this

  have h1 := lerayNativeLevelsNatIso_baseChange w (σ ≫ w) hC' hσ1 hC'σ h₄ hC'σ hq' hC'σ h'
    (vX := 𝟙 (Spec (.of (MvPolynomial (Fin e) B)))) (vP := vσ) (vQ := σ) (vY := vY) (vM := 𝟙 C'σ.P) (vS := σ)
    hJ' hPσ hK hQ hI hR 0 e ℓ he₂ hd' he he hY hY hS hY _ rfl _ rfl ν
  rw [lerayNativeLevelsNatIso_eq_shriekCorner w (σ' ≫ C'.j) C'.p σ (𝟙 _) C'σ.j C'σ.p hC' hσ1 hC'σ h₄ 0 e ℓ
      he₂ he hY hS,
    lerayNativeLevelsNatIso_eq_shriekCorner (σ ≫ w) C'σ.j C'σ.p (𝟙 _) (𝟙 _) C'σ.j C'σ.p hC'σ hq' hC'σ h' 0 e ℓ
      hd' he hY hY] at h1

  have h2 := higherShriekBaseChange_naturality σ (𝟙 (Spec (.of A'))) (𝟙 (Spec (.of B))) (𝟙 (Spec (.of B))) hK hQ
    0 (F := (RfShriek.higher C'σ.j C'σ.p (2 * e)).obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))).obj ν))
    (G := (CurveTr.Dsh ℓ (Spec (.of B))).obj ν) (T.hom.app ν)

  have h3 := openCounitLevels_baseChange ℓ σ (𝟙 (Spec (.of B))) hK hQ ν
  rw [higherShriekBaseChangeLevels_app, Category.assoc] at h3

  have b7 := relativeAffineSpaceTop_baseChange ℓ hℓ (AlgHom.id K B) e C'σ hC'σ C'σ hC'σ hJ7 hR ν
  rw [higherShriekBaseChangeLevels_congr_u ℓ C'σ.j C'σ.p C'σ.j C'σ.p hu7 hJ7 hI hR] at b7
  have h4 : (RfShriek.higher (𝟙 (Spec (.of B))) (𝟙 (Spec (.of B))) (2 * 0)).map ((smallEtalePullback vY).map (T.hom.app ν)) ≫
      (RfShriek.higher (𝟙 (Spec (.of B))) (𝟙 (Spec (.of B))) (2 * 0)).map (constIso vY L).hom =
      (RfShriek.higher (𝟙 (Spec (.of B))) (𝟙 (Spec (.of B))) (2 * 0)).map
          ((higherShriekBaseChangeLevels ℓ C'σ.j C'σ.p C'σ.j C'σ.p hI hR (2 * e)).app ν) ≫
        (RfShriek.higher (𝟙 (Spec (.of B))) (𝟙 (Spec (.of B))) (2 * 0)).map (T.hom.app ν) := by
    rw [← Functor.map_comp, ← Functor.map_comp, b7]

  have h6 := openCounitLevels_id_read ℓ (Spec (.of B)) ν

  rw [NatTrans.comp_app, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  have s1 := ab1 h3 h2
  have s2 := ab2 s1 h4
  have s3 := ab3 s2 h1

  rw [← oz_eq] at h6
  rw [h6] at s3
  have hB := lerayShriekCorner_outerIdentity_theta ℓ (σ ≫ w) C'σ.j C'σ.p (𝟙 (Spec (.of B))) (𝟙 (Spec (.of B))) (Category.id_comp _)
    hC'σ hq' h' e hd' hY ν (T.hom.app ν)
  have s5 := ab5 s3 hB
  exact ab6 s5 (rj_deg ℓ (σ' ≫ C'.j) C'.p C'σ.j C'σ.p hJ' hPσ (2 * e) (2 * (0 + e)) (by omega) ν
    (by rw [Nat.zero_add]; rfl))

end WeilConjectures.Etale
end

end
