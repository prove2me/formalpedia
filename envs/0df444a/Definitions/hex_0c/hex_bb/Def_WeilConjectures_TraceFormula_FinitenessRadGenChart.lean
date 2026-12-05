-- Prove2me | Definitions.hex_0c.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessRadGenChart
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenChart
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:06.981151+00:00
-- url     : https://prove2.me/theorems/0cbb8934-6920-52e6-bda9-486c777052a1
-- title:
--   Affine charts of the cover over a standard chart of the projective line
-- statement:
--   - `cB`: the standard chart $\operatorname{Spec}B[X]\to\mathbb P^1_B$ (coordinates $i,j$); `QB` the cover restricted to it; `C0` its global sections and `theta0` $:B_0[X]\to$ `C0`, giving a pullback square (`isPullback_C0`).
--   - `algPolyMap`, `algC0`: the induced algebra structures.
--   - `integralClosureRingEquiv`: integral closures along compatible ring isomorphisms; `exists_normalization_SpecMap`: the normalization of $\operatorname{Spec}S\to\operatorname{Spec}R$ is $\operatorname{Spec}$ of the integral closure; `exists_isIntegral_of_factor`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_49.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Affine charts of the cover over a standard chart of the projective line -/

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section Q

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) (i j : Fin 2) (hij : i ≠ j)
  (B : Type) [CommRing B] [Algebra A B]

/-- The standard affine chart `Spec B[X] ⟶ ℙ¹_B` with coordinates `(i, j)`. -/
abbrev cB : Spec (.of B[X]) ⟶ P1 B := chartι (ULift.{0} ℤ) B i j hij

/-- The cover `U'B` restricted to the chart `cB`. -/
abbrev QB : Scheme.{0} := pullback (pB i0 p B ≫ jB i0 B) (cB i j hij B)

end Q

section BC

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]

/-- The ring of global sections of `QB`. -/
abbrev C0 : CommRingCat.{0} := Γ(QB i0 p i j hij B0, ⊤)

/-- The ring map `B₀[X] → C0` corresponding to `QB ⟶ Spec B₀[X]`. -/
def theta0 : CommRingCat.of B0[X] ⟶ C0 i0 p i j hij B0 :=
  Spec.preimage ((QB i0 p i j hij B0).isoSpec.inv ≫ pullback.snd _ _)

theorem isPullback_C0 :
    IsPullback ((QB i0 p i j hij B0).isoSpec.inv ≫ pullback.fst _ _)
      (Spec.map (theta0 i0 p i j hij B0)) (pB i0 p B0 ≫ jB i0 B0) (cB i j hij B0) := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ (QB i0 p i j hij B0).isoSpec.symm rfl ?_
  · rw [theta0, Spec.map_preimage, Category.assoc, Category.assoc, pullback.condition]
  · rw [theta0, Spec.map_preimage]
    rfl

variable (B' : Type) [CommRing B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']

/-- The `B₀[X]`-algebra structure on `B'[X]`. -/
abbrev algPolyMap : Algebra B0[X] B'[X] := (Polynomial.mapRingHom (algebraMap B0 B')).toAlgebra

/-- The `B₀[X]`-algebra structure on `C0` given by `theta0`. -/
abbrev algC0 : Algebra B0[X] (C0 i0 p i j hij B0) := (theta0 i0 p i j hij B0).hom.toAlgebra

end BC

section NormSpec

/-- Integral closures are isomorphic along compatible ring isomorphisms. -/
def integralClosureRingEquiv {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S]
    [CommRing S'] [Algebra R S] [Algebra R' S'] (eR : R ≃+* R') (eS : S ≃+* S')
    (h : ∀ r, eS (algebraMap R S r) = algebraMap R' S' (eR r)) :
    integralClosure R S ≃+* integralClosure R' S' where
  toFun x := ⟨eS x, x.2.map_of_comp_eq eR.toRingHom eS.toRingHom (RingHom.ext fun r ↦ (h r).symm)⟩
  invFun y := ⟨eS.symm y, y.2.map_of_comp_eq eR.symm.toRingHom eS.symm.toRingHom
    (RingHom.ext fun r ↦ by
      change algebraMap R S (eR.symm r) = eS.symm (algebraMap R' S' r)
      rw [eq_comm, RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply])⟩
  left_inv x := Subtype.ext (eS.symm_apply_apply x.1)
  right_inv y := Subtype.ext (eS.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul eS x.1 y.1)
  map_add' x y := Subtype.ext (map_add eS x.1 y.1)

set_option backward.isDefEq.respectTransparency false in

theorem exists_normalization_SpecMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    ∃ e : Spec (.of (integralClosure R S)) ≅
        (Spec.map (CommRingCat.ofHom (algebraMap R S))).normalization,
      e.hom ≫ (Spec.map (CommRingCat.ofHom (algebraMap R S))).fromNormalization =
        Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R S))) := by
  set f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let U : (Spec (.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let ι := f.normalizationOpenCover.f U
  have hι : IsIso ι := isIso_of_isOpenImmersion_of_opensRange_eq_top ι (by
    rw [← f.fromNormalization_preimage U]
    rfl)
  letI := (f.app U.1).hom.toAlgebra
  letI : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of S), ⊤) := (f.app U.1).hom.toAlgebra
  have hnat : ∀ r : R, (Scheme.ΓSpecIso (.of S)).inv (algebraMap R S r) =
      algebraMap Γ(Spec (.of R), ⊤) Γ(Spec (.of S), f ⁻¹ᵁ ⊤) ((Scheme.ΓSpecIso (.of R)).inv r) :=
    fun r ↦ by
      change ((CommRingCat.ofHom (algebraMap R S)) ≫ (Scheme.ΓSpecIso (.of S)).inv) r =
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop) r
      rw [Scheme.ΓSpecIso_inv_naturality]
  let ρ := integralClosureRingEquiv
    ((Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv : R ≃+* Γ(Spec (.of R), ⊤))
    ((Scheme.ΓSpecIso (.of S)).symm.commRingCatIsoToRingEquiv :
      S ≃+* Γ(Spec (.of S), f ⁻¹ᵁ ⊤)) hnat
  refine ⟨Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso ρ.symm).op ≪≫ asIso ι, ?_⟩
  change Spec.map (CommRingCat.ofHom ρ.symm.toRingHom) ≫ ι ≫ f.fromNormalization = _
  rw [Scheme.Hom.ι_fromNormalization, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  change (Scheme.ΓSpecIso (.of S)).hom (algebraMap Γ(Spec (.of R), ⊤) Γ(Spec (.of S), f ⁻¹ᵁ ⊤)
    ((Scheme.ΓSpecIso (.of R)).inv r)) = algebraMap R S r
  rw [← hnat]
  simp

end NormSpec

section ChartXB

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B']

end ChartXB

section C0Facts

theorem exists_isIntegral_of_factor {R S : CommRingCat.{0}} (φ : R ⟶ S) (r : R) {W : Scheme.{0}}
    (a : Spec S ⟶ W) (v : W ⟶ Spec R) [IsOpenImmersion v] [IsFinite a]
    (hv : Set.range v = {x | r ∉ x.asIdeal}) (h : a ≫ v = Spec.map φ) (s : S) :
    letI := φ.hom.toAlgebra
    ∃ n : ℕ, IsIntegral R (φ r ^ n * s) := by
  letI := φ.hom.toAlgebra
  let l := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))
  have hl : Set.range l = {x | r ∉ x.asIdeal} := by
    have := PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
    ext x
    exact Set.ext_iff.mp this x
  let e := IsOpenImmersion.isoOfRangeEq v l (hv.trans hl.symm)
  have he : e.hom ≫ l = v := IsOpenImmersion.isoOfRangeEq_hom_fac v l _
  let ψ := Spec.preimage (a ≫ e.hom)
  have hψ : Spec.map ψ = a ≫ e.hom := Spec.map_preimage _
  have hcomp : CommRingCat.ofHom (algebraMap R (Localization.Away r)) ≫ ψ = φ := by
    rw [← Spec.map_inj, Spec.map_comp, hψ, Category.assoc, he, h]
  have hfin : ψ.hom.Finite := (IsFinite.SpecMap_iff ψ).mp (hψ ▸ inferInstance)
  letI := ψ.hom.toAlgebra
  have : IsScalarTower R (Localization.Away r) S := IsScalarTower.of_algebraMap_eq fun x ↦
    (congr($hcomp x)).symm
  have hint : IsIntegral (Localization.Away r) s := hfin.to_isIntegral s
  obtain ⟨⟨m, n, rfl⟩, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers r) s hint
  refine ⟨n, ?_⟩
  rwa [Submonoid.smul_def, Algebra.smul_def, map_pow] at hm

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p]
  (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]

theorem specMap_theta0 :
    Spec.map (theta0 i0 p i j hij B0) = (QB i0 p i j hij B0).isoSpec.inv ≫ pullback.snd _ _ := by
  rw [theta0, Spec.map_preimage]

theorem etale_theta0 : (theta0 i0 p i j hij B0).hom.Etale := by
  rw [← HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale), specMap_theta0]
  infer_instance

variable (g0 : B0[X])
  (hg0 : (cB i j hij B0) ⁻¹' Set.range (jB i0 B0) = {x | g0 ∉ x.asIdeal})

include hg0 in

theorem isUnit_theta0 : IsUnit ((theta0 i0 p i j hij B0).hom g0) := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(theta0 i0 p i j hij B0).hom g0})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let y : Spec (C0 i0 p i j hij B0) := ⟨M, hM.isPrime⟩
  have hy : Spec.map (theta0 i0 p i j hij B0) y ∈ {x | g0 ∉ x.asIdeal} := by
    rw [← hg0, Set.mem_preimage, specMap_theta0, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      ← pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  exact hy (hle (Ideal.subset_span rfl))

theorem isDomain_C0 [IsIntegral (U'B i0 p B0)] [Nonempty (QB i0 p i j hij B0)] :
    IsDomain (C0 i0 p i j hij B0) := by
  have : IsIntegral (QB i0 p i j hij B0) :=
    isIntegral_of_isOpenImmersion (pullback.fst (pB i0 p B0 ≫ jB i0 B0) (cB i j hij B0))
  infer_instance

end C0Facts

end WeilConjectures.TraceFormula.Finiteness


