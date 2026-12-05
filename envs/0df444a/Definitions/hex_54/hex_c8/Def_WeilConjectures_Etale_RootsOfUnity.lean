-- Prove2me | Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
-- name    : WeilConjectures_Etale_RootsOfUnity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:56:28.725971+00:00
-- url     : https://prove2.me/theorems/54c84ef3-caa6-5def-affe-a1587f3dc3e2
-- title:
--   The constant sheaf Z/N is isomorphic to μ_N over a field containing a primitive N-th root of unity
-- statement:
--   Let $K$ be a field with a primitive $N$-th root of unity $\zeta$ and $X$ a $K$-scheme ($s:X\to\operatorname{Spec}K$).
--   - `toGamma`: $K\to\Gamma(U,\mathcal O)$ for étale $U\to X$; `zetaUnit`, `zetaHom`: $\mathbb Z/N\to K^\times$, $k\mapsto\zeta^k$ (injective); `ZN` is $\mathbb Z/N$ as an abelian group.
--   - `psiApp`, `psi`: the map from the constant presheaf $\mathbb Z/N$ to $\mathbb G_m$, $k\mapsto\zeta^k$, killed by $N$, locally injective; its image sieve contains every $N$-torsion section, using Lagrange interpolation (`lagrangeAt`) to split a section with $a^N=1$ on charts (`chartK`, `chartG`, `chartLoc`, `chartLocHom`).
--   - `constZN`, `phiGm`, `phi`: the induced map from the constant sheaf to $\mu_N=\ker(N:\mathbb G_m\to\mathbb G_m)$; it is locally injective and locally surjective (instances), hence an isomorphism, `constIsoMu`: $\underline{\mathbb Z/N}_X\cong\mu_N$.
-- source:
--   Auxiliary material of this formalization (étale cohomology), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The constant sheaf Z/N is isomorphic to μ_N over a field containing a primitive N-th root of unity -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of K))

/-- The structure map `K → Γ(U, ⊤)` for an étale `U` over the `K`-scheme `X`. -/
def toGamma (U : X.Etale) : K →+* Γ(U.left, ⊤) :=
  (U.hom ≫ s).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

lemma toGamma_map {U V : X.Etale} (g : V ⟶ U) (c : K) :
    g.left.appTop (toGamma s U c) = toGamma s V c := by
  have hw : g.left ≫ U.hom = V.hom := MorphismProperty.Over.w g
  simp only [toGamma, RingHom.coe_comp, Function.comp_apply]
  rw [← hw, Category.assoc, Scheme.Hom.comp_appTop]
  rfl

lemma toGamma_injective (U : X.Etale) [Nonempty U.left] : Function.Injective (toGamma s U) := by
  have : Nonempty (⊤ : U.left.Opens) := ⟨⟨Classical.arbitrary U.left, trivial⟩⟩
  exact (toGamma s U).injective

variable (N : ℕ) [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N)

/-- The primitive root `ζ` as a unit. -/
def zetaUnit : Kˣ := (hζ.isUnit (NeZero.ne N)).unit

/-- `k ↦ ζ^k`, `ℤ/N → K^×`. -/
def zetaHom : ZMod N →+ Additive Kˣ :=
  ZMod.lift N ⟨zmultiplesHom _ (Additive.ofMul (zetaUnit N hζ)), by
    simp only [zmultiplesHom_apply, natCast_zsmul]
    rw [← ofMul_pow]
    have : zetaUnit N hζ ^ N = 1 := Units.ext (by simp [zetaUnit, hζ.pow_eq_one])
    rw [this, ofMul_one]⟩

lemma zetaHom_natCast (m : ℕ) : zetaHom N hζ m = Additive.ofMul (zetaUnit N hζ ^ m) := by
  rw [← Int.cast_natCast, zetaHom, ZMod.lift_coe]
  simp [ofMul_pow]

lemma zetaHom_injective : Function.Injective (zetaHom N hζ) := by
  rw [injective_iff_map_eq_zero]
  intro k hk
  rw [← ZMod.natCast_zmod_val k, zetaHom_natCast] at hk
  have h1 : ζ ^ k.val = 1 := by
    have := congr_arg (fun x : Additive Kˣ ↦ ((Additive.toMul x : Kˣ) : K)) hk
    simpa [zetaUnit] using this
  rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
  exact hζ.dvd_of_pow_eq_one _ h1

/-- `ℤ/N` as an abelian group (lifted universe). -/
abbrev ZN : Ab.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} (ZMod N))

/-- The map `ℤ/N → 𝔾_m(U)`, `k ↦ ζ^k`. -/
def psiApp (U : X.Etale) : ZN.{u} N ⟶ (Gm X).obj.obj (op U) :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((Units.map (toGamma s U).toMonoidHom).toAdditive.comp
      ((zetaHom N hζ).comp AddEquiv.ulift.toAddMonoidHom)))

lemma Gm.unit_psiApp (U : X.Etale) (k : ULift.{u + 1} (ZMod N)) :
    Gm.unit X (psiApp s N hζ U k) =
      Units.map (toGamma s U).toMonoidHom (Additive.toMul (zetaHom N hζ k.down)) :=
  rfl

/-- The map from the constant presheaf `ℤ/N` to `𝔾_m`. -/
def psi : (Functor.const X.Etaleᵒᵖ).obj (ZN.{u} N) ⟶ (Gm X).obj where
  app U := psiApp s N hζ U.unop
  naturality U V g := by
    simp only [Functor.const_obj_map]
    ext k
    apply Gm.unit_injective
    ext1
    change ((Gm.unit X (psiApp s N hζ V.unop k) : Γ(V.unop.left, ⊤))) =
      ((Gm.unit X ((Gm X).obj.map g.unop.op (psiApp s N hζ U.unop k))) : Γ(V.unop.left, ⊤))
    rw [Gm.unit_map, Gm.unit_psiApp, Gm.unit_psiApp]
    simp only [Units.coe_map]
    exact (toGamma_map s g.unop _).symm

lemma psi_comp_nsmul : psi s N hζ ≫ (N • 𝟙 (Gm X)).hom = 0 := by
  ext U k
  change (N • 𝟙 (Gm X)).hom.app U (psiApp s N hζ U.unop k) = 0
  rw [Gm.nsmul_app, ← map_nsmul]
  have : N • k = 0 := ULift.ext _ _ (by simp)
  rw [this, map_zero]

lemma psiApp_injective (V : X.Etale) [Nonempty V.left] : Function.Injective (psiApp s N hζ V) := by
  intro x y h
  have h' := congr_arg (Gm.unit X) h
  rw [Gm.unit_psiApp, Gm.unit_psiApp] at h'
  have hinj : Function.Injective (Units.map (toGamma s V).toMonoidHom) :=
    Units.map_injective (toGamma_injective s V)
  exact ULift.ext _ _ (zetaHom_injective N hζ (Additive.toMul.injective (hinj h')))

/-- `psi` is locally injective. -/
instance psi_isLocallyInjective :
    Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology X) (psi s N hζ) where
  equalizerSieve_mem {V} x y h := by
    rcases isEmpty_or_nonempty V.unop.left with hV | hV
    · exact mem_smallEtaleTopology_of_isEmpty _
    · obtain rfl : x = y := psiApp_injective s N hζ V.unop h
      rw [Presheaf.equalizerSieve_self_eq_top]
      exact GrothendieckTopology.top_mem _ _

section Lagrange

variable {R : Type*} [CommRing R] (z : K) (ρ : K →+* R) (a : R)

/-- The `k`-th Lagrange interpolation polynomial at the powers of `ζ`, evaluated at `a`. -/
def lagrangeAt (k : ℕ) : R :=
  (Lagrange.basis (Finset.range N) (fun m : ℕ ↦ z ^ m) k).eval₂ ρ a

include hζ in
lemma sum_lagrangeAt : ∑ k ∈ Finset.range N, lagrangeAt N ζ ρ a k = 1 := by
  have hinj : Set.InjOn (fun m : ℕ ↦ ζ ^ m) (Finset.range N) := fun i hi j hj h ↦
    hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  have := Lagrange.sum_basis hinj ⟨0, Finset.mem_range.mpr (NeZero.pos N)⟩
  simp only [lagrangeAt, ← Polynomial.eval₂_finsetSum, this, Polynomial.eval₂_one]

include hζ in
lemma sub_mul_lagrangeAt (ha : a ^ N = 1) {k : ℕ} (hk : k < N) :
    (a - ρ (ζ ^ k)) * lagrangeAt N ζ ρ a k = 0 := by
  classical
  have hks : k ∈ Finset.range N := Finset.mem_range.mpr hk
  have h1 : (X - C (ζ ^ k)) * Lagrange.basis (Finset.range N) (fun m ↦ ζ ^ m) k =
      C (Lagrange.nodalWeight (Finset.range N) (fun m ↦ ζ ^ m) k) *
        Lagrange.nodal (Finset.range N) (fun m ↦ ζ ^ m) := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hks, ← Lagrange.nodal_erase_eq_nodal_div hks,
      Lagrange.nodal_eq_mul_nodal_erase hks]
    ring
  have h2 : Lagrange.nodal (Finset.range N) (fun m ↦ ζ ^ m) = X ^ N - 1 := by
    rw [Lagrange.nodal_eq]
    have := X_pow_sub_C_eq_prod hζ (NeZero.pos N) (one_pow N)
    simpa using this.symm
  have := congr_arg (Polynomial.eval₂ ρ a) h1
  rw [h2] at this
  simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_pow, eval₂_one, ha, sub_self,
    mul_zero] at this
  simpa [lagrangeAt] using this

end Lagrange

section Cover

variable {U : X.Etale} (a : Γ(U.left, ⊤)ˣ) {R : CommRingCat.{u}} (j : Spec R ⟶ U.left) [Etale j]
  (k : ℕ)

/-- The structure map `K → R` on an affine chart. -/
def chartK : K →+* R := (chartRestrict j).comp (toGamma s U)

lemma toGamma_chart {B : CommRingCat.{u}} (φ : R ⟶ B) (hφ : φ.hom.Etale) (c : K) :
    toGamma s (chartObj j φ hφ) c = (Scheme.ΓSpecIso B).inv (φ (chartK s j c)) := by
  rw [← toGamma_map s (chartArrow j φ hφ), chartArrow_appTop]
  rfl

variable (z : K)

/-- The Lagrange element on an affine chart. -/
def chartG : R := lagrangeAt N z (chartK s j) (chartRestrict j (a : Γ(U.left, ⊤))) k

/-- The localization of a chart away from the Lagrange element. -/
abbrev chartLoc : CommRingCat.{u} := CommRingCat.of (Localization.Away (chartG s N a j k z))

/-- The localization map of a chart. -/
def chartLocHom : R ⟶ chartLoc s N a j k z := CommRingCat.ofHom (algebraMap _ _)

omit [NeZero N] [Etale j] in
lemma isUnit_chartLocHom : IsUnit (chartLocHom s N a j k z (chartG s N a j k z)) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (chartG s N a j k z)) _

omit [NeZero N] [Etale j] in
lemma etale_chartLocHom : (chartLocHom s N a j k z).hom.Etale := by
  rw [chartLocHom, CommRingCat.hom_ofHom]
  exact RingHom.etale_algebraMap.mpr
    (Algebra.Etale.of_isLocalizationAway (R := R) (A := Localization.Away (chartG s N a j k z))
      (chartG s N a j k z))

include hζ in

lemma chartLocHom_eq (ha : a ^ N = 1) {k : ℕ} (hk : k < N) :
    chartLocHom s N a j k ζ (chartRestrict j (a : Γ(U.left, ⊤))) =
      chartLocHom s N a j k ζ (chartK s j (ζ ^ k)) := by
  have h0 := sub_mul_lagrangeAt N hζ (chartK s j) (chartRestrict j (a : Γ(U.left, ⊤)))
    (by rw [← map_pow, ← Units.val_pow_eq_pow_val, ha, Units.val_one, map_one]) hk
  have hu := isUnit_chartLocHom s N a j k ζ
  rw [← sub_eq_zero, ← map_sub]
  have := congr_arg (chartLocHom s N a j k ζ) h0
  rw [map_mul, map_zero] at this
  exact (hu.mul_left_eq_zero).mp this

include hζ in

lemma psiApp_chart (ha : a ^ N = 1) {k : ℕ} (hk : k < N) :
    psiApp s N hζ (chartObj j (chartLocHom s N a j k ζ) (etale_chartLocHom s N a j k ζ))
      (ULift.up (k : ZMod N)) =
    (Gm X).obj.map (chartArrow j (chartLocHom s N a j k ζ) (etale_chartLocHom s N a j k ζ)).op
      (Gm.mk X a) := by
  apply Gm.unit_injective
  ext1
  rw [Gm.unit_map, Gm.unit_mk, chartArrow_appTop, Gm.unit_psiApp, zetaHom_natCast]
  simp only [toMul_ofMul, Units.coe_map, Units.val_pow_eq_pow_val]
  have h1 : ((zetaUnit N hζ : K)) ^ k = ζ ^ k := rfl
  erw [h1, toGamma_chart, chartLocHom_eq s N hζ a j ha hk]

end Cover

include hζ in

theorem imageSieve_psi_mem {U : X.Etale} (x : ToType ((Gm X).obj.obj (op U))) (hx : N • x = 0) :
    Presheaf.imageSieve (psi s N hζ) x ∈ Scheme.smallEtaleTopology X U := by
  set a := Gm.unit X x with ha_def
  have ha : a ^ N = 1 := by
    rw [ha_def, ← Gm.unit_nsmul, hx]; rfl
  let 𝒰 := U.left.affineOpenCover
  refine mem_smallEtaleTopology_of_jointly_surjective _
    (fun p : (i : 𝒰.I₀) × Fin N ↦ chartObj (𝒰.f p.1) (chartLocHom s N a (𝒰.f p.1) p.2 ζ)
      (etale_chartLocHom s N a (𝒰.f p.1) p.2 ζ))
    (fun p ↦ chartArrow _ _ _) (fun p ↦ ⟨ULift.up (p.2.val : ZMod N), ?_⟩) ?_
  · change psiApp s N hζ _ _ = _
    rw [psiApp_chart s N hζ a (𝒰.f p.1) ha p.2.isLt]
    congr 1
  · refine Set.eq_univ_of_forall fun t ↦ ?_
    obtain ⟨y, hy⟩ := 𝒰.covers t

    obtain ⟨k, hk, hky⟩ : ∃ k ∈ Finset.range N,
        chartG s N a (𝒰.f (𝒰.idx t)) k ζ ∉ y.asIdeal := by
      by_contra! h
      have := Ideal.sum_mem y.asIdeal h
      rw [show ∑ k ∈ Finset.range N, chartG s N a (𝒰.f (𝒰.idx t)) k ζ = 1 from
        sum_lagrangeAt N hζ _ _] at this
      exact y.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
    have hmem : y ∈ Set.range (PrimeSpectrum.comap (algebraMap (𝒰.X (𝒰.idx t))
        (Localization.Away (chartG s N a (𝒰.f (𝒰.idx t)) k ζ)))) := by
      rw [PrimeSpectrum.localization_away_comap_range
        (Localization.Away (chartG s N a (𝒰.f (𝒰.idx t)) k ζ)) (chartG s N a (𝒰.f (𝒰.idx t)) k ζ)]
      exact hky
    obtain ⟨w, hw⟩ := hmem
    refine Set.mem_iUnion.mpr ⟨⟨𝒰.idx t, ⟨k, Finset.mem_range.mp hk⟩⟩, w, ?_⟩
    change (Spec.map (chartLocHom s N a (𝒰.f (𝒰.idx t)) k ζ) ≫ 𝒰.f (𝒰.idx t)) w = t
    rw [Scheme.Hom.comp_apply, Spec.map_apply]
    have hφ : (chartLocHom s N a (𝒰.f (𝒰.idx t)) k ζ).hom = algebraMap _ _ := rfl
    rw [hφ, hw, hy]

variable (X) in

/-- The constant étale sheaf `ℤ/N`. -/
abbrev constZN : FiniteFields.Etale.SmallEtaleAbelianSheaf X :=
  (constantSheaf (Scheme.smallEtaleTopology X) Ab.{u + 1}).obj (ZN N)

/-- The map from the constant sheaf `ℤ/N` to `𝔾_m`. -/
def phiGm : constZN X N ⟶ Gm X :=
  ObjectProperty.homMk (sheafifyLift (Scheme.smallEtaleTopology X) (psi s N hζ) (Gm X).property)

lemma toSheafify_phiGm :
    toSheafify (Scheme.smallEtaleTopology X)
      ((Functor.const X.Etaleᵒᵖ).obj (ZN.{u} N)) ≫ (phiGm s N hζ).hom = psi s N hζ :=
  toSheafify_sheafifyLift _ _ _

lemma phiGm_comp_nsmul : phiGm s N hζ ≫ (N • 𝟙 (Gm X)) = 0 := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (Gm X).property
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  erw [reassoc_of% toSheafify_phiGm, psi_comp_nsmul]
  exact (Limits.comp_zero).symm

/-- The map from the constant sheaf `ℤ/N` to `μ_N`. -/
def phi : constZN X N ⟶ mu X N := kernel.lift _ (phiGm s N hζ) (phiGm_comp_nsmul s N hζ)

lemma phi_comp_ι : phi s N hζ ≫ kernel.ι _ = phiGm s N hζ := kernel.lift_ι _ _ _

omit [NeZero N] in

lemma nsmul_hom_app {F G : FiniteFields.Etale.SmallEtaleAbelianSheaf X} (f : F ⟶ G) (U : X.Etale)
    (t : ToType (F.obj.obj (op U))) : (N • f).hom.app (op U) t = N • f.hom.app (op U) t := by
  induction N with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih]

omit [NeZero N] in
variable (X) in

lemma mu_ι_injective (U : X.Etale) :
    Function.Injective ((kernel.ι (N • 𝟙 (Gm X))).hom.app (op U)) := by
  have h1 : Mono ((sheafToPresheaf _ _).map (kernel.ι (N • 𝟙 (Gm X)))) := inferInstance
  have h2 : Mono ((kernel.ι (N • 𝟙 (Gm X))).hom.app (op U)) :=
    (NatTrans.mono_iff_mono_app _).mp h1 (op U)
  exact (AddCommGrpCat.mono_iff_injective _).mp h2

/-- `phiGm` is locally injective. -/
instance phiGm_isLocallyInjective :
    Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology X) (phiGm s N hζ).hom := by
  have h := Presheaf.isLocallySurjective_toSheafify' (Scheme.smallEtaleTopology X)
    ((Functor.const X.Etaleᵒᵖ).obj (ZN.{u} N))
  exact @Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (psi s N hζ) (toSheafify_phiGm s N hζ) _ h

lemma phi_hom_comp_ι : (phi s N hζ).hom ≫ (kernel.ι (N • 𝟙 (Gm X))).hom = (phiGm s N hζ).hom := by
  rw [← ObjectProperty.FullSubcategory.comp_hom, phi_comp_ι]

/-- `phi` is locally injective. -/
instance phi_isLocallyInjective :
    Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology X) (phi s N hζ).hom :=
  Presheaf.isLocallyInjective_of_isLocallyInjective_fac _ (phi_hom_comp_ι s N hζ)

/-- `phi` is locally surjective. -/
instance phi_isLocallySurjective :
    Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X) (phi s N hζ).hom where
  imageSieve_mem {U} t := by
    set ι := kernel.ι (N • 𝟙 (Gm X))
    have hx : N • ι.hom.app (op U) t = 0 := by
      have := congr_arg (fun f ↦ f.hom.app (op U) t) (kernel.condition (N • 𝟙 (Gm X)))
      simp only [Preadditive.comp_nsmul, Category.comp_id] at this
      rw [nsmul_hom_app] at this
      simpa using this
    refine GrothendieckTopology.superset_covering _ ?_ (imageSieve_psi_mem s N hζ _ hx)
    rintro V g ⟨k, hk⟩
    let τ := toSheafify (Scheme.smallEtaleTopology X)
      ((Functor.const X.Etaleᵒᵖ).obj (ZN.{u} N))
    refine ⟨τ.app (op V) k, ?_⟩
    apply mu_ι_injective X N V
    have e1 := congr_arg (fun f ↦ f.app (op V) k) (toSheafify_phiGm s N hζ)
    have e2 := congr_arg (fun f ↦ f.app (op V) (τ.app (op V) k)) (phi_hom_comp_ι s N hζ)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e1 e2
    exact e2.trans (e1.trans (hk.trans (NatTrans.naturality_apply ι.hom g.op t).symm))

/-- `phi` is an isomorphism. -/
instance phi_isIso : IsIso (phi s N hζ) :=
  (Sheaf.isLocallyBijective_iff_isIso (phi s N hζ)).mp ⟨inferInstance, inferInstance⟩

/-- `ℤ/N_X ≅ μ_N`. -/
def constIsoMu : constZN X N ≅ mu X N := asIso (phi s N hζ)

end WeilConjectures.Etale


