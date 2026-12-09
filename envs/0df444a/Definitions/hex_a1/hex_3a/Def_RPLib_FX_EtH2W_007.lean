-- Prove2me | Definitions.hex_a1.hex_3a.Def_RPLib_FX_EtH2W_007
-- name    : RPLib_FX_EtH2W_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:15:28.42864+00:00
-- url     : https://prove2.me/theorems/a13a9008-e7d5-5313-ac81-990ba2176d0c
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 007
-- statement:
--   File 007 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Coh`: S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf
--   * `S4.Def_RP_EtCompact_P1Sky`: S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
--   * `S4.Def_RP_EtPBC_A_O2E1`: S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_0f.hex_0c.Def_RPLib_FX_EtH2W_005

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 007

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Coh`: S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf
* `S4.Def_RP_EtCompact_P1Sky`: S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
* `S4.Def_RP_EtPBC_A_O2E1`: S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Coh =====
section

/-!
# S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf

`H Λ F n := Ext^n(Λ_X, F)` in `EtSh Λ X` (a Grothendieck abelian category, so `Ext` exists and
there are enough injectives). Long exact sequences in `F` are Mathlib's
`Ext.covariant_sequence_exact₁/₂/₃` (E0Probe amendment A7).

Comparisons (via `extAdjEquiv`):
* `closedH`: for a closed immersion `i : Z ⟶ X`, `H^n(X, i_* G) ≃ H^n(Z, G)`;
* `openH`: for an open immersion `j : U ⟶ X`, `Ext^n_X(j_! Λ_U, F) ≃ H^n(U, F|_U)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe w v u

section ExtIso

end ExtIso

variable (Λ : Type u) [CommRing Λ]

theorem Hmap_apply {X : Scheme.{u}} {F G : EtSh Λ X} (φ : F ⟶ G) (n : ℕ) (x : H Λ F n) :
    Hmap Λ φ n x = x.comp (Ext.mk₀ φ) (add_zero n) :=
  rfl

section Closed

end Closed

section Open

end Open

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Sky =====
section

/-!
# S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`

* **`sections_surj_cover`**: for a short exact `0 → X₁ → X₂ → X₃ → 0` with `X₁` supported on closed points (Galois-trivial
  there), global sections of `X₂ → X₃` are surjective on `Y = U ∪ V` with `U`, `V`, `U ∩ V` affine;
* **`H1_eq_zero_of_cover`**: then `H¹(Y, X₁) = 0` (Cartan's argument with `0 → F → god F → Q → 0`);
* `P1.isLocallyNoetherian`; **`P1.H1_closed`**: `H¹(P¹, Z) = 0` when `Z` has zero stalk at the generic point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- **`H¹ = 0` for point-supported sheaves on a union of two affines with affine intersection.** -/
theorem H1_eq_zero_of_cover [IsLocallyNoetherian Y] (F : EtSh Λ Y)
    (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx F y))
    (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y))
    (U V : Y.Opens) (hUV : ∀ x : Y, x ∈ U ∨ x ∈ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUVa : IsAffineOpen (U ⊓ V)) (e : H Λ F 1) : e = 0 := by
  have hT : IsTerminal (etId Y) := IsTerminal.ofUniqueHom
    (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _))
    (fun V m => MorphismProperty.Over.Hom.ext ((Category.comp_id m.left).symm.trans (MorphismProperty.Over.w m)))
  have hE := godSC_shortExact F
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hE e (Ext.eq_zero_of_injective _)
    (show 0 + 1 = 0 + 1 from rfl)
  obtain ⟨a, ha⟩ := lift_unit hT (godSC Λ F).g
    (sections_surj_cover hE hF hG U V hUV hU hV hUVa) (Ext.homEquiv₀ x₃)
  have hx : x₃ = (Ext.mk₀ a).comp (Ext.mk₀ (godSC Λ F).g) (zero_add 0) := by
    rw [Ext.mk₀_comp_mk₀, ha, Ext.mk₀_homEquiv₀_apply]
  rw [hx, Ext.comp_assoc_of_second_deg_zero, hE.comp_extClass, Ext.comp_zero]

end RamanujanPetersson.EtCompact.Cech

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtCompact Polynomial

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_GalTr =====
section

/-!
# S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points

* `resFib_stalkAut`: the germ isomorphism `resFib g t : (res g F)_t ≅ F_(t ≫ g)` intertwines the action of an
  automorphism `τ` of `Spec Ω` over `U` on both sides;
* `autHom_ptIso`: across an isomorphism `e` of geometric points, `τ` on the target corresponds to
  `e.hom.left ≫ τ ≫ e.inv.left` on the source (`ptIso e`), and `stalkAut_ptIso` on stalks;
* for an open immersion `g` and `y : U`: `sepO g y : Ω_(g y) ≃ Ω_y` (behind `StkTr.mapPtIso`), the Galois transport
  `galTr g y : Gal (g y) → Gal y` (`galTrHom`, `galTr_left`), `resTrIso g y Λ F : (g^* F)_y ≅ F_(g y)` and
  **`stalkAut_resTr`**: `resTrIso` carries `galRep (g^* F) y (galTr σ)` to `galRep F (g y) σ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Res

end Res

section Pt

end Pt

section Open

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem sepO_algebraMap (r : X.residueField (g y)) :
    sepO g y (algebraMap _ (SeparableClosure (X.residueField (g y))) r) =
      algebraMap (U.residueField y) (SeparableClosure (U.residueField y)) ((g.residueFieldMap y).hom r) :=
  letI : Algebra (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))).hom.toAlgebra
  haveI : IsSepClosure (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    ⟨inferInstance, StkTr.sep_map g y⟩
  (IsSepClosure.equiv (X.residueField (g y)) (SeparableClosure (X.residueField (g y)))
    (SeparableClosure (U.residueField y))).commutes r

end Open

end RamanujanPetersson.EtCompact.GalTr

end

end

-- ===== S4.Def_RP_EtCompact_SpecLift =====
section

/-!
# S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure

`B = integralClosure A Ω` for a separably closed field `Ω` and a prime `𝔓` of `B`.
* `root_eq_of_sub_mem`: roots of `f` congruent modulo a prime of a domain, with `f'(a) ∉ 𝔓`, coincide.
* `exists_root_lift`: a root `c` of a monic `f` modulo `𝔓` with `f'(c) ∉ 𝔓` lifts to a root of `f` in `B`.
* `existsUnique_hasMap`: for a standard etale pair `P` over `A` and `w : P.Ring →ₐ[A] B ⧸ 𝔓` there is
  exactly one `x : B` with `P.HasMap (x : Ω)` and `x ≡ w X` modulo `𝔓`.
* `specLift P w : P.Ring →ₐ[A] Ω`, `specLift_unique`, and `specLift_fixed`: an automorphism of `Ω`
  acting trivially on `B ⧸ 𝔓` (inertia at `𝔓`) fixes `specLift P w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime] (P : StandardEtalePair A)

/-- HEADLINE (C1): existence and uniqueness of the specialization lift of a standard etale point. -/
theorem existsUnique_hasMap [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) :
    ∃! x : integralClosure A Ω, P.HasMap (x : Ω) ∧ Ideal.Quotient.mk 𝔓 x = w P.X := by
  haveI := nontriv 𝔓
  have hw : P.HasMap (w P.X) := StandardEtalePair.hasMap_X.map w
  have hwd := hw.isUnit_derivative_f
  have hmk : ∀ (y : integralClosure A Ω) (q : A[X]),
      Ideal.Quotient.mk 𝔓 (aeval y q) = aeval (Ideal.Quotient.mk 𝔓 y) q := fun y q => by
    rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_algHom_apply]
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (w P.X)
  have hcf : aeval c P.f ∈ 𝔓 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk, hc]; exact hw.1
  have hd : ∀ y : integralClosure A Ω, Ideal.Quotient.mk 𝔓 y = w P.X →
      aeval y (derivative P.f) ∉ 𝔓 := fun y hy h => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk, hy] at h
    rw [h] at hwd
    exact not_isUnit_zero hwd
  obtain ⟨a, ha, hac⟩ := exists_root_lift 𝔓 P.monic_f c hcf (hd c hc)
  have hamk : Ideal.Quotient.mk 𝔓 a = w P.X := by
    rw [← hc]; exact Ideal.Quotient.eq.mpr hac
  have hval : ∀ (y : integralClosure A Ω) (q : A[X]), ((aeval y q : integralClosure A Ω) : Ω) =
      aeval (y : Ω) q := fun y q => coe_aeval _ y q
  refine ⟨a, ⟨⟨?_, ?_⟩, hamk⟩, ?_⟩
  · rw [← hval, ha]; rfl
  · rw [← hval]
    refine Ne.isUnit (ne_zero_of_isUnit_mk 𝔓 ?_)
    rw [hmk, hamk]; exact hw.2
  · rintro y ⟨hy, hymk⟩
    have hyf : aeval y P.f = 0 := Subtype.ext (by rw [hval]; exact hy.1)
    have hya : y - a ∈ 𝔓 := Ideal.Quotient.eq.mp (hymk.trans hamk.symm)
    refine (root_eq_of_sub_mem 𝔓 (P.f.map (algebraMap A (integralClosure A Ω))) ?_ ?_ hya ?_).symm
    · rw [eval_map_algebraMap]; exact ha
    · rw [eval_map_algebraMap]; exact hyf
    · rw [derivative_map, eval_map_algebraMap]; exact hd a hamk

/-- The specialization lift `ψ : P.Ring →ₐ[A] Ω` of `w`. -/
def specLiftX [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) : integralClosure A Ω :=
  (existsUnique_hasMap 𝔓 P w).exists.choose

theorem specLiftX_spec [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) :
    P.HasMap (specLiftX 𝔓 P w : Ω) ∧ Ideal.Quotient.mk 𝔓 (specLiftX 𝔓 P w) = w P.X :=
  (existsUnique_hasMap 𝔓 P w).exists.choose_spec

/-- The specialization lift as an algebra map. -/
def specLift [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) : P.Ring →ₐ[A] Ω :=
  P.lift _ (specLiftX_spec 𝔓 P w).1

theorem specLift_X [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) :
    specLift 𝔓 P w P.X = specLiftX 𝔓 P w :=
  P.lift_X _ _

/-- Uniqueness of the specialization lift. -/
theorem specLift_unique [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓)
    (ψ : P.Ring →ₐ[A] Ω) (x : integralClosure A Ω) (hx : (x : Ω) = ψ P.X)
    (hxw : Ideal.Quotient.mk 𝔓 x = w P.X) : ψ = specLift 𝔓 P w := by
  have hψ : P.HasMap (x : Ω) := hx ▸ StandardEtalePair.hasMap_X.map ψ
  have h := (existsUnique_hasMap 𝔓 P w).unique ⟨hψ, hxw⟩ (specLiftX_spec 𝔓 P w)
  apply StandardEtalePair.hom_ext
  rw [← hx, specLift_X, h]

/-- HEADLINE (C1, Galois): an automorphism acting trivially modulo `𝔓` fixes the lift. -/
theorem specLift_fixed [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓)
    (σ : Ω ≃ₐ[A] Ω) (hσ : ∀ b, galB σ b - b ∈ 𝔓) :
    (σ : Ω →ₐ[A] Ω).comp (specLift 𝔓 P w) = specLift 𝔓 P w := by
  refine specLift_unique 𝔓 P w _ (galB σ (specLiftX 𝔓 P w)) ?_ ?_
  · rw [galB_coe, AlgHom.comp_apply, specLift_X]; rfl
  · rw [← (specLiftX_spec 𝔓 P w).2]
    exact Ideal.Quotient.eq.mpr (hσ _)

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

variable {κ : Type u} [Field κ] [Algebra A κ]

/-- The residue field `κ` is `B ⧸ 𝔓`, as `A`-algebras. -/
def quotEquiv [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω))) :
    κ ≃ₐ[A] integralClosure A Ω ⧸ 𝔓 :=
  (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A κ) hκ).symm.trans
    ((Ideal.quotientEquivAlgOfEq A (hker.trans (ker_quot 𝔓).symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A (integralClosure A Ω ⧸ 𝔓))
        (algebraMap_quot_surjective 𝔓 hκ hker.le)))

variable (P : StandardEtalePair A)

/-- The generic lift at `𝔓` of a `κ`-point `w` of a standard etale algebra. -/
def genLift [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) : P.Ring →ₐ[A] Ω :=
  specLift 𝔓 P ((quotEquiv 𝔓 hκ hker).toAlgHom.comp w)

/-- The generic lift sends `X` into `B`, to a lift of `w X`. -/
theorem genLift_X [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) :
    ∃ x : integralClosure A Ω, (x : Ω) = genLift 𝔓 P hκ hker w P.X ∧
      Ideal.Quotient.mk 𝔓 x = quotEquiv 𝔓 hκ hker (w P.X) :=
  ⟨specLiftX 𝔓 P _, (specLift_X 𝔓 P _).symm, (specLiftX_spec 𝔓 P _).2⟩

/-- Uniqueness of the generic lift. -/
theorem genLift_unique [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) (ψ : P.Ring →ₐ[A] Ω) (x : integralClosure A Ω) (hx : (x : Ω) = ψ P.X)
    (hxw : Ideal.Quotient.mk 𝔓 x = quotEquiv 𝔓 hκ hker (w P.X)) : ψ = genLift 𝔓 P hκ hker w :=
  specLift_unique 𝔓 P _ ψ x hx hxw

/-- HEADLINE (C2a, Galois): the decomposition group of `𝔓` fixes the generic lift. -/
theorem genLift_fixed [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) (σ : Ω ≃ₐ[A] Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) :
    (σ : Ω →ₐ[A] Ω).comp (genLift 𝔓 P hκ hker w) = genLift 𝔓 P hκ hker w :=
  specLift_fixed 𝔓 P _ σ (galB_sub_mem 𝔓 (algebraMap_quot_surjective 𝔓 hκ hker.le) σ hσ)

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenAlg =====
section

/-!
# (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart

`genLift_reduce`: whenever the generic lift of `w` sends `z` into `B = integralClosure A Ω`, the
reduction mod `𝔓` is `w z` (transported by `quotEquiv`).
`genLift_comp`: for an `A`-algebra map `φ : P₁.Ring → P₃.Ring` of standard etale algebras,
`genLift (w₃ ∘ φ) = genLift w₃ ∘ φ`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]
variable {κ : Type u} [Field κ] [Algebra A κ]

/-- (C2d-i) The generic lift reduces to `w` mod `𝔓` wherever it is integral. -/
theorem genLift_reduce [IsSepClosed Ω] [IsAlgClosed κ] (P : StandardEtalePair A)
    (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) (z : P.Ring) (y : integralClosure A Ω)
    (hy : (y : Ω) = genLift 𝔓 P hκ hker w z) :
    Ideal.Quotient.mk 𝔓 y = quotEquiv 𝔓 hκ hker (w z) := by
  obtain ⟨p, n, hp⟩ := (selfPres P).exists_mul_aeval_x_g_pow_eq_aeval_x z
  have hp' : z * aeval P.X P.g ^ n = aeval P.X p := hp
  obtain ⟨x, hx, hxw⟩ := genLift_X 𝔓 P hκ hker w
  let Φ : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓 := (quotEquiv 𝔓 hκ hker).toAlgHom.comp w
  let M : integralClosure A Ω →ₐ[A] integralClosure A Ω ⧸ 𝔓 := Ideal.Quotient.mkₐ A 𝔓
  have hMx : M x = Φ P.X := hxw
  have key : ∀ q : A[X], M (aeval x q) = Φ (aeval P.X q) := fun q => by
    rw [← Polynomial.aeval_algHom_apply M, ← Polynomial.aeval_algHom_apply Φ, hMx]
  have hcoe : ∀ q : A[X], ((aeval x q : integralClosure A Ω) : Ω) =
      genLift 𝔓 P hκ hker w (aeval P.X q) := fun q => by
    rw [coe_aeval, hx, Polynomial.aeval_algHom_apply]
  have hB : y * aeval x P.g ^ n = aeval x p := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hy, hcoe, hcoe, ← map_pow, ← map_mul, hp']
  have hu : IsUnit (Φ (aeval P.X P.g)) :=
    (IsUnit.of_mul_eq_one _ P.aeval_X_g_mul_mk_X).map Φ
  have h2 : M y * Φ (aeval P.X P.g) ^ n = Φ z * Φ (aeval P.X P.g) ^ n :=
    calc M y * Φ (aeval P.X P.g) ^ n = M (y * aeval x P.g ^ n) := by
          rw [map_mul, map_pow, key]
      _ = Φ (z * aeval P.X P.g ^ n) := by rw [hB, key, hp']
      _ = Φ z * Φ (aeval P.X P.g) ^ n := by rw [map_mul, map_pow]
  exact (hu.pow n).mul_left_inj.mp h2

/-- (C2d-ii) The generic lift is functorial in the standard chart. -/
theorem genLift_comp [IsSepClosed Ω] [IsAlgClosed κ] (P₁ P₃ : StandardEtalePair A)
    (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (φ : P₁.Ring →ₐ[A] P₃.Ring) (w₃ : P₃.Ring →ₐ[A] κ) :
    (genLift 𝔓 P₃ hκ hker w₃).comp φ = genLift 𝔓 P₁ hκ hker (w₃.comp φ) := by
  have hint : IsIntegral A (genLift 𝔓 P₃ hκ hker w₃ (φ P₁.X)) :=
    isIntegral_of_root P₁.monic_f (P₁.hasMap_X.map ((genLift 𝔓 P₃ hκ hker w₃).comp φ)).1
  exact genLift_unique 𝔓 P₁ hκ hker _ _ ⟨_, mem_ic hint⟩ rfl
    (genLift_reduce 𝔓 P₃ hκ hker w₃ (φ P₁.X) ⟨_, mem_ic hint⟩ rfl)

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_SepNbd =====
section

/-!
# S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element

`A` an integrally closed domain, `K` its fraction field, `Ω ⊇ K` separably closed and separable over `K`,
`B = integralClosure A Ω`, `P` a prime of `B`, `x ∈ P` such that every conjugate `y ≠ x` of `x` lies outside `P`.

* `SepNbd.deriv_notMem`: `f'(x) ∉ P` for `f = minpoly A x` (`f' (x) = ∏ (x - y)` over the other roots).
* `SepNbd.sepPair x`: the standard etale pair `(f, f')`.
* `GenPt.sepPt`: the fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`; `gl_sepPt_X`: its
  generic lift sends `X ↦ x`; `fix_of_genL`: an automorphism fixing the generic lift fixes `x`.
* `GenPt.conj_surj`: every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.
* **`GenPt.exists_sepNbd`** (C4c): for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
  `(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point `b` has `Stab(b) ⊆ Stab(m)`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SepNbd

open RamanujanPetersson.EtCompact.SpecLift

section Alg

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.SepNbd RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.GPtIso

section Nbd

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

/-- The `chi`-algebra map `(sepPair x).Ring → Ω_t`, `X ↦ x mod 𝔓`. -/
def sepWa (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    @AlgHom R (sepPair x).Ring (Om t) _ _ _ _ (chi t).hom.toAlgebra :=
  letI := (chi t).hom.toAlgebra
  (sepPair x).lift (((quotEquiv 𝔓 hκ hker).symm : _ →ₐ[R] Om t).comp (Ideal.Quotient.mkₐ R 𝔓) x) (by
    let φ : integralClosure R Ω →ₐ[R] Om t := ((quotEquiv 𝔓 hκ hker).symm : _ →ₐ[R] Om t).comp
      (Ideal.Quotient.mkₐ R 𝔓)
    have hφ : ∀ y, φ y = 0 → y ∈ 𝔓 := fun y hy => by
      have h1 : (quotEquiv 𝔓 hκ hker).symm (Ideal.Quotient.mk 𝔓 y) = 0 := hy
      rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
    have hf0 : aeval x (minpoly R (x : Ω)) = 0 := Subtype.ext ((coe_aeval _ x _).trans (minpoly.aeval R _))
    refine ⟨?_, ?_⟩
    · change aeval (φ x) (minpoly R (x : Ω)) = 0
      rw [aeval_algHom_apply, hf0, map_zero]
    · change IsUnit (aeval (φ x) (derivative (minpoly R (x : Ω))))
      rw [aeval_algHom_apply]
      exact isUnit_iff_ne_zero.2 fun h => hd (hφ _ h))

/-- `sepWa` as a ring map. -/
def sepW (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    (sepPair x).Ring →+* Om t :=
  letI := (chi t).hom.toAlgebra
  (sepWa t 𝔓 hκ hker x hd).toRingHom

omit [IsSepClosed Ω] in
theorem sepW_comm (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    CommRingCat.ofHom (algebraMap R (sepPair x).Ring) ≫
      CommRingCat.ofHom (sepW t 𝔓 hκ hker x hd) = chi t :=
  CommRingCat.hom_ext (RingHom.ext fun r => by
    let _ : Algebra R (Om t) := (chi t).hom.toAlgebra
    exact (sepWa t 𝔓 hκ hker x hd).commutes r)

/-- The fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`. -/
def sepPt (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    (geomPtAt t).point.fiber.obj (specE R (sepPair x).Ring) :=
  (Over.homMk (Spec.map (CommRingCat.ofHom (sepW t 𝔓 hκ hker x hd)))
      ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map (sepW_comm t 𝔓 hκ hker x hd)).trans
        (Spec.map_preimage (geomPtAt t).pt))) :
    CategoryTheory.Over.mk (geomPtAt t).pt ⟶ (Scheme.Etale.forget _).obj (specE R (sepPair x).Ring))

end Nbd

section Conj

end Conj

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem galTrInv_fix (τ : Gal y) (r : X.residueField (g y)) :
    (sepO g y).symm (τ (sepO g y (algebraMap _ (SeparableClosure (X.residueField (g y))) r))) =
      algebraMap _ (SeparableClosure (X.residueField (g y))) r := by
  rw [sepO_algebraMap, AlgEquiv.commutes, ← sepO_algebraMap, RingEquiv.symm_apply_apply]

/-- The inverse transport `Gal y → Gal (g y)`. -/
def galTrInv (τ : Gal y) : Gal (g y) :=
  AlgEquiv.ofRingEquiv (f := (sepO g y).trans (τ.toRingEquiv.trans (sepO g y).symm))
    (fun r => galTrInv_fix g y τ r)

theorem galTrInv_apply (τ : Gal y) (x : SeparableClosure (X.residueField (g y))) :
    galTrInv g y τ x = (sepO g y).symm (τ (sepO g y x)) := rfl

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_AbsWild_Fin =====
section

/-!
# S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure

Generic setting: `A` a Dedekind domain with fraction field `K`, `Ω ⊇ K` a field with `A → K → Ω`
(later `K = κ0 A`, `Ω = SeparableClosure K = (GenPt.genS A).Ω`). For a finite Galois intermediate field
`L : FiniteGaloisIntermediateField K Ω`:

* `S_L := integralClosure A L` is a Dedekind domain, finite over `A`, with fraction field `L`, and
  `Gal(L/K)` is a Galois group of `S_L / A` (`IsGaloisGroup`);
* `iota L : S_L →ₐ[A] integralClosure A Ω` is the inclusion, `QL Q L := Q.comap (iota L)` for a prime `Q` of
  `integralClosure A Ω`: prime, over the same prime of `A`, maximal when `Q ∩ A ≠ ⊥` (`QLh`: as a
  `HeightOneSpectrum`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Fin

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

variable (Q : Ideal (integralClosure A Ω))

variable {Q}

/-- `Q_L` as a height-one prime of `S_L`. -/
def QLh [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
    (L : FiniteGaloisIntermediateField K Ω) : HeightOneSpectrum (integralClosure A L) :=
  ⟨QL Q L, inferInstance, QL_ne_bot h0 L⟩

theorem QLh_asIdeal [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
    (L : FiniteGaloisIntermediateField K Ω) : (QLh h0 L).asIdeal = QL Q L := rfl

end Fin

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtPBC_A_O2E1 =====
section

/-!
# S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain

`A` Dedekind, `B` of finite type and formally unramified over `A` (e.g. etale).
* **`maximalIdeal_eq_map`**: at a prime `q` over a maximal `p`, `𝔪(B_q) = p B_q` (Mathlib's proof for finite `B`,
  with the Artinian fibre from `FormallyUnramified.finite_of_free`);
* **`isDedekindDomain_of_unramified`**: a domain `B` (with `A ↪ B`) is a Dedekind domain (incomparability from
  `Algebra.QuasiFinite.eq_of_le_of_under_eq` instead of integrality);
* **`isDomain_atPrime`**: if `B` is flat and `q` lies over `(π) ≠ 0`, then `B_q` is a domain (`𝔪 = (π)`, `π` regular,
  Krull intersection);
* **`exists_away_isDomain`**: if `B` is noetherian and `B_q` is a domain, some `B_g` (`g ∉ q`) is a domain;
* **`span_eq_of_unique`**: if `q` is the only maximal ideal containing `π`, then `π B = q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtPBC.EtDed

open IsLocalRing

section Max

end Max

section Ded

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [IsDedekindDomain A] [IsDomain B]
  [Algebra.FiniteType A B] [Algebra.FormallyUnramified A B]

/-- **A domain of finite type and unramified over a Dedekind domain (containing it) is Dedekind.** -/
theorem isDedekindDomain_of_unramified (hinj : Function.Injective (algebraMap A B)) : IsDedekindDomain B :=
  have : IsDedekindDomainDvr B :=
    { __ := Algebra.FiniteType.isNoetherianRing A B
      is_dvr_at_nonzero_prime := fun q hq _ => isDVR_of_ne_bot A B hinj q hq }
  inferInstance

end Ded

section Dom

end Dom

section Loc

end Loc

section Away

end Away

section Span

end Span

end RamanujanPetersson.EtPBC.EtDed


end


