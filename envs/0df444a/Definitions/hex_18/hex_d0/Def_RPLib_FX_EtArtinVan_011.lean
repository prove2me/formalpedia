-- Prove2me | Definitions.hex_18.hex_d0.Def_RPLib_FX_EtArtinVan_011
-- name    : RPLib_FX_EtArtinVan_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:53:16.790776+00:00
-- url     : https://prove2.me/theorems/18d05e9a-a741-5e35-9aee-c9e61ae6d848
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 011
-- statement:
--   File 011 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
--   * `S4.Def_RP_EtSheaves_TorSec`: S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover
--   * `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
--   * `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
--   * `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
--   * `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
--   * `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
--   * `S4.Def_RP_EtSheaves_GalGen`: S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`
--   * `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
--   * `S4.Def_RP_EtSheaves_SkyG`: S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point
--   * `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
--   * `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
--   * `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
--   * `S4.Def_RP_EtSheaves_GenChart`: S4-EtSheaves, O10f part d: standard etale charts with one generic point
--   * `S4.Def_RP_EtSheaves_InertiaFix`: S4-EtSheaves, O10c part 2a: an inertia element fixes a prime of `B ⊗[A] R'` over `(0)`
--   * `S4.Def_RP_EtSheaves_ConstFix`: S4-EtSheaves, O10c part 3: Galois elements fixing a trivialising lift act trivially
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtSheaves_InertiaLift2`: S4-EtSheaves, O10c part 2d: the inertia lift
--   * `S4.Def_RP_EtCompact_CechH`: S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)
--   * `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
--   * `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
--   * `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
--   * `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
--   * `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
--   * `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
--   * `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
--   * `S4.Def_RP_EtCompact_FibMk`: S4-EtCompact, B1b: fibre points from embeddings, and finite fixing sets
--   * `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
--   * `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
--   * `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--   * `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_c7.hex_7d.Def_RPLib_FX_EtArtinVan_009
import Definitions.hex_c1.hex_38.Def_RPLib_FX_EtArtinVan_010

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 011

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
* `S4.Def_RP_EtSheaves_TorSec`: S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover
* `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
* `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
* `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
* `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
* `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
* `S4.Def_RP_EtSheaves_GalGen`: S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`
* `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
* `S4.Def_RP_EtSheaves_SkyG`: S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point
* `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
* `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
* `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
* `S4.Def_RP_EtSheaves_GenChart`: S4-EtSheaves, O10f part d: standard etale charts with one generic point
* `S4.Def_RP_EtSheaves_InertiaFix`: S4-EtSheaves, O10c part 2a: an inertia element fixes a prime of `B ⊗[A] R'` over `(0)`
* `S4.Def_RP_EtSheaves_ConstFix`: S4-EtSheaves, O10c part 3: Galois elements fixing a trivialising lift act trivially
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtSheaves_InertiaLift2`: S4-EtSheaves, O10c part 2d: the inertia lift
* `S4.Def_RP_EtCompact_CechH`: S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)
* `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
* `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
* `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
* `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
* `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
* `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
* `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
* `S4.Def_RP_EtCompact_FibMk`: S4-EtCompact, B1b: fibre points from embeddings, and finite fixing sets
* `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
* `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
* `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
* `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_GalEt =====
section

/-!
# S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)

Let a finite group `G` act on `B` with `A = B^G` (`IsGaloisGroup G A B`), `A → B` injective and finite, and every
inertia group at a maximal ideal of `B` trivial. Then (Chase-Harrison-Rosenberg, Thm 1.3):

* `exists_chr`: there are `x y : Fin n → B` with `∑ x_i y_i = 1` and `∑ x_i σ(y_i) = 0` for `σ ≠ 1` (`CHR`);
* `projective`: `B` is a projective `A`-module (dual basis `b = ∑ tr(y_i b) x_i`, `sum_trL_smul`);
* `phi_injective`, `phi_surjective`, `torsorEquiv`: `B ⊗_A B ≅ Π_G B`, `b ⊗ b' ↦ (b σ(b'))_σ`;
* `formallyUnramified`, HEADLINE `etale`: `A → B` is etale.

For a `GalCover` `C` this gives `GalCover.etale C : Algebra.Etale A C.B`, the scheme form `GalCover.etale_spec`, and
the torsor isomorphism `GalCover.torsorEquiv C : C.B ⊗[A] C.B ≃ₐ[A] (C.G → C.B)`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves

namespace GalEt

section Pair

end Pair

section Trace

end Trace

section Torsor

variable (A : Type*) {B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

variable {A G} [Fintype G] {n : ℕ} {x y : Fin n → B}

variable [IsGaloisGroup G A B] [FaithfulSMul A B]

theorem torsorEquiv_tmul (h : CHR G x y) (b b' : B) (σ : G) : torsorEquiv h (b ⊗ₜ[A] b') σ = b * σ • b' := rfl

end Torsor

section Etale

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [IsGaloisGroup G A B] [FaithfulSMul A B] [Module.Finite A B]

/-- CHR (4): `A → B` is formally unramified. -/
theorem formallyUnramified [Fintype G] {n : ℕ} {x y : Fin n → B} (h : CHR G x y) :
    Algebra.FormallyUnramified A B := by
  have := projective (A := A) h
  have : Module.FinitePresentation A B := Module.finitePresentation_of_projective A B
  rw [Algebra.FormallyUnramified.iff_exists_tensorProduct]
  refine ⟨∑ i, x i ⊗ₜ[A] y i, fun s => phi_injective (A := A) h ?_, ?_⟩
  · rw [map_mul, map_zero]
    funext σ
    simp only [Pi.mul_apply, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, phi_tmul, one_mul, smul_one,
      mul_one, Pi.zero_apply]
    by_cases hσ : σ = 1
    · subst hσ; rw [one_smul, sub_self, zero_mul]
    · rw [h.ne σ hσ, mul_zero]
  · simp only [map_sum, Algebra.TensorProduct.lmul'_apply_tmul]
    exact h.one

/-- **HEADLINE (CHR 1.3).** A finite Galois extension `A = B^G ⊆ B` with trivial inertia at every maximal ideal is
etale. -/
theorem etale [Finite G] (hI : ∀ m : Ideal B, m.IsMaximal → m.inertia G = ⊥) : Algebra.Etale A B := by
  have := Fintype.ofFinite G
  obtain ⟨n, x, y, h⟩ := exists_chr hI
  have := projective (A := A) h
  have : Module.FinitePresentation A B := Module.finitePresentation_of_projective A B
  have := formallyUnramified (A := A) h
  exact Algebra.Etale.of_formallyUnramified_of_flat

end Etale

end GalEt

end RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-- **A Galois cover is etale.** -/
theorem etale : Algebra.Etale A C.B :=
  EtSheaves.GalEt.etale (G := C.G) fun m hm => C.unramified m hm.isPrime

/-- Scheme form: `Spec C.B → Spec A` is etale. -/
theorem etale_spec : AlgebraicGeometry.Etale (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A C.B))) :=
  (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).2
    (RingHom.etale_algebraMap.2 C.etale)

/-- The torsor isomorphism `B ⊗_A B ≅ Π_G B`, `b ⊗ b' ↦ (b σ(b'))_σ`. -/
noncomputable def torsorEquiv : C.B ⊗[A] C.B ≃ₐ[A] (C.G → C.B) :=
  have := Fintype.ofFinite C.G
  EtSheaves.GalEt.torsorEquiv C.exists_chr.choose_spec.choose_spec.choose_spec

theorem torsorEquiv_tmul (b b' : C.B) (σ : C.G) : C.torsorEquiv (b ⊗ₜ[A] b') σ = b * σ • b' := rfl

end RamanujanPetersson.GalCover

end

end

-- ===== S4.Def_RP_EtSheaves_TorSec =====
section

/-!
# S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover

For a Galois cover `C : GalCover A`, `π : Y = Spec B → X = Spec A` and `T` etale over `Y`, the maps
`ι σ : T → T ×_X Y`, `t ↦ (t, σ_Y t)` (`σ ∈ G`, `σ_Y = Spec σ`) cover `T ×_X Y` by pairwise disjoint sections, so for
every etale sheaf `F` on `X`, restriction is a bijection `F(T ×_X Y) ≅ Π_G F(T)` (`secEquiv`).

* `existsUnique_glue`: gluing for sheaves of modules along a covering family of arrows.
* `exists_eq_comp`: two maps `B → K` to a field that agree on `A` differ by some `σ ∈ G` (from `B ⊗_A B ≅ Π_G B`).
* `eq_of_comp_eq`: `φ ∘ σ = φ ∘ τ` for `φ : B → K` forces `σ = τ` (trivial inertia).
* `sec_cover`, `isEmpty_of_sec`, `existsUnique_sec`, `secEquiv`, `sec_naturality`, `pr_surjective`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

section Glue

universe u

end Glue

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-- **Points of `Y` over one point of `X` differ by `G`** (ring form, from `B ⊗_A B ≅ Π_G B`). -/
theorem exists_eq_comp {K : Type} [Field K] (γ β : C.B →+* K)
    (h : γ.comp (algebraMap A C.B) = β.comp (algebraMap A C.B)) : ∃ σ : C.G, β = γ.comp (rh C σ) := by
  classical
  have := Fintype.ofFinite C.G
  letI : Algebra A K := (γ.comp (algebraMap A C.B)).toAlgebra
  let γ' : C.B →ₐ[A] K := { γ with commutes' := fun _ => rfl }
  let β' : C.B →ₐ[A] K := { β with commutes' := fun a => (RingHom.congr_fun h a).symm }
  let ψ : (C.G → C.B) →ₐ[A] K :=
    (Algebra.TensorProduct.lift γ' β' fun _ _ => Commute.all _ _).comp C.torsorEquiv.symm.toAlgHom
  have hψ : ∀ b b' : C.B, ψ (fun σ => b * σ • b') = γ b * β b' := by
    intro b b'
    have e : (fun σ => b * σ • b') = C.torsorEquiv (b ⊗ₜ[A] b') :=
      funext fun σ => (C.torsorEquiv_tmul b b' σ).symm
    rw [e]
    show (Algebra.TensorProduct.lift γ' β' (fun _ _ => Commute.all _ _)) (C.torsorEquiv.symm (C.torsorEquiv (b ⊗ₜ[A] b'))) = _
    rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul]
    rfl
  have hone : ∑ σ : C.G, (Pi.single σ (1 : C.B) : C.G → C.B) = 1 := by
    simpa using Finset.univ_sum_single (1 : C.G → C.B)
  have hsum : ∑ σ : C.G, ψ (Pi.single σ 1) = 1 := by
    rw [← map_sum, hone, map_one]
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun σ => ψ (Pi.single σ 1)) (by rw [hsum]; exact one_ne_zero)
  have he : ψ (Pi.single σ 1) = 1 := by
    have h2 : ψ (Pi.single σ 1) * ψ (Pi.single σ 1) = ψ (Pi.single σ 1) * 1 := by
      rw [← map_mul, ← Pi.single_mul, mul_one, mul_one]
    exact mul_left_cancel₀ hσ h2
  have hloc : ∀ x x' : C.G → C.B, x σ = x' σ → ψ x = ψ x' := by
    intro x x' hxx
    have hx : ∀ y : C.G → C.B, ψ y = ψ (y * Pi.single σ 1) := fun y => by rw [map_mul, he, mul_one]
    rw [hx x, hx x']
    congr 1
    funext τ
    by_cases hτ : τ = σ
    · subst hτ
      simp [hxx]
    · simp [hτ]
  refine ⟨σ, RingHom.ext fun b' => ?_⟩
  have h1 := hψ 1 b'
  have h2 := hψ (σ • b') 1
  rw [map_one, one_mul] at h1
  rw [map_one, mul_one] at h2
  show β b' = γ (σ • b')
  rw [← h1, ← h2]
  exact hloc _ _ (by simp)

instance : Etale (pr C) := C.etale_spec

variable {C}

/-- `T` as an etale `X`-scheme. -/
abbrev tx (T : (SY C).Etale) : (SX A).Etale := (etComp (pr C)).obj T

/-- `T ×_X Y` as an etale `X`-scheme. -/
abbrev tp (T : (SY C).Etale) : (SX A).Etale := (etComp (pr C)).obj ((etPull (pr C)).obj (tx T))

/-- The section `ι σ` as a morphism of etale `X`-schemes. -/
def sec (T : (SY C).Etale) (σ : C.G) : tx T ⟶ tp T :=
  MorphismProperty.Over.homMk (secL T σ) (by
    show secL T σ ≫ pullback.snd (T.hom ≫ pr C) (pr C) ≫ pr C = T.hom ≫ pr C
    rw [secL_snd_assoc, act_pr]) trivial

theorem sec_left (T : (SY C).Etale) (σ : C.G) : (sec T σ).left = secL T σ := rfl

theorem sec_left_eq {T : (SY C).Etale} {W : (SX A).Etale} {σ τ : C.G} (gi gj : W ⟶ tx T)
    (h : gi ≫ sec T σ = gj ≫ sec T τ) : gi = gj := by
  let gl : W.left ⟶ T.left := gi.left
  let gl' : W.left ⟶ T.left := gj.left
  have h0 : gl ≫ secL T σ = gl' ≫ secL T τ := congrArg (fun φ : W ⟶ tp T => φ.left) h
  have h1 := congrArg (· ≫ pullback.fst (T.hom ≫ pr C) (pr C)) h0
  simp only [Category.assoc, secL_fst, Category.comp_id] at h1
  exact MorphismProperty.Over.Hom.ext h1

/-- **The sections are disjoint**: two of them agree only over the empty scheme. -/
theorem isEmpty_of_sec {T : (SY C).Etale} {W : (SX A).Etale} {σ τ : C.G} (hστ : σ ≠ τ) (g : W ⟶ tx T)
    (h : g ≫ sec T σ = g ≫ sec T τ) : IsEmpty W.left := by
  let gl : W.left ⟶ T.left := g.left
  have h0 : gl ≫ secL T σ = gl ≫ secL T τ := congrArg (fun φ : W ⟶ tp T => φ.left) h
  have h2 := congrArg (· ≫ pullback.snd (T.hom ≫ pr C) (pr C)) h0
  simp only [Category.assoc, secL_snd] at h2
  refine ⟨fun z => hστ ?_⟩
  let k := W.left.fromSpecResidueField z ≫ gl ≫ T.hom
  have hk : k ≫ act C σ = k ≫ act C τ := by
    simp only [k, Category.assoc, h2]
  apply eq_of_comp_eq C (Spec.preimage k).hom
  rw [← Spec.map_preimage k, act, act, ← Spec.map_comp, ← Spec.map_comp] at hk
  simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective hk)

variable (Λ : Type) [CommRing Λ]

/-- Restriction to the sections `ι σ`. -/
def secMap (F : EtSh Λ (SX A)) (T : (SY C).Etale) :
    F.obj.obj (op (tp T)) →ₗ[Λ] (C.G → F.obj.obj (op (tx T))) :=
  LinearMap.pi fun σ => (F.obj.map (sec T σ).op).hom

/-- The sections are natural in `T`. -/
theorem sec_naturality {T' T : (SY C).Etale} (h : T' ⟶ T) (σ : C.G) :
    sec T' σ ≫ (etComp (pr C)).map ((etPull (pr C)).map ((etComp (pr C)).map h)) =
      (etComp (pr C)).map h ≫ sec T σ :=
  MorphismProperty.Over.Hom.ext (secL_naturality h σ)

end TorSec

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_FV =====
section

/-!
# S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group

* `eqSh S a b`: for an etale sheaf `S` and families `a b : ι → (S ⟶ S)`, the subsheaf of sections `s` with
  `a i s = b i s` for all `i` (glued in `S`, membership by separatedness: `existsUnique_glueS`, `sep_eq`).
* For a Galois cover `C : GalCover A` (`π : Y = Spec B → X = Spec A`) and a representation `ρ` of `G` on `V`:
  `G` acts on `U ×_X Y` over `X` by `1 × σ_Y` (`tE`, natural in `U`), hence on `SV : U ↦ V_X(U ×_X Y)` (`aS`), and on
  values by `ρ(σ⁻¹)` (`th`, `bS`). `FV C Λ V ρ := eqSh (SV C Λ V) (aS C Λ V) (bS C Λ V ρ)`.
* `sec_tE`: `ι τ ≫ (1 × σ_Y) = ι (τ σ)`; `mem_FV_iff`: for `T` etale over `Y`, a section `s` of `V_X` over `T ×_X Y`
  lies in `F_V(T)` iff `s(τσ) = ρ(σ⁻¹) s(τ)` for all `σ τ`, where `s(τ)` is the restriction of `s` along `ι τ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

section EqSh

universe u

end EqSh

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-- `1 × σ_Y` as an endomorphism of the etale `X`-scheme `U ×_X Y`. -/
def tE (σ : C.G) (U : (SX A).Etale) :
    (etComp (pr C)).obj ((etPull (pr C)).obj U) ⟶ (etComp (pr C)).obj ((etPull (pr C)).obj U) :=
  MorphismProperty.Over.homMk (tL C σ U) (by
    show tL C σ U ≫ pullback.snd U.hom (pr C) ≫ pr C = pullback.snd U.hom (pr C) ≫ pr C
    rw [tL_snd_assoc, act_pr]) trivial

theorem tE_left (σ : C.G) (U : (SX A).Etale) : (tE C σ U).left = tL C σ U := rfl

theorem tE_naturality {U U' : (SX A).Etale} (f : U ⟶ U') (σ : C.G) :
    (etComp (pr C)).map ((etPull (pr C)).map f) ≫ tE C σ U' =
      tE C σ U ≫ (etComp (pr C)).map ((etPull (pr C)).map f) :=
  MorphismProperty.Over.Hom.ext (tL_naturality C f σ)

variable (Λ : Type) [CommRing Λ] (V : Type) [AddCommGroup V] [Module Λ V]

/-- The sheaf `SV : U ↦ V_X(U ×_X Y)` (`= π_* π^* V_X`). -/
def SV : EtSh Λ (SX A) :=
  ⟨(etPull (pr C)).op ⋙ (etComp (pr C)).op ⋙ (VX A Λ V).obj,
    (etPull (pr C)).op_comp_isSheaf_of_isSheaf (SX A).smallEtaleTopology (SY C).smallEtaleTopology _
      ((etComp (pr C)).op_comp_isSheaf (SY C).smallEtaleTopology (SX A).smallEtaleTopology (VX A Λ V))⟩

/-- `G` acting on `SV` through `1 × σ_Y`. -/
def aS (σ : C.G) : SV C Λ V ⟶ SV C Λ V :=
  ObjectProperty.homMk
    { app := fun U => (VX A Λ V).obj.map (tE C σ U.unop).op
      naturality := fun U U' f => by
        change (VX A Λ V).obj.map ((etComp (pr C)).map ((etPull (pr C)).map f.unop)).op ≫
            (VX A Λ V).obj.map (tE C σ U'.unop).op =
          (VX A Λ V).obj.map (tE C σ U.unop).op ≫
            (VX A Λ V).obj.map ((etComp (pr C)).map ((etPull (pr C)).map f.unop)).op
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp, ← op_comp,
          tE_naturality] }

variable {V} (ρ : Representation Λ C.G V)

/-- `G` acting on the values of `SV` through `ρ(σ⁻¹)`. -/
def bS (σ : C.G) : SV C Λ V ⟶ SV C Λ V :=
  ObjectProperty.homMk
    { app := fun U => (th C Λ ρ σ).hom.app (op ((etComp (pr C)).obj ((etPull (pr C)).obj U.unop)))
      naturality := fun _ _ f =>
        (th C Λ ρ σ).hom.naturality ((etComp (pr C)).map ((etPull (pr C)).map f.unop)).op }

/-- **The sheaf `F_V`**: sections `s` of `V_X` over `U ×_X Y` with `(1 × σ_Y)^* s = ρ(σ⁻¹) s` for all `σ`. -/
def FV : EtSh Λ (SX A) := eqSh (SV C Λ V) (aS C Λ V) (bS C Λ ρ)

variable {C}

/-- **`ι τ ≫ (1 × σ_Y) = ι (τ σ)`.** -/
theorem sec_tE (T : (SY C).Etale) (σ τ : C.G) : sec T τ ≫ tE C σ (tx T) = sec T (τ * σ) :=
  MorphismProperty.Over.Hom.ext (secL_tL T σ τ)

end TorSec

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Faith =====
section

/-!
# S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base

Germs of constant sections span the stalks of a constant sheaf (`constUnit_germ`); a section of a constant sheaf
has locally constant germs (`germ_constSh`, from local surjectivity of sheafification), so for maps `φ ψ` of constant
sheaves with finite source the locus of geometric points where their stalks agree is locally constant
(`constMap_stalk_locConst`). Transporting along a common etale trivialisation (`exists_common_triv`) gives the same
for `φ ψ : F ⟶ G` with `F` lisse and `G` locally constant (`stalkEq_locConst`). Headline: on a connected `X`, the stalk
functor at ANY geometric point is faithful on such maps (`stalk_faithful`, `stalkF_map_injective`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

namespace GeomPt

end GeomPt

variable {X : Scheme.{u}}

/-- **Agreement of stalk maps is locally constant** for `φ ψ : F ⟶ G`, `F` lisse, `G` locally constant. -/
theorem stalkEq_locConst {F G : EtSh Λ X} (hF : IsLisse Λ F) (hG : IsLocConst Λ G) (φ ψ : F ⟶ G)
    (s : GeomPt X) :
    ∃ O : Set X, IsOpen O ∧ s.center ∈ O ∧ ∀ s' : GeomPt X, s'.center ∈ O →
      ((s'.stalkF Λ).map φ = (s'.stalkF Λ).map ψ ↔ (s.stalkF Λ).map φ = (s.stalkF Λ).map ψ) := by
  obtain ⟨Y, h, hh, y, hy, M, N, hM, ⟨eF⟩, ⟨eG⟩⟩ := exists_common_triv hF hG s.center
  obtain ⟨t, ht, rfl⟩ := exists_geomPt_lift h s y hy
  have key : ∀ t' : GeomPt Y, ((t'.map h).stalkF Λ).map φ = ((t'.map h).stalkF Λ).map ψ ↔
      (t'.stalkF Λ).map (eF.inv ≫ (pull h Λ).map φ ≫ eG.hom) =
        (t'.stalkF Λ).map (eF.inv ≫ (pull h Λ).map ψ ≫ eG.hom) := fun t' => by
    rw [stalk_eq_iff_pull]
    simp only [Functor.map_comp, cancel_epi]
    exact (Iso.cancel_iso_hom_right _ _ ((t'.stalkF Λ).mapIso eG)).symm
  obtain ⟨O, hO, hyO, hc⟩ := constMap_stalk_locConst (eF.inv ≫ (pull h Λ).map φ ≫ eG.hom)
    (eF.inv ≫ (pull h Λ).map ψ ≫ eG.hom) t
  have hcen : ∀ t' : GeomPt Y, (t'.map h).center = h t'.center := fun t' =>
    Scheme.Hom.comp_apply t'.pt h default
  refine ⟨h '' O, h.isOpenMap O hO, ⟨t.center, hyO, (hcen t).symm⟩, ?_⟩
  rintro s' ⟨y', hy'O, hy'⟩
  obtain ⟨t', ht', rfl⟩ := exists_geomPt_lift h s' y' hy'
  rw [key, key]
  exact hc t' (ht' ▸ hy'O)

/-- **Faithfulness of the fibre functor on lisse sheaves (O10a)**: on a connected `X`, maps `φ ψ : F ⟶ G` (`F` lisse,
`G` locally constant) with the same stalk map at one geometric point `s` are equal. -/
theorem stalk_faithful [PreconnectedSpace X] {F G : EtSh Λ X} (hF : IsLisse Λ F) (hG : IsLocConst Λ G)
    {φ ψ : F ⟶ G} (s : GeomPt X) (h : (s.stalkF Λ).map φ = (s.stalkF Λ).map ψ) : φ = ψ := by
  have hf : IsLocallyConstant
      (fun x : X => ((geomPtAt x).stalkF Λ).map φ = ((geomPtAt x).stalkF Λ).map ψ) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨O, hO, hxO, hc⟩ := stalkEq_locConst hF hG φ ψ (geomPtAt x)
    refine ⟨O, hO, (center_geomPtAt x) ▸ hxO, fun x' hx' => propext (hc (geomPtAt x') ?_)⟩
    rw [center_geomPtAt]
    exact hx'
  have h0 : ((geomPtAt s.center).stalkF Λ).map φ = ((geomPtAt s.center).stalkF Λ).map ψ := by
    obtain ⟨O, -, hsO, hc⟩ := stalkEq_locConst hF hG φ ψ s
    exact (hc (geomPtAt s.center) (by rw [center_geomPtAt]; exact hsO)).2 h
  exact hom_ext_stalk Λ fun x => (hf.apply_eq_of_preconnectedSpace x s.center).mpr h0

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_StalkFV =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`

For a geometric point `t` of `Y = Spec B`, the stalk of `F_V` at `t ≫ π` is `V` (`stalkFV`: restriction to `Y`
(`resFibIso`), `F_V|_Y ≅ V_X|_Y` (`resIso`), constant stalks). Its inverse sends `v` to the germ of the section
`unitFV v` of `F_V` over `Y` (`stalkFV_inv`). The element `g ∈ G` acting on `Y` over `X` moves `unitFV v` to
`unitFV (ρ g v)` (`map_actE_unitFV`), so an automorphism `τ` of `Spec Ω` over `X` with `τ ≫ t = t ≫ g_Y` acts on the
stalk by `ρ g` (`stalkAut_stalkFV_inv`). Every such `τ` determines a unique `g` (`existsUnique_act`, trivial inertia),
`actOf`, multiplicative in `τ` (`actOf_comp`), and `τ` acts on the stalk by `ρ (actOf τ)` (`stalkAut_stalkFV`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ] {V : Type}
  [AddCommGroup V] [Module Λ V] (ρ : Representation Λ C.G V)

/-- `g ∈ G` acting on `Y`, as an endomorphism of `Y` over `X`. -/
def actE (g : C.G) : tx (etId (SY C)) ⟶ tx (etId (SY C)) :=
  MorphismProperty.Over.homMk (act C g) (by
    change act C g ≫ 𝟙 _ ≫ pr C = 𝟙 _ ≫ pr C
    rw [Category.id_comp, act_pr]) trivial

/-- **`ι 1 ≫ (g × 1) = g ≫ ι g⁻¹`** on `Y ×_X Y`. -/
theorem sec_actE (g : C.G) :
    sec (etId (SY C)) 1 ≫ (etComp (pr C)).map ((etPull (pr C)).map (actE g)) = actE g ≫ sec (etId (SY C)) g⁻¹ :=
  MorphismProperty.Over.Hom.ext (secL_mL g)

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_GalFV =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`

Every geometric point `s` of `X = Spec A` lifts to `Y = Spec B` (`exists_lift`); for a lift `l`, the stalk of `F_V`
at `s` is `V` (`stalkFVAt`), an automorphism `τ` of `Spec Ω` over `X` moves `l` by a unique `actOfL τ ∈ G`
(`actOfL_eq_iff`, multiplicative: `actOfL_comp`) and acts on the stalk by `ρ (actOfL τ)` (`stalkAut_stalkFVAt`).
At `x̄ = geomPtAt x` this gives a hom `galFV : Gal(κ(x)^sep/κ(x)) →* G` with open kernel (`isOpen_ker_galFV`, via
the regular representation and discreteness of stalks), and the Galois representation on `(F_V)_x̄` is
`ρ ∘ galFV` (`galRep_FV`, `stalkFVAt_galRep`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

/-- **Every geometric point of `X` lifts to `Y`.** -/
theorem exists_lift (s : GeomPt (SX A)) : ∃ l : Spec (CommRingCat.of s.Ω) ⟶ SY C, l ≫ pr C = s.pt := by
  obtain ⟨y, hy⟩ := pr_surjective C s.center
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (pr C) s.pt y hy
  exact ⟨l, hl⟩

section Act

end Act

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_GenBr =====
section

/-!
# S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`

For a field `K` (a fraction field of `A`), a field `κ` with `K → κ`, and a separably closed `Ω/κ`, the maximal
unramified extension `K_U = maxUnram A K` embeds into `Ω` over `K` (`emb`), and restriction along this embedding is a
continuous group homomorphism `toPi1 : Gal(Ω/κ) →* Pi1 A K` (`emb_toPi1`), surjective when `K → κ` is onto
(`toPi1_surjective`), with kernel the automorphisms fixing `emb(K_U)` (`toPi1_eq_one_iff`).

Specialised to the generic point `η = ⊥` of `Spec A` (`κ(η) ≅ K`, `fracIso`), this is the bridge
`genToPi1 : Gal η →* Pi1 A K` from the Galois group acting on stalks at `η̄` (`galRep`) to `GalCover`'s `π₁`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves

namespace GenBr

section Abstract

attribute [local instance] embAlg

attribute [local instance] embTower

end Abstract

section Generic

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

attribute [local instance] genAlg

attribute [local instance] genAlgSep

attribute [local instance] genTower

theorem genEmb_algebraMap (k : K) :
    genEmb A K (algebraMap K (maxUnram A K) k) =
      algebraMap (genField A) (SeparableClosure (genField A)) (fracIso A K k) :=
  (emb A K (SeparableClosure (genField A))).commutes k

theorem genEmb_genToPi1 (σ : Gal (genPt A)) (x : maxUnram A K) :
    genEmb A K (genToPi1 A K σ x) = σ (genEmb A K x) :=
  emb_toPi1 A K (SeparableClosure (genField A)) (genField A) σ x

theorem genToPi1_eq_one_iff (σ : Gal (genPt A)) :
    genToPi1 A K σ = 1 ↔ ∀ x : maxUnram A K, σ (genEmb A K x) = genEmb A K x :=
  toPi1_eq_one_iff A K (SeparableClosure (genField A)) (genField A) σ

theorem genToPi1_surjective : Function.Surjective (genToPi1 A K) :=
  toPi1_surjective A K (SeparableClosure (genField A)) (genField A) (fracIso A K).surjective

theorem genToPi1_continuous : Continuous (genToPi1 A K) :=
  toPi1_continuous A K (SeparableClosure (genField A)) (genField A)

end Generic

end GenBr

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GalGen =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`

For a finite Galois subextension `L ⊆ K_U` unramified over `A` and its cover `C = coverOf L`
(`B` = integral closure of `A` in `L`, `G = Gal(L/K)`), restriction is a hom `resL : π₁ = Gal(K_U/K) →* G`
(`resL_spec`). The embedding `K_U → κ(η)^sep` of `GenBr` gives a lift `lGen : Spec κ(η)^sep → Spec B` of the
generic geometric point `η̄` (`hlGen`), and for it `galFV = resL ∘ genToPi1` (`galFV_gen`). Hence the Galois
representation on `(F_V)_η̄` is `ρ ∘ resL ∘ genToPi1` (`stalkFVGen_galRep`): it factors through `π₁`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
variable (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

/-- `B → K_U → κ(η)^sep`. -/
def gam : (coverOf A K L hL).B →+* SeparableClosure (genField A) :=
  (genEmb A K).comp ((IntermediateField.inclusion (le_maxUnram A K L hL)).toRingHom.comp
    (algebraMap (integralClosure A L) L))

/-- The lift of the generic geometric point `η̄` to `Spec B` given by `gam`. -/
def lGen : Spec (CommRingCat.of (geomPtAt (genPt A)).Ω) ⟶ SY (coverOf A K L hL) :=
  Spec.map (CommRingCat.ofHom (gam A K L hL))

theorem hlGen : lGen A K L hL ≫ pr (coverOf A K L hL) = (geomPtAt (genPt A)).pt := by
  change Spec.map (CommRingCat.ofHom (gam A K L hL)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (coverOf A K L hL).B)) =
    Spec.map (CommRingCat.ofHom (algebraMap (genField A) (SeparableClosure (genField A)))) ≫
      (Spec (CommRingCat.of A)).fromSpecResidueField (genPt A)
  refine (Spec.map_comp _ _).symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun φ => Spec.map (CommRingCat.ofHom
    (algebraMap (genField A) (SeparableClosure (genField A)))) ≫ φ)
    (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of A) (genPt A)))
  refine Eq.trans ?_ (congrArg (fun φ => Spec.map (CommRingCat.ofHom
    (algebraMap (genField A) (SeparableClosure (genField A)))) ≫ φ) (Spec.map_comp _ _))
  refine Eq.trans ?_ (Spec.map_comp _ _)
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  exact (congrArg (genEmb A K) (gam_algebraMap A K L hL a)).trans ((genEmb_algebraMap A K _).trans
    (congrArg (algebraMap (genField A) (SeparableClosure (genField A))) (fracIso_algebraMap A K a)))

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtCompact_Exact =====
section

/-!
# S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)

Exactness is detected on stalks (`exact_iff_stalk`, `exact_of_family`):
* `f^*` for every `f`: `(f^*F)_s ≅ F_(s ≫ f)` (`pullStalkIso`);
* `i_*` for a closed immersion `i`: at points of `Z`, `i_* ⋙ (t ≫ i)-stalk ≅ t-stalk` (counit iso),
  off `Z` the stalks vanish;
* `j_!` for an open immersion `j`: `lshStalkIso` on the image, zero stalks off it.
Each functor is additive and preserves homology, hence preserves finite limits and colimits.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section Pull

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

instance pull_preservesFiniteLimits : PreservesFiniteLimits (pull f Λ) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance pull_preservesMonomorphisms : (pull f Λ).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_map_exact _ (pull_map_exact Λ f)

end Pull

section Closed

end Closed

section Open

end Open

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_SkyG =====
section

/-!
# S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point

For a point `Φ` of the small etale site of `X`, a family `act σ` of endomorphisms of its fibre functor and a family
`ρ σ` of linear endomorphisms of a module `M`, the maps `β : Φ.fiber.obj U → M` with `β (act σ a) = ρ σ (β a)` form a
sheaf `skyG` (glued along the jointly surjective fibres of a covering, well defined because `Φ.fiber.Elements` is
cofiltered). Evaluation at a fibre element gives `evG : (skyG)_Φ ⟶ M`, and a sheaf whose germs are equivariant maps to
`skyG` by `unitG` with `evG ∘ (unitG)_Φ = id`. Used for Galois descent over a field (O9).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} (Φ : GrothendieckTopology.Point.{u} (Scheme.smallEtaleTopology X)) {Γ : Type u}
  (act : Γ → (Φ.fiber ⟶ Φ.fiber)) (Λ : Type u) [CommRing Λ] {M : Type u} [AddCommGroup M] [Module Λ M]
  (ρ : Γ → (M →ₗ[Λ] M))

section Unit

variable (F : EtSh Λ X)
  (ρF : Γ → ((Φ.sheafFiber (A := ModuleCat.{u} Λ)).obj F →ₗ[Λ] (Φ.sheafFiber (A := ModuleCat.{u} Λ)).obj F))
  (hF : ∀ (σ : Γ) (U : X.Etale) (a : Φ.fiber.obj U) (z : F.obj.obj (op U)),
    (Φ.toPresheafFiber U ((act σ).app U a) F.obj).hom z = ρF σ ((Φ.toPresheafFiber U a F.obj).hom z))

/-- `evG ∘ (unitG)_Φ = id`: the germ of the germ map is evaluation. -/
theorem unitG_evG_apply (v : (Φ.sheafFiber (A := ModuleCat.{u} Λ)).obj F) :
    (evG Φ act Λ ρF).hom ((Φ.sheafFiber.map (unitG Φ act Λ F ρF hF)).hom v) = v := by
  obtain ⟨U, a, z, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := F.obj) v
  change (evG Φ act Λ ρF).hom ((Φ.toPresheafFiber U a F.obj ≫
    Φ.presheafFiber.map (unitG Φ act Λ F ρF hF).hom).hom z) = _
  rw [Φ.toPresheafFiber_naturality]
  exact evG_germ Φ act Λ ρF U a _

end Unit

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_GenFrac =====
section

/-!
# S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)

`A` a domain, `η` the generic point of `U = Spec A`, `Y = Spec κ(η)` with its point `x0 = ptOf η`,
`g : Y ⟶ U` (`= SgUnit.gη A`), `κ0 = κ(x0)`, `Ω = κ0^sep`.

* `botIso A : (⊥ : Ideal A).ResidueField ≃+* κ0`; instances `Algebra A κ0`, **`IsFractionRing A κ0`**,
  `Algebra A Ω`, `IsScalarTower A κ0 Ω`;
* `map_ptResidueIso_hom`, **`map_algebraMap`**: `Spec (A → κ0) = (Y → κ(x0)) ≫ g`;
* **`preimage_pt`**: the ring map of `x̄ ≫ g : Spec Ω → U` is `algebraMap A Ω`;
* **`phiA A V e he a : B →ₐ[A] Ω`**: `FibPt.phi` at a fibre point of `g^* V` as an `A`-algebra map.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFrac

open RamanujanPetersson.EtSheaves

variable (A : Type) [CommRing A] [IsDomain A]

theorem phiA_apply {B : Type} [CommRing B] [Algebra A B] (V : (Spec (CommRingCat.of A)).Etale)
    (e : V.left ⟶ Spec (CommRingCat.of B)) (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = V.hom)
    (a : (geomPtAt (x0 A)).point.fiber.obj ((etPull (gen A)).obj V)) (c : B) :
    phiA A V e he a c = (FibPt.phi (x0 A) (gen A) V e a).hom c := rfl

end RamanujanPetersson.EtCompact.GenFrac

end

end

-- ===== S4.Def_RP_EtCompact_LT =====
section

/-!
# S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)

`A` a domain, `g = gen A : Spec κ(η) ⟶ Spec A`, `x0` the point of `Spec κ(η)`, `Ω = κ(x0)^sep`.
`ι : Ns ⟶ I`, `p : I ⟶ Q` sheaves on `Spec κ(η)`, exact on stalks with `Gal` acting trivially on `ι(Ns)`.

* `specEt A B`: `Spec B` as an étale `Spec A`-scheme (`B` étale over `A`), `specEtMap h`, `Fib A B` (the fibre of the
  generic geometric point over `g^* Spec B`), `fmap`, `phiB A a : B →ₐ[A] Ω`, `phiB_map`;
* `KC hζ B q u e`: at every fibre point `a`, the germ of `q ∈ Q(g^* Spec B)` lifts to `m ∈ I_x̄` whose obstruction on
  `Stab(a)` is `∑ i, kchar(φ_a(u i)^{1/d}) • e i` (units `u i ∈ Bˣ`);
* **`exists_lift`**: then `q` lifts to `I` on an étale surjective `V' ⟶ Spec B` (Kummer covers adjoining the
  `d`-th roots of the `u i` one at a time; the empty case is `GalLift.exists_lift_of_fixed`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.LT

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer

variable (A : Type) [CommRing A] [IsDomain A]

variable {A}

variable (A)

/-- `φ_a : B →ₐ[A] Ω` at a fibre point. -/
def phiB {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B] (a : Fib A B) :
    B →ₐ[A] SeparableClosure (κ0 A) :=
  phiA A (specEt A B) (𝟙 _) (Category.id_comp _) a

theorem phiB_apply {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B] (a : Fib A B) (c : B) :
    phiB A a c = (FibPt.phi (x0 A) (gen A) (specEt A B) (𝟙 _) a).hom c := rfl

theorem phiB_map {B B' : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B] [CommRing B'] [Algebra A B']
    [Algebra.Etale A B'] (h : B →ₐ[A] B') (a : Fib A B') (c : B) :
    phiB A a (h c) = phiB A (fmap A h a) c := by
  have key : CommRingCat.ofHom h.toRingHom ≫ FibPt.phi (x0 A) (gen A) (specEt A B') (𝟙 _) a =
      FibPt.phi (x0 A) (gen A) (specEt A B) (𝟙 _) (fmap A h a) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans ?_
    refine (congrArg (· ≫ Spec.map (CommRingCat.ofHom h.toRingHom))
      (FibPt.map_phi (x0 A) (gen A) (specEt A B') (𝟙 _) a)).trans ?_
    refine Eq.trans ?_ (FibPt.map_phi (x0 A) (gen A) (specEt A B) (𝟙 _) (fmap A h a)).symm
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (((geomPtAt (x0 A)).liftOf a).left ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (pullback.fst (specEt A B').hom (gen A) ≫ ·) (Category.id_comp _)))).trans ?_
    refine Eq.trans ?_ (congrArg (((geomPtAt (x0 A)).liftOf (fmap A h a)).left ≫ ·)
      (Category.comp_id (pullback.fst (specEt A B).hom (gen A)))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (((geomPtAt (x0 A)).liftOf a).left ≫ ·) ?_
    exact (pullback.lift_fst _ _ _).symm
  exact congrArg (fun f => f.hom c) key

section Sheaves

end Sheaves

end RamanujanPetersson.EtCompact.LT

end

end

-- ===== S4.Def_RP_EtSheaves_Trans =====
section

/-!
# S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element

For an etale `W → X` and two lifts `a, b : Spec Ω → W` of the geometric point `geomPtAt x` (`Ω = κ(x)^sep`) that hit
the same point `w` of `W`, there is `σ ∈ Gal(Ω/κ(x))` with `σ · a = b` (`exists_galAct_eq`): both lifts are
`κ(x)`-embeddings `κ(w) → Ω`, which differ by an automorphism of the normal extension `Ω`. Consequently the germs of a
section at `a` and `b` differ by `σ` (`exists_germ_galRep`), with `σ` independent of the sheaf.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace Trans

variable {X : Scheme.{u}} (x : X)

/-- Two lifts `Spec Ω ⟶ W` of `geomPtAt x` through `g : W ⟶ X` hitting the same point differ by a Galois element. -/
theorem exists_galSpec_comp {W : Scheme.{u}} (g : W ⟶ X)
    (la lb : Spec (CommRingCat.of (SeparableClosure (X.residueField x))) ⟶ W)
    (wa : la ≫ g = (geomPtAt x).pt) (wb : lb ≫ g = (geomPtAt x).pt)
    (hab : la (IsLocalRing.closedPoint (SeparableClosure (X.residueField x))) =
      lb (IsLocalRing.closedPoint (SeparableClosure (X.residueField x)))) :
    ∃ σ : Gal x, galSpec x σ ≫ la = lb := by
  have key : ∀ (w w' : W) (α : W.residueField w ⟶ CommRingCat.of (SeparableClosure (X.residueField x)))
      (β : W.residueField w' ⟶ CommRingCat.of (SeparableClosure (X.residueField x))), w = w' →
      (Spec.map α ≫ W.fromSpecResidueField w) ≫ g = (geomPtAt x).pt →
      (Spec.map β ≫ W.fromSpecResidueField w') ≫ g = (geomPtAt x).pt →
      ∃ σ : Gal x, galSpec x σ ≫ (Spec.map α ≫ W.fromSpecResidueField w) =
        Spec.map β ≫ W.fromSpecResidueField w' := by
    intro w w' α β h hα hβ
    subst h
    exact exists_pair x g w α β hα hβ
  have ea := eq_specMap la
  have eb := eq_specMap lb
  obtain ⟨σ, hσ⟩ := key _ _ (W.descResidueField (Scheme.stalkClosedPointTo la))
    (W.descResidueField (Scheme.stalkClosedPointTo lb)) hab
    (by rw [ea] at wa; exact wa) (by rw [eb] at wb; exact wb)
  refine ⟨σ, ?_⟩
  rw [ea, eb]
  exact hσ

end Trans

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GenChart =====
section

/-!
# S4-EtSheaves, O10f part d: standard etale charts with one generic point

Let `B` be an integrally closed domain and `S` a standard etale `B`-algebra which is noetherian. For every prime `q` of
`S` there is `f ∉ q` such that `D(f) ⊆ Spec S` contains at most one prime over `(0) ⊆ B` (`exists_away`), i.e.
`Spec S_f` has at most one point over the generic point of `Spec B` (`exists_away_uniq`).

Proof: `S` has finitely many minimal primes; let `f` be a product of elements `f_p ∈ p \ q`, one for each minimal
prime `p ⊄ q`. A prime `p₁` over `(0)` missing `f` contains a minimal prime `p`, which must lie in `q`; `p` is also over
`(0)`, so `p = p₁` by the unibranch property at `p₁`, hence `p₁ ⊆ q`. Two such primes lie in `q` and coincide by the
unibranch property at `q`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtSheaves.GenChart

variable {B S : Type*} [CommRing B] [CommRing S] [Algebra B S] [IsDomain B] [IsIntegrallyClosed B]

/-- A prime over `(0)` missing the product of the `sep q p` over the minimal primes lies in `q`. -/
theorem le_of_notMem (P : StandardEtalePresentation B S) (q : Ideal S) [q.IsPrime] (s : Finset (Ideal S))
    (hs : ∀ p ∈ minimalPrimes S, p ∈ s) (p₁ : Ideal S) [p₁.IsPrime]
    (hf : ∏ p ∈ s, sep q p ∉ p₁) (h0 : p₁.comap (algebraMap B S) = ⊥) : p₁ ≤ q := by
  obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal S) ≤ p₁)
  have : p.IsPrime := hp.1.1
  have hpq : p ≤ q := by
    by_contra h
    exact hf (Ideal.IsPrime.prod_mem_iff.2 ⟨p, hs p hp, hle (sep_mem h).1⟩)
  have hp0 : p.comap (algebraMap B S) = ⊥ := eq_bot_iff.2 ((Ideal.comap_mono hle).trans h0.le)
  rw [← Unibranch.unibranch P hle le_rfl hp0 h0]
  exact hpq

end RamanujanPetersson.EtSheaves.GenChart

end

end

-- ===== S4.Def_RP_EtSheaves_InertiaFix =====
section

/-!
# S4-EtSheaves, O10c part 2a: an inertia element fixes a prime of `B ⊗[A] R'` over `(0)`

Let `τ : B ≃ₐ[A] B` satisfy `τ b - b ∈ Q` for all `b` (an inertia element at `Q`), and let `𝔮` be a
prime of `S = B ⊗[A] R'` containing `Q ⊗ 1`. Then `τ ⊗ 1` maps `𝔮` to itself. If moreover `B` is an
integrally closed domain and `R'` is standard etale over `A`, a minimal prime `𝔭 ≤ 𝔮` of `S` lies
over `(0)` (flatness) and is fixed by `τ ⊗ 1` (unibranch property, part 1).
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves.InertiaFix

variable {A B R' : Type*} [CommRing A] [CommRing B] [CommRing R'] [Algebra A B] [Algebra A R']

/-- HEADLINE: an inertia element at `Q` fixes a prime of `B ⊗[A] R'` over `(0)` below `𝔮`. -/
theorem exists_fixed_prime [IsDomain B] [IsIntegrallyClosed B] (P0 : StandardEtalePresentation A R')
    (τ : B ≃ₐ[A] B) (Q : Ideal B) (hτ : ∀ b, τ b - b ∈ Q) (𝔮 : Ideal (B ⊗[A] R')) [𝔮.IsPrime]
    (h𝔮 : ∀ b ∈ Q, b ⊗ₜ[A] (1 : R') ∈ 𝔮) :
    ∃ 𝔭 : Ideal (B ⊗[A] R'), 𝔭.IsPrime ∧ 𝔭 ≤ 𝔮 ∧ 𝔭.comap (algebraMap B (B ⊗[A] R')) = ⊥ ∧
      𝔭.comap (tauT τ) = 𝔭 := by
  haveI : Algebra.IsStandardEtale A R' := ⟨⟨P0⟩⟩
  haveI : Module.Flat A R' := inferInstance
  obtain ⟨𝔭, h𝔭, h𝔭q⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (B ⊗[A] R'))) (J := 𝔮)
    bot_le
  haveI : 𝔭.IsPrime := h𝔭.1.1
  have h0 : 𝔭.comap (algebraMap B (B ⊗[A] R')) = ⊥ := comap_eq_bot_of_mem_minimalPrimes h𝔭
  refine ⟨𝔭, inferInstance, h𝔭q, h0, ?_⟩
  refine Unibranch.unibranch (P0.baseChange (T := B)) (𝔮 := 𝔮) ?_ h𝔭q ?_ h0
  · calc 𝔭.comap (tauT τ) ≤ 𝔮.comap (tauT τ) := Ideal.comap_mono h𝔭q
      _ = 𝔮 := comap_tauT_eq τ Q hτ 𝔮 h𝔮
  · ext b
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    rw [tauT_algebraMap, ← Ideal.mem_comap, h0, Ideal.mem_bot, map_eq_zero_iff τ τ.injective]

end RamanujanPetersson.EtSheaves.InertiaFix

end

end

-- ===== S4.Def_RP_EtSheaves_ConstFix =====
section

/-!
# S4-EtSheaves, O10c part 3: Galois elements fixing a trivialising lift act trivially

Let `g : Y ⟶ X` be etale with `g^* F ≅ M_Y` constant, and `t` a geometric point of `Y`. Every element of
`F_(t ≫ g)` is the germ of a section of `F` over `Y → X` at the lift `t` (`exists_germ_of_triv`). Hence an
automorphism `τ` of `Spec Ω` with `τ ≫ t = t` acts trivially on `F_(t ≫ g)` (`stalkAut_triv_eq_id`), and
`σ ∈ Gal(κ(x)^sep/κ(x))` with `Spec σ ≫ l = l` for a lift `l : Spec Ω ⟶ Y` of `x̄` acts trivially on `F_x̄`
(`galRep_eq_id_of_triv`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

variable {X Y : Scheme.{u}} (g : Y ⟶ X) [Etale g]

/-- The same for any geometric point `s` of `X` with a lift `l : Spec Ω ⟶ Y` fixed by `τ`. -/
theorem stalkAut_eq_id_of_lift (F : EtSh Λ X) (M : ModuleCat.{u} Λ) (e : (pull g Λ).obj F ≅ constSh Λ Y M)
    (s : GeomPt X) (l : Spec (CommRingCat.of s.Ω) ⟶ Y) (hl : l ≫ g = s.pt)
    (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hτ : τ ≫ s.pt = s.pt)
    (hfix : τ ≫ l = l) :
    ((s.stalkAut Λ τ hτ).app F).hom = LinearMap.id := by
  obtain ⟨Ω, pt⟩ := s
  change Spec (CommRingCat.of Ω) ⟶ Y at l
  change Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω) at τ
  revert pt
  intro pt hl hτ hfix
  change l ≫ g = pt at hl
  subst hl
  exact stalkAut_triv_eq_id g F M e ⟨Ω, l⟩ τ hτ hfix

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_SgUnit =====
section

/-!
# S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)

For `g : Y ⟶ X` and a `Λ`-module `M`, `uC g M : M_X ⟶ g_* M_Y` is the sheafified map sending a constant section `m`
over `V` to the constant section `m` over `V ×_X Y` (`uC_constUnit`).
* `mono_uC`: it is a monomorphism when every nonempty etale `V` has nonempty `V ×_X Y` (constant sections over a
  nonempty object are injective, `constUnit_injective`, and every section is locally constant);
* `epi_uC`: it is an epimorphism when every point of every etale `V` has an etale neighbourhood `V'` with
  `V' ×_X Y` having at most one point (every section of `M_Y` over such an object is constant, `eq_constUnit`);
* **`isIso_uC_genPt`**, **`unitIsoPush`**: for `A` a noetherian integrally closed domain, `U = Spec A`, `η` its
  generic point and `g = Spec κ(η) ⟶ U`: `Λ_U ≅ g_* Λ_η` (charts with one generic point, `ChartSch.hChart`, and
  `g` a preimmersion, so `V ×_U Spec κ(η) ↪ V`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

namespace SgUnit

universe u

section General

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}} (g : Y ⟶ X) (M : ModuleCat.{u} Λ)

theorem isIso_uC (hne : ∀ V : X.Etale, V.left → Nonempty ((etPull g).obj V).left)
    (hloc : ∀ (V : X.Etale) (v : V.left), ∃ (V' : X.Etale) (f : V' ⟶ V) (v' : V'.left),
      f.left v' = v ∧ ∀ a b : ((etPull g).obj V').left, a = b) : IsIso (uC g M) := by
  have := mono_uC g M hne
  have := epi_uC g M hloc
  exact isIso_of_mono_of_epi _

end General

section Spec

end Spec

end SgUnit

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_InertiaLift2 =====
section

/-!
# S4-EtSheaves, O10c part 2d: the inertia lift

HEADLINE `exists_inertia_lift`: let `τ ∈ Gal(L/K)` act on `B` (`Frac B = L`, `B` integrally closed)
through `τB` with `τB b - b ∈ Q` for all `b` (inertia at `Q`), and let `R'` be standard etale over `A`
with a prime `u` over `Q ∩ A`. Then for any separably closed `Ω` normal over `K` there are
`ψ : R' →ₐ[A] Ω`, `ι : L →ₐ[K] Ω` and `τ' ∈ Aut(Ω/K)` with `τ' ∘ ψ = ψ` and `τ' ∘ ι = ι ∘ τ`.
-/

set_option autoImplicit false

open Polynomial TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves.InertiaLift

variable {A K L B R' : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra B L] [IsScalarTower A B L] [IsFractionRing B L]
  [CommRing R'] [Algebra A R']

/-- The lift for a fixed branch `𝔭` of `B ⊗[A] R'` over `(0)` with `(τB ⊗ 1)⁻¹ 𝔭 = 𝔭`. -/
theorem exists_lift [Algebra.IsSeparable K L] (P0 : StandardEtalePresentation A R')
    (τ : L ≃ₐ[K] L) (τB : B ≃ₐ[A] B) (hτB : ∀ b, algebraMap B L (τB b) = τ (algebraMap B L b))
    (𝔭 : Ideal (B ⊗[A] R')) [𝔭.IsPrime] (h0 : 𝔭.comap (algebraMap B (B ⊗[A] R')) = ⊥)
    (hfix : 𝔭.comap (InertiaFix.tauT τB) = 𝔭)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsSepClosed Ω]
    [Normal K Ω] :
    ∃ ψ : R' →ₐ[A] Ω, ∃ ι : L →ₐ[K] Ω, ∃ τ' : Ω ≃ₐ[K] Ω,
      (∀ r, τ' (ψ r) = ψ r) ∧ ∀ l, τ' (ι l) = ι (τ l) := by
  have hinj := algebraMap_injective 𝔭 h0
  let lam : L →+* Fld 𝔭 := IsFractionRing.lift (A := B) (K := L) hinj
  have hlam : ∀ b, lam (algebraMap B L b) = algebraMap B (Fld 𝔭) b :=
    IsFractionRing.lift_algebraMap hinj
  letI : Algebra L (Fld 𝔭) := lam.toAlgebra
  letI : Algebra K (Fld 𝔭) := (lam.comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L (Fld 𝔭) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower B L (Fld 𝔭) := IsScalarTower.of_algebraMap_eq (fun b => (hlam b).symm)
  haveI : IsScalarTower A L (Fld 𝔭) := IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap A (Fld 𝔭) a = lam (algebraMap A L a)
    rw [IsScalarTower.algebraMap_apply A B L, hlam, ← IsScalarTower.algebraMap_apply])
  haveI : IsScalarTower A K (Fld 𝔭) := IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap A (Fld 𝔭) a = lam (algebraMap K L (algebraMap A K a))
    rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A B L, hlam,
      ← IsScalarTower.algebraMap_apply])
  haveI : Algebra.IsSeparable L (Fld 𝔭) := isSeparable_frac 𝔭 P0 (Fld 𝔭)
  haveI : Algebra.IsSeparable K (Fld 𝔭) := Algebra.IsSeparable.trans K L (Fld 𝔭)
  have hIJ : 𝔭 = 𝔭.map ((InertiaFix.tauT τB : B ⊗[A] R' ≃ₐ[A] B ⊗[A] R') :
      B ⊗[A] R' →+* B ⊗[A] R') := by
    have h := Ideal.map_comap_of_surjective (InertiaFix.tauT (R' := R') τB)
      (InertiaFix.tauT τB).surjective 𝔭
    rw [hfix] at h
    exact h.symm
  let τD := Ideal.quotientEquivAlg 𝔭 𝔭 (InertiaFix.tauT τB) hIJ
  let τE : Fld 𝔭 ≃ₐ[K] Fld 𝔭 := IsFractionRing.fieldEquivOfAlgEquiv K (Fld 𝔭) (Fld 𝔭) τD
  have hτE : ∀ s, τE (algebraMap (B ⊗[A] R' ⧸ 𝔭) (Fld 𝔭) (Ideal.Quotient.mk 𝔭 s)) =
      algebraMap (B ⊗[A] R' ⧸ 𝔭) (Fld 𝔭) (Ideal.Quotient.mk 𝔭 (InertiaFix.tauT τB s)) := by
    intro s
    rw [IsFractionRing.fieldEquivOfAlgEquiv_algebraMap]
    exact congrArg _ (Ideal.quotientEquivAlg_mk 𝔭 (InertiaFix.tauT τB) hIJ s)
  have hB : ∀ b, τE (algebraMap B (Fld 𝔭) b) = algebraMap B (Fld 𝔭) (τB b) := by
    intro b
    rw [IsScalarTower.algebraMap_apply B (B ⊗[A] R' ⧸ 𝔭) (Fld 𝔭),
      IsScalarTower.algebraMap_apply B (B ⊗[A] R' ⧸ 𝔭) (Fld 𝔭) (τB b),
      ← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, hτE,
      InertiaFix.tauT_algebraMap]
  have hlamτ : ∀ l, τE (lam l) = lam (τ l) := by
    have h : (τE : Fld 𝔭 →+* Fld 𝔭).comp lam = lam.comp (τ : L →+* L) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors B)
      ext b
      show τE (lam (algebraMap B L b)) = lam (τ (algebraMap B L b))
      rw [hlam, hB, ← hτB, hlam]
    intro l
    exact congrArg (fun φ : L →+* Fld 𝔭 => φ l) h
  let ρ : R' →ₐ[A] Fld 𝔭 := (IsScalarTower.toAlgHom A (B ⊗[A] R' ⧸ 𝔭) (Fld 𝔭)).comp
    ((Ideal.Quotient.mkₐ A 𝔭).comp Algebra.TensorProduct.includeRight)
  have hρ : ∀ r, τE (ρ r) = ρ r := by
    intro r
    show τE (algebraMap (B ⊗[A] R' ⧸ 𝔭) (Fld 𝔭) (Ideal.Quotient.mk 𝔭 ((1 : B) ⊗ₜ r))) =
      algebraMap (B ⊗[A] R' ⧸ 𝔭) (Fld 𝔭) (Ideal.Quotient.mk 𝔭 ((1 : B) ⊗ₜ r))
    rw [hτE, InertiaFix.tauT_tmul, map_one]
  obtain ⟨j, τ', hj⟩ := exists_lift_aut (Ω := Ω) τE
  refine ⟨(j.restrictScalars A).comp ρ, j.comp (IsScalarTower.toAlgHom K L (Fld 𝔭)), τ',
    fun r => ?_, fun l => ?_⟩
  · show τ' (j (ρ r)) = j (ρ r)
    rw [hj, hρ]
  · show τ' (j (lam l)) = j (lam (τ l))
    rw [hj, hlamτ]

end RamanujanPetersson.EtSheaves.InertiaLift

end

end

-- ===== S4.Def_RP_EtCompact_CechH =====
section

/-!
# S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)

* `Cech.ExtraCodeg X`: maps `h_n : X[n+1] ⟶ X[n]` of a cosimplicial module with `δ₀ ≫ h = 𝟙` and
  `δ_{j+1} ≫ h = h ≫ δ_j`; **`Cech.ExtraCodeg.exactAt_succ`**: then the alternating coface complex is exact in
  every degree `n + 1` (the contracting homotopy `d h + h d = 𝟙`).
* `Cech.fib_ext`, `Cech.exists_fib`: an element of `Φ.fiber` of a finite wide pullback is determined by, and can be
  built from, compatible projections (`Φ.fiber` preserves finite limits).
* `Cech.cons`: for a section `σ` of `Φ.fiber f`, prepending `σ (base x)` to `x`; `Cech.δ_zero_cons`,
  `Cech.δ_succ_cons`: the extra degeneracy identities on the fibres of `(Arrow.mk f).cechNerve`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe v u w

section Htpy

end Htpy

section Fib

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C] (P : C ⥤ Type w)
  [PreservesFiniteLimits P] {V W : C} (f : V ⟶ W)

variable {P f} (σ : P.obj W → P.obj V) (hσ : ∀ w, P.map f (σ w) = w)

theorem cons_π {n : ℕ} (x : P.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f)))
    (j : Fin (n + 2)) :
    P.map (WidePullback.π (fun _ : Fin (n + 2) => f) j) (cons σ hσ x) = consFun σ x j :=
  (exists_fib P f (consFun σ x) _ (consFun_spec σ hσ x)).choose_spec j

theorem δ_zero_cons {n : ℕ} (x : P.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f))) :
    P.map ((Arrow.mk f).cechNerve.δ (n := n) 0) (cons σ hσ x) = x := by
  refine fib_ext (n := n) P f _ _ fun j => ?_
  rw [← Functor.map_comp_apply, δ_π, Fin.succAbove_zero, cons_π, consFun_succ]

theorem δ_succ_cons {n : ℕ} (j : Fin (n + 2))
    (x : P.obj (widePullback W (fun _ : Fin (n + 2) => V) (fun _ => f))) :
    P.map ((Arrow.mk f).cechNerve.δ (n := n + 1) j.succ) (cons σ hσ x) =
      cons σ hσ (P.map ((Arrow.mk f).cechNerve.δ (n := n) j) x) := by
  refine fib_ext (n := n + 1) P f _ _ fun k => ?_
  rw [← Functor.map_comp_apply, δ_π, cons_π, cons_π]
  induction k using Fin.cases with
  | zero =>
    rw [Fin.succ_succAbove_zero, consFun_zero, consFun_zero, ← Functor.map_comp_apply, δ_base]
  | succ k =>
    rw [Fin.succ_succAbove_succ, consFun_succ, consFun_succ, ← Functor.map_comp_apply, δ_π]

end Fib

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_God =====
section

/-!
# S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)

For `F : EtSh Λ Y`, `god Λ F := ∏ₓ (x_*) (J_x)` with `J_x` an injective module containing the stalk `F_x`
(`x : Y`, geometric points `geomPtAt x`).
* `god Λ F` is injective; `godι Λ F : F ⟶ god Λ F` is a monomorphism.
* `cover_of_surjective`: a surjective etale arrow is a covering of the small etale site.
* **`god_cech_exactAt'`**: the Cech complex of a surjective etale arrow with values in `god Λ F` is exact in degrees
  `≥ 1`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology Opposite Simplicial
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable (Λ : Type u) [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

theorem godι_π (x : Y) :
    godι Λ F ≫ Pi.π (fun x : Y => (geomPtAt x).point.skyscraperSheaf (godJ Λ F x)) x = godιx Λ F x :=
  Pi.lift_π _ _

instance : Mono (godι Λ F) := by
  refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg => ?_
  refine hom_ext_stalk Λ fun x => ?_
  rw [Functor.map_zero]
  change (geomPtAt x).point.sheafFiber.map g = 0
  have h1 : g ≫ godιx Λ F x = 0 := by
    have := congrArg (· ≫ Pi.π (fun x : Y => (geomPtAt x).point.skyscraperSheaf (godJ Λ F x)) x) hg
    simpa only [Category.assoc, godι_π, zero_comp] using this
  have h2 := congrArg ((geomPtAt x).point.skyscraperSheafAdjunction.homEquiv Z (godJ Λ F x)).symm h1
  rw [godιx, Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Adjunction.homEquiv_counit,
    Functor.map_zero, zero_comp] at h2
  exact (cancel_mono (godm Λ F x)).1 (h2.trans zero_comp.symm)

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_CartanA =====
section

/-!
# S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)

`cechC Λ F f` is the Cech complex of the etale sheaf `F` along `f : V ⟶ W`; `CechExact Λ F` says it is exact in
degrees `≥ 1` for every surjective `f` between affine etale objects. For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of etale sheaves:
* **`sections_surj`**: if `X₁` is Cech-exact, `X₂(T) → X₃(T)` is surjective for every affine `T`;
* **`cechExact_X₃`**: if `X₁` and `X₂` are Cech-exact, so is `X₃`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology Opposite Simplicial
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable (Λ : Type u) [CommRing Λ] {Y : Scheme.{u}}

variable {Λ}

section Nerve0

end Nerve0

section Sec

variable {S : ShortComplex (EtSh Λ Y)} (hS : S.ShortExact)

include hS in
/-- **Step 2 of Cartan's lemma**: the quotient of Cech-exact sheaves is Cech-exact. -/
theorem cechExact_X₃ (h1 : CechExact Λ S.X₁) (h2 : CechExact Λ S.X₂) : CechExact Λ S.X₃ := by
  intro V W f hV hW hf n
  refine cech_exactAt_of_elt S.X₃ f n fun q hq => ?_
  have := hV
  have := hW
  have : IsAffine (nv f (n + 1)).left := isAffine_cechNerve f (n + 1)
  obtain ⟨p, rfl⟩ := sections_surj hS h1 (nv f (n + 1)) q
  have hc : (S.g.hom.app (op (nv f (n + 2)))).hom ((cd S.X₂ f (n + 1) (n + 2)).hom p) = 0 := by
    rw [← cech_d_nat S.g f (n + 1) (n + 2) p]
    exact hq
  obtain ⟨a, ha⟩ := sec_exact hS (nv f (n + 2)) _ hc
  have hda : (cd S.X₁ f (n + 2) (n + 3)).hom a = 0 := by
    apply sec_inj hS (nv f (n + 3))
    rw [← cech_d_nat S.f f (n + 2) (n + 3) a, ha, map_zero, cd_cd]
  obtain ⟨b, hb⟩ := cech_exact_elt S.X₁ f (n + 1) (n + 2) (n + 3) rfl rfl (h1 f hV hW hf (n + 1)) a hda
  have hx : (cd S.X₂ f (n + 1) (n + 2)).hom (p - (S.f.hom.app (op (nv f (n + 1)))).hom b) = 0 := by
    rw [map_sub, cech_d_nat S.f f (n + 1) (n + 2) b, hb, ha, sub_self]
  obtain ⟨c, hc'⟩ := cech_exact_elt S.X₂ f n (n + 1) (n + 2) rfl rfl (h2 f hV hW hf n) _ hx
  refine ⟨(S.g.hom.app (op (nv f n))).hom c, ?_⟩
  rw [cech_d_nat S.g f n (n + 1) c, hc', map_sub, sec_fg, sub_zero]

end Sec

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_Germ =====
section

/-!
# S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)

* `etale_lqf`: etale morphisms are locally quasi-finite.
* `exists_fib_over`, `exists_lift_fib`: fibre points over a given point, lifts of fibre points along etale arrows.
* **`fiber_eq_of_pt`**: if `Gal x` is trivial, a fibre point of `geomPtAt x` is determined by its underlying point.
* `ux F x : F ⟶ x̄_* F_x̄` (the unit of the skyscraper adjunction), `ux_π_apply` (its components are the germs),
  `pi_ext`, `ux_eq_zero_iff`, `germ_map`.
* **`eq_zero_of_germs`**: a section all of whose germs vanish is zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

section Fib

end Fib

section Germ

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- Sections whose images under all units agree are equal. -/
theorem eq_of_ux {T : Y.Etale} (s s' : F.obj.obj (op T))
    (h : ∀ x : Y, ((ux F x).hom.app (op T)).hom s = ((ux F x).hom.app (op T)).hom s') : s = s' := by
  refine eq_of_germs F s s' fun x a => ?_
  exact (ux_π_apply F x a s).symm.trans
    ((congrArg (Pi.π (fun _ => Mx F x) a).hom (h x)).trans (ux_π_apply F x a s'))

end Germ

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_RepExt =====
section

/-!
# S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)

For `ρ : Representation Λ G M` and a 1-cocycle `c` (`IsCocycle ρ c`):
* `extRep ρ c hc` on `M × Λ`: `g • (m, a) = (ρ g m + a • c g, a)`; `M → M × Λ → Λ` is equivariant
  (`extRep_inl`, `extRep_snd`); `isOpen_ker_extRep`: open kernel if `ρ` has open kernel and `c` is locally constant;
* `exists_retraction_iff`: an equivariant retraction of `M → M × Λ` exists iff `c` is a coboundary;
* for an extension `0 → M →ⁱ E →ᵖ Λ → 0` of representations and `w ∈ E` with `p w = 1`: `extCocycle` is a cocycle
  (`isCocycle_extCocycle`), and `extIso : E ≃ₗ M × Λ` intertwines `ρE` with `extRep` (`extIso_equivariant`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtCompact

section RepExt

end RepExt

section FromExt

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  {ρ : Representation Λ G M} {E : Type*} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ G E}
  {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}

variable (h : IsRepExt ρ ρE i p) (w : E) (hw : p w = 1)

/-- The isomorphism `E ≃ M × Λ`. -/
def extIso : E ≃ₗ[Λ] M × Λ := LinearEquiv.ofBijective (extIsoFun h w hw) (extIsoFun_bijective h w hw)

theorem extIso_apply (v : E) : extIso h w hw v = extIsoFun h w hw v := rfl

end FromExt

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_FVMap =====
section

/-!
# S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms

* `eqShMap`: a map `φ : S ⟶ S'` intertwining `a, b` with `a', b'` restricts to the equaliser subsheaves.
* `cMap f : V_X ⟶ W_X` (constant sheaf map), `cMap_constUnit`; `sMap f : SV V ⟶ SV W`.
* `FVMap f hf : F_V ⟶ F_W` for a `G`-equivariant `f : V →ₗ W`; `eT_FVMap`, `FVMap_unitFV`.
* `stalkFV_FVMap`, `stalkFVAt_FVMap`, `stalkFVAt_FVMap_hom`: under `stalkFVAt`, the stalk map of `FVMap f` is `f`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

section EqMap

universe u

variable {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}}

variable {S S' : EtSh Λ Z} {ι : Type*} (a b : ι → (S ⟶ S)) (a' b' : ι → (S' ⟶ S')) (φ : S ⟶ S')
  (ha : ∀ i, a i ≫ φ = φ ≫ a' i) (hb : ∀ i, b i ≫ φ = φ ≫ b' i)

theorem eqShMap_val (U : Z.Etale) (s : (eqSh S a b).obj.obj (op U)) :
    (((eqShMap a b a' b' φ ha hb).hom.app (op U)).hom s).1 = (φ.hom.app (op U)).hom s.1 := rfl

end EqMap

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]

/-- `f` on `SV : U ↦ V_X(U ×_X Y)`. -/
def sMap (f : V →ₗ[Λ] W) : SV C Λ V ⟶ SV C Λ W :=
  ObjectProperty.homMk
    { app := fun U => (cMap Λ f).hom.app (op ((etComp (pr C)).obj ((etPull (pr C)).obj U.unop)))
      naturality := fun _ _ g =>
        (cMap Λ f).hom.naturality ((etComp (pr C)).map ((etPull (pr C)).map g.unop)).op }

theorem aS_sMap (f : V →ₗ[Λ] W) (σ : C.G) : aS C Λ V σ ≫ sMap (C := C) Λ f = sMap Λ f ≫ aS C Λ W σ :=
  Sheaf.hom_ext (NatTrans.ext (funext fun U => (cMap Λ f).hom.naturality (tE C σ U.unop).op))

theorem bS_sMap (ρV : Representation Λ C.G V) (ρW : Representation Λ C.G W) (f : V →ₗ[Λ] W)
    (hf : ∀ g : C.G, f ∘ₗ ρV g = ρW g ∘ₗ f) (σ : C.G) :
    bS C Λ ρV σ ≫ sMap (C := C) Λ f = sMap Λ f ≫ bS C Λ ρW σ :=
  Sheaf.hom_ext (NatTrans.ext (funext fun U => congrArg
    (fun χ : VX A Λ V ⟶ VX A Λ W => χ.hom.app (op ((etComp (pr C)).obj ((etPull (pr C)).obj U.unop))))
    (th_cMap Λ ρV ρW f hf σ)))

variable (ρV : Representation Λ C.G V) (ρW : Representation Λ C.G W) (f : V →ₗ[Λ] W)
  (hf : ∀ g : C.G, f ∘ₗ ρV g = ρW g ∘ₗ f)

/-- **`F_V ⟶ F_W` for a `G`-equivariant `f : V → W`.** -/
def FVMap : FV C Λ ρV ⟶ FV C Λ ρW :=
  eqShMap (aS C Λ V) (bS C Λ ρV) (aS C Λ W) (bS C Λ ρW) (sMap (C := C) Λ f) (aS_sMap Λ f)
    (bS_sMap Λ ρV ρW f hf)

end TorSec

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_LerayG =====
section

/-!
# S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)

Generic part (`LerayG`): `adj : L ⊣ R` between abelian categories, `L` preserving monomorphisms, `eAB : L A ≅ B`.
For `N : D` with injective presentation `N ↪ I ↠ Qt N`:
* `R1 R N := coker(R I → R (Qt N))` (`= R¹R N`), short exact `presA : 0 → R N → R I → C → 0` and
  `presB : 0 → C → R (Qt N) → R1 → 0`;
* `lift_push`: lifting `A`-sections along `R φ` from lifting `B`-sections along `φ`.
Under `hη : Ext²(B, -) = 0` and `hR : R1 R (Qt M) = 0` for all `M` (`R²R = 0`):
* **`H_push_Qt_eq_zero`**: `Ext^(m+1)(A, R (Qt M)) = 0`;
* **`H_push_eq_zero_of_R1`**: `Ext^(n+3)(A, R N) = 0` if `Ext^(n+1)(A, R1 R N) = 0`;
* **`H_push_two_eq_zero`**: `Ext²(A, R N) = 0` if every `A`-section of `R1 R N` lifts to `R (Qt N)`.
Specialised to `pull g ⊣ push g`, `A = Λ_X`, `B = Λ_Y` (étale cohomology `H Λ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- `0 → R N → R I → C → 0`. -/
abbrev presA (R : D ⥤ C) [R.PreservesZeroMorphisms] (N : D) : ShortComplex C :=
  ShortComplex.mk (R.map (Injective.ι N)) (Abelian.factorThruImage (pushπ R N)) (by
    rw [← cancel_mono (Abelian.image.ι (pushπ R N)), Category.assoc, Abelian.image.fac, zero_comp,
      ← Functor.map_comp, cokernel.condition, Functor.map_zero])

/-- `0 → C → R (Qt N) → R1 → 0`. -/
abbrev presB (R : D ⥤ C) (N : D) : ShortComplex C :=
  ShortComplex.mk (Abelian.image.ι (pushπ R N)) (cokernel.π (pushπ R N)) (by
    rw [← cancel_epi (Abelian.factorThruImage (pushπ R N)), ← Category.assoc, Abelian.image.fac,
      cokernel.condition, comp_zero])

end LerayG

open RamanujanPetersson.EtSheaves

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (Λ : Type u) [CommRing Λ]

/-- **`R¹g_* N`** := `coker(g_* I → g_* (I/N))`. -/
abbrev R1 (N : EtSh Λ Y) : EtSh Λ X := LerayG.R1 (push g Λ) N

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Cartan =====
section

/-!
# S4-EtCompact: Cartan's lemma (O8c (B), file C5b)

**`H_eq_zero_of_cechExact`**: on an affine scheme `Y`, an etale sheaf `F` that is Cech-exact on surjective arrows
between affine etale objects (`CechExact Λ F`) has `H^(n+1)(Y, F) = 0` for all `n`.

Proof: embed `F` into the injective, Cech-exact sheaf `god Λ F`; the quotient `Q` is Cech-exact (`cechExact_X₃`), global
sections of `god Λ F → Q` are surjective (`sections_surj`), so `H¹(F) = 0`, and `H^(n+2)(F) ≅ H^(n+1)(Q)`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

variable (Λ) in
/-- `0 → F → god F → god F / F → 0`. -/
abbrev godSC (F : EtSh Λ Y) : ShortComplex (EtSh Λ Y) := cokSC (godι Λ F)

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_FibMk =====
section

/-!
# S4-EtCompact, B1b: fibre points from embeddings, and finite fixing sets

`A` a domain, `g = gen A`, `x0`, `Ω = κ(x0)^sep` (an `A`-algebra), `B` étale over `A`.

* **`fibOf ψ : Fib A B`** for an `A`-algebra map `ψ : B →ₐ[A] Ω` (the lift `Spec Ω → Spec B ×_U Y`),
  `phi_fibOf`, **`phiB_fibOf`**: `φ_(fibOf ψ) = ψ`;
* **`fib_ext`**: fibre points with the same `φ` are equal;
* **`exists_fin_fix`**: every stalk element is fixed by all `σ` fixing some finite `T ⊆ κ(x)^sep` pointwise.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.FibMk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.LT

section Fin

end Fin

variable {A : Type} [CommRing A] [IsDomain A] {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]

/-- The fibre point of an `A`-algebra embedding `ψ : B →ₐ[A] Ω`. -/
def fibOf (ψ : B →ₐ[A] SeparableClosure (κ0 A)) : Fib A B :=
  (Over.homMk (pullback.lift (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (geomPtAt (x0 A)).pt (cond ψ))
    (pullback.lift_snd _ _ _) : CategoryTheory.Over.mk (geomPtAt (x0 A)).pt ⟶
      (Scheme.Etale.forget _).obj ((etPull (gen A)).obj (specEt A B)))

theorem liftOf_fibOf (ψ : B →ₐ[A] SeparableClosure (κ0 A)) :
    ((geomPtAt (x0 A)).liftOf (fibOf ψ)).left =
      pullback.lift (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (geomPtAt (x0 A)).pt (cond ψ) := rfl

theorem phi_fibOf (ψ : B →ₐ[A] SeparableClosure (κ0 A)) :
    FibPt.phi (x0 A) (gen A) (specEt A B) (𝟙 _) (fibOf ψ) = CommRingCat.ofHom ψ.toRingHom := by
  apply Spec.map_injective
  refine (FibPt.map_phi _ _ _ _ _).trans ?_
  refine (congrArg (((geomPtAt (x0 A)).liftOf (fibOf ψ)).left ≫ ·)
    (Category.comp_id (pullback.fst (specEt A B).hom (gen A)))).trans ?_
  exact pullback.lift_fst _ _ _

theorem phiB_fibOf (ψ : B →ₐ[A] SeparableClosure (κ0 A)) : phiB A (fibOf ψ) = ψ := by
  refine AlgHom.ext fun c => ?_
  exact congrArg (fun f => f.hom c) (phi_fibOf ψ)

/-- **Fibre points are determined by `φ`.** -/
theorem fib_ext {a a' : Fib A B} (h : ∀ c, phiB A a c = phiB A a' c) : a = a' := by
  have hφ : FibPt.phi (x0 A) (gen A) (specEt A B) (𝟙 _) a = FibPt.phi (x0 A) (gen A) (specEt A B) (𝟙 _) a' := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact h
  have e1 := FibPt.map_phi (x0 A) (gen A) (specEt A B) (𝟙 _) a
  have e2 := FibPt.map_phi (x0 A) (gen A) (specEt A B) (𝟙 _) a'
  rw [hφ, e2] at e1
  have e3 : ((geomPtAt (x0 A)).liftOf a).left ≫ pullback.fst (specEt A B).hom (gen A) =
      ((geomPtAt (x0 A)).liftOf a').left ≫ pullback.fst (specEt A B).hom (gen A) :=
    (congrArg (((geomPtAt (x0 A)).liftOf a).left ≫ ·)
      (Category.comp_id (pullback.fst (specEt A B).hom (gen A)))).symm.trans (e1.symm.trans
      (congrArg (((geomPtAt (x0 A)).liftOf a').left ≫ ·)
        (Category.comp_id (pullback.fst (specEt A B).hom (gen A)))))
  refine fiber_ext _ (pullback.hom_ext e3 ?_)
  exact (Over.w ((geomPtAt (x0 A)).liftOf a)).trans (Over.w ((geomPtAt (x0 A)).liftOf a')).symm

end RamanujanPetersson.EtCompact.FibMk

end

end

-- ===== S4.Def_RP_EtCompact_Chart =====
section

/-!
# S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)

`A` a noetherian integrally closed domain.

* **`exists_chart`**: every point of an étale `V ⟶ Spec A` is hit by `specEt A B ⟶ V` with at most one prime of `B`
  over `(0)` (`ChartAlg.exists_chartAlg` on an affine refinement);
* `subsingleton_pull` (then `g^* Spec B` has one point), `exists_prime_le` (going-down), `nonempty_fib`, `ker_le`
  (`ker φ_a ⊆ P₀` for every fibre point `a` and every prime `P₀`), `alg_injective`;
* **`exists_chart_sc`**: for `φ : G ⟶ C` epi and `b : Λ ⟶ C`, a chart `B` at `x` with a prime `P₀` over `x` on which
  `b(1)` lifts to `G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.Chart

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.LT

variable {A : Type} [CommRing A] [IsDomain A]

section B

variable {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]

/-- `ker φ_a` lies in every prime of `B` when `B` has one prime over `(0)`. -/
theorem ker_le
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
      P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂) (a : Fib A B) (P₀ : PrimeSpectrum B) :
    RingHom.ker (phiB A a) ≤ P₀.asIdeal := by
  obtain ⟨P, hP, hPb⟩ := exists_prime_le (A := A) P₀
  have hkb : (RingHom.ker (phiB A a)).comap (algebraMap A B) = ⊥ := by
    ext c
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, Ideal.mem_bot]
    exact ⟨fun h => alg_injective (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  have heq := huniq ⟨_, RingHom.ker_isPrime _⟩ P hkb hPb
  have hk : RingHom.ker (phiB A a) = P.asIdeal := congrArg PrimeSpectrum.asIdeal heq
  rw [hk]
  exact hP

end B

end RamanujanPetersson.EtCompact.Chart

end

end

-- ===== S4.Def_RP_EtArtinVan_Desc1 =====
section

/-!
# S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants

`k` is algebraic over a field `Fp`; `Ω = (k(X))^alg`, `x = X ∈ Ω`. For an intermediate field `E ⊆ k`:
* `transcendental_xO`: `x` is transcendental over `E`; `ratE E : E(X) →ₐ[E] Ω`, `X ↦ x`;
* `ratE_poly`: `ratE` agrees with `k(X) → Ω` on polynomials with coefficients in `E`;
* `exists_level`: every polynomial over `k(X)` has its image in `Ω[X]` lifted to `E(X)` for a finite `E / Fp`;
* `exists_desc`: a finite separable `L / k(X)` inside `Ω` is `k(X)⟮α⟯` with `α` a root of a monic separable
  polynomial over `E(X)`, `E / Fp` finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

variable {Fp : Type} [Field Fp] {k : Type} [Field k] [Algebra Fp k]

/-- **Descent of a finite separable extension of `k(X)`** to a finite field of constants. -/
theorem exists_desc [Algebra.IsAlgebraic Fp k]
    (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) [FiniteDimensional (RatFunc k) L]
    [Algebra.IsSeparable (RatFunc k) L] :
    ∃ (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)), FiniteDimensional Fp E ∧
      (∃ f0 : (RatFunc E)[X], f0.Monic ∧ f0.Separable ∧ eval₂ (ratE E).toRingHom α f0 = 0) ∧
      L = (RatFunc k)⟮α⟯ := by
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element (RatFunc k) L
  set α : AlgebraicClosure (RatFunc k) := (β : AlgebraicClosure (RatFunc k)) with hαdef
  have hβint : IsIntegral (RatFunc k) β := IsIntegral.of_finite (RatFunc k) β
  have hαint : IsIntegral (RatFunc k) α := hβint.map (IsScalarTower.toAlgHom (RatFunc k) L _)
  have hmin : minpoly (RatFunc k) α = minpoly (RatFunc k) β :=
    minpoly.algebraMap_eq (algebraMap L (AlgebraicClosure (RatFunc k))).injective β
  have hsep : (minpoly (RatFunc k) α).Separable := by
    rw [hmin]; exact Algebra.IsSeparable.isSeparable (RatFunc k) β
  obtain ⟨E, hE, hlift⟩ := exists_level (Fp := Fp) (minpoly (RatFunc k) α)
  obtain ⟨f0, hf0map, -, hf0monic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlift ((minpoly.monic hαint).map _)
  refine ⟨E, α, hE, ⟨f0, hf0monic, ?_, ?_⟩, ?_⟩
  · rw [← Polynomial.separable_map (ratE E).toRingHom, hf0map]
    exact hsep.map
  · rw [← Polynomial.eval_map, hf0map, Polynomial.eval_map_algebraMap, minpoly.aeval]
  · apply le_antisymm
    · intro y hy
      have h1 : (⟨y, hy⟩ : L) ∈ (RatFunc k)⟮β⟯ := by rw [hβ]; trivial
      have h2 : y ∈ ((RatFunc k)⟮β⟯).map (IsScalarTower.toAlgHom (RatFunc k) L
          (AlgebraicClosure (RatFunc k))) := (IntermediateField.mem_map _).2 ⟨_, h1, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
      exact h2
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact β.2

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc4 =====
section

/-!
# S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`

* `eLF : L ≃+* F̄` and the coercion lemmas `coe_algebraMap_L`, `coe_eLF`, `coe_X`;
  `comp_eq` and `classGroup_div` (the `l`-divisibility of `ClassGroup (integralClosure k[X] L)`) are in `Desc5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Final

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

theorem coe_X : ((algebraMap (JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k)))[X]
    (JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k))) X :
      JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k))) :
      AlgebraicClosure (RatFunc k)) = xO k := by
  rw [JacFrob.algebraMap_polyK, aeval_X]
  change ((RR.xF (constField E (Fun E α)) (Fun E α) : Fun E α) : AlgebraicClosure (RatFunc k)) = xO k
  rw [RR.xF, PicDescent.algebraMap_polyK, aeval_X, RR.xF]
  change ratE E (algebraMap E[X] (RatFunc E) X) = xO k
  rw [ratE, JacComplete.ratHom_algebraMap, aeval_X]

end Final

end Main

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_IndIso =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`

`C` a Galois cover with group `G`, `V` a `Λ`-module, `indRep` the action of `G` on `G → V`.

* `bijective_proj`: an additive functor `E` of `Λ`-modules splits `E(ι → V)` as `ι → E V`;
* `cpt T τ`: the `τ`-component on sections of `(G → V)_X` over `T`; `cpt_bijective`, `cpt_map`, `cpt_th`;
* `tL_mul`, `tL_one`, `tE_mul`, `tE_one`: `1 × σ_Y` is an action;
* **`indIso : F_{Ind V} ≅ SV`** (the component at `1`), so `F_{Ind V} ≅ π_* π^* V_X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Split

end Split

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

theorem tE_mul (σ τ : C.G) (U : (SX A).Etale) : tE C σ U ≫ tE C τ U = tE C (σ * τ) U :=
  MorphismProperty.Over.Hom.ext (tL_mul σ τ U)

theorem tE_one (U : (SX A).Etale) : tE C 1 U = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (tL_one U)

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

/-- The underlying object `U ×_X Y` of `SV`. -/
abbrev pU (U : (SX A).Etale) : (SX A).Etale := (etComp (pr C)).obj ((etPull (pr C)).obj U)

/-- The comparison `F_{Ind V} ⟶ SV`: the component at `1`. -/
def indMap : FV C Λ (indRep (C := C) (V := V) Λ) ⟶ SV C Λ V :=
  eqι (SV C Λ (C.G → V)) (aS C Λ (C.G → V)) (bS C Λ (indRep (C := C) (V := V) Λ)) ≫
    sMap Λ (LinearMap.proj (R := Λ) (φ := fun _ : C.G => V) 1)

theorem mem_FV_ind (U : (SX A).Etale) (s : (SV C Λ (C.G → V)).obj.obj (op U)) :
    s ∈ eqSecSub (SV C Λ (C.G → V)) (aS C Λ (C.G → V)) (bS C Λ (indRep (C := C) (V := V) Λ)) U ↔
      ∀ σ τ : C.G, ((VX A Λ V).obj.map (tE C σ U).op).hom (cpt Λ (pU U) τ s) = cpt Λ (pU U) (σ * τ) s := by
  constructor
  · intro h σ τ
    exact (cpt_map Λ (tE C σ U) τ s).symm.trans ((congrArg (cpt Λ (pU U) τ)
      ((mem_eqSecSub _ _ _ s).1 h σ)).trans (cpt_th Λ (pU U) σ τ s))
  · intro h
    refine (mem_eqSecSub _ _ _ s).2 fun σ => cpt_ext Λ (pU (C := C) U) fun τ => ?_
    exact (cpt_map Λ (tE C σ U) τ s).trans ((h σ τ).trans (cpt_th Λ (pU U) σ τ s).symm)

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_FinH =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover

`C` a Galois cover `π : Y = Spec B → X = Spec A` with group `G`.

* `prEt C`: `π` as an etale `X`-scheme; **`card_fiber`**: every geometric fibre of `π` has `|G|` points;
* `push_pr_preservesFiniteColimits`: `π_*` is exact;
* `svIso : SV ≅ π_* π^* V_X` (definitional), `resVX : π^* V_X ≅ V_Y`.
`finH` (`H^n(X, π_* G) ≃ H^n(Y, G)`) is in `FinH2`, `svH` (`H^n(X, SV) ≃ H^n(Y, V_Y)`) in `FinH3`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtShap

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-- `π : Y → X` as an etale `X`-scheme. -/
def prEt : (SX A).Etale := MorphismProperty.Over.mk ⊤ (pr C) (by infer_instance)

/-- The lift `l ≫ σ_Y` of a geometric point, as a point of the fibre. -/
def fibAct (y : SX A) (l : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ SY C) (hl : l ≫ pr C = (geomPtAt y).pt)
    (σ : C.G) : (geomPtAt y).point.fiber.obj (prEt C) :=
  Over.homMk (l ≫ act C σ) (by
    change (l ≫ act C σ) ≫ pr C = (geomPtAt y).pt
    rw [Category.assoc, act_pr, hl])

theorem fibAct_left (y : SX A) (l : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ SY C)
    (hl : l ≫ pr C = (geomPtAt y).pt) (σ : C.G) : (fibAct C y l hl σ).left = l ≫ act C σ := rfl

variable (Λ : Type) [CommRing Λ]

variable (V : Type) [AddCommGroup V] [Module Λ V]

/-- `SV = π_* π^* V_X` (definitionally). -/
def svIso : SV C Λ V ≅ (push (pr C) Λ).obj ((res (pr C) Λ).obj (VX A Λ V)) := Iso.refl _

/-- `π^* V_X ≅ V_Y`. -/
def resVX : (res (pr C) Λ).obj (VX A Λ V) ≅ constSh Λ (SY C) (ModuleCat.of Λ V) :=
  ((pullIsoRes (pr C) Λ).app (VX A Λ V)).symm ≪≫ pullConst Λ (pr C) (ModuleCat.of Λ V)

end RamanujanPetersson.EtArtinVan.Lisse

end

end


