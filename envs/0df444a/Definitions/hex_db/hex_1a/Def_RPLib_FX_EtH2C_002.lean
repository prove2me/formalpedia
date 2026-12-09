-- Prove2me | Definitions.hex_db.hex_1a.Def_RPLib_FX_EtH2C_002
-- name    : RPLib_FX_EtH2C_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:58:49.86372+00:00
-- url     : https://prove2.me/theorems/db1a0dcc-3eeb-54b1-880e-ea9996509f91
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 002
-- statement:
--   File 002 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S4.Def_RP_EtCompact_FVExact`: S4-EtCompact, O9b part 3: `F_V` over one Galois cover is exact
--   * `S4.Def_RP_EtCompact_MV`: S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)
--   * `S4.Def_RP_EtPi1_Ufd`: S4-EtPi1, O4: valuations at prime elements of a UFD, and `N`-th powers
--   * `S4.Def_RP_EtCompact_Kappa`: S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle
--   * `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
--   * `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
--   * `S4.Def_RP_EtCompact_GmRoot`: S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)
--   * `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
--   * `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_ce.hex_d8.Def_RPLib_FX_EtH2W_015
import Definitions.hex_e5.hex_e4.Def_RPLib_FX_EtH2W_017

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 002

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S4.Def_RP_EtCompact_FVExact`: S4-EtCompact, O9b part 3: `F_V` over one Galois cover is exact
* `S4.Def_RP_EtCompact_MV`: S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)
* `S4.Def_RP_EtPi1_Ufd`: S4-EtPi1, O4: valuations at prime elements of a UFD, and `N`-th powers
* `S4.Def_RP_EtCompact_Kappa`: S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle
* `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
* `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
* `S4.Def_RP_EtCompact_GmRoot`: S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)
* `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
* `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CurveCoh_Curve =====
section

/-!
# S4-CurveCoh, part 7: the curve instance

`U = Spec A` with function field `K` (for the project's curves `K = 𝔽_q(X)`), `π₁(U) = Gal(K_U/K)`
(`Pi1 A K`, S4-GalCover, Krull topology, compact).

* Constants: `IsConst q x` (`x ∈ 𝔽_{qⁿ}` for some `n ≥ 1`); the geometric fundamental group
  `pi1geo A K q = π₁(U ⊗ 𝔽̄_q)`, the automorphisms fixing every constant: closed (`pi1geo_isClosed`), normal,
  compact (`pi1geo_compactSpace`, used by the colimit description `curveH1_exists_finite_level`).
* Frobenius lifts `IsFrobLift A K q φ` (`φ x = x^q` on constants): two lifts differ by `π₁^geo`
  (`IsFrobLift.inv_mul_mem`). The EXISTENCE of a lift (the constant-field extensions are unramified, so lie in `K_U`)
  is not proved here: every statement takes the lift `φ` as an argument (supplied by S4-Kummer / CP4a).
* Boundary: for a chart ring `R0` with fraction field `K` (for `∞`: `R0 = O_∞`, S3-Places `Places.Oinf`), the
  pro-chart `proChart A K R0 = integralClosure R0 K_U` with its `π₁(U)`-action; `BdryData` chooses representatives
  `P s` of the `π₁^geo`-orbits of the boundary points (a `π₁(U)`-stable predicate `B`, for `∞` the nonzero primes);
  `I s = BdryData.inertia s` is the inertia group (review R5). `conj_mem_inertia_smul`: inertia is transported by
  conjugation, so every `ψ` permutes the boundary (`BdryData.exists_compat`, giving the data of `frobH1c`).
  Two boundary families (e.g. `∞` and finite removed points) combine with `bdryCompat_sum`.
* Curve cohomology (any commutative coefficient ring `Λ`, review R19): `curveH0/H1/H1c/H1par/H2c` and the
  GEOMETRIC Frobenius `geomFrobH0/H1/H1c/Bdry/H2c` (`F = T_{φ⁻¹}`, `q` on `H²_c`), the exact sequence `curve_les`,
  Frobenius compatibility `geomFrob_les`.
* Lisse coefficients `IsLisse ρ` (open kernel): they factor through a finite Galois etale cover
  (`IsLisse.exists_cover`, via S4-GalCover `exists_cover_of_isOpen`).
* Sanity: `curveH0_trivialEquiv` (`H⁰(Λ) = Λ`, e.g. `Λ = ℤ/lⁿ`), `curveH2c_trivialEquiv` with
  `geomFrobH2c_trivial` (`F = q` on `H²_c(Λ) = Λ(-1)`), `finrank_curveH1c_trivial` (rank of `H¹_c(Λ)` is
  `#boundary - 1` when `H¹_par = 0`, e.g. on `U_j` where S4-Kummer gives `Pic(Ū_j) = 0`).
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

/-! ## Constants and the geometric fundamental group -/

section Geo

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)

/-! ## Boundary points and their inertia -/

section Boundary

end Boundary

/-! ## Curve cohomology and the geometric Frobenius -/

section Cohomology

variable {A K} {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)]
  [IsScalarTower R0 K (maxUnram A K)] {S : Type}
  {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Pi1 A K) M)

/-! ## Lisse coefficients -/

/-- A lisse sheaf on `U` in the `π₁` model: a representation of `π₁(U)` with open kernel. -/
def IsLisse : Prop := IsOpen (ρ.ker : Set (Pi1 A K))

end Cohomology

/-! ## Sanity checks for the constant sheaf -/

section Sanity

end Sanity

end Geo

/-! ## The boundary at infinity (S3-Places) -/

section Infinity

end Infinity

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_FVExact =====
section

/-!
# S4-EtCompact, O9b part 3: `F_V` over one Galois cover is exact

For a finite Galois cover `C` of `Spec A` and equivariant maps `V₁ →ᶠ V₂ →ᵍ V₃` of `C.G`-representations:
* `FVMap_comp_eq_zero`: `g ∘ f = 0` gives `F(f) ≫ F(g) = 0`;
* **`FV_shortExact`**: if `0 → V₁ → V₂ → V₃ → 0` is exact, then `0 → F_{V₁} → F_{V₂} → F_{V₃} → 0` is a short
  exact sequence of etale sheaves (checked on every stalk: each geometric point lifts to the cover, and there the
  stalk sequence is the `V`-sequence).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module Λ V₁] [AddCommGroup V₂] [Module Λ V₂]
  [AddCommGroup V₃] [Module Λ V₃]
  (ρ₁ : Representation Λ C.G V₁) (ρ₂ : Representation Λ C.G V₂) (ρ₃ : Representation Λ C.G V₃)
  (f : V₁ →ₗ[Λ] V₂) (g : V₂ →ₗ[Λ] V₃) (hf : ∀ σ : C.G, f ∘ₗ ρ₁ σ = ρ₂ σ ∘ₗ f)
  (hg : ∀ σ : C.G, g ∘ₗ ρ₂ σ = ρ₃ σ ∘ₗ g)

theorem FVMap_comp_eq_zero (hfg : g ∘ₗ f = 0) : FVMap Λ ρ₁ ρ₂ f hf ≫ FVMap Λ ρ₂ ρ₃ g hg = 0 := by
  refine hom_ext_stalk Λ (fun x => ?_)
  obtain ⟨l, hl⟩ := exists_lift (C := C) (geomPtAt x)
  refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
  rw [Functor.map_comp, Functor.map_zero, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.zero_apply,
    LinearMap.comp_apply, ← iso_hom_inv_apply Λ (stalkFVAt Λ ρ₁ (geomPtAt x) l hl) w,
    stalkFVAt_FVMap, stalkFVAt_FVMap, ← LinearMap.comp_apply g f, hfg, LinearMap.zero_apply, map_zero]

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_MV =====
section

/-!
# S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)

* `mvS F U V`: the short complex `j_{U⊓V!}F ⟶ j_{U!}F ⊞ j_{V!}F ⟶ F`; **`mvS_shortExact`** when `U ∪ V = X`.
* `subsingleton_ext_biprod`, **`precomp_extClass_bijective`**: `Ext` out of a biproduct; the connecting map of the
  contravariant `Ext` sequence is bijective when the middle terms vanish.
* `cutExt j G n : Ext^n(j_{U!}Λ_U, G) ≃ H^n(U, G|_U)`, `cutH j n`, `cutHOpen W n`.
* **`P1.h2Equiv`**: `H^2(P^1, Λ) ≃ H^1(U ⊓ V, Λ)` for the two standard charts, when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe w v u

section ExtGen

end ExtGen

section MV

end MV

section Cut

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

/-- `Ext^n_X(j_{U!}Λ_U, Λ_X) ≃ H^n(U, Λ_U)`. -/
def cutH (n : ℕ) : Ext (openCut Λ j.opensRange (unitSh Λ X)) (unitSh Λ X) n ≃+ H Λ (unitSh Λ Y) n :=
  (cutExt j (unitSh Λ X) n).trans (Hiso Λ (resUnitIsoOf (Λ := Λ) j) n)

end Cut

section CutOpen

end CutOpen

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPi1_Ufd =====
section

/-!
# S4-EtPi1, O4: valuations at prime elements of a UFD, and `N`-th powers

* `exists_associated_pow_of_dvd_multiplicity`: in a UFD, if `N ∣ multiplicity π f` for every prime `π`, then `f` is
  associated to an `N`-th power (`normalizedFactors f = N • t`).
* `exists_eq_unit_mul_pow`: for `a ≠ 0` in the fraction field `K` of a UFD `R`, if `N` divides
  `ord_π(den a) - ord_π(num a)` for every prime `π`, then `a = u · b ^ N` with `u ∈ Rˣ`, `b ∈ K` (the reduced fraction
  `num/den` has coprime parts, so `N` divides both orders).
* `isDedekindDomain_atPrime`: for `R` noetherian and `π ≠ 0` with `(π)` prime, `D = R_(π)` is a Dedekind domain (a
  noetherian local domain with principal maximal ideal, `tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain`).
* `place π D hπ`: the closed point of `Spec D` as a height-one prime; `log_intValuation_place`:
  `log v(f) = -ord_π(f)` for `f ∈ R`, and `log_valuation_place`: `log v(a) = ord_π(den a) - ord_π(num a)` for `a ∈ K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsLocalRing IsDedekindDomain

namespace RamanujanPetersson
namespace EtPi1

section Pow

variable {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- In a UFD, an element whose multiplicities are all divisible by `N` is associated to an `N`-th power. -/
theorem exists_associated_pow_of_dvd_multiplicity {f : R} (hf : f ≠ 0) {N : ℕ}
    (h : ∀ π : R, Prime π → N ∣ multiplicity π f) : ∃ d : R, Associated (d ^ N) f := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  set s := UniqueFactorizationMonoid.normalizedFactors f with hs
  have hc : ∀ x ∈ s, N ∣ s.count x := by
    intro x hx
    have hirr : Irreducible x := UniqueFactorizationMonoid.irreducible_of_normalized_factor x hx
    have hnorm : normalize x = x := UniqueFactorizationMonoid.normalize_normalized_factor x hx
    rw [← hnorm, ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hf]
    exact h x (UniqueFactorizationMonoid.prime_of_normalized_factor x hx)
  refine ⟨(∑ x ∈ s.toFinset, (s.count x / N) • ({x} : Multiset R)).prod, ?_⟩
  rw [← Multiset.prod_nsmul]
  have hst : N • ∑ x ∈ s.toFinset, (s.count x / N) • ({x} : Multiset R) = s := by
    rw [Finset.smul_sum]
    conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq s]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [smul_smul, Nat.mul_div_cancel' (hc x (Multiset.mem_toFinset.1 hx))]
  rw [hst]
  exact UniqueFactorizationMonoid.prod_normalizedFactors hf

end Pow

section DVR

end DVR

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_Kappa =====
section

/-!
# S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle

`A` noetherian integrally closed domain, `G` lisse on `Spec A` with fibre representation `ρ = fibRep G` of
`π₁ = Pi1 A K` on `M = G_η̄`, `c` a continuous (locally constant) 1-cocycle.
* `nonempty_realExt`: there is a short exact `0 → G → P → Λ_X → 0` with lisse `P` realizing `c` (`P = F_V` for the
  extension representation `V = M × Λ` of `extRep ρ c` over one Galois cover, `G ≅ F_M`, `Λ_X ≅ F_Λ`);
* `kappa`: its class; **`kappa_eq`**: every short exact sequence realizing `c` has class `κ(c)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

theorem modIso_injective {Λ : Type} [CommRing Λ] {M N : ModuleCat.{0} Λ} (e : M ≅ N) :
    Function.Injective e.hom.hom := fun a b h => by
  have h' := congrArg e.inv.hom h
  rwa [iso_hom_inv_apply, iso_hom_inv_apply] at h'

/-- `(a ≪≫ b⁻¹)(a⁻¹ u) = b⁻¹ u` (generic: keeps concrete sheaf isomorphisms out of `rw`). -/
theorem trans_symm_inv_apply {Λ : Type} [CommRing Λ] {M N P : ModuleCat.{0} Λ} (a : M ≅ N) (b : P ≅ N) (u : N) :
    (a ≪≫ b.symm).hom.hom (a.inv.hom u) = b.inv.hom u := by
  rw [Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply, iso_inv_hom_apply, Iso.symm_hom]

/-- The cocycle identity of `w = F⁻¹(0, 1)` in an extension representation, generically. -/
theorem coc_aux {Λ : Type} [CommRing Λ] {Pi : Type} [Group Pi] {M : Type} [AddCommGroup M] [Module Λ M]
    {N : ModuleCat.{0} Λ} (F : N ≅ ModuleCat.of Λ (M × Λ)) (gal : N →ₗ[Λ] N) (ρ : Representation Λ Pi M)
    (c : Pi → M) (hc : IsCocycle ρ c) (τ : Pi)
    (hgal : ∀ n, F.hom.hom (gal n) = extRep ρ c hc τ (F.hom.hom n)) (w : N)
    (hw : F.hom.hom w = ((0 : M), (1 : Λ))) (y : N) (hy : F.hom.hom y = LinearMap.inl Λ M Λ (c τ)) :
    gal w - w = y := by
  apply modIso_injective F
  rw [map_sub, hgal, hw, hy, extRep_apply]
  refine Prod.ext ?_ ?_ <;> simp

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

omit [IsIntegrallyClosed A] in
theorem exists_cIso : ∃ e : stalk Λ (unitSh Λ (Spec (CommRingCat.of A))) (genPt A) ≅ ModuleCat.of Λ Λ,
    e = constStalkIso Λ (geomPtAt (genPt A)) (ModuleCat.of Λ Λ) := ⟨_, rfl⟩

/-- The generic stalk of `Λ_X` is `Λ`. Sealed behind `Classical.choose` (with `cIso_eq`) so that the kernel never
unfolds the colimit construction when comparing terms under it. -/
def cIso : stalk Λ (unitSh Λ (Spec (CommRingCat.of A))) (genPt A) ≅ ModuleCat.of Λ Λ :=
  Classical.choose (exists_cIso A)

omit [IsIntegrallyClosed A] in
theorem cIso_eq : cIso A (Λ := Λ) = constStalkIso Λ (geomPtAt (genPt A)) (ModuleCat.of Λ Λ) :=
  Classical.choose_spec (exists_cIso A)

omit [IsIntegrallyClosed A] in
theorem oneStalk_eq : oneStalk Λ (genPt A) = (cIso A (Λ := Λ)).inv.hom (1 : Λ) := by
  rw [cIso_eq]
  rfl

variable [IsNoetherianRing A]

variable {A K}
variable (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

/-- The Galois action on the generic stalk of `F_Λ` (trivial representation) is trivial. -/
theorem galRep_FV_trivial (σ : Gal (genPt A))
    (y : stalk Λ (FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G Λ)) (genPt A)) :
    galRep Λ (FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G Λ)) (genPt A) σ y = y := by
  have h := stalkFVGen_galRep A K L hL Λ (Representation.trivial Λ (coverOf A K L hL).G Λ) σ y
  rw [Representation.trivial_apply] at h
  exact modIso_injective _ h

section SIso

variable {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]

theorem exists_sIso (ρ : Representation Λ (coverOf A K L hL).G V) :
    ∃ e : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) ≅ ModuleCat.of Λ V,
      e = stalkFVAt Λ ρ (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL) := ⟨_, rfl⟩

/-- The generic stalk of `F_V` is `V` (sealed like `cIso`; `sIso_eq`). -/
def sIso (ρ : Representation Λ (coverOf A K L hL).G V) :
    stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) ≅ ModuleCat.of Λ V :=
  Classical.choose (exists_sIso L hL ρ)

theorem sIso_eq (ρ : Representation Λ (coverOf A K L hL).G V) :
    sIso L hL ρ = stalkFVAt Λ ρ (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL) :=
  Classical.choose_spec (exists_sIso L hL ρ)

theorem sIso_galRep (ρ : Representation Λ (coverOf A K L hL).G V) (σ : Gal (genPt A))
    (w : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A)) :
    (sIso L hL ρ).hom.hom (galRep Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) σ w) =
      ρ (resL A K L hL (genToPi1 A K σ)) ((sIso L hL ρ).hom.hom w) := by
  rw [sIso_eq]
  exact stalkFVGen_galRep A K L hL Λ ρ σ w

end SIso

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_H1 =====
section

/-!
# S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`

* `isRepExt_fibRep`: the generic stalk of `0 → G → P → Λ_X → 0` (`G`, `P` lisse) is an extension of
  `π₁`-representations;
* **`exists_kappa_eq`**: `κ` is surjective (write `e` as the class of a short exact sequence, its middle term is lisse
  by `isLisse_of_ext`, its generic stalk gives the cocycle);
* `kappaZ : Z¹ →+ H¹`, with kernel the coboundaries;
* **`h1Equiv A K hG : H Λ G 1 ≃+ CurveCoh.H1 (fibRep G) ⊤`**, with `h1Equiv_symm_mk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- A function that only depends on `ρ τ`, for `ρ` with open kernel, is locally constant. -/
theorem isLocallyConstant_of_rep {M : Type} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Pi1 A K) M)
    (hρ : IsOpen (ρ.ker : Set (Pi1 A K))) {β : Type} (c : Pi1 A K → β)
    (hc : ∀ τ τ', ρ τ = ρ τ' → c τ = c τ') : IsLocallyConstant c := by
  rw [IsLocallyConstant.iff_exists_open]
  intro τ
  refine ⟨(fun σ => τ⁻¹ * σ) ⁻¹' (ρ.ker : Set (Pi1 A K)), hρ.preimage (continuous_mul_left τ⁻¹), ?_,
    fun σ hσ => hc _ _ ?_⟩
  · show τ⁻¹ * τ ∈ ρ.ker
    rw [inv_mul_cancel]
    exact one_mem _
  · have h : ρ (τ⁻¹ * σ) = 1 := MonoidHom.mem_ker.1 hσ
    calc ρ σ = ρ (τ * (τ⁻¹ * σ)) := by rw [mul_inv_cancel_left]
      _ = ρ τ * ρ (τ⁻¹ * σ) := map_mul _ _ _
      _ = ρ τ := by rw [h, mul_one]

variable [IsNoetherianRing A]

section Z1

variable {A K} {G : EtSh Λ (Spec (CommRingCat.of A))} {hG : IsLisse Λ G}

/-- A cocycle on `↥⊤` read on `π₁`. -/
def cz (z : CurveCoh.Z1 (EssSurj.fibRep A K G hG) ⊤) (τ : Pi1 A K) : stalk Λ G (genPt A) :=
  z.1 ⟨τ, Subgroup.mem_top τ⟩

theorem isCocycle_cz (z : CurveCoh.Z1 (EssSurj.fibRep A K G hG) ⊤) :
    IsCocycle (EssSurj.fibRep A K G hG) (cz z) := fun g h =>
  ((CurveCoh.mem_Z1 _ _ _).1 z.2).2 ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩

theorem isLocallyConstant_cz (z : CurveCoh.Z1 (EssSurj.fibRep A K G hG) ⊤) : IsLocallyConstant (cz z) :=
  ((CurveCoh.mem_Z1 _ _ _).1 z.2).1.comp_continuous
    (continuous_id.subtype_mk fun τ => Subgroup.mem_top τ)

end Z1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_A1Kum =====
section

/-!
# S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)

`A = k[X]`, `K = Frac A`, `K_U = maxUnram A K`, `π₁ = Pi1 A K`, `N` invertible in `k`.

* `dvd_ord_of_unram0`: for a UFD `R` and `L ∈ unramSet R K`, an `N`-th root `α ∈ L` of `a ∈ Kˣ` forces
  `N ∣ ord_π(den a) - ord_π(num a)` at every prime `π` (level-`0` form of `EtPi1.dvd_ord_of_unram`).
* `fixed_of_pow_fixed`: if `α ∈ K_U` and `α ^ N ∈ K`, then `α ∈ K` (units of `k[X]` are `N`-th powers, roots of unity
  lie in `k`).
* `hom_eq_zero_A1`, `hom_eq_zero_A1_tors`: every locally constant homomorphism `π₁ → V`, `N • V = 0`, vanishes
  (Kummer: `exists_kchar_eq`; finite image + characters).
* **`A1.subsingleton_h1`**: `H^1(A^1_k, Λ) = 0` when `N • Λ = 0`, `(N : k) ≠ 0` (`h1Equiv`).
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Kummer EtPi1

section Ord0

end Ord0

section Kum

variable {k : Type} [Field k] [IsAlgClosed k] {K : Type} [Field K] [Algebra k[X] K] [IsFractionRing k[X] K]

theorem exists_primitiveRoot_of_ne {N : ℕ} [NeZero N] (hN : (N : k) ≠ 0) : ∃ ζ : k, IsPrimitiveRoot ζ N := by
  haveI : NeZero (N : k) := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic N k) (degree_cyclotomic_pos N k (NeZero.pos N)).ne'
  exact ⟨ζ, (isRoot_cyclotomic_iff).1 hζ⟩

omit [IsAlgClosed k] in
variable (K) in
theorem isPrimitiveRoot_image {N : ℕ} [NeZero N] {ζ : k} (hζ : IsPrimitiveRoot ζ N) :
    IsPrimitiveRoot (algebraMap K (maxUnram k[X] K) (algebraMap k[X] K (C ζ))) N := by
  have hinj : Function.Injective ((algebraMap K (maxUnram k[X] K)).comp ((algebraMap k[X] K).comp C)) :=
    (algebraMap K (maxUnram k[X] K)).injective.comp ((IsFractionRing.injective k[X] K).comp C_injective)
  exact hζ.map_of_injective hinj

theorem dlog_mul' {E : Type} [Field E] {N : ℕ} [NeZero N] {ζ : E} (hζ : IsPrimitiveRoot ζ N) {x y : E}
    (hx : x ^ N = 1) (hy : y ^ N = 1) : dlog hζ (x * y) = dlog hζ x + dlog hζ y :=
  epow_injective hζ (by
    rw [epow_dlog hζ (by rw [mul_pow, hx, hy, one_mul]), epow_add hζ, epow_dlog hζ hx, epow_dlog hζ hy])

end Kum

section H1

variable (k : Type) [Field k] [IsAlgClosed k] (K : Type) [Field K] [Algebra k[X] K] [IsFractionRing k[X] K]

theorem fibRep_unitSh {Λ : Type} [CommRing Λ] (τ : Pi1 k[X] K) :
    EssSurj.fibRep k[X] K (unitSh Λ (Spec (CommRingCat.of k[X]))) isLisse_unitSh τ = LinearMap.id := by
  obtain ⟨σ, rfl⟩ := genToPi1_surjective k[X] K τ
  rw [EssSurj.fibRep_genToPi1, galRep_unitSh]

end H1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GmRoot =====
section

/-!
# S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)

`R = k[X]_X`, `K = k(X)`, `E = K_U = maxUnram R K`, `Γ = π₁(G_m) = Gal(E/K)`.

* `LX.exists_root_X`: **`X^{1/N}` lies in `E`** (`N` invertible in `k`; `root_mem_maxUnram_of_dvd` with `M = K`,
  `X` a unit of `R`).
* `kchar_pow_left'`: `kchar (γ ^ j) = j • kchar γ`.
* **`LX.exists_kchar_eq_nsmul`**: for `k` algebraically closed, every Kummer character on `π₁(G_m)` is a multiple of
  the character of `X^{1/N}` (`α ^ N = c X^m b^N` by `dvd_ord_of_unram0` + units of `R`).
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Kummer EtPi1

section Root

variable (k : Type) [Field k]

theorem LX.isUnit_algebraMap_X : IsUnit (algebraMap k[X] (LX k) X) :=
  IsLocalization.Away.algebraMap_isUnit X

theorem LX.isUnit_natCast {N : ℕ} (hN : (N : k) ≠ 0) : IsUnit (N : LX k) := by
  have h : IsUnit (C (N : k) : k[X]) := Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hN)
  rw [map_natCast] at h
  have h2 := h.map (algebraMap k[X] (LX k))
  rwa [map_natCast] at h2

end Root

section KPow

variable {K E : Type} [Field K] [Field E] [Algebra K E] {Γ : Subgroup (E ≃ₐ[K] E)} {N : ℕ} [NeZero N]
  {ζ : E} (hζ : IsPrimitiveRoot ζ N)

theorem kchar_pow_left' {γ : Eˣ} (hγ : γ ∈ rad Γ N) (σ : Γ) (j : ℕ) :
    kchar hζ (γ ^ j) σ = j • kchar hζ γ σ := by
  induction j with
  | zero => rw [pow_zero, zero_smul]; exact kchar_of_fix hζ (fixUnits Γ).one_mem σ
  | succ j ih => rw [pow_succ, kchar_mul_left hζ ((rad Γ N).pow_mem hγ j) hγ σ, ih, succ_nsmul]

end KPow

section Kum

end Kum

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GmKc =====
section

/-!
# S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)

`R = k[X]_X`, `K = k(X)`, `E = K_U = maxUnram R K`, `Γ = π₁(G_m)`, `N = lⁿ` invertible in `k`, `k` algebraically
closed, `γ ^ N = X`.

* `LX.exists_kchar_eq_one`: some `σ₁` has `kchar γ σ₁ = 1` (else `γ ^ l^(n-1) ∈ K` and `X` is an `l`-th power).
* `LX.hom_eq_kchar_smul`: every locally constant homomorphism `c : Γ → V` (`N • V = 0`) is
  `c σ = (kchar γ σ).val • c σ₁`.
* `LX.h1LinEquiv`: `H¹_cont(Γ, M) ≃ M` (trivial action, `N • M = 0`), evaluation at `σ₁`.
* **`Gm.nonempty_h1Equiv`**: `H^1(G_m, Λ) ≃+ Λ` for `lⁿ • Λ = 0`.
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Kummer EtPi1

section Gen

theorem mod_nsmul' {N : ℕ} {V : Type} [AddCommGroup V] {v : V} (hv : N • v = 0) (x : ℕ) :
    (x % N) • v = x • v := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  rw [add_nsmul, mul_nsmul, hv, nsmul_zero, add_zero]

theorem val_add_nsmul {N : ℕ} [NeZero N] {V : Type} [AddCommGroup V] {v : V} (hv : N • v = 0) (a b : ZMod N) :
    (a + b).val • v = a.val • v + b.val • v := by
  rw [ZMod.val_add, mod_nsmul' hv, add_nsmul]

theorem val_one_nsmul {N : ℕ} {V : Type} [AddCommGroup V] {v : V} (hv : N • v = 0) :
    (1 : ZMod N).val • v = v := by
  rw [ZMod.val_one_eq_one_mod, mod_nsmul' hv, one_nsmul]

variable {K E : Type} [Field K] [Field E] [Algebra K E] {Γ : Subgroup (E ≃ₐ[K] E)}

theorem kchar_pow_right' {N : ℕ} [NeZero N] {ζ : E} (hζ : IsPrimitiveRoot ζ N) (hζΓ : ∀ σ ∈ Γ, σ ζ = ζ)
    {α : Eˣ} (hα : α ∈ rad Γ N) (σ : Γ) (j : ℕ) : kchar hζ α (σ ^ j) = j • kchar hζ α σ := by
  induction j with
  | zero => rw [pow_zero, zero_smul]; exact kchar_one hζ hζΓ hα
  | succ j ih => rw [pow_succ, kchar_mul hζ hζΓ hα, ih, succ_nsmul]

theorem exists_kchar_eq_one' {l n : ℕ} [Fact l.Prime] (hn : 0 < n) [NeZero (l ^ n)] {ζ : E}
    (hζ : IsPrimitiveRoot ζ (l ^ n)) (hζΓ : ∀ σ ∈ Γ, σ ζ = ζ) {α : Eˣ} (hα : α ∈ rad Γ (l ^ n)) {τ0 : Γ}
    (h0 : (l ^ (n - 1)) • kchar hζ α τ0 ≠ 0) : ∃ τ : Γ, kchar hζ α τ = 1 := by
  have hl : l.Prime := Fact.out
  have hu : IsUnit (kchar hζ α τ0) := by
    rw [← ZMod.natCast_zmod_val (kchar hζ α τ0), ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hl).2 fun hd => h0 ?_).symm
    obtain ⟨w, hw⟩ := hd
    rw [← ZMod.natCast_zmod_val (kchar hζ α τ0), hw, nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hn, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  refine ⟨τ0 ^ ((hu.unit⁻¹ : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)).val, ?_⟩
  rw [kchar_pow_right' hζ hζΓ hα, nsmul_eq_mul, ZMod.natCast_zmod_val, IsUnit.val_inv_mul]

end Gen

section Kc

end Kc

section H1Gen

end H1Gen

section GmH1

end GmH1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_StkTr =====
section

/-!
# S4-EtCompact, E2 (O7b): stalks along an open immersion

For an open immersion `j : U ⟶ X` and a point `t : U`:
* `mapPtIso j t`: the geometric points `geomPtAt t ≫ j` and `geomPtAt (j t)` are isomorphic;
* **`resStkIso`**: `(j^* F)_t ≅ F_(j t)`; **`lshStkIso`**: `(j_! G)_(j t) ≅ G_t` (naturally);
* `isZero_res`, `isZero_lsh_kernel`, `isZero_lsh_cokernel`: vanishing transfers along these isomorphisms;
* `isZero_cokernel_counit`: the cokernel of `j_! j^* F ⟶ F` vanishes at `j t`;
* **`pushStkIso`**: `((g ≫ j)_* M)_(j t) ≅ (g_* M)_t`, naturally in `M`; `epi_map_of_iso`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

/-- Epimorphisms transfer along an isomorphism of functors. -/
theorem epi_map_of_iso {C D : Type*} [Category C] [Category D] {Φ Ψ : C ⥤ D} (α : Φ ≅ Ψ) {A B : C}
    (f : A ⟶ B) (h : Epi (Ψ.map f)) : Epi (Φ.map f) := by
  rw [← NatIso.naturality_2 α f]
  infer_instance

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

variable (Λ : Type u) [CommRing Λ]

/-- **`(j_! G)_(j t) ≅ G_t`**, naturally in `G`. -/
def lshStkIso (t : U) : lsh j Λ ⋙ (geomPtAt (j t)).stalkF Λ ≅ (geomPtAt t).stalkF Λ :=
  Functor.isoWhiskerLeft (lsh j Λ) (ptIsoSheafFiber Λ (mapPtIso j t)) ≪≫ lshStalkIso j Λ (geomPtAt t)

variable {Λ}

theorem isZero_lsh (G : EtSh Λ U) (t : U) (h : IsZero (stalk Λ G t)) :
    IsZero (stalk Λ ((lsh j Λ).obj G) (j t)) :=
  h.of_iso ((lshStkIso j Λ t).app G)

theorem isZero_lsh_kernel {G G' : EtSh Λ U} (φ : G ⟶ G') (t : U) (h : IsZero (stalk Λ (kernel φ) t)) :
    IsZero (stalk Λ (kernel ((lsh j Λ).map φ)) (j t)) :=
  (isZero_lsh j _ t h).of_iso (((geomPtAt (j t)).stalkF Λ).mapIso (PreservesKernel.iso (lsh j Λ) φ).symm)

variable (Λ) {W : Scheme.{u}} (g : W ⟶ U)

/-- `(g ≫ j)_* ⋙ j^* ≅ g_*`. -/
def pushResIso : push (g ≫ j) Λ ⋙ res j Λ ≅ push g Λ :=
  Functor.isoWhiskerRight (pushCompIso Λ g j).symm (res j Λ) ≪≫
    Functor.associator (push g Λ) (push j Λ) (res j Λ) ≪≫
    Functor.isoWhiskerLeft (push g Λ) (asIso (resAdj j Λ).counit) ≪≫ Functor.rightUnitor (push g Λ)

/-- **`((g ≫ j)_* M)_(j t) ≅ (g_* M)_t`**, naturally in `M`. -/
def pushStkIso (t : U) : push (g ≫ j) Λ ⋙ (geomPtAt (j t)).stalkF Λ ≅ push g Λ ⋙ (geomPtAt t).stalkF Λ :=
  Functor.isoWhiskerLeft (push (g ≫ j) Λ) (resStkIso j Λ t).symm ≪≫
    (Functor.associator (push (g ≫ j) Λ) (res j Λ) ((geomPtAt t).stalkF Λ)).symm ≪≫
    Functor.isoWhiskerRight (pushResIso j Λ g) ((geomPtAt t).stalkF Λ)

end RamanujanPetersson.EtCompact.StkTr

end

end

-- ===== S4.Def_RP_EtCompact_PushBC =====
section

/-!
# S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart

For an etale `c : V ⟶ X` and any `j : U ⟶ X`, put `U' = V ×_X U` with `j' = fst : U' ⟶ V`, `i = snd : U' ⟶ U`.
* `etBC`: `etComp c ⋙ etPull j ≅ etPull j' ⋙ etComp i` (`(W → V → X) ×_X U ≅ W ×_V U'` over `U`);
* **`pushResBC`**: `j_* ⋙ c^* ≅ i^* ⋙ j'_*` on etale sheaves (base change for an etale map);
* `stkBC` (`c` an open immersion): `(j_* G)_(c t) ≅ (j'_* (i^* G))_t`;
* **`stalkEquivBC`** (b2 on a chart): for `c : Spec A ⟶ X`, `j` open, `G` lisse, `t` closed,
  `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}`;
* on `P¹`: `p1Chart k s` (`chartA1` or `chartA1'`) and `p1Pt k s` with `p1Chart k s (p1Pt k s) = s` (closed if `s` is),
  `nonempty_pb` (`U ×_{P¹} A¹ ≠ ∅` for `U` nonempty), **`stalkEquivP1`**: `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PushBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Gen

end Gen

section Chart

open RamanujanPetersson.EtCompact.RelFull

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ] {X U : Scheme.{0}} (c : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion c]
  (j : U ⟶ X) [IsOpenImmersion j] [Nonempty (pullback c j : Scheme.{0})]

/-- **(b2) on a chart**: `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}` for `G` lisse on `U`. -/
def stalkEquivBC (G : EtSh Λ U) (hG : IsLisse Λ G) :
    stalk Λ ((push j Λ).obj G) (c t) ≃ₗ[Λ]
      invII A t ((push (pullback.fst c j) Λ).obj ((res (pullback.snd c j) Λ).obj G)) :=
  (stkBC c j Λ G t).toLinearEquiv.trans
    (stalkEquiv k A t ht (pullback.fst c j) ((res (pullback.snd c j) Λ).obj G) (isLisse_res _ hG))

end Chart

section P1

open RamanujanPetersson.EtCompact.RelFull

variable (k : Type) [Field k]

variable {k} [IsAlgClosed k] {Λ : Type} [CommRing Λ] {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j] [Nonempty U]

/-- **(b2') on `P¹`**: for `s` closed, `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}` on the chart `p1Chart k s`. -/
def stalkEquivP1 (G : EtSh Λ U) (hG : IsLisse Λ G) (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invII (Polynomial k) (p1Pt k s)
      ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) :=
  (eqToIso (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s))).symm.toLinearEquiv.trans
    (stalkEquivBC k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) (p1Chart k s) j G hG)

end P1

end RamanujanPetersson.EtCompact.PushBC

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

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

variable {Λ : Type*} [CommRing Λ] {Γ Γ' V W : Type*} [Group Γ] [Group Γ'] [AddCommGroup V] [Module Λ V]
  [AddCommGroup W] [Module Λ W]

/-- The invariants of a subgroup `H`. -/
def invH (ρ : Representation Λ Γ V) (H : Subgroup Γ) : Submodule Λ V where
  carrier := {v | ∀ σ ∈ H, ρ σ v = v}
  add_mem' {a b} ha hb σ hσ := by
    rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := map_zero _
  smul_mem' c a ha σ hσ := by
    rw [map_smul, ha σ hσ]

theorem mem_invH (ρ : Representation Λ Γ V) (H : Subgroup Γ) (v : V) : v ∈ invH ρ H ↔ ∀ σ ∈ H, ρ σ v = v :=
  Iff.rfl

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_GenFld =====
section

/-!
# S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`

* `chainSep j' i η : Ω_{j' η} ≃ Ω_{i η}` with `chainGal_apply` (`chainGal σ = chainSep ∘ σ ∘ chainSep⁻¹`, rfl);
  `trSep`, `trGal_apply` (the same at arbitrary points);
* on `P¹` (`j : Spec A ⟶ P¹` open, `s : P¹`): `sepP1 j s`, `thetaP1_apply`; `phiP1 j s : Ω_genS(A¹) ≃ Ω_{η, A}`
  (`SpInv.sepE` then `sepP1`) with **`thetaP1_conj`** (`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`);
* `phiP1_mem_bot`: `Φ(k[X]) ⊆ κ(η_A)` (fixed by `Gal(Ω/κ(η))`, infinite Galois theory), hence the **base map**
  `iotaP1 j s : k[X] →+* κ(η_A)` with **`iotaP1_spec`**: `algebraMap κ Ω (ι a) = Φ (algebraMap k[X] Ω_genS a)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFld

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenTr

universe u

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i] (η : U')

/-- The field isomorphism `Ω_{j' η} ≃ Ω_{i η}` behind `chainGal`. -/
def chainSep : SeparableClosure (X.residueField (j' η)) ≃+* SeparableClosure (Y.residueField (i η)) :=
  (sepO j' η).trans (sepO i η).symm

theorem chainGal_apply (σ : Gal (j' η)) (x : SeparableClosure (Y.residueField (i η))) :
    chainGal j' i η σ x = chainSep j' i η (σ ((chainSep j' i η).symm x)) := rfl

end Chain

section Tr

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

/-- `chainSep` moved to arbitrary points: the field isomorphism behind `trGal`. -/
def trSep (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) : SeparableClosure ((Spec (CommRingCat.of A0)).residueField x0) ≃+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField x1) := by
  subst h0 h1
  exact chainSep j' i η

theorem trGal_apply (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (σ : Gal x0) (x : SeparableClosure ((Spec (CommRingCat.of A)).residueField x1)) :
    trGal A0 A j' i η h0 h1 σ x = trSep A0 A j' i η h0 h1 (σ ((trSep A0 A j' i η h0 h1).symm x)) := by
  subst h0 h1
  rfl

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- The field isomorphism `Ω_{η, A¹} ≃ Ω_{η, A}` behind `thetaP1 j s`. -/
def sepP1 : SeparableClosure (GenBr.genField (Polynomial k)) ≃+* SeparableClosure (GenBr.genField A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  trSep (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)
    (genEta (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_fst (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_snd (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))

end P1

end RamanujanPetersson.EtCompact.GenFld

end

end

-- ===== S4.Def_RP_EtCompact_InGal =====
section

/-!
# S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart

Abstract setting of `GenBr.toPi1`: `Ω` separably closed over `κ`, `K → κ` onto, `emb : K_U → Ω`. For a base ring
`R0 → K` let `B = integralClosure R0 Ω` and `C = proChart A K R0 = integralClosure R0 K_U` (so `emb : C → B`).
For a prime `𝔓` of `B` with `P' = 𝔓 ∩ C`:

* `toPi1_mem_inertia`: if `σ ∈ Gal(Ω/κ)` stabilizes `𝔓` and `B/𝔓` is the image of `R0`, then `toPi1 σ ∈ I(P')`;
* **`exists_lift_stab`**: every `g ∈ π₁` fixing `P'` lifts to `σ ∈ Gal(Ω/κ)` stabilizing `𝔓` (transitivity of the
  profinite group `Gal(Ω/E_κ)` on the primes of `B` over `P'`, `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`).
-/

set_option autoImplicit false

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.InGal

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.CurveCoh

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]
variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [Algebra R0 κ] [Algebra R0 Ω] [IsScalarTower R0 K Ω] [IsScalarTower R0 κ Ω]

/-- `emb` is `R0`-linear. -/
theorem emb_algebraMap (r : R0) : emb A K Ω (algebraMap R0 (maxUnram A K) r) = algebraMap R0 Ω r := by
  rw [IsScalarTower.algebraMap_apply R0 K (maxUnram A K), AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

/-- `emb` as an `R0`-algebra map. -/
def embR0 : maxUnram A K →ₐ[R0] Ω := { (emb A K Ω).toRingHom with commutes' := emb_algebraMap A K Ω R0 }

theorem embR0_apply (x : maxUnram A K) : embR0 A K Ω R0 x = emb A K Ω x := rfl

/-- `emb` restricted to the pro-chart, into `B = integralClosure R0 Ω`. -/
def embC : proChart A K R0 →+* integralClosure R0 Ω where
  toFun c := ⟨emb A K Ω (c : maxUnram A K), (isIntegral_algHom_iff (embR0 A K Ω R0) (emb A K Ω).toRingHom.injective).2 c.2⟩
  map_one' := Subtype.ext (map_one (emb A K Ω))
  map_mul' x y := Subtype.ext (map_mul (emb A K Ω) (x : maxUnram A K) (y : maxUnram A K))
  map_zero' := Subtype.ext (map_zero (emb A K Ω))
  map_add' x y := Subtype.ext (map_add (emb A K Ω) (x : maxUnram A K) (y : maxUnram A K))

theorem embC_coe (c : proChart A K R0) : (embC A K Ω R0 c : Ω) = emb A K Ω (c : maxUnram A K) := rfl

section Lift

variable (h : Function.Surjective (algebraMap K κ))

/-- `emb(K_U)` as an intermediate field of `Ω/κ`. -/
def Eκ : IntermediateField κ Ω :=
  { (emb A K Ω).fieldRange.toSubfield with
    algebraMap_mem' := fun c => by
      obtain ⟨r, rfl⟩ := h c
      refine ⟨algebraMap K (maxUnram A K) r, ?_⟩
      show emb A K Ω (algebraMap K (maxUnram A K) r) = algebraMap κ Ω (algebraMap K κ r)
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }

theorem mem_Eκ (x : Ω) : x ∈ Eκ A K Ω κ h ↔ ∃ e, emb A K Ω e = x := Iff.rfl

theorem fixE_R0 (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) (r : R0) : τ (algebraMap R0 Ω r) = algebraMap R0 Ω r := by
  rw [IsScalarTower.algebraMap_apply R0 κ Ω, IsScalarTower.algebraMap_apply κ (Eκ A K Ω κ h) Ω, AlgEquiv.commutes]

instance smulComm_E : SMulCommClass (Ω ≃ₐ[Eκ A K Ω κ h] Ω) R0 Ω where
  smul_comm σ r x := by
    rw [Algebra.smul_def, Algebra.smul_def, AlgEquiv.smul_def, AlgEquiv.smul_def, map_mul, fixE_R0 A K Ω κ R0 h σ r]

variable [IsGalois κ Ω]

/-- `B` with the discrete topology. -/
abbrev topB : TopologicalSpace (integralClosure R0 Ω) := ⊥

attribute [local instance] topB

instance discB : DiscreteTopology (integralClosure R0 Ω) := ⟨rfl⟩

end Lift

end RamanujanPetersson.EtCompact.InGal

end

end

-- ===== S4.Def_RP_EtCompact_SpNat =====
section

/-!
# S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`

For an open immersion `j : Spec A ⟶ P¹` and a closed point `s`, the isomorphism
`Inert.stalkEquivInert K j s G hG hs : (j_* G)_s̄ ≃ M^{I_s}` (and `GenTr.stalkEquivGen`) has as underlying map the
morphism **`spHom j s hs G : (j_* G)_s̄ ⟶ G_η̄`**, defined for every sheaf `G` (no lisse hypothesis):
transport along `p1Chart k s (p1Pt k s) = s`, `PushBC.stkBC`, the specialization `sheafFiber spEta`, `GenTr.genIso`.
* `paste4` (pasting four commutative squares); naturality of the pieces: `eqToHom_stalk_natural`, `resTrIso_natural`, `chainIso_natural`, `trIso_natural`,
  `genIso_natural`, `stkBC_natural`;
* **`spHom_natural`**: `(j_* φ)_s̄ ≫ spHom G' = spHom G ≫ φ_η̄`;
* `stalkEquivGen_val`, `stalkEquivInert_val` (both `rfl`) and **`spS_natural`** (elementwise, for lisse `G`, `G'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpNat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt

section Pt

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

/-- Transport of stalks along an equality of points is natural. -/
theorem eqToHom_stalk_natural {F F' : EtSh Λ X} (φ : F ⟶ F') {x y : X} (h : x = y) :
    eqToHom (congrArg (stalk Λ F) h) ≫ ((geomPtAt y).stalkF Λ).map φ =
      ((geomPtAt x).stalkF Λ).map φ ≫ eqToHom (congrArg (stalk Λ F') h) := by
  subst h
  simp

end Pt

section Paste

end Paste

section Tr

end Tr

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type u) [CommRing Λ] (η : U')

/-- `chainIso` is natural in the sheaf. -/
theorem chainIso_natural {G G' : EtSh Λ Y} (φ : G ⟶ G') :
    ((geomPtAt (j' η)).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫ (chainIso j' i Λ G' η).hom =
      (chainIso j' i Λ G η).hom ≫ ((geomPtAt (i η)).stalkF Λ).map φ := by
  have h1 := resTrIso_natural Λ j' η ((push j' Λ).map ((res i Λ).map φ))
  have h1' : ((geomPtAt (j' η)).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫
      (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G'))).inv =
      (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv ≫
        ((geomPtAt η).stalkF Λ).map ((res j' Λ).map ((push j' Λ).map ((res i Λ).map φ))) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  have h2 : (res j' Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫ (resAdj j' Λ).counit.app ((res i Λ).obj G') =
      (resAdj j' Λ).counit.app ((res i Λ).obj G) ≫ (res i Λ).map φ :=
    (resAdj j' Λ).counit.naturality ((res i Λ).map φ)
  have h3 := resTrIso_natural Λ i η φ
  rw [chainIso_hom, chainIso_hom, reassoc_of% h1', ← Functor.map_comp_assoc, h2, Functor.map_comp_assoc, h3]
  simp only [Category.assoc]

end Chain

section Gen

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i] (Λ : Type) [CommRing Λ]

omit [IsDomain A0] [IsDomain A] in
/-- `trIso` is natural in the sheaf. -/
theorem trIso_natural (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ G') :
    ((geomPtAt x0).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫ (trIso A0 A j' i Λ G' η h0 h1).hom =
      (trIso A0 A j' i Λ G η h0 h1).hom ≫ ((geomPtAt x1).stalkF Λ).map φ := by
  subst h0 h1
  exact chainIso_natural j' i Λ η φ

/-- **`genIso` is natural in the sheaf.** -/
theorem genIso_natural [Nonempty U'] {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ G') :
    ((geomPtAt (GenBr.genPt A0)).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫
        (genIso A0 A j' i Λ G').hom =
      (genIso A0 A j' i Λ G).hom ≫ ((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ :=
  trIso_natural A0 A j' i Λ _ _ _ φ

end Gen

section BC

end BC

section P1

end P1

end RamanujanPetersson.EtCompact.SpNat

end

end


