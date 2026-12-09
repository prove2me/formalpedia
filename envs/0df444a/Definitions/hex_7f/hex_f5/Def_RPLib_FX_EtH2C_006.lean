-- Prove2me | Definitions.hex_7f.hex_f5.Def_RPLib_FX_EtH2C_006
-- name    : RPLib_FX_EtH2C_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:01:33.734602+00:00
-- url     : https://prove2.me/theorems/7ff5bea4-fe75-5b69-a0a4-22fc6ddf743c
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 006
-- statement:
--   File 006 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_TameInertia`: Tame inertia (S4-PD item (2)): `Hom(I_x, M) = M(-1)` at a boundary place
--   * `S4.Def_RP_EtPi1_Tr`: S4-EtPi1, O2: trivial inertia passes to intermediate fields and to larger base rings
--   * `S4.Def_RP_EtPi1_Ufd`: S4-EtPi1, O4: valuations at prime elements of a UFD, and `N`-th powers
--   * `S4.Def_RP_EtCompact_Kappa`: S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle
--   * `S4.Def_RP_EtCompact_Bridge`: S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`
--   * `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
--   * `S4.Def_RP_EtCompact_GmRoot`: S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)
--   * `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
--   * `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--   * `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
--   * `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
--   * `S4.Def_RP_EtCompact_P1H3`: S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`
--   * `S4.Def_RP_EtCompact_ParCoc`: S4-EtCompact, (c) T7c: a cocycle with a fixed lift is a coboundary on the fixing subgroup
--   * `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
--   * `S4.Def_RP_EtCompact_ParNec`: S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`
--   * `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
--   * `S4.Def_RP_EtH2C_Loc1`: S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift
--   * `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
--   * `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
--   * `S4.Def_RP_EtH2W_PiB`: S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`
--   * `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
--   * `S4.Def_RP_EtH2C_TrQ`: S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate
--   * `S4.Def_RP_EtH2C_Stk`: S4-EtH2-C (FL a): a section of `R¹ j_* G` on `P¹` is determined by its germ at `∞`
--   * `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
--   * `S4.Def_RP_EtH2C_TmL`: S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic
--   * `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
--   * `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_95.hex_da.Def_RPLib_FX_EtH2C_001
import Definitions.hex_db.hex_1a.Def_RPLib_FX_EtH2C_002
import Definitions.hex_87.hex_fd.Def_RPLib_FX_EtH2C_004

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 006

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_TameInertia`: Tame inertia (S4-PD item (2)): `Hom(I_x, M) = M(-1)` at a boundary place
* `S4.Def_RP_EtPi1_Tr`: S4-EtPi1, O2: trivial inertia passes to intermediate fields and to larger base rings
* `S4.Def_RP_EtPi1_Ufd`: S4-EtPi1, O4: valuations at prime elements of a UFD, and `N`-th powers
* `S4.Def_RP_EtCompact_Kappa`: S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle
* `S4.Def_RP_EtCompact_Bridge`: S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`
* `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
* `S4.Def_RP_EtCompact_GmRoot`: S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)
* `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
* `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
* `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
* `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
* `S4.Def_RP_EtCompact_P1H3`: S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`
* `S4.Def_RP_EtCompact_ParCoc`: S4-EtCompact, (c) T7c: a cocycle with a fixed lift is a coboundary on the fixing subgroup
* `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
* `S4.Def_RP_EtCompact_ParNec`: S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`
* `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
* `S4.Def_RP_EtH2C_Loc1`: S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift
* `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
* `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
* `S4.Def_RP_EtH2W_PiB`: S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`
* `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
* `S4.Def_RP_EtH2C_TrQ`: S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate
* `S4.Def_RP_EtH2C_Stk`: S4-EtH2-C (FL a): a section of `R¹ j_* G` on `P¹` is determined by its germ at `∞`
* `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
* `S4.Def_RP_EtH2C_TmL`: S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic
* `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
* `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
* `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_TameInertia =====
section

/-!
# Tame inertia (S4-PD item (2)): `Hom(I_x, M) = M(-1)` at a boundary place

Let `Q` be a boundary prime of the pro-chart of `K_U / K` (the maximal extension unramified over the affine ring `A`)
lying over a place `x` of `R0` where some `a ∈ A` has a pole, let `N` be a unit in `A` and `R0`, and let `ζ ∈ K_U` be a
primitive `N`-th root of unity fixed by the inertia group `I(Q) ≤ Pi1 A K`. Then (`tame_inertia`) there are a locally
constant homomorphism `θ : I(Q) → ℤ/N` (the tame character) and `σ₀ ∈ I(Q)` with `θ σ₀ = 1` such that

* (twist) for every `φ ∈ Pi1` stabilising `Q` (the decomposition group) with `φ ζ = ζ ^ w`,
  `θ σ = w * θ (φ⁻¹ σ φ)`: `θ` transforms by the cyclotomic character, i.e. `Hom(I(Q), ℤ/N) ≅ ℤ/N(-1)`;
* (coefficients) for every abelian group `M` killed by `N` (e.g. any `Λ`-module with `N Λ = 0`, such as `O/λ^n`),
  every locally constant homomorphism `χ : I(Q) → M` is `σ ↦ (θ σ).val • χ σ₀`, and every `m ∈ M` arises this way;
  so evaluation at `σ₀` is a bijection `Hom_cont(I(Q), M) ≅ M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

/-- **Tame inertia (S4-PD item (2)).** `Hom_cont(I(Q), M) ≅ M(-1)` for every `N`-torsion coefficient group `M`,
with the twist by the cyclotomic character of the decomposition group. -/
theorem tame_inertia {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q)
    [Ring.HasFiniteQuotients R0] {p : ℕ} [Fact p.Prime] [CharP K p] {N : ℕ} [NeZero N]
    (hNA : IsUnit (N : A)) (hNR : IsUnit (N : R0)) {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ N)
    (hζI : ∀ σ ∈ Q.inertia (Pi1 A K), σ ζ = ζ)
    (x : IsDedekindDomain.HeightOneSpectrum R0) (hx : x.asIdeal = Q.comap (algebraMap R0 (proChart A K R0)))
    {a : A} (ha : 1 < x.valuation K (algebraMap A K a)) :
    ∃ θ : Q.inertia (Pi1 A K) → ZMod N, ∃ σ₀ : Q.inertia (Pi1 A K),
      IsLocallyConstant θ ∧ (∀ σ τ, θ (σ * τ) = θ σ + θ τ) ∧ θ σ₀ = 1 ∧
      (∀ φ : Pi1 A K, ∀ hφ : (∀ b : proChart A K R0, φ • b ∈ Q ↔ b ∈ Q), ∀ w : ZMod N, φ ζ = epow ζ w →
        ∀ σ (hσ : σ ∈ Q.inertia (Pi1 A K)), θ ⟨σ, hσ⟩ = w * θ ⟨φ⁻¹ * σ * φ, inertia_conj hφ hσ⟩) ∧
      ∀ (M : Type) [AddCommGroup M], (∀ m : M, N • m = 0) →
        (∀ χ : Q.inertia (Pi1 A K) → M, IsLocallyConstant χ → (∀ σ τ, χ (σ * τ) = χ σ + χ τ) →
          ∀ σ, χ σ = (θ σ).val • χ σ₀) ∧
        ∀ m : M, IsLocallyConstant (fun σ => (θ σ).val • m) ∧
          (∀ σ τ, (θ (σ * τ)).val • m = (θ σ).val • m + (θ τ).val • m) ∧ (θ σ₀).val • m = m := by
  obtain ⟨θ, hθc, hθm, ⟨σ₀, hθ1⟩, huniq, htw⟩ := exists_tame_char (p := p) hQ hNA hNR hζ hζI x hx ha
  refine ⟨θ, σ₀, hθc, hθm, hθ1, htw, fun M _ hM => ⟨fun χ hχc hχ σ => ?_, fun m => ⟨?_, ?_, ?_⟩⟩⟩
  · exact eq_val_nsmul_of_gen hM hθ1 (fun χ' hc' h' => (huniq χ' hc' h').exists) χ hχc hχ σ
  · exact isLocallyConstant_val_nsmul hθc m
  · exact val_nsmul_mul hM hθm m
  · rw [hθ1]
    exact one_val_nsmul hM m

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_Tr =====
section

/-!
# S4-EtPi1, O2: trivial inertia passes to intermediate fields and to larger base rings

* `inertia_eq_bot_of_tower`: `K ⊆ K' ⊆ L`, `A → R'` with `A → R' → L` and `R' → K' → L` compatible: if every inertia
  group of `Gal(L/K)` on `integralClosure A L` is trivial, then every inertia group of `Gal(L/K')` on
  `integralClosure R' L` is trivial (an inertia element of `Gal(L/K')` restricts to an inertia element of `Gal(L/K)` at
  the prime `Q' ∩ integralClosure A L`).
* `inertia_eq_bot_of_unramSet`: the same for `L ∈ unramSet A K` (input of `dvd_log_valuation_of_inertia`, `EtPi1_Ram`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1

section Tower

variable {A K L : Type} [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L]
  {K' R' : Type} [Field K'] [CommRing R'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
  [Algebra A R'] [Algebra R' L] [IsScalarTower A R' L] [Algebra R' K'] [IsScalarTower R' K' L]

/-- **Trivial inertia passes up a tower.** -/
theorem inertia_eq_bot_of_tower
    (h : ∀ Q : Ideal (integralClosure A L), Q.IsPrime → Q.inertia (L ≃ₐ[K] L) = ⊥)
    (Q' : Ideal (integralClosure R' L)) (hQ' : Q'.IsPrime) : Q'.inertia (L ≃ₐ[K'] L) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  have hQ : (Q'.comap (closureIncl (A := A) (L := L) (R' := R'))).IsPrime := Ideal.comap_isPrime _ Q'
  have hmem : σ.restrictScalars K ∈
      (Q'.comap (closureIncl (A := A) (L := L) (R' := R'))).inertia (L ≃ₐ[K] L) := by
    intro x
    show _ ∈ Q'.comap _
    rw [Ideal.mem_comap]
    have hx : closureIncl (A := A) (L := L) (R' := R') ((σ.restrictScalars K) • x - x) =
        σ • closureIncl (A := A) (L := L) (R' := R') x - closureIncl x := by
      apply Subtype.ext
      simp [AlgEquiv.smul_def]
    rw [hx]
    exact hσ (closureIncl x)
  rw [h _ hQ, Subgroup.mem_bot] at hmem
  rw [Subgroup.mem_bot]
  ext y
  exact DFunLike.congr_fun hmem y

end Tower

section UnramSet

end UnramSet

end EtPi1
end RamanujanPetersson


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

end Pow

section DVR

variable {R : Type} [CommRing R] [IsDomain R] (π : R) [(Ideal.span {π}).IsPrime]
  (D : Type) [CommRing D] [Algebra R D] [IsLocalization.AtPrime D (Ideal.span {π})]

variable [IsLocalRing D] [IsDedekindDomain D]

/-- `log v_π(f) = -ord_π(f)` for `0 ≠ f ∈ R`. -/
theorem log_intValuation_place [WfDvdMonoid R] (hπ : π ≠ 0) {f : R} (hf : f ≠ 0) :
    WithZero.log ((place π D hπ).intValuation (algebraMap R D f)) = -(multiplicity π f : ℤ) := by
  have hprime : Prime π := (Ideal.span_singleton_prime hπ).1 inferInstance
  obtain ⟨g, hfg, hg⟩ := (FiniteMultiplicity.of_prime_left hprime hf).exists_eq_pow_mul_and_not_dvd
  have hgu : (place π D hπ).intValuation (algebraMap R D g) = 1 := by
    rw [HeightOneSpectrum.intValuation_eq_one_iff]
    show algebraMap R D g ∉ maximalIdeal D
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff D (Ideal.span {π}) g, Ideal.mem_span_singleton]
    exact hg
  have hπv : (place π D hπ).intValuation (algebraMap R D π) = WithZero.exp (-1 : ℤ) :=
    HeightOneSpectrum.intValuation_singleton _
      (fun h => hπ (algebraMap_atPrime_injective π D (h.trans (map_zero _).symm)))
      (maximalIdeal_atPrime_eq π D)
  conv_lhs => rw [hfg]
  rw [map_mul, map_pow, map_mul, map_pow, hgu, hπv, mul_one, WithZero.log_pow, WithZero.log_exp]
  simp

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra D K] [IsScalarTower R D K]
  [IsFractionRing D K]

/-- `log v_π(a) = ord_π(den a) - ord_π(num a)` for `0 ≠ a ∈ Frac R`. -/
theorem log_valuation_place [UniqueFactorizationMonoid R] (hπ : π ≠ 0) {a : K} (ha : a ≠ 0) :
    WithZero.log ((place π D hπ).valuation K a) =
      (multiplicity π (IsFractionRing.den R a : R) : ℤ) - multiplicity π (IsFractionRing.num R a) := by
  have hn := num_ne_zero (R := R) K ha
  have hd := den_ne_zero (R := R) K a
  have hn' : algebraMap R D (IsFractionRing.num R a) ≠ 0 :=
    fun h => hn (algebraMap_atPrime_injective π D (h.trans (map_zero _).symm))
  have hd' : algebraMap R D (IsFractionRing.den R a : R) ≠ 0 :=
    fun h => hd (algebraMap_atPrime_injective π D (h.trans (map_zero _).symm))
  conv_lhs => rw [← IsFractionRing.mk'_num_den' R a]
  rw [map_div₀, IsScalarTower.algebraMap_apply R D K, IsScalarTower.algebraMap_apply R D K (IsFractionRing.den R a : R),
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    WithZero.log_div (HeightOneSpectrum.intValuation_ne_zero _ _ hn')
      (HeightOneSpectrum.intValuation_ne_zero _ _ hd'),
    log_intValuation_place π D hπ hn, log_intValuation_place π D hπ hd]
  ring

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

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

omit [IsIntegrallyClosed A] in
theorem gs_id_apply {F : EtSh Λ (Spec (CommRingCat.of A))} (v : stalk Λ F (genPt A)) : gs A (𝟙 F) v = v := by
  show (((geomPtAt (genPt A)).stalkF Λ).map (𝟙 F)).hom v = v
  rw [CategoryTheory.Functor.map_id]
  rfl

omit [IsIntegrallyClosed A] in
theorem gs_inv_hom_apply {F G : EtSh Λ (Spec (CommRingCat.of A))} (E : F ≅ G) (v : stalk Λ F (genPt A)) :
    gs A E.inv (gs A E.hom v) = v := by
  rw [← gs_comp_apply, E.hom_inv_id, gs_id_apply]

omit [IsIntegrallyClosed A] in
/-- Generic: `(φ ≫ E⁻¹)_η̄ x = u` from `φ_η̄ x = E_η̄ u`. -/
theorem gs_comp_inv_eq {U P Q : EtSh Λ (Spec (CommRingCat.of A))} (φ : P ⟶ Q) (E : U ≅ Q)
    (x : stalk Λ P (genPt A)) (u : stalk Λ U (genPt A)) (h : gs A φ x = gs A E.hom u) : gs A (φ ≫ E.inv) x = u := by
  rw [gs_comp_apply, h, gs_inv_hom_apply]

variable [IsNoetherianRing A]

/-- **An extension of `Λ_X` by `G` realizing `c`**, with lisse middle term. -/
structure RealExt (G : EtSh Λ (Spec (CommRingCat.of A))) (c : Pi1 A K → stalk Λ G (genPt A)) where
  P : EtSh Λ (Spec (CommRingCat.of A))
  f : G ⟶ P
  g : P ⟶ unitSh Λ (Spec (CommRingCat.of A))
  w : stalk Λ P (genPt A)
  zero : f ≫ g = 0
  se : (ShortComplex.mk f g zero).ShortExact
  lis : IsLisse Λ P
  real : Realizes A K c f g w

variable {A K}
variable (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

section SIso

variable {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]

theorem sIso_FVMap (ρ : Representation Λ (coverOf A K L hL).G V) (ρW : Representation Λ (coverOf A K L hL).G W)
    (f : V →ₗ[Λ] W) (hf : ∀ σ, f ∘ₗ ρ σ = ρW σ ∘ₗ f) (v : V) :
    gs A (FVMap Λ ρ ρW f hf) ((sIso L hL ρ).inv.hom v) = (sIso L hL ρW).inv.hom (f v) := by
  rw [sIso_eq, sIso_eq]
  exact stalkFVAt_FVMap Λ ρ ρW f hf (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL) v

/-- `sIso_FVMap` with the value `f v` supplied, so no computation happens under the stalk isomorphism. -/
theorem sIso_FVMap' (ρ : Representation Λ (coverOf A K L hL).G V) (ρW : Representation Λ (coverOf A K L hL).G W)
    (f : V →ₗ[Λ] W) (hf : ∀ σ, f ∘ₗ ρ σ = ρW σ ∘ₗ f) (v : V) (w : W) (h : f v = w) :
    gs A (FVMap Λ ρ ρW f hf) ((sIso L hL ρ).inv.hom v) = (sIso L hL ρW).inv.hom w := by
  rw [sIso_FVMap, h]

end SIso

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Bridge =====
section

/-!
# S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`

* `fibRep_natural`: stalk maps intertwine the fibre representations;
* `kappa_comp` (naturality), **`kappa_add`**, `kappa_zero`, **`kappa_coboundary`** (`κ(dm) = 0`);
* **`exists_coboundary_of_kappa_eq_zero`**: `κ(c) = 0` only for coboundaries.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

omit [IsIntegrallyClosed A] in
theorem gs_add_apply {F G : EtSh Λ (Spec (CommRingCat.of A))} (φ ψ : F ⟶ G) (v : stalk Λ F (genPt A)) :
    gs A (φ + ψ) v = gs A φ v + gs A ψ v := by
  show (((geomPtAt (genPt A)).stalkF Λ).map (φ + ψ)).hom v = _
  rw [CategoryTheory.Functor.map_add, ModuleCat.hom_add, LinearMap.add_apply]

omit [IsIntegrallyClosed A] in
theorem gs_zero_apply {F G : EtSh Λ (Spec (CommRingCat.of A))} (v : stalk Λ F (genPt A)) :
    gs A (0 : F ⟶ G) v = 0 := by
  show (((geomPtAt (genPt A)).stalkF Λ).map (0 : F ⟶ G)).hom v = 0
  rw [CategoryTheory.Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- Stalk maps intertwine the fibre representations. -/
theorem fibRep_natural {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (φ : F ⟶ G) (τ : Pi1 A K) (v : stalk Λ F (genPt A)) :
    gs A φ (EssSurj.fibRep A K F hF τ v) = EssSurj.fibRep A K G hG τ (gs A φ v) := by
  obtain ⟨σ, rfl⟩ := genToPi1_surjective A K τ
  rw [EssSurj.fibRep_genToPi1, EssSurj.fibRep_genToPi1]
  exact LinearMap.congr_fun (galRep_natural Λ φ (genPt A) σ) v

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

/-- The generic stalk of `0 → G → P → Λ_X → 0` (`G`, `P` lisse) is an extension of `π₁`-representations. -/
theorem isRepExt_fibRep {G P : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (hP : IsLisse Λ P)
    {f : G ⟶ P} {g : P ⟶ unitSh Λ (Spec (CommRingCat.of A))} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact) :
    IsRepExt (EssSurj.fibRep A K G hG) (EssSurj.fibRep A K P hP) (gs A f)
      (unitCoord Λ (genPt A) ∘ₗ gs A g) := by
  have hR := isRepExt_stalk (genPt A) hS
  refine ⟨hR.inj, hR.exact, fun τ => LinearMap.ext fun v => fibRep_natural A K hG hP f τ v, fun τ => ?_⟩
  obtain ⟨σ, rfl⟩ := genToPi1_surjective A K τ
  rw [EssSurj.fibRep_genToPi1]
  exact hR.equiv_p σ

section Z1

end Z1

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

theorem LX.algebraMap_X : algebraMap (LX k) (RatFunc k) (algebraMap k[X] (LX k) X) = RatFunc.X := by
  rw [LX.algebraMap_algebraMap, RatFunc.algebraMap_X]

end Root

section KPow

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

end Gen

section Kc

end Kc

section H1Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {N : ℕ} [NeZero N]
  {M : Type} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Pi1 (LX k) (RatFunc k)) M)

/-- Evaluation of a cocycle at `σ₁`. -/
def LX.h1Lin (hρ : ∀ g, ρ g = LinearMap.id) (σ₁ : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k)))) :
    CurveCoh.H1 ρ ⊤ →ₗ[Λ] M :=
  Submodule.liftQ _ ((LinearMap.proj σ₁).comp (CurveCoh.Z1 ρ ⊤).subtype) (fun z hz => by
    obtain ⟨-, m, hm⟩ := (CurveCoh.mem_B1 _ _ _).1 hz
    rw [LinearMap.mem_ker]
    have h := hm σ₁
    rw [hρ, LinearMap.id_apply, sub_self] at h
    exact h)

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

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

variable (Λ : Type u) [CommRing Λ]

variable {Λ}

theorem isZero_lsh_cokernel {G G' : EtSh Λ U} (φ : G ⟶ G') (t : U) (h : IsZero (stalk Λ (cokernel φ) t)) :
    IsZero (stalk Λ (cokernel ((lsh j Λ).map φ)) (j t)) :=
  (isZero_lsh j _ t h).of_iso (((geomPtAt (j t)).stalkF Λ).mapIso (PreservesCokernel.iso (lsh j Λ) φ).symm)

end RamanujanPetersson.EtCompact.StkTr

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

end Pt

section Paste

end Paste

section Tr

end Tr

section Chain

end Chain

section Gen

end Gen

section BC

end BC

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **The specialization map `(j_* G)_s̄ ⟶ G_η̄`** (any `G`): transport to the chart point, `stkBC`, the
specialization `sheafFiber spEta` on the chart, and `genIso`. -/
def spHom (G : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ ((push j Λ).obj G) s ⟶ stalk Λ G (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  eqToHom (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s).symm) ≫
    (stkBC (p1Chart k s) j Λ G (p1Pt k s)).hom ≫
    (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
        ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) ≫
    (genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G).hom

end P1

end RamanujanPetersson.EtCompact.SpNat

end

end

-- ===== S4.Def_RP_EtCompact_GGerm =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 1: germs of global sections

For a geometric point `t` of `Y` and a global section `z` of `F` (a section over `etId Y`),
**`gg t F z`** is its germ at `t` (over `etId Y` at the unique fibre element `t.top`).
* `toEtId_ext` (maps to `etId Y` are unique), `germ_restrict` (the germ of a restriction of `z` is `gg z`);
* `map_gg` (sheaf maps), `sheafFiber_gg` (morphisms of points), `resFib_gg` (stalks of a restriction),
  `resTrIso_gg`, `resTrIso_inv_gg`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GGerm

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ]

section Gen

variable {Y : Scheme.{u}}

/-- Maps to the identity `etId Y` are unique. -/
theorem toEtId_ext {W : Y.Etale} (f g : W ⟶ etId Y) : f = g :=
  MorphismProperty.Over.Hom.ext (((Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f)).trans
    ((Category.comp_id g.left).symm.trans (MorphismProperty.Over.w g)).symm)

/-- The germ of a restriction of a global section is its global germ. -/
theorem germ_restrict (t : GeomPt Y) (F : EtSh Λ Y) {W : Y.Etale} (a : t.point.fiber.obj W) (f : W ⟶ etId Y)
    (z : F.obj.obj (op (etId Y))) :
    (t.point.toPresheafFiber W a F.obj).hom ((F.obj.map f.op).hom z) = gg t F z := by
  have h := GrothendieckTopology.Point.toPresheafFiber_w (A := ModuleCat.{u} Λ) t.point f a F.obj
  rw [t.eq_top (t.point.fiber.map f a)] at h
  exact congrArg (fun φ => ModuleCat.Hom.hom φ z) h

end Gen

section Res

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g] (t : GeomPt U)

/-- `resFib` on the global germ of a restricted global section. -/
theorem resFib_gg (F : EtSh Λ X) (r : (etComp g).obj (etId U) ⟶ etId X) (z : F.obj.obj (op (etId X))) :
    (resFib g t Λ F).hom (gg t ((res g Λ).obj F) ((F.obj.map r.op).hom z)) = gg (t.map g) F z :=
  (resFib_germ g t Λ F (etId U) t.top ((F.obj.map r.op).hom z)).trans
    (germ_restrict (t.map g) F (liftX g t t.top) r z)

end Res

section Tr

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- **`resTrIso` on global germs.** -/
theorem resTrIso_gg (F : EtSh Λ X) (r : (etComp g).obj (etId U) ⟶ etId X) (z : F.obj.obj (op (etId X))) :
    (resTrIso g y Λ F).hom.hom (gg (geomPtAt y) ((res g Λ).obj F) ((F.obj.map r.op).hom z)) =
      gg (geomPtAt (g y)) F z := by
  rw [resTrIso_hom]
  exact (congrArg ((ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.app F).hom
    (resFib_gg g (geomPtAt y) F r z)).trans (sheafFiber_gg _ F z)

theorem resTrIso_inv_gg (F : EtSh Λ X) (r : (etComp g).obj (etId U) ⟶ etId X) (z : F.obj.obj (op (etId X))) :
    (resTrIso g y Λ F).inv.hom (gg (geomPtAt (g y)) F z) =
      gg (geomPtAt y) ((res g Λ).obj F) ((F.obj.map r.op).hom z) := by
  rw [← resTrIso_gg g y F r z]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ (gg (geomPtAt y) ((res g Λ).obj F) ((F.obj.map r.op).hom z)))
    (resTrIso g y Λ F).hom_inv_id

end Tr

end RamanujanPetersson.EtCompact.GGerm

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

/-- Pasting five commutative squares. -/
theorem paste5 {C : Type*} [Category C] {x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : C} {e : x0 ⟶ x1} {b : x1 ⟶ x2}
    {c : x2 ⟶ x3} {a : x3 ⟶ x4} {g : x4 ⟶ x5} {e' : y0 ⟶ y1} {b' : y1 ⟶ y2} {c' : y2 ⟶ y3} {a' : y3 ⟶ y4}
    {g' : y4 ⟶ y5} {m0 : x0 ⟶ y0} {m1 : x1 ⟶ y1} {m2 : x2 ⟶ y2} {m3 : x3 ⟶ y3} {m4 : x4 ⟶ y4} {m5 : x5 ⟶ y5}
    (h1 : m0 ≫ e' = e ≫ m1) (h2 : m1 ≫ b' = b ≫ m2) (h3 : m2 ≫ c' = c ≫ m3) (h4 : m3 ≫ a' = a ≫ m4)
    (h5 : m4 ≫ g' = g ≫ m5) :
    m0 ≫ e' ≫ b' ≫ c' ≫ a' ≫ g' = (e ≫ b ≫ c ≫ a ≫ g) ≫ m5 := by
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5]

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- Transport of global germs along an equality of points. -/
theorem eqToHom_gg (P : EtSh Λ X) {x y : X} (h : x = y) (z : P.obj.obj (op (etId X))) :
    (eqToHom (congrArg (stalk Λ P) h)).hom (gg (geomPtAt x) P z) = gg (geomPtAt y) P z := by
  subst h
  rfl

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **The germ-computable specialization map `(j_* G)_s̄ ⟶ G_η̄`**: as `spHom`, with the chart restriction done
by `resTrIso`. -/
def spHom' (G : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ ((push j Λ).obj G) s ⟶ stalk Λ G (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  eqToHom (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s).symm) ≫
    (resTrIso (p1Chart k s) (p1Pt k s) Λ ((push j Λ).obj G)).inv ≫
    ((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app G) ≫
    (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
        ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) ≫
    (genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G).hom

/-- The comparison iso of `(j_* G)_s̄` between the two chart restrictions. -/
def thetaIso (G : EtSh Λ (Spec (CommRingCat.of A))) :
    stalk Λ ((push j Λ).obj G) s ≅ stalk Λ ((push j Λ).obj G) s :=
  (eqToIso (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s))).symm ≪≫
    (resTrIso (p1Chart k s) (p1Pt k s) Λ ((push j Λ).obj G)).symm ≪≫
    (StkTr.resStkIso (p1Chart k s) Λ (p1Pt k s)).app ((push j Λ).obj G) ≪≫
    eqToIso (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s))

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

-- ===== S4.Def_RP_EtCompact_SpOne =====
section

/-!
# S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`

* `toId`, `restr_eq`, `restr1`-`restr3`: restrictions of a global section `z` only depend on the source object;
* section formulas `unit_sec`, `counit_sec`, `pushResBC_sec` (all `rfl`);
* `chainIso_gg`, `trIso_gg`, `genIso_gg`: the generic-stalk transport on global germs;
* **`spHom'_gg`**: `κ_F (gg s F z) = gg (j η) F z` for `κ_F = unit_s ≫ spHom' ≫ resTrIso j η` and global `z`;
* `oneStalk_gg`, **`spOne`**: `κ` sends `1_s̄` to `1_{j η̄}` for the constant sheaf `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpOne

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtCompact.SpPr

section Restr

variable {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}} (F : EtSh Λ Z) (z : F.obj.obj (op (etId Z)))

/-- The map from an etale `Z`-scheme to `etId Z`. -/
def toId (W : Z.Etale) : W ⟶ etId Z := MorphismProperty.Over.homMk W.hom (Category.comp_id _) trivial

theorem restr_eq {W : Z.Etale} (m m' : W ⟶ etId Z) : (F.obj.map m.op).hom z = (F.obj.map m'.op).hom z := by
  rw [toEtId_ext m m']

theorem restr1 {W W' : Z.Etale} (f : W' ⟶ W) (m : W ⟶ etId Z) (m' : W' ⟶ etId Z) :
    (F.obj.map f.op).hom ((F.obj.map m.op).hom z) = (F.obj.map m'.op).hom z := by
  rw [← restr_eq F z (f ≫ m) m', op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

theorem restr2 {W W' W'' : Z.Etale} (g : W'' ⟶ W') (f : W' ⟶ W) (m : W ⟶ etId Z) (m' : W'' ⟶ etId Z) :
    (F.obj.map g.op).hom ((F.obj.map f.op).hom ((F.obj.map m.op).hom z)) = (F.obj.map m'.op).hom z := by
  rw [restr1 F z f m (f ≫ m), restr1 F z g (f ≫ m) m']

theorem restr3 {W W' W'' W''' : Z.Etale} (h : W''' ⟶ W'') (g : W'' ⟶ W') (f : W' ⟶ W) (m : W ⟶ etId Z)
    (m' : W''' ⟶ etId Z) :
    (F.obj.map h.op).hom ((F.obj.map g.op).hom ((F.obj.map f.op).hom ((F.obj.map m.op).hom z))) =
      (F.obj.map m'.op).hom z := by
  rw [restr1 F z f m (f ≫ m), restr2 F z h g (f ≫ m) m']

end Restr

section Sec

end Sec

section Chain

end Chain

section Gen

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.SpOne

end

end

-- ===== S4.Def_RP_EtCompact_FixLift =====
section

/-!
# S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point

* `eq_smul_one_of_iso`, `unitSh_stalk_span` (every element of `(Λ_X)_x̄` is `r • 1`), `resUnit_stalk_span`
  (every element of `(j^* Λ)_η̄` is `r • γ` with `γ = resTrIso⁻¹ (1_{j η̄})`);
* **`exists_fixed_lift`**: for an epi `g : E ⟶ Λ_{P¹}` with `j^* E` lisse and any `ψ : j^* Λ_{P¹} ≅ Λ_U`, some
  `w ∈ (j^* E)_η̄` is fixed by the inertia `I_s` of a closed point `s` and maps to `1` under `(j^* g ≫ ψ)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.FixLift

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.SpOne

section Span

variable {Λ : Type u} [CommRing Λ]

theorem eq_smul_one_of_iso {M : ModuleCat.{u} Λ} (e : M ≅ ModuleCat.of Λ Λ) (y : M) :
    y = (e.hom.hom y : Λ) • e.inv.hom (1 : Λ) :=
  (congrArg (fun φ => ModuleCat.Hom.hom φ y) e.hom_inv_id).symm.trans
    ((congrArg e.inv.hom (mul_one (e.hom.hom y)).symm).trans (e.inv.hom.map_smul (e.hom.hom y) 1))

/-- Every element of `(Λ_X)_x̄` is a multiple of `1`. -/
theorem unitSh_stalk_span {X : Scheme.{u}} (x : X) (y : stalk Λ (unitSh Λ X) x) :
    ∃ r : Λ, y = r • oneStalk Λ x :=
  ⟨_, eq_smul_one_of_iso (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)) y⟩

/-- Every element of `(j^* Λ_X)_y` is a multiple of `γ = resTrIso⁻¹ (1_{j y})`. -/
theorem resUnit_stalk_span {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (x : U)
    (y : stalk Λ ((res j Λ).obj (unitSh Λ X)) x) :
    ∃ r : Λ, y = r • (resTrIso j x Λ (unitSh Λ X)).inv.hom (oneStalk Λ (j x)) := by
  obtain ⟨r, hr⟩ := unitSh_stalk_span (j x) ((resTrIso j x Λ (unitSh Λ X)).hom.hom y)
  refine ⟨r, ?_⟩
  rw [← LinearMap.map_smul, ← hr]
  exact (congrArg (fun φ => ModuleCat.Hom.hom φ y) (resTrIso j x Λ (unitSh Λ X)).hom_inv_id).symm

end Span

section P1

end P1

end RamanujanPetersson.EtCompact.FixLift

end

end

-- ===== S4.Def_RP_EtCompact_PushStk =====
section

/-!
# S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`

* **`pushStkIso j u F : (j_* F)_{j u} ≅ F_u`** for an open immersion `j` (`resTrIso⁻¹` and the counit iso),
  `pushStkIso_hom`, **`pushStkIso_natural`**;
* `isClosed_of_not_mem_range`: for a nonempty open `j : Spec A ⟶ P¹`, every point off the image is closed.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.PushStk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.SpPr

section Gen

end Gen

section P1

variable {k : Type} [Field k] {A : Type} [CommRing A] [IsDomain A]

/-- Points of `P¹` off a nonempty open `Spec A` are closed. -/
theorem isClosed_of_not_mem_range (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
    (hs : s ∉ Set.range j) : IsClosed ({s} : Set (P1 k)) := by
  refine CurveHn.P1.isClosed_of_ne_genPt k s ?_
  rintro rfl
  apply hs
  exact ((P1.isGenericPoint_genPt k).mem_open_set_iff j.isOpenEmbedding.isOpen_range).2
    ⟨j (GenBr.genPt A), trivial, GenBr.genPt A, rfl⟩

end P1

end RamanujanPetersson.EtCompact.PushStk

end

end

-- ===== S4.Def_RP_EtCompact_P1H3 =====
section

/-!
# S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`

`j = chartA1 : A¹ ⟶ P¹`, `g = gen k[X]` the generic point of `A¹`.
* `P1.H_of_lsh`: `0 → j_! j^* F → F → Q → 0` with `Q` point-supported (E3) reduces to `j_! j^* F`;
* `P1.lsh_H`: `j_! Y ≅ j_! j^* j_* Y ↪ j_* Y` in `H^(n+3)` (the cokernel is point-supported);
* `P1.isZero_R1_gen`, `P1.isZero_R1_qt`, **`P1.H_push_eq_zero`**: `H^(n+3)(P¹, (g ≫ j)_* N) = 0` (Leray-lite);
* **`P1.H_add_three_eq_zero_all`**: dévissage along `j_!` of the unit `G ⟶ g_* g^* G` (kernel and cokernel vanish at
  the generic point, so they are acyclic by E3).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

section H3

open RamanujanPetersson.CdOne RamanujanPetersson.Tsen RamanujanPetersson.EtCompact.GenFrac

/-- `H^(n+3)(P¹, F) = 0` follows from `H^(n+3)(P¹, j_! j^* F) = 0` (the cokernel of the counit is point-supported). -/
theorem P1.H_of_lsh (F : EtSh Λ (P1 k)) (n : ℕ)
    (h : ∀ e : H Λ ((lsh (chartA1 k) Λ).obj ((res (chartA1 k) Λ).obj F)) (n + 3), e = 0) (e : H Λ F (n + 3)) :
    e = 0 := by
  have hm := mono_lshAdj_counit (chartA1 k) Λ F
  have hS := @Cech.cokSC_shortExact _ _ _ _ _ _ hm
  have hQ : IsZero (Cech.Mx (cokernel ((lshAdj (chartA1 k) Λ).counit.app F)) (P1.genPt k)) := by
    rw [← map_genPt k k[X] (chartA1 k)]
    exact StkTr.isZero_cokernel_counit (chartA1 k) F _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS e (P1.H_closed k _ hQ (n + 2) _)
  rw [← hx₁, h x₁, Abelian.Ext.zero_comp]

/-- The generic stalk of `R¹(g ≫ j)_* N` vanishes (`g` the generic point of `A¹`, `j` the chart). -/
theorem P1.isZero_R1_gen (N : EtSh Λ (Spec ((Spec (CommRingCat.of k[X])).residueField (GenBr.genPt k[X])))) :
    IsZero (Cech.Mx (R1 (gen k[X] ≫ chartA1 k) Λ N) (P1.genPt k)) := by
  rw [← map_genPt k k[X] (chartA1 k)]
  refine GPtIso.isZero_cokernel Λ _ _
    (StkTr.epi_map_of_iso (StkTr.pushStkIso (chartA1 k) Λ (gen k[X]) (GenBr.genPt k[X])) _ ?_)
  exact GPtIso.epi_of_ptIso Λ (GPtIso.genPtIso k[X]) _ (GenStalk.epi_push (cokernel.π (Injective.ι N)))

variable (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

theorem P1.isZero_R1_qt (M : EtSh Λ (Spec ((Spec (CommRingCat.of k[X])).residueField (GenBr.genPt k[X])))) :
    IsZero (R1 (gen k[X] ≫ chartA1 k) Λ (Qt Λ M)) := by
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_ne k hl
  refine R2Gen.isZero_R1_qt_of_C1 (GenBr.genPt k[X]) (isC1_genField_polynomial k) l ?_
    (hζ.map_of_injective (genConst_injective k)) m hΛ (gen k[X] ≫ chartA1 k) M
  rw [← map_natCast (genConst k)]
  exact (_root_.map_ne_zero (genConst k)).2 hl

end H3

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_ParCoc =====
section

/-!
# S4-EtCompact, (c) T7c: a cocycle with a fixed lift is a coboundary on the fixing subgroup

For an extension `0 → M →i E →p Λ → 0` of representations (`IsRepExt`) and `w ∈ E`, if some `w'` with
`p w' = p w` is fixed by a subgroup `H`, then **`extCocycle h w`** restricted to `H` is a coboundary
(**`extCocycle_cobdry_of_fixed`**).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtCompact.ParCoc

open RamanujanPetersson.EtCompact

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  {ρ : Representation Λ G M} {E : Type*} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ G E}
  {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}

/-- **(T7c)** If `w'` with `p w' = p w` is fixed by `H`, then `g ↦ i⁻¹(g w - w)` is a coboundary on `H`. -/
theorem extCocycle_cobdry_of_fixed (h : IsRepExt ρ ρE i p) (w w' : E) (hp : p w' = p w) (H : Subgroup G)
    (hw' : ∀ τ ∈ H, ρE τ w' = w') : ∃ b : M, ∀ τ ∈ H, extCocycle h w τ = ρ τ b - b := by
  have hk : w' - w ∈ LinearMap.range i := by
    rw [h.exact, LinearMap.mem_ker, map_sub, hp, sub_self]
  obtain ⟨b', hb'⟩ := hk
  refine ⟨-b', fun τ hτ => h.inj ?_⟩
  have e1 : i (ρ τ b') = ρE τ (i b') := by
    rw [← LinearMap.comp_apply i (ρ τ), h.equiv_i τ, LinearMap.comp_apply]
  rw [i_extCocycle]
  simp only [map_sub, map_neg, e1, hb', hw' τ hτ]
  abel

end RamanujanPetersson.EtCompact.ParCoc

end

end

-- ===== S4.Def_RP_EtCompact_ParInj =====
section

/-!
# S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`

For an open immersion `j : U ⟶ X`:
* `resH j F n : H^n(X, F) → H^n(U, F|_U)` (`e ↦ mk₀ (Λ_U ≅ j^* Λ_X) ∘ j^*(e)`), `resH_extClass`;
* **`resH_push_injective`**: for `F = j_* G` the map `H¹(X, j_* G) → H¹(U, j^* j_* G)` is injective
  (an extension of `Λ_X` by `j_* G` that splits on `U` splits: retraction `η ≫ j_* r ≫ j_* ε`);
* `resPush j G : H¹(X, j_* G) →+ H¹(U, G)` (composed with the counit iso) and `resPush_injective`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParInj

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- A retraction of `L f` gives a retraction of `f : R B ⟶ A` (unit, `R r`, counit). -/
theorem adj_retract {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {A : C} {B : D} (f : R.obj B ⟶ A) (r : L.obj A ⟶ L.obj (R.obj B)) (hr : L.map f ≫ r = 𝟙 _) :
    f ≫ adj.unit.app A ≫ R.map r ≫ R.map (adj.counit.app B) = 𝟙 _ := by
  have hn : f ≫ adj.unit.app A = adj.unit.app (R.obj B) ≫ R.map (L.map f) := adj.unit.naturality f
  rw [reassoc_of% hn, ← R.map_comp_assoc, hr, CategoryTheory.Functor.map_id, Category.id_comp,
    adj.right_triangle_components]

end RamanujanPetersson.EtCompact.ParInj

end

end

-- ===== S4.Def_RP_EtCompact_ParNec =====
section

/-!
# S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`

* `shortExact_endMod`, **`extClass_endMod`** (generic abelian): changing the ends of a short exact sequence by
  isomorphisms `a : X₁ ≅ B₁`, `b : X₃ ≅ B₃` changes its class by `mk₀ b⁻¹ ∘ - ∘ mk₀ a`;
* **`h1Equiv_resPush_mem`**: for `j : Spec A ⟶ P¹` open and `G` lisse on `Spec A`, the image of
  `e ∈ H¹(P¹, j_* G)` in `H¹_cont(π₁, G_η̄)` (via `resPush` and `h1Equiv`) is unramified at every boundary point:
  it lies in `H1par (fibRep G) ⊤ (s ↦ inertP1 K j s)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParNec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact

section Gen

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

omit [HasExt.{w} C] in
/-- Changing the ends of a short exact sequence by isomorphisms keeps it short exact. -/
theorem shortExact_endMod {S : ShortComplex C} (hS : S.ShortExact) {B₁ B₃ : C} (a : S.X₁ ≅ B₁)
    (b : S.X₃ ≅ B₃) : (ShortComplex.mk (a.inv ≫ S.f) (S.g ≫ b.hom) (by simp)).ShortExact :=
  ShortComplex.shortExact_of_iso (ShortComplex.isoMk a (Iso.refl _) b (by simp) (by simp)) hS

/-- **The class of an end-modified short exact sequence.** -/
theorem extClass_endMod {S : ShortComplex C} (hS : S.ShortExact) {B₁ B₃ : C} (a : S.X₁ ≅ B₁)
    (b : S.X₃ ≅ B₃) :
    ((Ext.mk₀ b.inv).comp hS.extClass (zero_add 1)).comp (Ext.mk₀ a.hom) (add_zero 1) =
      (shortExact_endMod hS a b).extClass := by
  have hn := hS.extClass_naturality (shortExact_endMod hS a b)
    { τ₁ := a.hom, τ₂ := 𝟙 _, τ₃ := b.hom, comm₁₂ := by simp, comm₂₃ := by simp }
  rw [Ext.comp_assoc_of_third_deg_zero, hn, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.ParNec

end

end

-- ===== S4.Def_RP_EtCompact_ParPush =====
section

/-!
# S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`

* `adj_tri`, `map_zero_of` (generic), `unitPush j : Λ_X ⟶ j_* Λ_U`, `cu j F : j^* j_* F ⟶ F`, `push_shortExact`;
* **`resPush_unitPush`**: `resPush` of `[Λ_X → j_* Λ_U] ∘ [j_* S]` is `[S]`.

(Split from `ParExt` on 2026-11-20: the kernel check of the combined file was over the per-file budget.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

section Gen

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- `F f ≫ F g = 0` from `f ≫ g = 0`. -/
theorem map_zero_of {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] {P Q T : C} {f : P ⟶ Q} {g : Q ⟶ T} (w : f ≫ g = 0) : F.map f ≫ F.map g = 0 :=
  (F.map_comp f g).symm.trans ((congrArg F.map w).trans (F.map_zero P T))

/-- The counit `j^* j_* F ⟶ F`, with its source written as `res (push F)`. -/
def cu (F : EtSh Λ U) : (res j Λ).obj ((push j Λ).obj F) ⟶ F := (resAdj j Λ).counit.app F

/-- `j_*` of a short exact sequence ending in `Λ_U` whose last map stays epi. -/
theorem push_shortExact {G E : EtSh Λ U} {f : G ⟶ E} {g : E ⟶ unitSh Λ U} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hg : Epi ((push j Λ).map g)) :
    (ShortComplex.mk ((push j Λ).map f) ((push j Λ).map g) (map_zero_of (push j Λ) w)).ShortExact :=
  ParSuf.map_shortExact_of_epi (resAdj j Λ) hS hg

end Gen

end RamanujanPetersson.EtCompact.ParExt

end

end

-- ===== S4.Def_RP_EtH2W_IPl =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form

For `A → B` injective with `g := Spec.map (A → B)` étale, `g (genPt B) = genPt A` (`gM_genPt`). The composite
`EE : Ω_A ≃+* Ω_B` of the identifications behind `conj` (`GenPt.sepE`), `GalTrE.sepE` and the point transport
`sepCongr` is `A`-linear (`EE_algebraMap`, from the `Over`-isomorphisms of geometric points and faithfulness of
`Spec`). `phi := galCongr ∘ galTrE g (genPt B) : Gal(genPt B) →* Gal(genPt A)` satisfies
`conj A (phi σ) = EE⁻¹ ∘ conj B σ ∘ EE` (`conj_phi`); it is injective (`phi_injective`), and every `ρ` whose
`EE`-conjugate fixes `B` is in its range (`exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IPl

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac

section Congr

universe u

end Congr

section Gen

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

theorem phi_injective : Function.Injective (phi A B hAB) := by
  intro σ σ' h
  apply conj_injective B
  intro x
  have := congrArg (fun τ => GenPt.conj A τ ((EE A B hAB).symm x)) h
  simp only [conj_phi, RingEquiv.apply_symm_apply] at this
  exact (EE A B hAB).symm.injective this

end Gen

end RamanujanPetersson.EtH2W.IPl

end

end

-- ===== S4.Def_RP_EtPi1Geo_ChB =====
section

/-!
# S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point

* `p1Chart_infPt`: the chart at `∞` is `chartA1'`; **`X_mem_p1Pt_infPt`**: `X ∈ p1Pt ∞` (else `p1Pt ∞` lies in
  `D(X) = range Spec(K[X] → K[X][1/X])`, and `chart_square` puts `∞` in the range of `chartA1`).
* `resA R x a`: the residue of `a : R` at a point `x` of `Spec R`; `resA_congr` (moving the point).
* **`trSep_resA`**: if `ψ : W ⟶ U'` hits `η` at `w`, a relation `a · b = b'` between residues read in `κ(w)` through
  `ψ ≫ j'` and `ψ ≫ i` holds for `trSep` (`subst`, `residueFieldMap_comp`, `sepO_algebraMap`).
* `sepE_symm_algebraMap`: `sepE⁻¹ (algebraMap A Ω a) = algebraMap (resA A η a)` at the generic point.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GenPt

section ChB

end ChB

section Res

end Res

section TS

variable {A0 A : Type} [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

omit [IsDomain A0] [IsDomain A] in
/-- **`trSep` read through a test point `w` of `ψ : W ⟶ U'` over `η`.** -/
theorem trSep_resA {W : Scheme.{0}} (ψ : W ⟶ U') (w : W) {η : U'} (hw : ψ w = η)
    {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0) (h1 : i η = x1)
    (a : A0) (b b' : A)
    (H : ((ψ ≫ j').residueFieldMap w).hom (resA A0 ((ψ ≫ j') w) a) *
        ((ψ ≫ i).residueFieldMap w).hom (resA A ((ψ ≫ i) w) b) =
      ((ψ ≫ i).residueFieldMap w).hom (resA A ((ψ ≫ i) w) b')) :
    trSep A0 A j' i η h0 h1 (algebraMap _ _ (resA A0 x0 a)) * algebraMap _ _ (resA A x1 b) =
      algebraMap _ _ (resA A x1 b') := by
  subst hw h0 h1
  rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp] at H
  have H0 : (ψ.residueFieldMap w).hom ((j'.residueFieldMap (ψ w)).hom (resA A0 (j' (ψ w)) a) *
      (i.residueFieldMap (ψ w)).hom (resA A (i (ψ w)) b)) =
      (ψ.residueFieldMap w).hom ((i.residueFieldMap (ψ w)).hom (resA A (i (ψ w)) b')) := by
    rw [map_mul]
    exact H
  have H' := (ψ.residueFieldMap w).hom.injective H0
  show (sepO i (ψ w)).symm (sepO j' (ψ w) (algebraMap _ _ (resA A0 (j' (ψ w)) a))) *
      algebraMap _ _ (resA A (i (ψ w)) b) = algebraMap _ _ (resA A (i (ψ w)) b')
  apply (sepO i (ψ w)).injective
  rw [map_mul, RingEquiv.apply_symm_apply, sepO_algebraMap, sepO_algebraMap, sepO_algebraMap, ← map_mul, H']

end TS

section SpE

end SpE

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_Loc1 =====
section

/-!
# S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift

`A` a normal noetherian finite type `k`-domain, `t` a closed point, `j : U ⟶ Spec A` an open immersion, `U ≠ ∅`.
For `0 → G → I → Q → 0` on `U` with `G` lisse and `s : Λ_U ⟶ Q`: if the generic stalk of `j_* I` has an
`II A t`-fixed vector `ŷ` over the generic germ of `s`, the germ of `s` at `t̄` lifts through `(j_* I)_t̄`.
* `stalk_pb_exists`: elements of the generic stalk of `j_*` of a pullback (stalks of `j_*` preserve pullbacks);
* `fixLift_pb`: the pullback `P = I ×_Q Λ_U` then has a fixed lift of `1`;
* **`exists_lift_of_gen`**, `exists_lift_of_gen'` (for `c : Λ_{Spec A} ⟶ j_* Q`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtH2W

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

variable {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- The generic `j_*`-germ of `1` is Galois fixed. -/
theorem galRep_unitPush_one (σ : Gal (GenBr.genPt A)) :
    galRep Λ ((push j Λ).obj (unitSh Λ U)) (GenBr.genPt A) σ
      ((((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ (GenBr.genPt A))) =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ (GenBr.genPt A)) := by
  have e := LinearMap.congr_fun (galRep_natural Λ (ParExt.unitPush (Λ := Λ) j) (GenBr.genPt A) σ)
    (oneStalk Λ (GenBr.genPt A))
  simp only [LinearMap.comp_apply, galRep_unitSh, LinearMap.id_apply] at e
  exact e.symm

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_PhiB =====
section

/-!
# S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart

* `cocOf`: for `f : M₁ ↪ M₂` equivariant and `y ∈ M₂` with `σy - y ∈ f(M₁)`, the cocycle `σ ↦ f⁻¹(σy - y)` on `Γ`
  (`cocOf_mem_Z1`: locally constant once `y` has an open stabiliser), `cocOf_sub`, `fixed_of_cob`;
* `stalk_push_inj/_exact/_surj`: the generic stalk of `j_*` of a short exact sequence on `U` is short exact;
* **`exists_phiB`**: on a chart `(A, t)`, for `Γ ⊇ II A t`, a map `Φ : Hom(Λ, j_* Q) → H¹(Γ, (j_* G)_η̄)` with
  `Φ c = Φ c' → (c - c')_t̄ (1)` lifts through `(j_* I)_t̄` (LOC1, `exists_lift_of_gen'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Topology

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Coc

end Coc

section Gen

variable {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y) (x : X)
  (hx : j u0 = x) {S : ShortComplex (EtSh Λ Y)} (hS : S.ShortExact)
include hx hS

theorem stalk_push_inj :
    Function.Injective (((geomPtAt x).stalkF Λ).map ((push j Λ).map S.f)).hom := by
  subst hx
  have h := (hS.map_of_exact ((geomPtAt u0).stalkF Λ)).mono_f
  have hi : Function.Injective (((geomPtAt u0).stalkF Λ).map S.f).hom := (ModuleCat.mono_iff_injective _).1 h
  intro a b hab
  apply (pushGenIso j u0 S.X₁).toLinearEquiv.injective
  apply hi
  have e1 := pushGenIso_natural_apply j u0 S.f a
  have e2 := pushGenIso_natural_apply j u0 S.f b
  change (((geomPtAt u0).stalkF Λ).map S.f).hom ((pushGenIso j u0 S.X₁).hom.hom a) =
    (((geomPtAt u0).stalkF Λ).map S.f).hom ((pushGenIso j u0 S.X₁).hom.hom b)
  rw [← e1, ← e2, hab]

theorem stalk_push_exact (y : stalk Λ ((push j Λ).obj S.X₂) x)
    (hy : (((geomPtAt x).stalkF Λ).map ((push j Λ).map S.g)).hom y = 0) :
    ∃ m, (((geomPtAt x).stalkF Λ).map ((push j Λ).map S.f)).hom m = y := by
  subst hx
  have h := (hS.map_of_exact ((geomPtAt u0).stalkF Λ)).exact
  rw [ShortComplex.moduleCat_exact_iff] at h
  obtain ⟨m, hm⟩ := h ((pushGenIso j u0 S.X₂).hom.hom y) (by
    change (((geomPtAt u0).stalkF Λ).map S.g).hom ((pushGenIso j u0 S.X₂).hom.hom y) = 0
    rw [← pushGenIso_natural_apply, hy, map_zero])
  refine ⟨(pushGenIso j u0 S.X₁).inv.hom m, (pushGenIso j u0 S.X₂).toLinearEquiv.injective ?_⟩
  change (pushGenIso j u0 S.X₂).hom.hom _ = (pushGenIso j u0 S.X₂).hom.hom y
  rw [pushGenIso_natural_apply]
  change (((geomPtAt u0).stalkF Λ).map S.f).hom m = _ at hm
  rw [← hm]
  congr 1
  exact congrArg (fun φ => ModuleCat.Hom.hom φ m) (pushGenIso j u0 S.X₁).inv_hom_id

theorem stalk_push_surj :
    Function.Surjective (((geomPtAt x).stalkF Λ).map ((push j Λ).map S.g)).hom := by
  subst hx
  have h := (hS.map_of_exact ((geomPtAt u0).stalkF Λ)).epi_g
  have hs : Function.Surjective (((geomPtAt u0).stalkF Λ).map S.g).hom := (ModuleCat.epi_iff_surjective _).1 h
  intro q
  obtain ⟨y, hy⟩ := hs ((pushGenIso j u0 S.X₃).hom.hom q)
  refine ⟨(pushGenIso j u0 S.X₂).inv.hom y, (pushGenIso j u0 S.X₃).toLinearEquiv.injective ?_⟩
  change (pushGenIso j u0 S.X₃).hom.hom _ = (pushGenIso j u0 S.X₃).hom.hom q
  rw [pushGenIso_natural_apply, ← hy]
  congr 1
  exact congrArg (fun φ => ModuleCat.Hom.hom φ y) (pushGenIso j u0 S.X₂).inv_hom_id

end Gen

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_KAr =====
section

/-!
# S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`

For the cone complex of `S4-PD` (`cx1 (c, b) = (c|_{Γ ⊓ I s} - d b_s)_s`, `H2K = Π_s Z¹(Γ ⊓ I s) / range cx1`):
* `bdB`: the coboundaries `Π_s B¹(Γ ⊓ I s)`; `H1K := Π_s Z¹(Γ ⊓ I s) / bdB` (local `H¹`'s);
* `resK : Z¹(Γ) → H1K`, with kernel the parabolic cocycles (`ker_resK`);
* **`card_H1K`**: `Nat.card H1K = Nat.card H2K * Nat.card (H¹ / H¹_par)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

/-- `b ↦ (d b_s)_s`. -/
def cobAll : (S → M) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
  LinearMap.pi fun s => cob ρ hρ (Γ ⊓ I s) ∘ₗ LinearMap.proj s

/-- `Π_s B¹(Γ ⊓ I s)`. -/
def bdB : Submodule k ((s : S) → Z1 ρ (Γ ⊓ I s)) := LinearMap.range (cobAll ρ Γ I hρ)

/-- `H¹_K := Π_s Z¹(Γ ⊓ I s) / Π_s B¹(Γ ⊓ I s)`. -/
abbrev H1K : Type := ((s : S) → Z1 ρ (Γ ⊓ I s)) ⧸ bdB ρ Γ I hρ

theorem cx1_eq (p : Z1 ρ Γ × (S → M)) :
    cx1 ρ Γ I hρ p = resAll ρ Γ I p.1 - cobAll ρ Γ I hρ p.2 := by
  funext s
  rfl

end

end RamanujanPetersson.EtH2C


end

-- ===== S4.Def_RP_EtH2W_PiB =====
section

/-!
# S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`

R27's `π₁`-form of W∞ is a sufficient hypothesis for `WInf` (ROUTE_DECISION_1202.md section 4, (f0)).

* `PiA.exists_fgal_of_open`: an open subgroup of a Krull Galois group, transported along a field isomorphism,
  contains the kernel of restriction to a finite Galois level;
* `PiA.exists_pow_trick`: a power of `σ` with the same `r`-image whose image in a finite quotient is a `p`-element;
* `PiA.exists_conj_mem_W`: finite-level transitivity, conjugating `p`-elements of inertia at `Q₁` into `W L Q₂`;
* `pp_over`, `exists_fgal_galRep` (`galRep G ∘ θ∞` factors through a finite level of `Ω_∞`);
* **`wInf_of_pi1`** (f0).
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace RamanujanPetersson.EtH2W.PiA

section Conj

end Conj

end RamanujanPetersson.EtH2W.PiA

namespace RamanujanPetersson.EtH2W

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

omit [IsAlgClosed k] in
/-- The chosen prime `PP` of the `∞`-chart lies over `t∞`. -/
theorem pp_over : OverInf k (GenPt.PP k[X] (tInf k)) := by
  ext a
  rw [← GenPt.PP_ker, RingHom.mem_ker, EtPi1Geo.chi_eq_zero_iff]

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2C_InfT =====
section

/-!
# S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`

* `continuous_of_intertwine`: a homomorphism of Krull Galois groups intertwined by an injective ring map
  `e (φ σ x) = σ (e x)` is continuous;
* **`psiInf`** `= genToPi1 ∘ θ∞ : Gal(η̄, ∞-chart) →* π₁(A¹)` and **`continuous_psiInf`**;
* **`isClosed_II`**: the stabiliser `II A t` of `PP A t` is closed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift Polynomial

section Gen

end Gen

section II

variable (A : Type) [CommRing A] [IsDomain A] (t : Spec (CommRingCat.of A))

/-- **`II A t` is closed** (each condition is constant on cosets of the open fixer of one element). -/
theorem isClosed_II : IsClosed (GenPt.II A t : Set (Gal (GenBr.genPt A))) := by
  have hII : (GenPt.II A t : Set (Gal (GenBr.genPt A))) =
      ⋂ b, {σ | galB (GenPt.conj A σ) b ∈ GenPt.PP A t ↔ b ∈ GenPt.PP A t} := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact GenPt.mem_II A t σ
  rw [hII]
  refine isClosed_iInter fun b => ?_
  let z := (GenPt.sepE A).symm (b : (GenPt.genS A).Ω)
  let H := (IntermediateField.adjoin (GenBr.genField A) ({z} : Set (SeparableClosure (GenBr.genField A)))).fixingSubgroup
  have : FiniteDimensional (GenBr.genField A)
      (IntermediateField.adjoin (GenBr.genField A) ({z} : Set (SeparableClosure (GenBr.genField A)))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have hO : IsOpen (H : Set (Gal (GenBr.genPt A))) := IntermediateField.fixingSubgroup_isOpen _
  have hfix : ∀ σ τ : Gal (GenBr.genPt A), τ ∈ H → galB (GenPt.conj A (σ * τ)) b = galB (GenPt.conj A σ) b := by
    intro σ τ hτ
    apply Subtype.ext
    rw [galB_coe, galB_coe, GenPt.conj_apply, GenPt.conj_apply, AlgEquiv.mul_apply]
    have hz : τ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ z
      (IntermediateField.mem_adjoin_simple_self _ z)
    exact congrArg (fun w => GenPt.sepE A (σ w)) hz
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨σ • (H : Set (Gal (GenBr.genPt A))), ?_, hO.smul σ, ⟨1, H.one_mem, by show σ * 1 = σ; exact mul_one σ⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  intro h
  apply hσ
  have h' : galB (GenPt.conj A (σ * τ)) b ∈ GenPt.PP A t ↔ b ∈ GenPt.PP A t := h
  rwa [hfix σ τ hτ] at h'

end II

section Psi

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- `ψ∞ = genToPi1 ∘ θ∞ : Gal(η̄, ∞-chart) →* π₁(A¹)`. -/
def psiInf : Gal (GenBr.genPt k[X]) →* Pi1 k[X] FK :=
  (GenBr.genToPi1 k[X] FK).comp (EtH2W.thInf k).toMonoidHom

end Psi

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TrQ =====
section

/-!
# S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate

`A` a domain, `Ω = Ω_A`, `B = integralClosure A Ω`.
* `stabQ A Q ≤ Gal(η̄)`: the stabiliser of a prime `Q` of `B` (`mem_stabQ`; `II_eq_stabQ`: `II A t = stabQ A (PP A t)`);
* `isClosed_stabQ`;
* `isInvariant_Ω`: `B^{Gal(Ω/κ₀)} = A` for `A` integrally closed;
* **`exists_conj`**: two primes of `B` over the same prime of `A` are conjugate (profinite transitivity);
* `conjE`: `π ↦ g π g⁻¹ : stabQ A Q ≃* stabQ A P` when `conjK g • Q = P`, with continuous inverse.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift

variable (A : Type) [CommRing A] [IsDomain A]

/-- The stabiliser of a prime `Q` of `integralClosure A Ω` in `Gal(η̄)`. -/
def stabQ (Q : Ideal (integralClosure A (GenPt.genS A).Ω)) : Subgroup (Gal (GenBr.genPt A)) :=
  (MulAction.stabilizer ((GenPt.genS A).Ω ≃ₐ[GenFrac.κ0 A] (GenPt.genS A).Ω) Q).comap
    (AbsWild.conjK A).toMonoidHom

theorem mem_stabQ_smul (Q : Ideal (integralClosure A (GenPt.genS A).Ω)) (π : Gal (GenBr.genPt A)) :
    π ∈ stabQ A Q ↔ AbsWild.conjK A π • Q = Q := Iff.rfl

variable {A}

variable (A) [IsIntegrallyClosed A]

/-- `(integralClosure A Ω)^{Gal(Ω/κ₀)} = A`. -/
theorem isInvariant_Ω : Algebra.IsInvariant A (integralClosure A (GenPt.genS A).Ω)
    ((GenPt.genS A).Ω ≃ₐ[GenFrac.κ0 A] (GenPt.genS A).Ω) := by
  refine ⟨fun b hb => ?_⟩
  have hfix : ∀ σ : (GenPt.genS A).Ω ≃ₐ[GenFrac.κ0 A] (GenPt.genS A).Ω,
      σ (b : (GenPt.genS A).Ω) = b := fun σ => congrArg Subtype.val (hb σ)
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := GenFrac.κ0 A) (K := (GenPt.genS A).Ω)
    (b : (GenPt.genS A).Ω)).2 hfix
  have hint : IsIntegral A c := by
    have hb' : IsIntegral A (b : (GenPt.genS A).Ω) := b.2
    rw [← hc] at hb'
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A (GenFrac.κ0 A) (GenPt.genS A).Ω)
      (algebraMap (GenFrac.κ0 A) (GenPt.genS A).Ω).injective).1 hb'
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨a, Subtype.ext ?_⟩
  show algebraMap A (GenPt.genS A).Ω a = b
  rw [IsScalarTower.algebraMap_apply A (GenFrac.κ0 A) (GenPt.genS A).Ω, ha]
  exact hc

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Stk =====
section

/-!
# S4-EtH2-C (FL a): a section of `R¹ j_* G` on `P¹` is determined by its germ at `∞`

`j = chartA1 k : A¹ ⟶ P¹`. The stalk of `R¹ j_* G = coker(j_* I → j_* (I/G))` vanishes on the range of `j`
(`isZero_stalk_R1_range`), so `b : Λ_{P¹} ⟶ R¹ j_* G` with zero stalk map at `∞` is zero (`R1_hom_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] {Λ : Type} [CommRing Λ]

theorem isZero_stalk_R1_range (G : EtSh Λ (A1 k)) (u : A1 k) :
    IsZero (((geomPtAt (chartA1 k u)).stalkF Λ).obj (LerayG.R1 (push (chartA1 k) Λ) G)) :=
  GPtIso.isZero_cokernel (s := geomPtAt (chartA1 k u)) (φ := LerayG.pushπ (push (chartA1 k) Λ) G)
    (h := ParSuf.epi_push_stalk_range (chartA1 k) (cokernel.π (Injective.ι G)) u inferInstance)

/-- **FL (a)**: `b ∈ Γ(P¹, R¹ j_* G)` with zero germ at `∞` is zero. -/
theorem R1_hom_eq_zero (G : EtSh Λ (A1 k)) (b : unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G)
    (hb : ((geomPtAt (P1.infPt k)).stalkF Λ).map b = 0) : b = 0 := by
  apply hom_ext_stalk
  intro x
  rw [Functor.map_zero]
  by_cases hx : x = P1.infPt k
  · subst hx
    exact hb
  · obtain ⟨u, rfl⟩ := (P1.mem_range_chartA1_iff k x).2 hx
    exact (isZero_stalk_R1_range k G u).eq_of_tgt _ _

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Tm =====
section

/-!
# S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic

Generic `Swan.LocData G L` (valuation `v`, uniformizer `ϖ`) with a field of constants `k → L` that approximates every
integral element mod `𝔭` (`hres`) and has nonnegative valuation (`hv0`):
* `uT σ = σ ϖ · ϖ⁻¹` (a unit), `tameC σ ∈ k` the constant with `v(uT σ - tameC σ) ≥ 1`;
* **`tameChar : G →* kˣ`** with **`ker_tameChar : ker = G_1`** (`G_1 = ramFn.lower 1`);
* **`isCyclic_quot_lower`**: `G ⧸ G_1` is cyclic (`[Finite G]`).
Group theory used by the inflation argument (phase T, INF):
* **`exists_pow_mul_mem`**: `D ⧸ W` cyclic, `χ : D ↠ ℤ/N` trivial on `W`, `χ d = 0` ⇒ `d = y ^ N * w`, `w ∈ W`;
* `cocycle_pow`: `c (y ^ n) = Σ_{i<n} ρ(y)^i (c y)`; `sum_range_mul_eq_zero`: geometric sums collapse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.AbsWild

section Gen

variable {G L k : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : Swan.LocData G L)
  [Field k] [Algebra k L]

variable (hres : ∀ x : L, 0 ≤ D.v x → ∃ c : k, 1 ≤ D.v (x - algebraMap k L c))

/-- The tame constant: `v(σ ϖ / ϖ - tameC σ) ≥ 1`. -/
def tameC (σ : G) : k := Classical.choose (hres (uT D σ) (v_unit_nonneg D σ))

theorem tameC_spec (σ : G) : 1 ≤ D.v (uT D σ - algebraMap k L (tameC D hres σ)) :=
  Classical.choose_spec (hres (uT D σ) (v_unit_nonneg D σ))

theorem tameC_ne_zero (σ : G) : tameC D hres σ ≠ 0 := by
  intro h0
  have h := tameC_spec D hres σ
  rw [h0, map_zero, sub_zero] at h
  have h2 : D.v (σ • D.ϖ) = D.v (uT D σ) + 1 := by rw [smul_ϖ_eq D σ, D.v.map_mul, D.v_ϖ]
  rw [D.v_smul, D.v_ϖ] at h2
  have h3 : (1 : WithTop ℤ) + 1 ≤ 1 :=
    calc (1 : WithTop ℤ) + 1 ≤ D.v (uT D σ) + 1 := add_le_add h le_rfl
      _ = 1 := h2.symm
  rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe] at h3
  omega

include hres

end Gen

section Grp

/-- `D ⧸ W` cyclic, `χ : D ↠ ℤ/N` trivial on `W`, `χ d = 0` ⇒ `d = y ^ N * w` with `w ∈ W`. -/
theorem exists_pow_mul_mem {D : Type*} [Group D] (W : Subgroup D) [W.Normal] [IsCyclic (D ⧸ W)]
    {N : ℕ} [NeZero N] (χ : D →* Multiplicative (ZMod N)) (hχ : Function.Surjective χ)
    (hW : W ≤ χ.ker) {d : D} (hd : χ d = 1) : ∃ y : D, ∃ w ∈ W, d = y ^ N * w := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := D ⧸ W)
  obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g
  have hdec : ∀ x : D, ∃ n : ℤ, ∃ w ∈ W, x = g0 ^ n * w := by
    intro x
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (QuotientGroup.mk x))
    refine ⟨n, (g0 ^ n)⁻¹ * x, ?_, (mul_inv_cancel_left _ _).symm⟩
    rw [← QuotientGroup.eq, QuotientGroup.mk_zpow]
    exact hn
  have hχdec : ∀ (n : ℤ) (w : D), w ∈ W → χ (g0 ^ n * w) = χ g0 ^ n := by
    intro n w hw
    rw [map_mul, map_zpow, hW hw, mul_one]
  have hgen : ∀ z : Multiplicative (ZMod N), z ∈ Subgroup.zpowers (χ g0) := by
    intro z
    obtain ⟨x, rfl⟩ := hχ z
    obtain ⟨n, w, hw, rfl⟩ := hdec x
    exact ⟨n, (hχdec n w hw).symm⟩
  have hord : orderOf (χ g0) = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  obtain ⟨n, w, hw, rfl⟩ := hdec d
  rw [hχdec n w hw] at hd
  have hdvd : (N : ℤ) ∣ n := by
    rw [← hord]
    exact orderOf_dvd_iff_zpow_eq_one.2 hd
  obtain ⟨j, rfl⟩ := hdvd
  exact ⟨g0 ^ j, w, hw, by rw [← zpow_natCast, ← zpow_mul, mul_comm j]⟩

/-- Inhomogeneous cocycles on powers: `c (y ^ n) = Σ_{i<n} ρ(y)^i (c y)`. -/
theorem cocycle_pow {R D M : Type*} [CommRing R] [Group D] [AddCommGroup M] [Module R M]
    (ρ : Representation R D M) (c : D → M) (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) (y : D) (n : ℕ) :
    c (y ^ n) = ∑ i ∈ Finset.range n, (ρ y ^ i) (c y) := by
  induction n with
  | zero =>
    have h := hc 1 1
    rw [mul_one, map_one, Module.End.one_apply] at h
    rw [pow_zero, Finset.sum_range_zero]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | succ n ih => rw [pow_succ, hc, ih, map_pow, Finset.sum_range_succ]

end Grp

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TmL =====
section

/-!
# S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic

At a finite Galois level `L` of the absolute picture (S4-AbsWild `locData k h0 hk L`), with the constants `k → A → L`:
* `hres_L`, `hv0_L`: residues are constants (from `res_QL`, `hk`) and constants have valuation `≥ 0`;
* **`isCyclic_inertia_quot`**: `inertia(Q_L) ⧸ G_1` is cyclic (tame character into `kˣ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.AbsWild RamanujanPetersson.Swan IsDedekindDomain

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω)

include h0 hk

theorem hv0_L : ∀ c : k, 0 ≤ (locData k h0 hk L).v (((algebraMap A L).comp (algebraMap k A)) c) := by
  intro c
  rw [locData_v]
  exact adicAdd_algebraMap_nonneg (QLh h0 L) (algebraMap A (integralClosure A L) (algebraMap k A c))

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtPi1Geo_BS =====
section

/-!
# S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`

For `F = 𝔽_q(T)` the residue field of `R_∞` at `∞` is `𝔽_q` (`exists_sub_mem_span_piInf`), so every `r ∈ R_∞` has
the constant residue `a ∈ 𝔽_q` at every boundary prime (`hres_inf`); `exists_pi1geo_smul` (S4-CP4a) then makes any
two boundary primes `π₁^geo`-conjugate: **`bdryS_subsingleton`**, and with `nonempty_bdryS` the boundary type
`BdryS` of `bdryInf` is a singleton.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial Places CurveCoh CP4a
open scoped Pointwise

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime]
  [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

/-- `x - b, x - c ∈ Q ⟹ c - b ∈ Q`, stated over the generic pro-chart so that the concrete `𝔽_q(T)` instances
unify first-order (`Ideal.sub_mem` there needs a `Ring` instance path that does not unify at instance transparency). -/
theorem proChart_sub_mem_of {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
    [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)] (Q : Ideal (proChart A K R0))
    {x b c : proChart A K R0} (h2 : x - b ∈ Q) (h : x - c ∈ Q) : c - b ∈ Q := by
  have := Q.sub_mem h2 h
  rwa [sub_sub_sub_cancel_left] at this

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_ChC =====
section

/-!
# S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`

`psiInf K : Spec K[X][1/X] ⟶ pullback (p1Chart ∞) chartA1` (from `chart_square`) hits `genEta` at the generic
point (`psiInf_w`); reading residues there (`psi_res_fst`, `psi_res_snd`) and `trSep_resA` give
**`iotaP1_inf_mul`**: `α(a) β(b) = β(b')` in `K[X][1/X]` ⇒ `ι(a) · b = b'` in `κ(η_{K[T]})`; hence
**`iotaP1_inf_X`** (`ι(X) · T = 1`), **`iotaP1_inf_C`** (`ι(c) = c`) and their `fracIso` forms
**`fracIso_symm_iotaP1_X`** (`ι(X) = 1/T` in `FK`) and **`fracIso_symm_iotaP1_C`**.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenTr

theorem resA_specMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (y : Spec (CommRingCat.of S))
    (a : R) :
    ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap y).hom (resA R (Spec.map (CommRingCat.ofHom φ) y) a) =
      resA S y (φ a) :=
  congrArg (fun f => f.hom a) (GalTrE.algebraMap_residueFieldIso_inv_residueFieldMap (CommRingCat.ofHom φ) y)

section ChC

variable (K : Type) [Field K]

instance isDomain_Lx : IsDomain (Lx K) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

theorem algebraMap_Lx_injective : Function.Injective (algebraMap (Polynomial K) (Lx K)) :=
  IsLocalization.injective (Lx K) (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

end ChC

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_InfC1 =====
section

/-!
# S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`

`∞`-chart, `Q := PP k[X] t∞`, finite Galois levels `L` of `Ω / κ0`:
* `fL L = rst_L ∘ conjK` and `fL_mem_inertia` (`II` lands in the inertia group of `Q_L`);
* `phiL L : II →* inertia(Q_L)`, `KL L := ker(II → inertia(Q_L) ⧸ G_1)`, **`isCyclic_KL`** (`II ⧸ KL L` cyclic),
  `mem_KL_iff`, **`KL_mono`** (`L₁ ≤ L₂ → KL L₂ ≤ KL L₁`);
* `pw_le_II`, `exists_pw_of_mem_W` (wild decomposition) and **`exists_level`** (open `V` contains `ker fL` for some `L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

/-- The finite Galois levels of `Ω / κ0` on the `∞`-chart. -/
abbrev FL := FiniteGaloisIntermediateField (GenFrac.κ0 k[X]) (GenPt.genS k[X]).Ω

/-- `h0` for `Q = PP k[X] t∞`. -/
theorem h0I : (GenPt.PP k[X] (tInf k)).comap
    (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) ≠ ⊥ :=
  AbsWild.h0_of_over (isClosed_tInf k) (pp_over k)

/-- `hk` for `Q = PP k[X] t∞`. -/
theorem hkI : ∀ a : k[X], ∃ c : k, a - algebraMap k k[X] c ∈ (GenPt.PP k[X] (tInf k)).comap
    (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) :=
  AbsWild.hk_of_over k (isClosed_tInf k) (pp_over k)

end RamanujanPetersson.EtH2C

end

end


