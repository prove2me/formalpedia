-- Prove2me | Definitions.hex_72.hex_32.Def_RPLib_FX_EtH2C_008
-- name    : RPLib_FX_EtH2C_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:03:37.171763+00:00
-- url     : https://prove2.me/theorems/72326f87-c4f9-54a0-b079-3cad4a88b101
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 008
-- statement:
--   File 008 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1_Ufd`: S4-EtPi1, O4: valuations at prime elements of a UFD, and `N`-th powers
--   * `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
--   * `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
--   * `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
--   * `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
--   * `S4.Def_RP_EtH2C_TrG`: S4-EtH2-C FL (e), generic part: transporting degree-1 classes
--   * `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
--   * `S4.Def_RP_EtPi1Geo_Den`: S4-EtPi1Geo, part (2): clearing denominators at `∞`
--   * `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtH2C_ExtC`: S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`
--   * `S4.Def_RP_EtH2C_ImA`: S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count
--   * `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
--   * `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
--   * `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
--   * `S4.Def_RP_EtLin_Gen`: S4-EtLin, Gen: generic Λ-linearity (adjoints, homology, right derived functors, Ext upgrade lemmas)
--   * `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
--   * `S4.Def_RP_EtLin_Fun`: S4-EtLin, Fun: the named functors on étale sheaves are `Λ`-linear
--   * `S4.Def_RP_EtH2C_ImC`: S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`
--   * `S4.Def_RP_EtH2C_LerC`: S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`
--   * `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
--   * `S4.Def_RP_EtH2C_HcLes`: S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps
--   * `S4.Def_RP_EtH2C_HcF`: S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse
--   * `S4.Def_RP_EtLin_GenB`: S4-EtLin, GenB: generic scalar compatibility of the comparison composites
--   * `S4.Def_RP_EtPBC_C3_Tr`: S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2
--   * `S4.Def_RP_EtH2C_Qt`: S4-EtH2-C (S, part 4): the canonical quotient `q_G : G ↠ N_G` onto the constant coinvariants
--   * `S4.Def_RP_EtH2C_Up`: S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_63.hex_e5.Def_RPLib_FX_EtH2C_005
import Definitions.hex_7f.hex_f5.Def_RPLib_FX_EtH2C_006

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 008

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1_Ufd`: S4-EtPi1, O4: valuations at prime elements of a UFD, and `N`-th powers
* `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
* `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
* `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
* `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
* `S4.Def_RP_EtH2C_TrG`: S4-EtH2-C FL (e), generic part: transporting degree-1 classes
* `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
* `S4.Def_RP_EtPi1Geo_Den`: S4-EtPi1Geo, part (2): clearing denominators at `∞`
* `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtH2C_ExtC`: S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`
* `S4.Def_RP_EtH2C_ImA`: S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count
* `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
* `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
* `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
* `S4.Def_RP_EtLin_Gen`: S4-EtLin, Gen: generic Λ-linearity (adjoints, homology, right derived functors, Ext upgrade lemmas)
* `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
* `S4.Def_RP_EtLin_Fun`: S4-EtLin, Fun: the named functors on étale sheaves are `Λ`-linear
* `S4.Def_RP_EtH2C_ImC`: S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`
* `S4.Def_RP_EtH2C_LerC`: S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`
* `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
* `S4.Def_RP_EtH2C_HcLes`: S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps
* `S4.Def_RP_EtH2C_HcF`: S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse
* `S4.Def_RP_EtLin_GenB`: S4-EtLin, GenB: generic scalar compatibility of the comparison composites
* `S4.Def_RP_EtPBC_C3_Tr`: S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2
* `S4.Def_RP_EtH2C_Qt`: S4-EtH2-C (S, part 4): the canonical quotient `q_G : G ↠ N_G` onto the constant coinvariants
* `S4.Def_RP_EtH2C_Up`: S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`
-/

set_option autoImplicit false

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

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **`N`-th powers up to units in the fraction field of a UFD.** -/
theorem exists_eq_unit_mul_pow {a : K} (ha : a ≠ 0) {N : ℕ}
    (h : ∀ π : R, Prime π →
      (N : ℤ) ∣ (multiplicity π (IsFractionRing.den R a : R) : ℤ) - multiplicity π (IsFractionRing.num R a)) :
    ∃ u : Rˣ, ∃ b : K, a = algebraMap R K u * b ^ N := by
  have hrel := IsFractionRing.num_den_reduced R a
  have hsplit : ∀ π : R, Prime π → N ∣ multiplicity π (IsFractionRing.num R a) ∧
      N ∣ multiplicity π (IsFractionRing.den R a : R) := by
    intro π hπ
    have h1 := h π hπ
    by_cases hn : π ∣ IsFractionRing.num R a
    · have hd : ¬ π ∣ (IsFractionRing.den R a : R) := fun hd => hπ.not_isUnit (hrel hn hd)
      rw [multiplicity_eq_zero.2 hd, Nat.cast_zero, zero_sub, Int.dvd_neg] at h1
      exact ⟨Int.natCast_dvd_natCast.1 h1, by rw [multiplicity_eq_zero.2 hd]; exact dvd_zero N⟩
    · rw [multiplicity_eq_zero.2 hn, Nat.cast_zero, sub_zero] at h1
      exact ⟨by rw [multiplicity_eq_zero.2 hn]; exact dvd_zero N, Int.natCast_dvd_natCast.1 h1⟩
  obtain ⟨d1, u1, hu1⟩ := exists_associated_pow_of_dvd_multiplicity (num_ne_zero K ha)
    (fun π hπ => (hsplit π hπ).1)
  obtain ⟨d2, u2, hu2⟩ := exists_associated_pow_of_dvd_multiplicity (den_ne_zero K a)
    (fun π hπ => (hsplit π hπ).2)
  refine ⟨u1 * u2⁻¹, algebraMap R K d1 / algebraMap R K d2, ?_⟩
  conv_lhs => rw [← IsFractionRing.mk'_num_den' R a, ← hu1, ← hu2]
  have hinv : algebraMap R K ((u2⁻¹ : Rˣ) : R) = (algebraMap R K (u2 : R))⁻¹ :=
    map_units_inv (algebraMap R K : R →* K) u2
  rw [Units.val_mul, map_mul, map_mul, map_mul, map_pow, map_pow, div_pow, hinv]
  ring

end Pow

section DVR

end DVR

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_AbsWild_PEl =====
section

/-!
# S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`

* `mem_lower_one_of_pow_eq_one` (generic `Swan.LocData G L` with `CharP L p`): if `σ ^ (p ^ a) = 1` then
  `σ ∈ G_1`. Proof: `σ ϖ = u ϖ` with `v u ≥ 0`; `σ` acts trivially on integral elements mod `𝔭` (`res`), so
  `v(σ^n ϖ - u^n ϖ) ≥ 2`; at `n = p^a` this gives `v((1 - u)^(p^a)) ≥ 1`, so `v(1 - u) ≥ 1` and
  `v(σ ϖ - ϖ) ≥ 2`.
* `mem_W_of_pow`: `σ ∈ inertia Q_L`, `σ ^ (p ^ a) = 1` ⇒ `σ ∈ W L Q`;
  `exists_pow_eq_one_of_mem_W`: every `τ ∈ W L Q` has `τ ^ (p ^ b) = 1` (`|W L Q|` is a power of `p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section GenPEl

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : Swan.LocData G L)

theorem v_pow_smul_sub_unit (σ : G) : ∀ n : ℕ,
    1 + 1 ≤ D.v (σ ^ n • D.ϖ - (σ • D.ϖ * D.ϖ⁻¹) ^ n * D.ϖ)
  | 0 => by simp
  | n + 1 => by
    have ih := v_pow_smul_sub_unit σ n
    have hu0 : 0 ≤ D.v (σ • D.ϖ * D.ϖ⁻¹) := v_unit_nonneg D σ
    set u := σ • D.ϖ * D.ϖ⁻¹ with hu
    have huϖ : σ • D.ϖ = u * D.ϖ := by rw [hu, inv_mul_cancel_right₀ D.ϖ_ne_zero]
    have e : σ ^ (n + 1) • D.ϖ - u ^ (n + 1) * D.ϖ =
        (σ ^ n • u) * (σ ^ n • D.ϖ - u ^ n * D.ϖ) + (σ ^ n • u - u) * (u ^ n * D.ϖ) := by
      rw [pow_succ, mul_smul, huϖ, smul_mul']; ring
    rw [e]
    refine D.v.map_le_add ?_ ?_
    · rw [D.v.map_mul, D.v_smul]
      calc (1 + 1 : WithTop ℤ) = 0 + (1 + 1) := (zero_add _).symm
        _ ≤ _ := add_le_add hu0 ih
    · rw [D.v.map_mul, D.v.map_mul, D.v.map_pow, D.v_ϖ]
      calc (1 + 1 : WithTop ℤ) = 1 + (0 + 1) := by rw [zero_add]
        _ ≤ _ := add_le_add (one_le_v_smul_sub D (σ ^ n) hu0) (add_le_add (nsmul_nonneg hu0 n) le_rfl)

end GenPEl

section Spec

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω) {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Elements of `W L Q` are `p`-elements.** -/
theorem exists_pow_eq_one_of_mem_W {τ : L ≃ₐ[K] L} (hτ : τ ∈ W k h0 hk L) : ∃ b : ℕ, τ ^ (p ^ b) = 1 := by
  obtain ⟨b, hb⟩ := card_W_eq_pow k h0 hk L (p := p)
  refine ⟨b, ?_⟩
  have h1 : (⟨τ, hτ⟩ : W k h0 hk L) ^ Nat.card (W k h0 hk L) = 1 := pow_card_eq_one'
  rw [hb] at h1
  simpa using congrArg Subtype.val h1

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Tow =====
section

/-!
# S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)

Here `Ω / K` is Galois (later `Ω = SeparableClosure K`).

* `fixH h12 ⊆ Gal(L2/K)`: the elements fixing `L1`; `mem_L1_of_fixH`: its fixed points in `L2` lie in `L1`
  (infinite Galois theory of `Ω / K`, `InfiniteGalois.fixedField_fixingSubgroup`);
* `exists_fixH_stab`: `fixH` acts transitively on the primes of `S_L2` over `Q_L1`
  (`Algebra.IsInvariant.exists_smul_of_under_eq` over the fixed subalgebra), in elementwise form;
* `exists_rst_inertia`: every `τ` in the inertia group of `Q_L1` is `rst L1 σ` with `rst L2 σ` in the inertia
  group of `Q_L2` (decomposition group = inertia group, `mem_inertia_of_forall`);
* **`exists_rst_W`**: every `τ ∈ W L1` is `rst L1 σ` with `rst L2 σ ∈ W L2` (the `p`-part of a lift, `PEl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section Tow

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

variable {Q : Ideal (integralClosure A Ω)} [Q.IsPrime]

include h12 in
/-- **Transitivity of `Gal(L2/L1)` on the primes of `S_L2` over `Q_L1`** (elementwise form): if `g1⁻¹`
preserves `Q_L2` on `fixH`-fixed elements, some `h ∈ fixH` makes `h * g1` stabilise `Q_L2`. -/
theorem exists_fixH_stab {g1 : L2 ≃ₐ[K] L2}
    (hg1 : ∀ x : integralClosure A L2, (∀ g ∈ fixH (L1 := L1) (L2 := L2), g • x = x) →
      (g1⁻¹ • x ∈ QL Q L2 ↔ x ∈ QL Q L2)) :
    ∃ h ∈ fixH (L1 := L1) (L2 := L2), ∀ x : integralClosure A L2, (h * g1) • x ∈ QL Q L2 ↔ x ∈ QL Q L2 := by
  obtain ⟨g, hg⟩ := exists_smul_of_fixed (G := fixH (L1 := L1) (L2 := L2)) (QL Q L2) (g1 • QL Q L2)
    fun b hb => by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      exact (hg1 b fun g hg => hb ⟨g, hg⟩).symm
  refine ⟨(g : L2 ≃ₐ[K] L2)⁻¹, (fixH (L1 := L1) (L2 := L2)).inv_mem g.2, fun x => ?_⟩
  have hy : g1 • x ∈ g1 • QL Q L2 ↔ g1 • x ∈ g • QL Q L2 := Iff.of_eq (congrArg (fun I => g1 • x ∈ I) hg)
  have h1 : g1 • x ∈ g1 • QL Q L2 ↔ x ∈ QL Q L2 := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  have h2 : g1 • x ∈ g • QL Q L2 ↔ g⁻¹ • (g1 • x) ∈ QL Q L2 := Ideal.mem_pointwise_smul_iff_inv_smul_mem
  rw [mul_smul]
  exact (h1.symm.trans (hy.trans h2)).symm

end Tow

end RamanujanPetersson.AbsWild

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

variable {Λ : Type} [CommRing Λ] {G : Type} [Group G]
  {M₁ M₂ : Type} [AddCommGroup M₁] [Module Λ M₁] [AddCommGroup M₂] [Module Λ M₂]
  (ρ₁ : Representation Λ G M₁) (ρ₂ : Representation Λ G M₂) (Γ : Subgroup G)
  (f : M₁ →ₗ[Λ] M₂) (hf : Function.Injective f)

theorem f_cocOf (y : M₂) (hy : ∀ σ : Γ, ρ₂ σ y - y ∈ LinearMap.range f) (σ : Γ) :
    f (cocOf ρ₂ Γ f hf y hy σ) = ρ₂ σ y - y := by
  have := congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply ⟨_, hy σ⟩)
  rwa [LinearEquiv.ofInjective_apply] at this

end Coc

section Gen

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

/-- `Z¹(Γ) → H1K`. -/
def resK : Z1 ρ Γ →ₗ[k] H1K ρ Γ I hρ := (bdB ρ Γ I hρ).mkQ ∘ₗ resAll ρ Γ I

end

end RamanujanPetersson.EtH2C


end

-- ===== S4.Def_RP_EtH2C_TrG =====
section

/-!
# S4-EtH2-C FL (e), generic part: transporting degree-1 classes

* `exists_inj_H1`: a cocycle transport `c ↦ c'` with `c' ∘ φ = T ∘ c` (`T` a linear equivalence intertwining `ρ₁`
  and `ρ₂ ∘ φ`) gives an injective map `H¹(Γ₁, M₁) → H¹(Γ₂, M₂)`;
* `exists_z1_of_equiv`: such a transport along a group isomorphism `e : Γ₁ ≃* Γ₂` with continuous inverse;
* `exists_inj_H1K`: `H¹(Γ ⊓ I s₀, M) ↪ H¹_K` when the boundary index type is `{s₀}`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

section Tr

end Tr

section K

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

/-- With one boundary point `s₀`, `H¹(Γ ⊓ I s₀, M)` injects into `H¹_K`. -/
theorem exists_inj_H1K (s₀ : S) (hS : ∀ s, s = s₀) :
    ∃ F : H1 ρ (Γ ⊓ I s₀) → H1K ρ Γ I hρ, Function.Injective F := by
  have hle : ∀ s, Γ ⊓ I s ≤ Γ ⊓ I s₀ := fun s => le_of_eq (by rw [hS s])
  let R : Z1 ρ (Γ ⊓ I s₀) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
    LinearMap.pi fun s => res ρ (Γ ⊓ I s₀) (hle s)
  have hs : Function.Surjective (H1.mk ρ (Γ ⊓ I s₀)) := Submodule.mkQ_surjective _
  refine ⟨fun x => Submodule.Quotient.mk (R (Function.surjInv hs x)), fun x y hxy => ?_⟩
  rw [← Function.surjInv_eq hs x, ← Function.surjInv_eq hs y]
  set a := Function.surjInv hs x
  set b := Function.surjInv hs y
  have hd := (Submodule.Quotient.eq _).1 hxy
  rw [← map_sub] at hd
  obtain ⟨m, hm⟩ := hd
  apply (Submodule.Quotient.eq _).2
  show ((a - b : Z1 ρ (Γ ⊓ I s₀)) : (Γ ⊓ I s₀ : Subgroup G) → M) ∈ B1 ρ (Γ ⊓ I s₀)
  refine (mem_B1 _ _ _).2 ⟨(a - b).2, m s₀, fun σ => ?_⟩
  have h1 := congrArg (fun f : ((s : S) → Z1 ρ (Γ ⊓ I s)) => ((f s₀ : Z1 ρ (Γ ⊓ I s₀)) :
    (Γ ⊓ I s₀ : Subgroup G) → M) σ) hm
  simp only [cobAll, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, cob_apply, R,
    res_apply] at h1
  simpa using h1.symm

end K

end RamanujanPetersson.EtH2C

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

end II

section Psi

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

theorem psiInf_apply (σ : Gal (GenBr.genPt k[X])) :
    psiInf k FK σ = GenBr.genToPi1 k[X] FK (EtH2W.thInf k σ) := rfl

end Psi

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtPi1Geo_Den =====
section

/-!
# S4-EtPi1Geo, part (2): clearing denominators at `∞`

* `exists_isIntegralElem_mul` (generic): if every `a : A` has a denominator `s ∈ M` over `φ : R →+* A`
  (`φ s * a ∈ φ(R)`), then every `y` integral over `A` has `s ∈ M` with `φ s * y` integral over `R`.
* `exists_den_Oinf`: every `z ∈ O_∞ ⊂ 𝔽_q(T)` is `n(1/T) / s(1/T)` with `s(0) ≠ 0` (`evI` = evaluation at `1/T`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial

section Den

variable {R A L : Type} [CommRing R] [CommRing A] [CommRing L] [Algebra A L] (φ : R →+* A) (M : Submonoid R)
  (hsurj : ∀ a : A, ∃ s ∈ M, ∃ x : R, φ s * a = φ x)

variable [IsDomain A]

include hsurj in
/-- **Clearing denominators** in an integral equation. -/
theorem exists_isIntegralElem_mul (hφ : Function.Injective φ) (h0 : (0 : R) ∉ M) (y : L) (hy : IsIntegral A y) :
    ∃ s ∈ M, ((algebraMap A L).comp φ).IsIntegralElem (algebraMap A L (φ s) * y) := by
  classical
  obtain ⟨p, hp, hpy⟩ := hy
  obtain ⟨s, hs, h⟩ := exists_common_den φ M hsurj (Finset.image p.coeff (Finset.range (p.natDegree + 1)))
  have hc : ∀ i, ∃ x : R, φ s * p.coeff i = φ x := by
    intro i
    by_cases hi : i ≤ p.natDegree
    · exact h _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩)
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), mul_zero, map_zero]⟩
  have hl : C (φ s) * p ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    obtain ⟨x, hx⟩ := hc i
    exact ⟨x, by rw [coeff_C_mul, hx]⟩
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 hl
  have hs0 : φ s ≠ 0 := fun e => h0 (hφ (e.trans (map_zero φ).symm) ▸ hs)
  have hlc : P.leadingCoeff = s := by
    apply hφ
    rw [← leadingCoeff_map_of_injective hφ, hP, leadingCoeff_mul, leadingCoeff_C, hp.leadingCoeff, mul_one]
  letI : Algebra R L := ((algebraMap A L).comp φ).toAlgebra
  have hP0 : aeval y P = 0 := by
    rw [aeval_def, show algebraMap R L = (algebraMap A L).comp φ from rfl, ← eval₂_map, hP, eval₂_mul, hpy,
      mul_zero]
  have := isIntegral_leadingCoeff_smul P y hP0
  rw [hlc, Algebra.smul_def] at this
  exact ⟨s, hs, this⟩

end Den

section Oinf

end Oinf

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Ev =====
section

/-!
# S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`

`phiR : 𝔽_q[u] → R_∞`, `u ↦ 1/T`, is injective and every element of `R_∞` has a denominator `s(1/T)` with
`s(0) ≠ 0` (`M0`); so (**`exists_den_mul`**) every `b` of the pro-chart `proChart R_fin 𝔽_q(T) R_∞` has
`s ∈ M0` with `s(1/T) · b` integral over `𝔽_q[u]`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial Places CurveCoh

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)]

theorem coe_algebraMap_phiR (s : Fq[X]) :
    ((algebraMap (Rinf Fq (RatFunc Fq)) (maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (phiR Fq s) :
      maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) : AlgebraicClosure (RatFunc Fq)) =
      algebraMap (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) (evI Fq s) := by
  rw [← coe_phiR]
  rfl

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_InstA1 =====
section

/-!
# S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`

`k` algebraically closed and algebraic over the finite field `𝔽_q`, `FK = Frac k[X]` (any `IsFractionRing`).
The algebras `𝔽_q[X] → k[X]`, `𝔽_q[X] → FK`, `𝔽_q(X) → FK`, `k → FK` are local (`algPK`, `algPF`, `algRF`,
`algKF`); the field hypotheses of `cmp` are `hgen_A1`, `hcl_A1`, `isAlgebraic_A1`, `hq_A1`; the ring one
`isIntegral_A1`. Exports **`cmpA1`**, **`iotaA1`** (a ring isomorphism), **`cmpA1_apply`**, and the
restriction lemmas **`iotaA1_algebraMap`**, **`iotaA1_C`** (`k` goes to the constants through `kA1`),
**`iotaA1_X`** (`X ↦ X`), `kA1_surj` (every constant of `𝔽_q(X)‾` is `kA1 c`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

section A1

variable (Fq k FK : Type) [Field Fq] [Field k] [Algebra Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- `FK = 𝔽_q(X)(k)`. -/
theorem mem_adjoin_A1 (y : FK) : letI := algRF Fq k FK; letI := algKF k FK
    y ∈ adjoin (RatFunc Fq) (Set.range (algebraMap k FK)) := by
  letI := algRF Fq k FK; letI := algKF k FK
  have hX : algebraMap k[X] FK X ∈ adjoin (RatFunc Fq) (Set.range (algebraMap k FK)) := by
    rw [← algRF_X Fq k FK]
    exact IntermediateField.algebraMap_mem _ _
  have hpoly : ∀ f : k[X], algebraMap k[X] FK f ∈ adjoin (RatFunc Fq) (Set.range (algebraMap k FK)) := by
    intro f
    rw [f.as_sum_range_C_mul_X_pow, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul, map_pow]
    exact mul_mem (subset_adjoin _ _ ⟨f.coeff i, rfl⟩) (pow_mem hX _)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) y
  exact div_mem (hpoly a) (hpoly b)

variable (p : ℕ) [Fact p.Prime] [Finite Fq] [CharP Fq p]

omit [Fact p.Prime] in
theorem hgen_A1 [Algebra.IsAlgebraic Fq k] : letI := algRF Fq k FK
    ∀ c : FK, c ∈ adjoin (RatFunc Fq) {x : FK | IsConst p x} := by
  letI := algRF Fq k FK; letI := algKF k FK
  exact hgen_of p (RatFunc Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_A1 Fq k FK)

include p in
theorem isAlgebraic_A1 [Algebra.IsAlgebraic Fq k] : letI := algRF Fq k FK
    Algebra.IsAlgebraic (RatFunc Fq) FK := by
  letI := algRF Fq k FK; letI := algKF k FK
  exact isAlgebraic_of p (RatFunc Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_A1 Fq k FK)

end A1

section CmpA1

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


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

section ChC

variable (K : Type) [Field K]

theorem specMap_genPt : Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) (GenBr.genPt (Lx K)) =
    GenBr.genPt (Polynomial K) :=
  PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ (algebraMap_Lx_injective K))

end ChC

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh Places

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

omit [IsAlgClosed k] in
theorem bd_eq_inf (b : Bd (chartA1 k)) : b.1 = P1.infPt k := by
  by_contra h
  exact b.2 ((P1.mem_range_chartA1_iff k b.1).2 h)

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_H2KTr =====
section

/-!
# S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups

* `z1Pull`: pull back locally constant cocycles along a continuous hom of subgroups compatible with the actions;
* for `φ : G' →* G`, `e : Γ' ≃ₜ* Γ` with `e g = φ g`, and inertia families on the same index set with
  `g ∈ I' s ↔ φ g ∈ I s` on `Γ'`: `iotS`, `kapS` (`Γ ⊓ I s ⇄ Γ' ⊓ I' s`), `piTr` and
  **`h2KTr : H2K (ρ ∘ φ) Γ' I' ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx RamanujanPetersson.EtPi1Geo

section Pull

end Pull

section Tr

variable {k : Type} [CommRing k] {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : G' →* G)
  {Γ : Subgroup G} {Γ' : Subgroup G'} (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g)
  {S : Type} (I : S → Subgroup G) (I' : S → Subgroup G')
  (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s)

/-- The inverse transported degree-1 term. -/
def trQ (p : Z1 ρ Γ × (S → M)) : Z1 (ρ.comp φ) Γ' × (S → M) :=
  (⟨fun g => (p.1 : Γ → M) (e g), (ambTr_mem_Z1 ρ φ e he _).1 (by
    show (fun g => (p.1 : Γ → M) (e (e.symm g))) ∈ Z1 ρ Γ
    have h : (fun g => (p.1 : Γ → M) (e (e.symm g))) = (p.1 : Γ → M) :=
      funext fun g => congrArg (p.1 : Γ → M) (e.apply_symm_apply g)
    rw [h]
    exact p.1.2)⟩, p.2)

end Tr

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin3 =====
section

/-!
# S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite

* `h1KFun : H1K → Π_s H¹(Γ ⊓ I s)` is injective (`h1KFun_injective`), so `H1K` is finite when `S` and the local
  `H¹` are (`finite_H1K_of`);
* `h1Pull`: along a continuous surjective compatible `f : A₁ →* A₂`, `H¹(A₂) ↪ H¹(A₁)` (`finite_H1_of_pull`);
* **`finite_H1K_A1`**: for `ρ` of `π₁(A¹)` with open kernel on a finite `M` (`Λ` killed by `l ^ m`, `l ≠ p`),
  `H1K ρ ⊤ (I∞)` is finite (pull back to `II` along `ψ∞`, `finite_H1II`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx Polynomial

section Gen

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

theorem h1mk_eq_of_mem (a b : (s : S) → Z1 ρ (Γ ⊓ I s)) (hab : a - b ∈ bdB ρ Γ I hρ) (s : S) :
    H1.mk ρ (Γ ⊓ I s) (a s) = H1.mk ρ (Γ ⊓ I s) (b s) := by
  obtain ⟨m, hm⟩ := hab
  have h1 : a s - b s = cob ρ hρ (Γ ⊓ I s) (m s) := by
    rw [← Pi.sub_apply, ← hm]
    rfl
  show Submodule.Quotient.mk (a s) = Submodule.Quotient.mk (b s)
  rw [Submodule.Quotient.eq, h1, Submodule.mem_comap, mem_B1]
  exact ⟨(cob ρ hρ (Γ ⊓ I s) (m s)).2, m s, fun _ => rfl⟩

theorem mem_of_h1mk_eq (a b : (s : S) → Z1 ρ (Γ ⊓ I s))
    (h : ∀ s, H1.mk ρ (Γ ⊓ I s) (a s) = H1.mk ρ (Γ ⊓ I s) (b s)) : a - b ∈ bdB ρ Γ I hρ := by
  have h' : ∀ s, ∃ m : M, ∀ g : (Γ ⊓ I s : Subgroup G),
      (((a - b) s : Z1 ρ (Γ ⊓ I s)) : _ → M) g = ρ g m - m := by
    intro s
    have hs := h s
    change Submodule.Quotient.mk (a s) = Submodule.Quotient.mk (b s) at hs
    rw [Submodule.Quotient.eq, Submodule.mem_comap, mem_B1] at hs
    exact hs.2
  choose m hm using h'
  exact LinearMap.mem_range.2 ⟨m, _root_.funext fun s => Subtype.ext (_root_.funext fun g => (hm s g).symm)⟩

/-- `H1K → Π_s H¹(Γ ⊓ I s)`, `[(z_s)_s] ↦ ([z_s])_s` (a plain map). -/
def h1KFun (q : H1K ρ Γ I hρ) : (s : S) → H1 ρ (Γ ⊓ I s) :=
  Quotient.liftOn' q (fun a s => H1.mk ρ (Γ ⊓ I s) (a s))
    (fun a b hab => _root_.funext (h1mk_eq_of_mem ρ Γ I hρ a b
      ((Submodule.Quotient.eq (bdB ρ Γ I hρ)).1 (Quotient.sound hab))))

end Gen

section Pull

end Pull

section A1

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ExtC =====
section

/-!
# S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`

`j : U ⟶ X` an open immersion, `G` an etale sheaf on `U`, `I = Injective.under G`, `Q = I/G`,
`0 → j_* G → j_* I → J → 0` (`presA`, `J = im(j_* I → j_* Q)`).
* `flatU j a : Λ_U ⟶ F` for `a : Λ_X ⟶ j_* F` (restriction, `Λ_U ≅ j^* Λ_X`, counit);
* **`resPush_deltaA`**: `resPush (δ_A y) = δ_U (flatU (y ≫ ι_J))` for `y : Λ_X ⟶ J`
  (`Ext.mapExactFunctor_extClass`, `extClass_naturality` along the counit map `j^*(presA) ⟶ injPres G`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- The counit map from the restricted `presA` to the injective presentation of `G`. -/
def presAMap (G : EtSh Λ U) :
    (LerayG.presA (push j Λ) G).map (res j Λ) ⟶ injPres G where
  τ₁ := (resAdj j Λ).counit.app G
  τ₂ := (resAdj j Λ).counit.app (Injective.under G)
  τ₃ := (res j Λ).map (Abelian.image.ι (LerayG.pushπ (push j Λ) G)) ≫
    (resAdj j Λ).counit.app (LerayG.Qt G)
  comm₁₂ := ((resAdj j Λ).counit.naturality (Injective.ι G)).symm
  comm₂₃ := by
    change _ = (res j Λ).map (Abelian.factorThruImage _) ≫ (res j Λ).map (Abelian.image.ι _) ≫ _
    rw [← Category.assoc, ← Functor.map_comp, Abelian.image.fac]
    exact ((resAdj j Λ).counit.naturality (cokernel.π (Injective.ι G))).symm

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImA =====
section

/-!
# S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count

`j : U ⟶ X` an open immersion, `G` an etale sheaf on `U`, `I = Injective.under G`, `Q = I/G`.
* `card_range_eq_quot`: a generic counting lemma for abelian groups (all the quotient algebra happens here, so the
  kernel never unfolds the `Ext` group structure);
* `flatU` is a bijection `Γ(X, j_* F) ≃ Γ(U, F)`;
* `dUf G a := δ_U (flatU a) ∈ Ext¹(Λ_U, G)`, additive (`dUf_add`). `EtH2C_ImB`: onto, kernel; `EtH2C_ImC`:
  `card_im_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- `dUf G a := δ_U (flatU a) = flatU a ∘ extClass(injPres G)`: `Γ(X, j_* Q) → Ext¹(Λ_U, G)`. -/
def dUf (G : EtSh Λ U) (a : unitSh Λ X ⟶ (push j Λ).obj (LerayG.Qt G)) : Ext (unitSh Λ U) G 1 :=
  (Ext.mk₀ (flatU j a)).comp (injPres_shortExact G).extClass (zero_add 1)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_EpiC =====
section

/-!
# S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi

`epi_toConst`: for `F` lisse on `Spec A` and `φ : F ⟶ N_X` (constant, `N` finite) with `φ_η̄` onto, `φ` is an
epimorphism (`F ≅ F_V` and `N_X ≅ F_{triv}` over one Galois cover, `FV_full`, `epi_FVMap_of_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

/-- Constant sheaves have trivial Galois action. -/
theorem galRep_const {Λ : Type} [CommRing Λ] {X : Scheme.{0}} (M : ModuleCat.{0} Λ) (x : X) (σ : Gal x) :
    galRep Λ (constSh Λ X M) x σ = LinearMap.id :=
  galRep_eq_id_of_triv (𝟙 X) (constSh Λ X M) x M (pullConst Λ (𝟙 X) M) (geomPtAt x).pt
    (Category.comp_id _) σ (galSpec_comp x σ)

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

/-- The constant sheaf `N` is `F_{triv}` over any cover in `unramSet`. The stalk isomorphisms are taken
opaquely (`Nonempty`), so the kernel never unfolds the stalk colimits under them. -/
theorem nonempty_const_iso_FV (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
    (N : ModuleCat.{0} Λ) [Module.Finite Λ N] :
    Nonempty (constSh Λ (Spec (CommRingCat.of A)) N ≅
      FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G N)) := by
  obtain ⟨e1⟩ : Nonempty (stalk Λ (constSh Λ (Spec (CommRingCat.of A)) N) (genPt A) ≅ ModuleCat.of Λ N) :=
    ⟨constStalkIso Λ (geomPtAt (genPt A)) N⟩
  obtain ⟨e2⟩ : Nonempty (stalk Λ (FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G N))
      (genPt A) ≅ ModuleCat.of Λ N) :=
    ⟨stalkFVAt Λ _ (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)⟩
  exact EssSurj.nonempty_iso_of_stalk A (isLisse_constSh N) (isLisse_FV Λ _) (e1 ≪≫ e2.symm)
    (fun σ v => by
      rw [Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        galRep_const, LinearMap.id_apply, galRep_FV_trivN])

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_H2KCj =====
section

/-!
# S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family

* For `γ : S → Γ` and families with `g ∈ J s ↔ γ_s⁻¹ g γ_s ∈ I s` on `Γ`: `cnjS` (`Γ ⊓ J s → Γ ⊓ I s`),
  `z1Cnj` (`c ↦ (h ↦ ρ γ_s (c (γ_s⁻¹ h γ_s)))`), `cnjP` (`(c, b) ↦ (c, ρ γ_s b_s - c γ_s)`), `piCnj_cx1` and
  **`h2KCnj : H2K ρ Γ I →ₗ H2K ρ Γ J`**, **`h2KCnj_bijective`**.
* For `σ : S' ≃ S`: **`h2KRe : H2K ρ Γ (I ∘ σ) ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

section Cnj

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}

/-- `Γ ⊓ J s → Γ ⊓ I s`, `h ↦ γ_s⁻¹ h γ_s`. -/
def cnjS (γ : S → Γ) (I J : S → Subgroup G)
    (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s) (s : S) :
    (Γ ⊓ J s : Subgroup G) →* (Γ ⊓ I s : Subgroup G) where
  toFun h := ⟨(((γ s)⁻¹ * ⟨h, (Subgroup.mem_inf.1 h.2).1⟩ * γ s : Γ) : G),
    Subgroup.mem_inf.2 ⟨Subtype.prop _, (hJ s _).1 (Subgroup.mem_inf.1 h.2).2⟩⟩
  map_one' := Subtype.ext (by
    show (((γ s)⁻¹ * 1 * γ s : Γ) : G) = 1
    rw [mul_one, inv_mul_cancel]
    rfl)
  map_mul' a b := Subtype.ext (by
    show (((γ s)⁻¹ * (⟨a, (Subgroup.mem_inf.1 a.2).1⟩ * ⟨b, (Subgroup.mem_inf.1 b.2).1⟩) * γ s : Γ) : G) =
      (((γ s)⁻¹ * ⟨a, (Subgroup.mem_inf.1 a.2).1⟩ * γ s : Γ) : G) *
        (((γ s)⁻¹ * ⟨b, (Subgroup.mem_inf.1 b.2).1⟩ * γ s : Γ) : G)
    rw [← Subgroup.coe_mul]
    congr 1
    group)

variable (γ : S → Γ) (I J : S → Subgroup G)
  (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s)

theorem coe_cnjS (s : S) (h : (Γ ⊓ J s : Subgroup G)) :
    ((cnjS Γ γ I J hJ s h : (Γ ⊓ I s : Subgroup G)) : G) =
      (((γ s)⁻¹ * ⟨h, (Subgroup.mem_inf.1 h.2).1⟩ * γ s : Γ) : G) := rfl

/-- Conjugation on the degree-1 term. -/
def cnjP (p : Z1 ρ Γ × (S → M)) : Z1 ρ Γ × (S → M) :=
  (p.1, fun s => ρ (γ s) (p.2 s) - (p.1 : Γ → M) (γ s))

end Cnj

section Re

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S S' : Type}
  (σ : S' ≃ S) (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

theorem cx1_re (p : Z1 ρ Γ × (S' → M)) : cx1 ρ Γ (fun s' => I (σ s')) hρ p =
    (reE ρ Γ σ I).symm (cx1 ρ Γ I hρ (p.1, fun s => p.2 (σ.symm s))) := by
  funext s'
  refine Subtype.ext (funext fun g => ?_)
  rw [reE_symm_apply, cx1_apply, cx1_apply]
  simp only [Equiv.symm_apply_apply]

theorem cx1_re' (p : Z1 ρ Γ × (S → M)) : (reE ρ Γ σ I).symm (cx1 ρ Γ I hρ p) =
    cx1 ρ Γ (fun s' => I (σ s')) hρ (p.1, fun s' => p.2 (σ s')) := by
  funext s'
  refine Subtype.ext (funext fun g => ?_)
  rw [reE_symm_apply, cx1_apply, cx1_apply]

end Re

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Io1 =====
section

/-!
# S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`

`HcFun Λ` packages a `Λ`-linear functor `T` on `Λ`-modules (`map_id`, `map_comp`, `map_add`, `map_smul`) that is
onto along onto maps (`surj`) and exact in the middle at `ker g ↪ M ↠ N` (`exact`); the instance used is
`H²_c(A¹, -)` on constant sheaves (`Def_RP_EtH2C_HcFn`). For `t ∈ T(Λ)`, `iota t M m := T(1 ↦ m) t` is
`Λ`-linear and natural. If `t = tr⁻¹ 1` for `tr : T(Λ) ≃ₗ[Λ] Λ`, then `ι` is bijective on `Λ^ι` and, by
right exactness, on every finite `M` over a finite `Λ`: **`iotaEquiv`** `M ≃ₗ[Λ] T(M)` (Eilenberg-Watts).
Abstract on purpose: no sheaf cohomology types here, so the kernel checks stay cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

/-- A `Λ`-linear functor on `Λ`-modules, onto along onto maps and exact at `ker g ↪ M ↠ N`. -/
structure HcFun (Λ : Type) [CommRing Λ] where
  /-- the value on objects -/
  obj : ModuleCat.{0} Λ → Type
  [acg : ∀ M, AddCommGroup (obj M)]
  [mod : ∀ M, Module Λ (obj M)]
  /-- the value on maps -/
  map : ∀ {M N : ModuleCat.{0} Λ}, (M ⟶ N) → obj M →ₗ[Λ] obj N
  map_id : ∀ (M : ModuleCat.{0} Λ) (x : obj M), map (𝟙 M) x = x
  map_comp : ∀ {M N P : ModuleCat.{0} Λ} (f : M ⟶ N) (g : N ⟶ P) (x : obj M), map (f ≫ g) x = map g (map f x)
  map_add : ∀ {M N : ModuleCat.{0} Λ} (f g : M ⟶ N) (x : obj M), map (f + g) x = map f x + map g x
  map_smul : ∀ {M N : ModuleCat.{0} Λ} (r : Λ) (f : M ⟶ N) (x : obj M), map (r • f) x = r • map f x
  surj : ∀ {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (g : M →ₗ[Λ] N),
    Function.Surjective g → Function.Surjective (map (ModuleCat.ofHom g))
  exact : ∀ {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (g : M →ₗ[Λ] N),
    Function.Surjective g → ∀ y : obj (ModuleCat.of Λ M), map (ModuleCat.ofHom g) y = 0 →
      ∃ z : obj (ModuleCat.of Λ (LinearMap.ker g)), map (ModuleCat.ofHom (LinearMap.ker g).subtype) z = y

attribute [instance] HcFun.acg HcFun.mod

namespace HcFun

variable {Λ : Type} [CommRing Λ] (T : HcFun Λ)

theorem map_zero' {M N : ModuleCat.{0} Λ} (x : T.obj M) : T.map (0 : M ⟶ N) x = 0 := by
  have h := T.map_add (0 : M ⟶ N) 0 x
  rw [add_zero] at h
  simpa using h

theorem map_sum {ι : Type} (s : Finset ι) {M N : ModuleCat.{0} Λ} (f : ι → (M ⟶ N)) (x : T.obj M) :
    T.map (∑ i ∈ s, f i) x = ∑ i ∈ s, T.map (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero']
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add, ih]

/-- **`ι_M(m) = T(1 ↦ m) t`.** -/
def iota (t : T.obj (ModuleCat.of Λ Λ)) (M : ModuleCat.{0} Λ) (m : M) : T.obj M :=
  T.map (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)) t

variable (t : T.obj (ModuleCat.of Λ Λ))

section Free

variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem sum_prj_sng : ∑ i, prj (Λ := Λ) ι i ≫ sng ι i = 𝟙 (ModuleCat.of Λ (ι → Λ)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
  simp [Pi.single_apply]

end Free

end HcFun

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtLin_Gen =====
section

/-!
# S4-EtLin, Gen: generic Λ-linearity (adjoints, homology, right derived functors, Ext upgrade lemmas)

* `leftAdjoint_linear` / `rightAdjoint_linear`: an adjoint of a linear functor is linear;
* `homologyMap_smul'`, instance `homologyFunctor_linear'` (`HomologicalComplex.homologyFunctor` is linear);
* instance **`rightDerived_linear`**: `R^n F` is `R`-linear for a linear additive `F`;
* **upgrade lemmas** `ext_map_smul`, `ext_map_smul_nat`, `ext_toMod_smul`, `mod_toExt_smul`: an additive map out
  of `Ext A N n` (or out of `S.obj N` for a linear `S : C ⥤ ModuleCat R`) that is natural in `N` is `R`-linear
  (`Ext.smul_eq_comp_mk₀`); `extLinearMap`, `extLinearEquiv` package them.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

universe w w' v u v' u'

section Adj

variable {R : Type*} [Semiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]

/-- **A left adjoint of a linear functor is linear.** -/
theorem leftAdjoint_linear {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) [G.Linear R] : L.Linear R := by
  rw [Functor.linear_iff]
  intro X r
  apply (adj.homEquiv X (L.obj X)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality, Functor.map_smul,
    CategoryTheory.Functor.map_id]
  simp

end Adj

section Homology

end Homology

section RDer

end RDer

section ExtUp

end ExtUp

section ExtMod

end ExtMod

section ExtPack

end ExtPack

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtLin_ExtL =====
section

/-!
# S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps

Generic (any `Λ`-linear abelian category, `HasExt` implicit): `extIsoLeftL`, `extIsoRightL`, `extAdjMap_smul`,
`extAdjEquivL` (for `L ⊣ R` with `R` linear). Étale: `HmapL`, `HisoL`. Each `…L` has `…L_apply` (`rfl`) to the
additive original.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe w v u v' u'

section Gen

variable {Λ : Type*} [Ring Λ] {C : Type u} [Category.{v} C] [Abelian C] [Linear Λ C] {hC : HasExt.{w} C}

variable (Λ) in
/-- `extIsoLeft` is `Λ`-linear. -/
def extIsoLeftL {A A' : C} (e : A ≅ A') (B : C) (n : ℕ) : Ext A' B n ≃ₗ[Λ] Ext A B n :=
  (extIsoLeft e B n).toLinearEquiv (fun r x => Ext.comp_smul _ x (zero_add n) r)

theorem extIsoLeftL_apply {A A' : C} (e : A ≅ A') (B : C) (n : ℕ) (x : Ext A' B n) :
    extIsoLeftL Λ e B n x = extIsoLeft e B n x :=
  rfl

variable (Λ) in
/-- `extIsoRight` is `Λ`-linear. -/
def extIsoRightL (A : C) {B B' : C} (e : B ≅ B') (n : ℕ) : Ext A B n ≃ₗ[Λ] Ext A B' n :=
  (extIsoRight A e n).toLinearEquiv (fun r x => Ext.smul_comp x _ (add_zero n) r)

theorem extIsoRightL_apply (A : C) {B B' : C} (e : B ≅ B') (n : ℕ) (x : Ext A B n) :
    extIsoRightL Λ A e n x = extIsoRight A e n x :=
  rfl

end Gen

section Adj

variable {Λ : Type*} [Ring Λ] {C : Type u} [Category.{v} C] [Abelian C] [Linear Λ C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear Λ D] {hC : HasExt.{w} C} {hD : HasExt.{w} D}
  {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [G.Linear Λ]

theorem extAdjMap_smul (A : C) (B : D) (n : ℕ) (r : Λ) (e : Ext (L.obj A) B n) :
    extAdjMap adj A B n (r • e) = r • extAdjMap adj A B n e := by
  rw [extAdjMap_apply, extAdjMap_apply, Functor.mapExactFunctor_smul, Ext.comp_smul]

variable (Λ) in
/-- **`Ext (L A) B n ≃ₗ[Λ] Ext A (G B) n`** for `L ⊣ G` with `G` exact and linear. -/
def extAdjEquivL [EnoughInjectives D] [L.PreservesMonomorphisms] (A : C) (B : D) (n : ℕ) :
    Ext (L.obj A) B n ≃ₗ[Λ] Ext A (G.obj B) n :=
  (extAdjEquiv adj A B n).toLinearEquiv (fun r e => extAdjMap_smul adj A B n r e)

theorem extAdjEquivL_apply [EnoughInjectives D] [L.PreservesMonomorphisms] (A : C) (B : D) (n : ℕ)
    (e : Ext (L.obj A) B n) : extAdjEquivL Λ adj A B n e = extAdjEquiv adj A B n e :=
  rfl

end Adj

section Et

end Et

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtLin_Fun =====
section

/-!
# S4-EtLin, Fun: the named functors on étale sheaves are `Λ`-linear

`Functor.Linear Λ` for `push`, `res` (pushforwards along continuous functors), `pull`, `lsh` (left adjoints),
the stalk functors `stalkF`, `quotFunctor`, `cutWVFunctor`, `cutFunctor`, `Cpt.ext` and `Cpt.Rshriek`
(`R^n` of a linear functor, `EtLin.rightDerived_linear`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe w v u v' u' v'' u''

section Site

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (G : C ⥤ D)
  {A : Type u''} [Category.{v''} A] [Preadditive A] {R : Type*} [Semiring R] [Linear R A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsContinuous J K]

/-- **Pushforward of sheaves along a continuous functor is linear.** -/
instance sheafPushforwardContinuous_linear : (G.sheafPushforwardContinuous A J K).Linear R where
  map_smul _ _ := rfl

end Site

variable {Λ : Type u} [CommRing Λ]

instance push_linear {X Y : Scheme.{u}} (f : X ⟶ Y) : (push f Λ).Linear Λ :=
  sheafPushforwardContinuous_linear _ _ _

instance res_linear {U X : Scheme.{u}} (g : U ⟶ X) [Etale g] : (res g Λ).Linear Λ :=
  sheafPushforwardContinuous_linear _ _ _

instance pull_linear {X Y : Scheme.{u}} (f : X ⟶ Y) : (pull f Λ).Linear Λ :=
  leftAdjoint_linear (pullAdj f Λ)

instance lsh_linear {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] : (lsh j Λ).Linear Λ :=
  leftAdjoint_linear (lshAdj j Λ)

/-- **Stalk functors are linear.** -/
instance stalkF_linear {X : Scheme.{u}} (s : GeomPt X) : (s.stalkF Λ).Linear Λ := by
  rw [Functor.linear_iff]
  intro F r
  change s.point.presheafFiber.map (r • 𝟙 F.obj) = r • 𝟙 _
  refine s.point.presheafFiber_hom_ext (fun U x => ?_)
  simp only [GrothendieckTopology.Point.toPresheafFiber_naturality, NatTrans.app_smul, NatTrans.id_app,
    Linear.smul_comp, Category.id_comp]
  exact ((Linear.comp_smul _ _ _ _ r (𝟙 _)).trans (congrArg (fun g => r • g) (Category.comp_id _))).symm

instance ext_linear {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) : (c.ext Λ).Linear Λ := inferInstance

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtH2C_ImC =====
section

/-!
# S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`

* `rP` = `resPush` on `Ext`; `dUf ∘ ι = rP ∘ δ_X` (`dUf_iota`, from `resPush_deltaA`); `δ_X` is onto (`deltaX_surj`);
* **`card_im_eq`**: `|range(Γ(X, j_* Q) → Γ(X, R¹))| = |Ext¹(Λ_U, G) / range rP|` (generic `card_range_eq_quot`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem deltaX_surj (G : EtSh Λ U) (e : Ext (unitSh Λ X) ((push j Λ).obj G) 1) :
    ∃ y : unitSh Λ X ⟶ Abelian.image (LerayG.pushπ (push j Λ) G),
      (Ext.mk₀ y).comp (LerayG.presA_shortExact (resAdj j Λ) G).extClass (zero_add 1) = e := by
  have hS := LerayG.presA_shortExact (resAdj j Λ) G
  have : Injective (LerayG.presA (push j Λ) G).X₂ :=
    LerayG.injective_push (resAdj j Λ) (Injective.under G)
  obtain ⟨x₃, hx⟩ := Ext.covariant_sequence_exact₁ (hS := hS) (x₁ := e)
    (hx₁ := Ext.eq_zero_of_injective _) (hn₀ := zero_add 1)
  obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₃
  exact ⟨y, hx⟩

theorem rightComp_eq_zero_iff (G : EtSh Λ U) (s : unitSh Λ X ⟶ (push j Λ).obj (LerayG.Qt G)) :
    Preadditive.rightComp (unitSh Λ X) (cokernel.π (LerayG.pushπ (push j Λ) G)) s = 0 ↔
      ∃ y, Preadditive.rightComp (unitSh Λ X) (Abelian.image.ι (LerayG.pushπ (push j Λ) G)) y = s := by
  have hS := LerayG.presB_shortExact (push j Λ) G
  have := hS.mono_f
  constructor
  · intro h
    exact ⟨hS.exact.lift s h, hS.exact.lift_f s h⟩
  · rintro ⟨y, rfl⟩
    show (y ≫ Abelian.image.ι _) ≫ cokernel.π _ = 0
    rw [Category.assoc, show Abelian.image.ι (LerayG.pushπ (push j Λ) G) ≫
      cokernel.π (LerayG.pushπ (push j Λ) G) = 0 from (LerayG.presB (push j Λ) G).zero, comp_zero]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_LerC =====
section

/-!
# S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`), from the proof of `LerayG.H_push_two_eq_zero_of`:
* `delta2 adj N : Hom(A, R¹R N) →+ Ext²(A, R N)` (the two boundary maps), `delta2_comp_pi` (it kills sections that
  lift to `R (I/N)`), **`delta2_surjective`** when `Ext²(B, N) = 0`;
* **`card_ext_two_le`**: `Nat.card Ext²(A, R N) ≤ Nat.card (Hom(A, R¹R N) ⧸ im Hom(A, R (I/N)))` (finite quotient).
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
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.PreservesZeroMorphisms]
  [L.PreservesMonomorphisms] {A : C} {B : D} (eAB : L.obj A ≅ B) [HasExt.{w} C] [HasExt.{w} D]

/-- The Leray boundary `δ : Hom(A, R¹R N) → Ext²(A, R N)`. -/
def delta2 (N : D) : (A ⟶ R1 R N) →+ Ext.{w} A (R.obj N) 2 where
  toFun y := ((Ext.mk₀ y).comp (presB_shortExact R N).extClass (zero_add 1)).comp
    (presA_shortExact adj N).extClass (show 1 + 1 = 2 from rfl)
  map_zero' := by rw [Ext.mk₀_zero, Ext.zero_comp, Ext.zero_comp]
  map_add' y y' := by rw [Ext.mk₀_add, Ext.add_comp, Ext.add_comp]

theorem delta2_apply (N : D) (y : A ⟶ R1 R N) : delta2.{w} adj N y = ((Ext.mk₀ y).comp
    (presB_shortExact R N).extClass (zero_add 1)).comp (presA_shortExact adj N).extClass
    (show 1 + 1 = 2 from rfl) := rfl

end LerayG

end RamanujanPetersson.EtCompact

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcFn =====
section

/-!
# S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves

* `CohFun Λ C`: a `Λ`-linear functor `C → Mod_Λ` (on objects `obj`, on maps `map`) that is right exact on short
  exact sequences (`surj`, `exact`). Example: `H^n_c` with `H^{n+1}_c = 0` (`Def_RP_EtH2C_HcCo`).
* `CohFun.toHcFun T Φ`: `T ∘ Φ : Mod_Λ → Mod_Λ` is an `HcFun` for an exact `Λ`-linear `Φ`.
* The constant-sheaf functor is `Λ`-linear and exact; `cS k Λ` on `A¹_k`.
All proofs are abstract (no `H_c` types), which keeps kernel checking cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLin

universe u v w

/-- A right exact `Λ`-linear "cohomology" functor `C → Mod_Λ`, unbundled. -/
structure CohFun (Λ : Type) [CommRing Λ] (C : Type w) [Category.{v} C] [Abelian C] [Linear Λ C] where
  /-- the value on objects -/
  obj : C → Type
  [acg : ∀ F, AddCommGroup (obj F)]
  [mod : ∀ F, Module Λ (obj F)]
  /-- the value on maps -/
  map : ∀ {F G : C}, (F ⟶ G) → obj F →ₗ[Λ] obj G
  map_id : ∀ (F : C) (x : obj F), map (𝟙 F) x = x
  map_comp : ∀ {F G H : C} (a : F ⟶ G) (b : G ⟶ H) (x : obj F), map (a ≫ b) x = map b (map a x)
  map_add : ∀ {F G : C} (a b : F ⟶ G) (x : obj F), map (a + b) x = map a x + map b x
  map_smul : ∀ {F G : C} (r : Λ) (a : F ⟶ G) (x : obj F), map (r • a) x = r • map a x
  surj : ∀ {S : ShortComplex C}, S.ShortExact → Function.Surjective (map S.g)
  exact : ∀ {S : ShortComplex C}, S.ShortExact → ∀ y : obj S.X₂, map S.g y = 0 → ∃ x : obj S.X₁, map S.f x = y

attribute [instance] CohFun.acg CohFun.mod

namespace CohFun

end CohFun

section Gen

variable (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]

instance sections_linear :
    ((sheafSections X.smallEtaleTopology (ModuleCat.{u} Λ)).obj (Opposite.op (⊤_ X.Etale))).Linear Λ where
  map_smul _ _ := rfl

instance constantSheaf_linear : (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).Linear Λ :=
  leftAdjoint_linear (constantSheafAdj _ _ (terminalIsTerminal (C := X.Etale)))

instance constantSheaf_preservesFiniteLimits :
    PreservesFiniteLimits (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const _ ⋙ presheafToSheaf _ _))

end Gen

section A1

variable (k : Type) [Field k] (Λ : Type) [CommRing Λ]

/-- The constant-sheaf functor on `A¹_k`. -/
abbrev cS : ModuleCat.{0} Λ ⥤ EtSh Λ (A1 k) := constantSheaf (A1 k).smallEtaleTopology (ModuleCat.{0} Λ)

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcLes =====
section

/-!
# S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps

For `S` short exact: `hcMapU_exact₂` (`H^n_c(S.X₁) → H^n_c(S.X₂) → H^n_c(S.X₃)` is exact) and
`hcMapU_surjective` (`H^n_c(S.X₂) → H^n_c(S.X₃)` is onto when `H^{n+1}_c(S.X₁) = 0`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- The short complex `S` conjugated by `cut univ ≅ id`. -/
abbrev cutSC (S : ShortComplex (EtSh Λ X)) : ShortComplex (EtSh Λ X) :=
  ShortComplex.mk ((cutUnivIso S.X₁).hom ≫ S.f ≫ (cutUnivIso S.X₂).inv)
    ((cutUnivIso S.X₂).hom ≫ S.g ≫ (cutUnivIso S.X₃).inv) (by simp)

theorem cutSC_shortExact {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) :
    ((cutSC S).map (c.ext Λ)).ShortExact := by
  have e : S ≅ cutSC S := ShortComplex.isoMk (cutUnivIso S.X₁).symm (cutUnivIso S.X₂).symm
    (cutUnivIso S.X₃).symm (by simp) (by simp)
  exact (ShortComplex.shortExact_of_iso e hS).map_of_exact (c.ext Λ)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcF =====
section

/-!
# S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse

`Γ(P¹, R¹ j_* G)` is finite (`card_R1_le` + `exists_inj_K`), `δ : Γ(P¹, R¹ j_* G) ↠ H²(P¹, j_* G)` is onto
(`delta2_surjective`, `H²(A¹, G) = 0`), and `H²_c(A¹, G) ≃ H²(P¹, j_* G)` (`P1.hcPushEquiv`). **`finite_hc2`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] [Finite Λ]

omit [Fintype Fq] [DecidableEq (RatFunc Fq)] [IsAlgClosed k] [Algebra.IsAlgebraic Fq k] in
include p Fq in
/-- `(l : k) ≠ 0` for a prime `l ≠ p = char k`. -/
theorem cast_l_ne_zero {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) : (l : k) ≠ 0 := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  intro h
  rw [CharP.cast_eq_zero_iff k p] at h
  exact hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).1 h).symm

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtLin_GenB =====
section

/-!
# S4-EtLin, GenB: generic scalar compatibility of the comparison composites

Proved once over abstract categories, with the `HasExt` instances as implicit binders (so that a concrete
instantiation carries exactly the instance terms of its expected type; kernel cost, see
`scratch/kb/kernel_tax_raw_hasext.md`):
* `adjIso_smul` (`extAdjEquiv.symm ≫ extIsoLeft`, the shape of `closedH`), `lerayIso_smul`
  (`lerayRowEquiv ≫ extIsoLeft`, the shape of `lerayPushEquiv`), `edgeIso_smul` (`edgeEquiv ≫ extIsoLeft`, the
  shape of `acyclicPushEquiv`), `postcomp_smul`;
* `AddEquiv.trans_smul'`, `AddEquiv.symm_smul'`: scalar compatibility passes to composites and inverses.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtCompact

universe w v u v' u'

section Mod

variable {R : Type*} [Ring R] {M N P : Type*} {_ : AddCommGroup M} {_ : AddCommGroup N} {_ : AddCommGroup P}
  {_ : Module R M} {_ : Module R N} {_ : Module R P}

theorem trans_smul' (e : M ≃+ N) (f : N ≃+ P) (he : ∀ (r : R) (x : M), e (r • x) = r • e x)
    (hf : ∀ (r : R) (y : N), f (r • y) = r • f y) (r : R) (x : M) : (e.trans f) (r • x) = r • (e.trans f) x := by
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, he, hf]

theorem symm_smul' (e : M ≃+ N) (he : ∀ (r : R) (x : M), e (r • x) = r • e x) (r : R) (y : N) :
    e.symm (r • y) = r • e.symm y := by
  apply e.injective
  rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end Mod

section Gen

variable {R : Type*} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] {hC : HasExt.{w} C}

theorem extIsoLeft_smul {A A' : C} (e : A ≅ A') (B : C) (n : ℕ) (r : R) (x : Ext A' B n) :
    extIsoLeft e B n (r • x) = r • extIsoLeft e B n x :=
  Ext.comp_smul _ x (zero_add n) r

end Gen

section Adj

variable {R : Type*} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear R D] {hC : HasExt.{w} C} {hD : HasExt.{w} D}
  {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [G.Linear R] [EnoughInjectives D] [L.PreservesMonomorphisms]

/-- The composite `extAdjEquiv.symm ≫ extIsoLeft` (the shape of `closedH`) commutes with scalars. -/
theorem adjIso_smul (A : C) {A' : D} (e : A' ≅ L.obj A) (B : D) (n : ℕ) (r : R) (x : Ext A (G.obj B) n) :
    ((extAdjEquiv adj A B n).symm.trans (extIsoLeft e B n)) (r • x) =
      r • ((extAdjEquiv adj A B n).symm.trans (extIsoLeft e B n)) x :=
  trans_smul' _ _ (symm_smul' _ (extAdjMap_smul adj A B n)) (extIsoLeft_smul e B n) r x

end Adj

section Ler

end Ler

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtPBC_C3_Tr =====
section

/-!
# S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2

Context: `K` algebraically closed, `l` prime invertible in `K`, `l^m Λ = 0` (`hΛ : ∀ x, l^m • x = 0`, the
`S4-EtPBC-C2` form). The twists are `tw K Λ (l^m) X n` (`Def_RP_EtPBC_C3_Tw`).

* `lpow_cast`, `lpow_succ_cast`, `lpow_ne_zero`: `(l^m : Λ) = 0`, `(l^(m+1) : Λ) = 0`, `(l^m : K) ≠ 0`;
* `zetaL K l hl m`: the chosen primitive `l^m`-th root of unity (`zeta0`); `twTrivL : Λ(n) ≅ Λ` at `zetaL`;
* `A1.hcTwL`: `H^q_c(A^1, Λ(n)) ≃ₗ[Λ] H^q_c(A^1, Λ)`;
* **`A1.nonempty_hc2EquivL`**: `H^2_c(A^1_k, Λ) ≃ₗ[Λ] Λ` (the `Λ`-linear Kummer chain `LinB`, `LinB2`, `LinC`,
  `LinC2`, `LinG`); the named trace `tr` built from it is in `Def_RP_EtPBC_C3_TrL`;
* `A1.hc_unit_eq_zero`, `A1.hc_tw_eq_zero`: `H^q_c(A^1_K, Λ) = H^q_c(A^1_K, Λ(n)) = 0` for `q ≠ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtCompact.CurveHn

universe u

section Num

variable (l : ℕ) [Fact l.Prime] (m : ℕ)

instance neZero_lpow : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

end Num

section Triv

end Triv

section Hc2

end Hc2

section Van

end Van

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtH2C_Qt =====
section

/-!
# S4-EtH2-C (S, part 4): the canonical quotient `q_G : G ↠ N_G` onto the constant coinvariants

For `G` lisse on `A¹_k`, `N_G := (G_η̄)_{π₁}` (`coinvG`, the coinvariants of `fibRep G`). `qG` is the unique
sheaf map `G ⟶ N_G` (constant sheaf) whose generic stalk map is `G_η̄ ↠ N_G` (`qG_stalk`; `EssSurj.full`).
**`epi_qG`**: `q_G` is an epimorphism (`epi_toConst`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (k : Type) [Field k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ : Type} [CommRing Λ]

/-- **`N_G := (G_η̄)_{π₁}`**, the coinvariants of the fibre representation. -/
abbrev coinvG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : ModuleCat.{0} Λ :=
  ModuleCat.of Λ (Representation.Coinvariants (EssSurj.fibRep k[X] FK G hG))

theorem finite_coinvG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : Module.Finite Λ (coinvG k FK G hG) := by
  have : Module.Finite Λ (stalk Λ G (genPt k[X])) := hG.finite_stalkF _
  exact Module.Finite.of_surjective _ (Representation.Coinvariants.mk_surjective _)

theorem isLisse_coinvG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : IsLisse Λ ((cS k Λ).obj (coinvG k FK G hG)) := by
  have := finite_coinvG k FK G hG
  exact isLisse_constSh (coinvG k FK G hG)

/-- The generic-stalk map `G_η̄ ↠ N_G = (N_G)_η̄`. -/
def qStalk (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) :
    stalk Λ G (genPt k[X]) →ₗ[Λ] stalk Λ ((cS k Λ).obj (coinvG k FK G hG)) (genPt k[X]) :=
  (constStalkIso Λ (geomPtAt (genPt k[X])) (coinvG k FK G hG)).inv.hom ∘ₗ
    Representation.Coinvariants.mk (EssSurj.fibRep k[X] FK G hG)

theorem qStalk_surjective (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : Function.Surjective (qStalk k FK G hG) :=
  (iso_hom_surj (constStalkIso Λ (geomPtAt (genPt k[X])) (coinvG k FK G hG)).symm).comp
    (Representation.Coinvariants.mk_surjective _)

theorem qStalk_equivariant (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) (σ : Gal (genPt k[X]))
    (v : stalk Λ G (genPt k[X])) :
    qStalk k FK G hG (galRep Λ G (genPt k[X]) σ v) =
      galRep Λ ((cS k Λ).obj (coinvG k FK G hG)) (genPt k[X]) σ (qStalk k FK G hG v) := by
  rw [galRep_const, LinearMap.id_apply, qStalk, LinearMap.comp_apply, LinearMap.comp_apply,
    ← EssSurj.fibRep_genToPi1 k[X] FK G hG σ, Representation.Coinvariants.mk_self_apply]

/-- **The canonical quotient `q_G : G ⟶ N_G`** (constant sheaf on the coinvariants). -/
def qG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : G ⟶ (cS k Λ).obj (coinvG k FK G hG) :=
  (EssSurj.full k[X] (isLisse_coinvG k FK G hG) (qStalk k FK G hG) (qStalk_equivariant k FK G hG)).choose

theorem qG_stalk (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) :
    (((geomPtAt (genPt k[X])).stalkF Λ).map (qG k FK G hG)).hom = qStalk k FK G hG :=
  (EssSurj.full k[X] (isLisse_coinvG k FK G hG) (qStalk k FK G hG) (qStalk_equivariant k FK G hG)).choose_spec

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Up =====
section

/-!
# S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`

`G` lisse on `A¹_k` (`k` algebraically closed over `𝔽_q`) with `fibRep G = ρ ∘ φ` for a representation `ρ` of
`π₁(R_fin, 𝔽_q(T))` on the stalk with open kernel. **`card_hc2_le_coinv`**: `|H²_c(A¹, G)| ≤ |Coinvariants ρ_G|`.
Chain: `card_hc2_le_H2K` (E2 + count), `card_H2K_congr`, `card_h2K_A1_le` (K3), `card_coinv_top`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh RamanujanPetersson.Places

/-- `H2K` depends on the representation only up to equality. -/
theorem card_H2K_congr {Λ G M S : Type} [CommRing Λ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M]
    [Module Λ M] {ρ₁ ρ₂ : Representation Λ G M} (h : ρ₁ = ρ₂) (Γ : Subgroup G) (I : S → Subgroup G)
    (hρ₁ : IsOpen (ρ₁.ker : Set G)) (hρ₂ : IsOpen (ρ₂.ker : Set G)) :
    Nat.card (H2K ρ₁ Γ I hρ₁) = Nat.card (H2K ρ₂ Γ I hρ₂) := by
  subst h
  rfl

/-- Coinvariants over `⊤` are the coinvariants. -/
theorem coinv_ker_top {Λ G V : Type} [CommRing Λ] [Group G] [AddCommGroup V] [Module Λ V]
    (ρ : Representation Λ G V) :
    Representation.Coinvariants.ker (ρ.comp (⊤ : Subgroup G).subtype) = Representation.Coinvariants.ker ρ := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, x⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker g.1 x
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, x⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker (ρ := ρ.comp (⊤ : Subgroup G).subtype) ⟨g, trivial⟩ x

end RamanujanPetersson.EtH2C

end

end


