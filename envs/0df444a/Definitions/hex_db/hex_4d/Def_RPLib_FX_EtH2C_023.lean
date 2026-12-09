-- Prove2me | Definitions.hex_db.hex_4d.Def_RPLib_FX_EtH2C_023
-- name    : RPLib_FX_EtH2C_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:21:28.92822+00:00
-- url     : https://prove2.me/theorems/db4db3c4-a83f-539a-83a1-2dd444e1c78e
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 023
-- statement:
--   File 023 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1_Ram`: S4-EtPi1, O1: trivial inertia gives ramification index one, with no perfectness hypothesis
--   * `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
--   * `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
--   * `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
--   * `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
--   * `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_05.hex_a3.Def_RPLib_FX_EtH2C_020
import Definitions.hex_ae.hex_5d.Def_RPLib_FX_EtH2C_021

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 023

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1_Ram`: S4-EtPi1, O1: trivial inertia gives ramification index one, with no perfectness hypothesis
* `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
* `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
* `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
* `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
* `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPi1_Ram =====
section

/-!
# S4-EtPi1, O1: trivial inertia gives ramification index one, with no perfectness hypothesis

Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn` needs a perfect residue field at the base prime. The residue fields
of `F[x₁, …, xₙ]` at height-one primes are not perfect for `n ≥ 2`, so here:

* `card_stabilizer_le`: `|D_P| ≤ |I_P| · f(P|p)` for any Galois `R → S` (`S/R` finite): the decomposition group modulo
  inertia is `Aut(κ(P)/κ(p))` (`IsFractionRing.stabilizerQuotientInertiaEquiv`, no separability needed), and
  `|Aut| ≤ [κ(P) : κ(p)]` (`AlgEquiv.card_le`).
* `ramificationIdxIn_eq_one_of_inertia_eq_bot`: if `I_P = ⊥` then `e(p) = 1` (fundamental identity
  `#primes · e · f = |G|` and orbit-stabilizer `#primes · |D_P| = |G|` give `e f = |D_P| ≤ f`).
* `dvd_log_valuation_of_inertia`: over a Dedekind `R` with fraction field `K`, for `L/K` finite Galois whose inertia
  groups on `integralClosure R L` are all trivial: `α ∈ L`, `α ^ N = a ∈ K` ⟹ `N ∣ v(a)` at every place `v` of `R`.
-/

set_option autoImplicit false

open IsDedekindDomain

namespace RamanujanPetersson
namespace EtPi1

open scoped Pointwise

section Ram

end Ram

section Val

variable (R K L : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [Algebra R L] [IsScalarTower R K L]

/-- **Kummer radicals in an extension with trivial inertia have `N`-divisible valuations** (Dedekind base, no
perfectness hypothesis). -/
theorem dvd_log_valuation_of_inertia (hI : InertiaTrivial R K L) {N : ℕ} {α : L} {a : K}
    (hα : α ^ N = algebraMap K L a) (v : HeightOneSpectrum R) :
    (N : ℤ) ∣ WithZero.log (v.valuation K a) := by
  have : IsFractionRing (integralClosure R L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := R) K L
  have : Module.Finite R (integralClosure R L) := IsIntegralClosure.finite R K L (integralClosure R L)
  have : IsGaloisGroup (L ≃ₐ[K] L) R (integralClosure R L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) R (integralClosure R L) K L
  have : Module.IsTorsionFree R (integralClosure R L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_integralClosure_injective R K L)
  have : FaithfulSMul R (integralClosure R L) :=
    (faithfulSMul_iff_algebraMap_injective R _).2 (algebraMap_integralClosure_injective R K L)
  have : IsDedekindDomain (integralClosure R L) :=
    integralClosure.isDedekindDomain (A := R) (K := K) (L := L)
  have : Module.Flat R (integralClosure R L) := inferInstance
  obtain ⟨w, rfl⟩ := exists_heightOne_under R (B := integralClosure R L) v
  have : w.asIdeal.LiesOver (w.under R).asIdeal := ⟨rfl⟩
  have he : (w.under R).asIdeal.ramificationIdx' w.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under R).ne_bot,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx (w.under R).asIdeal w.asIdeal (L ≃ₐ[K] L)]
    exact ramificationIdxIn_eq_one_of_inertia_eq_bot (G := L ≃ₐ[K] L) _ w.asIdeal
      (hI w.asIdeal w.isPrime)
  have hval := HeightOneSpectrum.valuation_liesOver L (w.under R) w a
  rw [he, pow_one] at hval
  rw [hval, ← hα, map_pow, WithZero.log_pow]
  exact ⟨_, nsmul_eq_mul _ _⟩

end Val

end EtPi1
end RamanujanPetersson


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

variable {R K : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Orders of `N`-th powers at level `0`.** -/
theorem dvd_ord_of_unram0 {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet R K)
    {N : ℕ} {α : AlgebraicClosure K} (hαL : α ∈ L) {a : K}
    (ha : α ^ N = algebraMap K (AlgebraicClosure K) a) (ha0 : a ≠ 0) (π : R) (hπ : Prime π) :
    (N : ℤ) ∣ (multiplicity π (IsFractionRing.den R a : R) : ℤ) - multiplicity π (IsFractionRing.num R a) := by
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  let D : Subalgebra R K :=
    Localization.subalgebra.ofField K (Ideal.span {π}).primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)
  have : IsLocalization.AtPrime D (Ideal.span {π}) := Localization.subalgebra.isLocalization_ofField K _ _
  have : IsFractionRing D K := Localization.subalgebra.isFractionRing_ofField K _ _
  have : IsLocalRing D := IsLocalization.AtPrime.isLocalRing D (Ideal.span {π})
  have : IsDedekindDomain D := isDedekindDomain_atPrime π D
  let _ : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  have : @IsScalarTower D K L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : @IsScalarTower R D L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K L := hL.1
  have : IsGalois K L := hL.2.1
  have hI : InertiaTrivial D K L := fun Q hQ => inertia_eq_bot_of_unramSet hL Q hQ
  have hαN : (⟨α, hαL⟩ : L) ^ N = algebraMap K L a := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact ha
  have h := dvd_log_valuation_of_inertia D K L hI hαN (place π D hπ.ne_zero)
  rwa [log_valuation_place π D K hπ.ne_zero ha0] at h

end Ord0

section Kum

end Kum

section H1

end H1

end RamanujanPetersson.EtCompact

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

section Lift

variable (h : Function.Surjective (algebraMap K κ))

attribute [local instance high] algCB

attribute [local instance high] smulCB

variable [IsGalois κ Ω]

attribute [local instance] isInvariant_CB

attribute [local instance] topB

include h in
/-- **Lifting**: every `g ∈ π₁` stabilizing `P' = 𝔓 ∩ C` is `toPi1 σ` for some `σ ∈ Gal(Ω/κ)` stabilizing `𝔓`. -/
theorem exists_lift_stab (PP : Ideal (integralClosure R0 Ω)) [PP.IsPrime] (g : Pi1 A K)
    (hg : g • PP.comap (embC A K Ω R0) = PP.comap (embC A K Ω R0)) :
    ∃ σ : Ω ≃ₐ[κ] Ω, σ • PP = PP ∧ toPi1 A K Ω κ σ = g := by
  obtain ⟨σ1, rfl⟩ := toPi1_surjective A K Ω κ h g
  have hQ : (σ1 • PP).IsPrime := Ideal.IsPrime.smul σ1
  have hPQ : (σ1 • PP).under (proChart A K R0) = PP.under (proChart A K R0) := by
    change (σ1 • PP).comap (embC A K Ω R0) = PP.comap (embC A K Ω R0)
    rw [comap_smul, hg]
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := proChart A K R0)
    (G := Ω ≃ₐ[Eκ A K Ω κ h] Ω) (σ1 • PP) PP hPQ
  refine ⟨resκ A K Ω κ h τ * σ1, ?_, ?_⟩
  · rw [mul_smul, smul_resκ, ← hτ]
  · rw [map_mul, toPi1_resκ, one_mul]

end Lift

end RamanujanPetersson.EtCompact.InGal

end

end

-- ===== S4.Def_RP_EtCompact_Inert =====
section

/-!
# S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`

Generic part (any `k[X]`-algebra structures on `κ(η_A)`, `K`, `K_U`, `Ω_η` with `Φ` `k[X]`-linear, `hΦ`):
`phiA`, `phiB` (`Φ` on integral closures), `PPq = Φ(𝔓)` (prime), **`stab_iff`** (`σ ∈ II ↔ θ_s σ • 𝔓' = 𝔓'`),
`PPq_res` (`B/𝔓'` is the image of `k[X]`), `chartPrime = 𝔓' ∩ proChart A K k[X]` and **`map_II_eq`**
(`genToPi1 (θ_s (II)) = I(P_s)`, via `InGal.toPi1_mem_inertia` and `InGal.exists_lift_stab`).
`invH_genToPi1`: `Gal`-invariants are `fibRep`-invariants of the image.
On `P¹` with the base map `iotaP1 j s`: **`inertP1 K j s : Subgroup (Pi1 A K)`**, `map_II_eq_inertP1`, and
**`stalkEquivInert K j G hG s hs : (j_* G)_s̄ ≃ₗ[Λ] invH (fibRep A K G hG) (inertP1 K j s)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.Inert

open scoped Pointwise

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Gen

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)

/-- `B/𝔓'` is the image of `k[X]` (from `PP_res`). -/
theorem PPq_res (hs : IsClosed ({s} : Set (P1 k)))
    (b : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :
    ∃ a : Polynomial k, b - algebraMap (Polynomial k) _ a ∈ PPq j s hΦ := by
  obtain ⟨a, ha⟩ := PP_res k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) ((phiB j s hΦ).symm b)
  refine ⟨a, ?_⟩
  rw [mem_PPq, map_sub, AlgEquiv.commutes]
  exact ha

end Gen

section Rep

end Rep

section P1

end P1

end RamanujanPetersson.EtCompact.Inert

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

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

variable {p : ℕ} [Fact p.Prime] [CharP K p]

include h12 p in
/-- **`W L2` maps onto `W L1`**, read through `Gal(Ω/K)`. -/
theorem exists_rst_W {τ : L1 ≃ₐ[K] L1} (hτ : τ ∈ W k h0 hk L1) :
    ∃ σ : Ω ≃ₐ[K] Ω, rst L2 σ ∈ W k h0 hk L2 ∧ rst L1 σ = τ := by
  have hp : p.Prime := Fact.out
  obtain ⟨σ0, hI, hσ0⟩ := exists_rst_inertia h12 k h0 hk (W_le_inertia k h0 hk L1 hτ)
  obtain ⟨c, hc⟩ := exists_pow_eq_one_of_mem_W k h0 hk L1 (p := p) hτ
  have hgN : rst L2 σ0 ^ Nat.card (L2 ≃ₐ[K] L2) = 1 := pow_card_eq_one'
  have hτN : τ ^ Nat.card (L2 ≃ₐ[K] L2) = 1 := by
    rw [← hσ0, ← map_pow, ← map_one (rst L1)]
    exact rst_eq_of_le h12 (by rw [map_pow, map_one]; exact hgN)
  obtain ⟨a, m, hpm, hNam⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := L2 ≃ₐ[K] L2)).ne' p hp.ne_one
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have hoτ : orderOf τ ∣ p ^ a := by
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hc)
    have h1 : orderOf τ ∣ p ^ a * m := by rw [← hNam]; exact orderOf_dvd_of_pow_eq_one hτN
    rw [hj] at h1 ⊢
    exact (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)).dvd_of_dvd_mul_right h1
  obtain ⟨e, he1, he0⟩ := Nat.chineseRemainder hcop 1 0
  refine ⟨σ0 ^ e, ?_, ?_⟩
  · rw [map_pow]
    refine mem_W_of_pow k h0 hk L2 (p := p) (pow_mem hI e) (a := a) ?_
    obtain ⟨t, ht⟩ := Nat.modEq_zero_iff_dvd.1 he0
    rw [← pow_mul, ht, show m * t * p ^ a = p ^ a * m * t by ring, ← hNam, pow_mul, hgN, one_pow]
  · rw [map_pow, hσ0]
    have := (pow_eq_pow_iff_modEq (x := τ) (n := e) (m := 1)).2 (Nat.ModEq.of_dvd hoτ he1)
    rwa [pow_one] at this

end Tow

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Onto =====
section

/-!
# S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)

* `exists_pw0_rst`: every `τ ∈ W L` is `rst L σ` for some `σ ∈ Pw0` (finite-intersection property in the
  compact group `Gal(Ω/K)`; the closed sets `{σ | rst L' σ ∈ W L' ∧ rst L σ = τ}` are nonempty by
  `exists_rst_W` and decrease along `⊔` by `rst_mem_W_of_le`);
* `proUnit_pw0`: for `N` open normal, `N = ker (rst L)` for a finite Galois `L` (infinite Galois theory), so
  `(Pw0 : Pw0 ∩ N) = |rst L (Pw0)|` divides `|W L|`, which is prime to `l`; with `l ^ m = 0` in `Λ` it is a unit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Onto

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  {p : ℕ} [Fact p.Prime] [CharP K p]

include p in
/-- **`Pw0` maps onto every finite-level wild inertia group `W L`.** -/
theorem exists_pw0_rst (L : FiniteGaloisIntermediateField K Ω) {τ : L ≃ₐ[K] L} (hτ : τ ∈ W k h0 hk L) :
    ∃ σ ∈ Pw0 K k h0 hk, rst L σ = τ := by
  let C : FiniteGaloisIntermediateField K Ω → Set (Ω ≃ₐ[K] Ω) :=
    fun L' => {σ | rst L' σ ∈ W k h0 hk L' ∧ rst L σ = τ}
  have hC : ∀ L', C L' = (rst L') ⁻¹' (W k h0 hk L' : Set (L' ≃ₐ[K] L')) ∩ (rst L) ⁻¹' {τ} :=
    fun L' => rfl
  have hne : ∀ L', (C L').Nonempty := fun L' => by
    obtain ⟨σ, h1, h2⟩ := exists_rst_W (le_sup_left : L ≤ L ⊔ L') k h0 hk (p := p) hτ
    exact ⟨σ, rst_mem_W_of_le k h0 hk (p := p) (le_sup_right : L' ≤ L ⊔ L') h1, h2⟩
  have hcl : ∀ L', IsClosed (C L') := fun L' => by
    rw [hC]
    exact (isClosed_rst_preimage L' _).inter (isClosed_rst_preimage L _)
  have hdir : Directed (· ⊇ ·) C := fun L1 L2 => ⟨L1 ⊔ L2,
    fun σ hσ => ⟨rst_mem_W_of_le k h0 hk (p := p) le_sup_left hσ.1, hσ.2⟩,
    fun σ hσ => ⟨rst_mem_W_of_le k h0 hk (p := p) le_sup_right hσ.1, hσ.2⟩⟩
  have : Nonempty (FiniteGaloisIntermediateField K Ω) := ⟨L⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun L' => (hcl L').isCompact) hcl
  rw [Set.mem_iInter] at hσ
  exact ⟨σ, (mem_Pw0 (K := K) k h0 hk).2 fun L' => (hσ L').1, (hσ L).2⟩

end Onto

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtPi1Geo_Ker =====
section

/-!
# S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`

* `chi_eq_zero_iff`: the ring map `chi t : R → Ω_t` of the geometric point at `t` has kernel `t`.
* `algebraMap_mem_chartPrime`: `a ∈ p1Pt s ⟹ a ∈ P_s` (`Inert.chartPrime`, the prime of the pro-chart).
* `algebraMap_notMem_chartPrime_inf`: at `s = ∞`, a polynomial with `P(0) ≠ 0` is not in `P_∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.InGal Polynomial

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Rho

end Rho

section Chart

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)

theorem algebraMap_mem_chartPrime (a : Polynomial k) (ha : a ∈ (p1Pt k s).asIdeal) :
    algebraMap (Polynomial k) (CurveCoh.proChart A K (Polynomial k)) a ∈ chartPrime K j s hΦ := by
  rw [chartPrime, Ideal.mem_comap]
  have e : embC A K (SeparableClosure (GenBr.genField A)) (Polynomial k)
      (algebraMap (Polynomial k) (CurveCoh.proChart A K (Polynomial k)) a) =
      algebraMap (Polynomial k) (integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) a :=
    Subtype.ext (emb_algebraMap A K (SeparableClosure (GenBr.genField A)) (Polynomial k) a)
  rw [e, mem_PPq, AlgEquiv.commutes]
  have h : a ∈ RingHom.ker (chi (p1Pt k s)).hom := (chi_eq_zero_iff (p1Pt k s) a).2 ha
  rw [PP_ker] at h
  exact h

end Chart

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_AbsWild_Cnj =====
section

/-!
# S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`

`Ω_A = (genS A).Ω = SeparableClosure κ0` with `κ0 = Frac A`.

* `conjK : Gal(genPt A) ≃* Gal(Ω_A/κ0)` (conjugation by `sepE`), with `conjK_open` (the `IPro.phi_open` pattern);
* `Pw A k h0 hk := (Pw0 κ0 k h0 hk).comap conjK`, with **`pw_stab`**, **`pw_normal`**, **`proUnit_pw`** and
  **`exists_pw_restr`** (`Pw` maps onto every finite-level `W L`);
* `A = k[X]`, `t` closed: `PwT k t ht Q hQ hQt` and **`wildBase_of_pw`**: `WildBase t jI G'` as soon as every
  `Pw`-invariant stalk element vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.AbsWild

section Cnj

end Cnj

section Pw

variable (A : Type) [CommRing A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈
    Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))

/-- **`Pw` maps onto every finite-level wild inertia group.** -/
theorem exists_pw_restr {p : ℕ} [Fact p.Prime] [CharP (EtCompact.GenFrac.κ0 A) p]
    (L : FiniteGaloisIntermediateField (EtCompact.GenFrac.κ0 A) (EtCompact.GenPt.genS A).Ω)
    {τ : L ≃ₐ[EtCompact.GenFrac.κ0 A] L} (hτ : τ ∈ W k h0 hk L) :
    ∃ σ ∈ Pw A k h0 hk, rst L (conjK A σ) = τ := by
  obtain ⟨σ, hσ, hστ⟩ := exists_pw0_rst k h0 hk (p := p) L hτ
  refine ⟨(conjK A).symm σ, ?_, ?_⟩
  · rw [mem_Pw, MulEquiv.apply_symm_apply]
    exact hσ
  · rw [MulEquiv.apply_symm_apply]
    exact hστ

end Pw

section Base

open Polynomial

end Base

end RamanujanPetersson.AbsWild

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

/-- `H¹ / H¹_par ≃ range resK`. -/
def h1QuotEquiv : (H1 ρ Γ ⧸ H1par ρ Γ I) ≃ₗ[k] LinearMap.range (resK ρ Γ I hρ) :=
  (Submodule.quotientQuotientEquivQuotient _ _ (B1_le_Z1par ρ Γ I)).trans
    ((Submodule.quotEquivOfEq _ _ (ker_resK ρ Γ I hρ).symm).trans (resK ρ Γ I hρ).quotKerEquivRange)

/-- **K arithmetic**: `|H1K| = |H2K| · |H¹ / H¹_par|`. -/
theorem card_H1K :
    Nat.card (H1K ρ Γ I hρ) = Nat.card (H2K ρ Γ I hρ) * Nat.card (H1 ρ Γ ⧸ H1par ρ Γ I) := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.range (resK ρ Γ I hρ)), mul_comm,
    Nat.card_congr (h2KEquiv ρ Γ I hρ).toEquiv, Nat.card_congr (h1QuotEquiv ρ Γ I hρ).toEquiv]

end

end RamanujanPetersson.EtH2C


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

variable (hv0 : ∀ c : k, 0 ≤ D.v (algebraMap k L c))

include hres hv0

theorem tameC_mul (σ τ : G) : tameC D hres (σ * τ) = tameC D hres σ * tameC D hres τ := by
  apply tameC_eq_of D hres hv0
  have hσ := tameC_spec D hres σ
  have hτ := tameC_spec D hres τ
  have hu0σ := v_unit_nonneg D σ
  have hu0τ := v_unit_nonneg D τ
  rw [uT_mul]
  have e : σ • uT D τ * uT D σ - algebraMap k L (tameC D hres σ * tameC D hres τ) =
      (σ • uT D τ - uT D τ) * uT D σ + (uT D τ - algebraMap k L (tameC D hres τ)) * uT D σ +
        (uT D σ - algebraMap k L (tameC D hres σ)) * algebraMap k L (tameC D hres τ) := by
    rw [map_mul]; ring
  rw [e]
  refine D.v.map_le_add (D.v.map_le_add ?_ ?_) ?_
  · rw [D.v.map_mul]; exact one_le_add_of (one_le_v_smul_sub D σ hu0τ) hu0σ
  · rw [D.v.map_mul]; exact one_le_add_of hτ hu0σ
  · rw [D.v.map_mul]; exact one_le_add_of hσ (hv0 _)

/-- **The tame character** `σ ↦ (σ ϖ / ϖ mod 𝔭) ∈ kˣ`. -/
def tameChar : G →* kˣ where
  toFun σ := Units.mk0 (tameC D hres σ) (tameC_ne_zero D hres σ)
  map_one' := Units.ext (tameC_one D hres hv0)
  map_mul' σ τ := Units.ext (tameC_mul D hres hv0 σ τ)

theorem tameChar_val (σ : G) : (tameChar D hres hv0 σ : k) = tameC D hres σ := rfl

/-- **`ker (tameChar) = G_1`.** -/
theorem ker_tameChar : (tameChar D hres hv0).ker = D.ramFn.lower 1 := by
  ext σ
  rw [MonoidHom.mem_ker, ← tameC_eq_one_iff D hres hv0, ← Units.val_eq_one]
  rfl

/-- **`G ⧸ G_1` is cyclic.** -/
theorem isCyclic_quot_lower [Finite G] : IsCyclic (G ⧸ D.ramFn.lower 1) := by
  let e : G ⧸ D.ramFn.lower 1 ≃* G ⧸ (tameChar D hres hv0).ker :=
    QuotientGroup.quotientMulEquivOfEq (ker_tameChar D hres hv0).symm
  have hinj : Function.Injective
      ((Units.coeHom k).comp ((QuotientGroup.kerLift (tameChar D hres hv0)).comp e.toMonoidHom)) := by
    intro a b h
    exact e.injective (QuotientGroup.kerLift_injective _ (Units.ext h))
  exact isCyclic_of_injective_ringHom _ hinj

end Gen

section Grp

end Grp

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfC2 =====
section

/-!
# S4-EtH2-C phase T (InfC2): the tame step at `∞`

* `map_II_psiInf`: `ψ∞(II) = I∞` (`map_II_eq_inertP1`); `psiII : II →* I∞`, surjective and continuous;
* **`hT_inf`**: for `n ∈ II` with `ψ∞ n = 1` and every open `V ≤ Gal(η̄)`, some power `n ^ u` (`u` prime to `l`) is
  `v · π` with `v ∈ V`, `π ∈ Pw` (finite level `L`, `a = v_l |D_L|`, tame character `θ` of order `l ^ a` on `I∞`
  pulled back to `II`, `tame_pow_mem` at the level `L ⊔ L''` of `θ ∘ ψ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W Polynomial

section Psi

end Psi

section Tame

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

include p in
/-- A character of order `l ^ a` with an open level kills `Pw`. -/
theorem chi_pw {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) {a : ℕ} [CharP k p]
    (χ : GenPt.II k[X] (tInf k) →* Multiplicative (ZMod (l ^ a))) {L : FL k}
    (hL : ∀ x : GenPt.II k[X] (tInf k), fL k L x = 1 → χ x = 1) {π : Gal (GenBr.genPt k[X])}
    (hπ : π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k)) : χ ⟨π, pw_le_II k hπ⟩ = 1 := by
  have : CharP (GenFrac.κ0 k[X]) p := AbsWild.charP_κ0 k[X] k p
  have hW : fL k L π ∈ AbsWild.W k (h0I k) (hkI k) L :=
    (AbsWild.mem_Pw0 k (h0I k) (hkI k)).1 ((AbsWild.mem_Pw k[X] k (h0I k) (hkI k)).1 hπ) L
  obtain ⟨b, hb⟩ := AbsWild.exists_pow_eq_one_of_mem_W k (h0I k) (hkI k) L (p := p) hW
  have h1 : χ ⟨π, pw_le_II k hπ⟩ ^ (p ^ b) = 1 := by
    rw [← map_pow]
    refine hL _ ?_
    show fL k L (π ^ (p ^ b)) = 1
    rw [map_pow, hb]
  have h2 : χ ⟨π, pw_le_II k hπ⟩ ^ (l ^ a) = 1 := by
    rw [← ofAdd_toAdd (χ ⟨π, pw_le_II k hπ⟩), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      ofAdd_zero]
  have hcop : Nat.Coprime (p ^ b) (l ^ a) :=
    Nat.Coprime.pow b a ((Nat.coprime_primes (Fact.out : p.Prime) hl).2 hlp.symm)
  have h3 := (pow_gcd_eq_one (a := χ ⟨π, pw_le_II k hπ⟩)).2 ⟨h1, h2⟩
  rwa [hcop.gcd_eq_one, pow_one] at h3

end Tame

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

variable (γ : S → Γ) (I J : S → Subgroup G)
  (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s)

theorem rho_cnjS (s : S) (h : (Γ ⊓ J s : Subgroup G)) (x : M) :
    ρ (γ s) (ρ (cnjS Γ γ I J hJ s h) x) = ρ h (ρ (γ s) x) := by
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, coe_cnjS]
  have e : (γ s : G) * (((γ s)⁻¹ * ⟨h, (Subgroup.mem_inf.1 h.2).1⟩ * γ s : Γ) : G) = (h : G) * (γ s : G) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [e]

/-- For a cocycle on `Γ`: `ρ γ (c (γ⁻¹ x γ)) = c x + ρ x (c γ) - c γ`. -/
theorem cocycle_conj {c : Γ → M} (hc : c ∈ Z1 ρ Γ) (η x : Γ) :
    ρ η (c (η⁻¹ * x * η)) = c x + ρ x (c η) - c η := by
  have h1 := ((mem_Z1 ρ Γ c).1 hc).2 η (η⁻¹ * x * η)
  have h2 := ((mem_Z1 ρ Γ c).1 hc).2 x η
  have e : η * (η⁻¹ * x * η) = x * η := by group
  rw [e, h2] at h1
  rw [h1]
  abel

variable (hρ : IsOpen (ρ.ker : Set G))

include hJ in
theorem hJinv : ∀ (s : S) (g : Γ), (g : G) ∈ I s ↔ ((((γ s)⁻¹)⁻¹ * g * (γ s)⁻¹ : Γ) : G) ∈ J s := by
  intro s g
  rw [hJ s, inv_inv]
  have e : (γ s)⁻¹ * (γ s * g * (γ s)⁻¹) * γ s = g := by group
  rw [e]

theorem cnjS_cnjS_inv (s : S) (g : (Γ ⊓ I s : Subgroup G)) :
    cnjS Γ γ I J hJ s (cnjS Γ (fun s => (γ s)⁻¹) J I (hJinv Γ γ I J hJ) s g) = g := by
  apply Subtype.ext
  show (γ s : G)⁻¹ * (((γ s : G)⁻¹)⁻¹ * (g : G) * (γ s : G)⁻¹) * (γ s : G) = g
  group

end Cnj

section Re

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

namespace HcFun

variable {Λ : Type} [CommRing Λ] (T : HcFun Λ)

variable (t : T.obj (ModuleCat.of Λ Λ))

section Free

variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem iota_surj_free (tr : T.obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ) (y : T.obj (ModuleCat.of Λ (ι → Λ))) :
    ∃ v, T.iota (tr.symm 1) (ModuleCat.of Λ (ι → Λ)) v = y := by
  have h1 : y = ∑ i, T.map (sng ι i) (T.map (prj ι i) y) := by
    conv_lhs => rw [← T.map_id _ y, ← sum_prj_sng, map_sum]
    exact Finset.sum_congr rfl fun i _ => T.map_comp _ _ y
  refine ⟨∑ i, Pi.single i (tr (T.map (prj ι i) y)), ?_⟩
  rw [← iotaL_apply, _root_.map_sum]
  conv_rhs => rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iotaL_apply]
  conv_rhs => rw [eq_iota_tr T tr (T.map (prj ι i) y), iota_natural]
  rfl

theorem iota_inj_free (tr : T.obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ) (v : ι → Λ)
    (hv : T.iota (tr.symm 1) (ModuleCat.of Λ (ι → Λ)) v = 0) : v = 0 := by
  funext i
  have h := congrArg (T.map (prj ι i)) hv
  rw [iota_natural, _root_.map_zero, iota_one_eq] at h
  have h2 := congrArg tr h
  rw [tr.map_smul, tr.apply_symm_apply, smul_eq_mul, mul_one, _root_.map_zero] at h2
  exact h2

end Free

end HcFun

end RamanujanPetersson.EtH2C

end

end


