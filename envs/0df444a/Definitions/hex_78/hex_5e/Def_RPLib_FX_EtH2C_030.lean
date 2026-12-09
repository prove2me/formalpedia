-- Prove2me | Definitions.hex_78.hex_5e.Def_RPLib_FX_EtH2C_030
-- name    : RPLib_FX_EtH2C_030
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:28:10.720101+00:00
-- url     : https://prove2.me/theorems/785e3ab6-3fa2-521d-a6ff-89c997b34a8c
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 030
-- statement:
--   File 030 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtPi1_FunA`: S4-EtPi1, O8 (part 1): unramified extensions stay unramified under base change
--   * `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
--   * `S4.Def_RP_EtH2C_ChS`: S4-EtH2-C FL (d)+(e) on one chart: a separating map on sections of `jI_* S.X₃`
--   * `S4.Def_RP_EtH2C_Cmn`: S4-EtH2-C FL (b): finitely many germs on one common chart
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--   * `S4.Def_RP_EtH2C_HcEx`: S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor
--   * `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_c7.hex_2e.Def_RPLib_FX_EtH2C_026

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 030

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtPi1_FunA`: S4-EtPi1, O8 (part 1): unramified extensions stay unramified under base change
* `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
* `S4.Def_RP_EtH2C_ChS`: S4-EtH2-C FL (d)+(e) on one chart: a separating map on sections of `jI_* S.X₃`
* `S4.Def_RP_EtH2C_Cmn`: S4-EtH2-C FL (b): finitely many germs on one common chart
* `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
* `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
* `S4.Def_RP_EtH2C_HcEx`: S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor
* `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
-/

set_option autoImplicit false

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

/-- **Locally constant homomorphisms `π₁(A^1_k) → ℤ/N` vanish.** -/
theorem hom_eq_zero_A1 {N : ℕ} [NeZero N] (hN : (N : k) ≠ 0)
    (c : (⊤ : Subgroup (Pi1 k[X] K)) → ZMod N) (hc : IsLocallyConstant c)
    (hadd : ∀ σ τ, c (σ * τ) = c σ + c τ) : c = 0 := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_of_ne hN
  have hζE := isPrimitiveRoot_image K hζ
  have hζΓ : ∀ σ ∈ (⊤ : Subgroup (Pi1 k[X] K)),
      σ (algebraMap K (maxUnram k[X] K) (algebraMap k[X] K (C ζ))) =
        algebraMap K (maxUnram k[X] K) (algebraMap k[X] K (C ζ)) := fun σ _ => AlgEquiv.commutes σ _
  obtain ⟨α, hα, hαc⟩ := exists_kchar_eq hζE hζΓ c hc hadd
  have hfix : α ∈ fixUnits (⊤ : Subgroup (Pi1 k[X] K)) := fun σ _ =>
    fixed_of_pow_fixed hN (α : maxUnram k[X] K) α.ne_zero (fun τ => hα τ (Subgroup.mem_top τ)) σ
  have h0 := (kchar_eq_zero_iff hζE hα).2 hfix
  funext σ
  rw [← hαc σ, h0 σ]
  rfl

/-- Finite coefficients killed by `N`. -/
theorem hom_eq_zero_A1_fin {N : ℕ} [NeZero N] (hN : (N : k) ≠ 0) {M : Type} [AddCommGroup M] [Finite M]
    (hM : ∀ x : M, N • x = 0) (c : (⊤ : Subgroup (Pi1 k[X] K)) → M) (hlc : IsLocallyConstant c)
    (hadd : ∀ g h, c (g * h) = c g + c h) : c = 0 := by
  have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hpow : ∀ (ψ : AddChar M ℂ) (x : M), ψ x ^ N = 1 := fun ψ x => by
    rw [← AddChar.map_nsmul_eq_pow, hM, AddChar.map_zero_eq_one]
  funext g
  refine AddChar.forall_apply_eq_zero.1 fun ψ => ?_
  have h := hom_eq_zero_A1 (K := K) hN (fun γ => dlog hζ (ψ (c γ)))
    (hlc.comp fun x => dlog hζ (ψ x)) (fun γ δ => by
      rw [hadd, AddChar.map_add_eq_mul, dlog_mul' hζ (hpow ψ _) (hpow ψ _)])
  have hg := congrFun h g
  simp only [Pi.zero_apply] at hg
  rw [← epow_dlog hζ (hpow ψ (c g)), hg]
  simp [epow]

end Kum

section H1

end H1

end RamanujanPetersson.EtCompact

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

end Chain

section Tr

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

theorem phiP1_fixed (τ : Gal (GenBr.genPt A)) (a : Polynomial k) :
    τ (phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a)) =
      phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) := by
  obtain ⟨σ, rfl⟩ := (thetaP1 j s).surjective τ
  rw [thetaP1_conj, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

/-- `Φ(k[X]) ⊆ κ(η)`: its elements are fixed by `Gal(Ω/κ(η))` (infinite Galois theory). -/
theorem phiP1_mem_bot (a : Polynomial k) :
    phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) ∈
      (⊥ : IntermediateField (GenBr.genField A) (SeparableClosure (GenBr.genField A))) := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup
    (⊥ : IntermediateField (GenBr.genField A) (SeparableClosure (GenBr.genField A))),
    IntermediateField.mem_fixedField_iff]
  intro τ _
  exact phiP1_fixed j s τ a

/-- **The base map** `ι_s : k[X] → κ(η_A)` of the chart at `s` (`Φ(k[X]) ⊆ κ(η)`). -/
def iotaP1 : Polynomial k →+* GenBr.genField A :=
  (IntermediateField.botEquiv (GenBr.genField A) (SeparableClosure (GenBr.genField A))).toAlgHom.toRingHom.comp
    ((iotaF j s).codRestrict _ (phiP1_mem_bot j s))

end P1

end RamanujanPetersson.EtCompact.GenFld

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

theorem phiB_symm_smul (σ : Gal (GenBr.genPt (Polynomial k)))
    (b : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :
    (phiB j s hΦ).symm (thetaP1 j s σ • b) = galB (conj (Polynomial k) σ) ((phiB j s hΦ).symm b) := by
  apply Subtype.ext
  show (phiP1 j s).symm (thetaP1 j s σ (b : SeparableClosure (GenBr.genField A))) =
    conj (Polynomial k) σ ((phiP1 j s).symm (b : SeparableClosure (GenBr.genField A)))
  rw [thetaP1_conj, RingEquiv.symm_apply_apply]

end Gen

section Rep

end Rep

section P1

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_EtPi1_FunA =====
section

/-!
# S4-EtPi1, O8 (part 1): unramified extensions stay unramified under base change

`A → A'`, `K → K'` compatible (`A → K → K'`, `A → A' → K'`), `ι : K̄ →ₐ[K] K̄'` any `K`-embedding.

* `bcField f = K'(roots of f)` in `K̄'` (splitting field, finite, Galois when `f` is separable);
* `rootSet_bc`: the roots of `f` in `K̄'` are the `ι`-images of its roots in `K̄`;
* `icMap`: `integralClosure A L → integralClosure A' L'` induced by `ι`;
* `bcField_unram`: for `L ∈ unramSet A K` the splitting field of `L` over `K'` has trivial inertia over `A'`
  (an inertia element restricts, via `ι`, to an inertia element of `Gal(L/K)`, which is trivial);
* `map_mem_maxUnram`: `ι (K_U(A)) ⊆ K_U(A')`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open GalCover Lefschetz Polynomial

noncomputable section

section FunA

variable {A K A' K' : Type} [CommRing A] [Field K] [Algebra A K]
  [CommRing A'] [Field K'] [Algebra A' K'] [Algebra K K'] [Algebra A A'] [Algebra A K']
  [IsScalarTower A K K'] [IsScalarTower A A' K']
  (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K')

/-- **`ι` maps `K_U(A)` into `K_U(A')`.** -/
theorem map_mem_maxUnram {y : AlgebraicClosure K} (hy : y ∈ maxUnram A K) : ι y ∈ maxUnram A' K' := by
  obtain ⟨L, hL, hyL⟩ := (Lefschetz.mem_maxUnram_iff A K y).1 hy
  have := hL.1
  have := hL.2.1
  obtain ⟨f, hsep, hspl⟩ := IsGalois.is_separable_splitting_field (F := K) (E := L)
  have : IsGalois K' (bcField (K' := K') f) := bcField_isGalois hsep
  exact (Lefschetz.mem_maxUnram_iff A' K' _).2 ⟨bcField f, ⟨inferInstance, inferInstance, bcField_unram hL f⟩,
    map_mem_bcField ι f ⟨y, hyL⟩⟩

end FunA

end

end EtPi1
end RamanujanPetersson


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

/-- At `∞`, `P(0) ≠ 0` keeps `P` out of the chart prime. -/
theorem algebraMap_notMem_chartPrime_inf
    (hΦ : ∀ a : Polynomial k, phiP1 j (P1.infPt k) (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
      algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a) (P : Polynomial k) (hP : P.coeff 0 ≠ 0) :
    algebraMap (Polynomial k) (CurveCoh.proChart A K (Polynomial k)) P ∉ chartPrime K j (P1.infPt k) hΦ := by
  intro h
  have hX := algebraMap_mem_chartPrime K j (P1.infPt k) hΦ X (X_mem_p1Pt_infPt k)
  obtain ⟨Q, hQ⟩ : X ∣ P - C (P.coeff 0) := X_dvd_sub_C
  have hC : algebraMap (Polynomial k) (CurveCoh.proChart A K (Polynomial k)) (C (P.coeff 0)) ∈
      chartPrime K j (P1.infPt k) hΦ := by
    have e : C (P.coeff 0) = P - X * Q := by rw [← hQ]; ring
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ h (Ideal.mul_mem_right _ _ hX)
  have hu : IsUnit (algebraMap (Polynomial k) (CurveCoh.proChart A K (Polynomial k)) (C (P.coeff 0))) :=
    (Polynomial.isUnit_C.2 (Ne.isUnit hP)).map _
  exact (chartPrime_isPrime K j (P1.infPt k) hΦ).ne_top (Ideal.eq_top_of_isUnit_mem _ hC hu)

end Chart

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_ChS =====
section

/-!
# S4-EtH2-C FL (d)+(e) on one chart: a separating map on sections of `jI_* S.X₃`

`(B, v)` an etale chart of `A¹ = Spec k[X]` over a closed point `t`. Given, for every prime `Q` over `t`, an
injection of `H¹(stab Q, (jI_* S.X₁)_η̄)` into a fixed `T`, **`exists_sep_chart`** gives `Ψ : Γ(B, jI_* S.X₃) → T`
such that `Ψ z = Ψ z'` makes the germ of `z - z'` at `v` liftable through `jI_* S.g`
(`exists_phiB` on the chart, `exists_inj_chart`, then the base injection).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.EtH2W.IPl RamanujanPetersson.CurveCoh

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **FL (d)+(e), one chart**: a map `Ψ : Γ(B, jI_* S.X₃) → T` whose fibres have liftable difference germs. -/
theorem exists_sep_chart (t : A1 k) (ht : IsClosed ({t} : Set (A1 k))) {U : Scheme.{0}} (jI : U ⟶ A1 k)
    [IsOpenImmersion jI] [Nonempty U] (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact)
    (hG : IsLisse Λ S.X₁) {T : Type}
    (hK : ∀ (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [Q.IsPrime],
      Q.comap (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) = t.asIdeal →
      ∃ F : H1 (galRep Λ ((push jI Λ).obj S.X₁) (GenBr.genPt k[X])) (stabQ k[X] Q) → T, Function.Injective F)
    (B : Type) [CommRing B] [IsDomain B] [Algebra k[X] B] [Algebra.Etale k[X] B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap k[X] B) = ⊥ →
      P₂.asIdeal.comap (algebraMap k[X] B) = ⊥ → P₁ = P₂)
    (v : Spec (CommRingCat.of B)) (hv : chMap k B v = t) :
    ∃ Ψ : ((push jI Λ).obj S.X₃).obj.obj (op (LT.specEt k[X] B)) → T,
      ∀ z z', Ψ z = Ψ z' → ∃ y,
        (((geomPtAt v).stalkF Λ).map ((res (LT.specEt k[X] B).hom Λ).map ((push jI Λ).map S.g))).hom y =
          GGerm.gg (geomPtAt v) ((res (LT.specEt k[X] B).hom Λ).obj ((push jI Λ).obj S.X₃))
            (EtFinite.resSec _ (LT.specEt k[X] B) (z - z')) := by
  have hAB := algebraMap_injective k B
  have : IsDedekindDomain B := isDedekindDomain_of_uniq k B huniq
  let _ : Algebra k B := ((algebraMap k[X] B).comp (algebraMap k k[X])).toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have hvc : IsClosed ({v} : Set (Spec (CommRingCat.of B))) :=
    Cech.isClosed_pt (T := LT.specEt k[X] B) v (by
      rw [show (LT.specEt k[X] B).hom v = t from hv]
      exact ht)
  have hmax : v.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal v).mp hvc
  have hresB : ∀ c : B, ∃ a : k[X], c - algebraMap k[X] B a ∈ v.asIdeal := by
    intro c
    let := Ideal.Quotient.field v.asIdeal
    have : Module.Finite k (B ⧸ v.asIdeal) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ v.asIdeal)
    obtain ⟨c0, hc0⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ v.asIdeal)).2
      (Ideal.Quotient.mk v.asIdeal c)
    refine ⟨algebraMap k k[X] c0, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← IsScalarTower.algebraMap_apply k k[X] B,
      Ideal.Quotient.mk_algebraMap, hc0, sub_self]
  have : Etale (gM k[X] B) := etale_chMap k B
  have : Nonempty (pullback (chMap k B) jI : Scheme.{0}) := by
    obtain ⟨p, ⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_preirreducible_inter
      (chMap k B).isOpenMap.isOpen_range jI.isOpenEmbedding.isOpen_range ⟨_, v, rfl⟩
      (Set.range_nonempty _)
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y (hx.trans hy.symm)
    exact ⟨z⟩
  obtain ⟨Φ, hΦ⟩ := exists_phiB k B v hvc (pullback.fst (chMap k B) jI)
    (S.map (res (pullback.snd (chMap k B) jI) Λ)) (hS.map_of_exact _) (PushBC.isLisse_res _ hG)
    (GamB k[X] B hAB v) (II_le_GamB k[X] B hAB v)
  obtain ⟨F₁, hF₁⟩ := exists_inj_chart k[X] B hAB v (fun b => GenPt.PP_res k B v hvc b) hresB jI S.X₁
  obtain ⟨F₂, hF₂⟩ := hK (IStab.QA k[X] B hAB v) (by
    rw [IStab.QA_comap]
    exact congrArg PrimeSpectrum.asIdeal hv)
  let q : ((push jI Λ).obj S.X₃).obj.obj (op (LT.specEt k[X] B)) →
      ((push (pullback.fst (chMap k B) jI) Λ).obj (S.map (res (pullback.snd (chMap k B) jI) Λ)).X₃).obj.obj
        (op (etId _)) := fun z =>
    (((PushBC.pushResBC (chMap k B) jI Λ).hom.app S.X₃).hom.app (op (etId _))).hom
      (EtFinite.resSec _ (LT.specEt k[X] B) z)
  have hq : ∀ z z', q (z - z') = q z - q z' := fun z z' => by
    simp only [q, EtFinite.resSec, map_sub]
    exact map_sub _ _ _
  refine ⟨fun z => F₂ (F₁ (Φ (PtSec.ofSec (q z)))), fun z z' h => ?_⟩
  obtain ⟨y, hy⟩ := hΦ _ _ (hF₁ (hF₂ h))
  refine exists_pre_of_natIso _ (PushBC.pushResBC (chMap k B) jI Λ) S.g _ ⟨y, hy.trans ?_⟩
  have e1 : (((geomPtAt v).stalkF Λ).map ((PushBC.pushResBC (chMap k B) jI Λ).hom.app S.X₃)).hom
      (GGerm.gg (geomPtAt v) ((res (LT.specEt k[X] B).hom Λ).obj ((push jI Λ).obj S.X₃))
        (EtFinite.resSec _ (LT.specEt k[X] B) (z - z'))) =
      GGerm.gg (geomPtAt v) _ (q (z - z')) :=
    GGerm.map_gg (geomPtAt v) ((PushBC.pushResBC (chMap k B) jI Λ).hom.app S.X₃)
      (EtFinite.resSec _ (LT.specEt k[X] B) (z - z'))
  refine Eq.trans ?_ e1.symm
  rw [Functor.map_sub, ModuleCat.hom_sub, LinearMap.sub_apply, ← gg_eq_ofSec, ← gg_eq_ofSec, hq]
  unfold GGerm.gg
  exact (map_sub _ _ _).symm

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Cmn =====
section

/-!
# S4-EtH2-C FL (b): finitely many germs on one common chart

* `exists_common`: finitely many objects of a cofiltered category have a common lower bound;
* **`exists_sep_germs`**: for finitely many germs `x i` at a closed point `t` of `A¹` of `jI_* S.X₃`, a map
  `f : ι → T` with `f i = f j → x i - x j ∈ range (jI_* S.g)_t` (common chart via `GenPt.exists_chart_lift`,
  then `exists_sep_chart` and `germ_mem_range`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.CurveCoh

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **FL (b)**: finitely many germs of `jI_* S.X₃` at `t` are separated modulo `range (jI_* S.g)_t` by a map
to `T`. -/
theorem exists_sep_germs (t : A1 k) (ht : IsClosed ({t} : Set (A1 k))) {U : Scheme.{0}} (jI : U ⟶ A1 k)
    [IsOpenImmersion jI] [Nonempty U] (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact)
    (hG : IsLisse Λ S.X₁) {T : Type}
    (hK : ∀ (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [Q.IsPrime],
      Q.comap (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) = t.asIdeal →
      ∃ F : H1 (galRep Λ ((push jI Λ).obj S.X₁) (GenBr.genPt k[X])) (stabQ k[X] Q) → T, Function.Injective F)
    {ι : Type} [Finite ι] (x : ι → ((geomPtAt t).stalkF Λ).obj ((push jI Λ).obj S.X₃)) :
    ∃ f : ι → T, ∀ i j, f i = f j →
      ∃ y, (((geomPtAt t).stalkF Λ).map ((push jI Λ).map S.g)).hom y = x i - x j := by
  have hrep : ∀ i, ∃ (W : (A1 k).Etale) (a : (geomPtAt t).point.fiber.obj W)
      (z : ((push jI Λ).obj S.X₃).obj.obj (op W)),
      ((geomPtAt t).point.toPresheafFiber W a ((push jI Λ).obj S.X₃).obj).hom z = x i := fun i => by
    obtain ⟨W, a, z, hz⟩ := (geomPtAt t).point.toPresheafFiber_jointly_surjective (x i)
    exact ⟨W, a, z, hz⟩
  choose W a z hz using hrep
  obtain ⟨E, hE⟩ := exists_common (fun i => (geomPtAt t).point.fiber.elementsMk (W i) (a i))
  let g : ∀ i, E ⟶ (geomPtAt t).point.fiber.elementsMk (W i) (a i) := fun i => (hE i).some
  obtain ⟨B, _, _, _, Fm, a', hFa, huniq⟩ := GenPt.exists_chart_lift (A := k[X]) (t := t) E.1 E.2
  obtain ⟨v, hv, hva⟩ : ∃ v : Spec (CommRingCat.of B), chMap k B v = t ∧ Cech.fpt t a' = v :=
    ⟨_, Cech.fib_over t a', rfl⟩
  subst hv
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨v⟩
  have : IsDedekindDomain B := isDedekindDomain_of_uniq k B huniq
  obtain ⟨Ψ, hΨ⟩ := exists_sep_chart k _ ht jI S hS hG hK B huniq v rfl
  let z' : ι → ((push jI Λ).obj S.X₃).obj.obj (op (LT.specEt k[X] B)) := fun i =>
    (((push jI Λ).obj S.X₃).obj.map (Fm ≫ (g i).1).op).hom (z i)
  have hz' : ∀ i, ((geomPtAt (chMap k B v)).point.toPresheafFiber (LT.specEt k[X] B) a'
      ((push jI Λ).obj S.X₃).obj).hom (z' i) = x i := by
    intro i
    have ha : (geomPtAt (chMap k B v)).point.fiber.map (Fm ≫ (g i).1) a' = a i := by
      rw [Functor.map_comp, types_comp_apply, hFa]
      exact (g i).2
    have hw := congrArg (fun f => ModuleCat.Hom.hom f (z i))
      ((geomPtAt (chMap k B v)).point.toPresheafFiber_w (Fm ≫ (g i).1) a' ((push jI Λ).obj S.X₃).obj)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
    rw [← hz i, ← ha, ← hw]
  refine ⟨fun i => Ψ (z' i), fun i j h => ?_⟩
  have : Etale (LT.specEt k[X] B).hom := (LT.specEt k[X] B).prop
  have : Subsingleton (Gal ((LT.specEt k[X] B).hom v)) := CurveHn.gal_closed k k[X] (chMap k B v) ht
  obtain ⟨y, hy⟩ := germ_mem_range ((push jI Λ).map S.g) (LT.specEt k[X] B) v a' hva (z' i - z' j)
    (hΨ _ _ h)
  refine ⟨y, hy.trans ?_⟩
  rw [map_sub]
  exact congrArg₂ (· - ·) (hz' i) (hz' j)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtPi1Geo_Fm =====
section

/-!
# S4-EtPi1Geo, part (2): the prime matching at `∞`

Given a ring isomorphism `ι : K_U ≃ K_U^{F_q}` (`maxUnram A K ≃+* maxUnram R_fin 𝔽_q(T)`) carrying the chart
algebra at `∞` into `R_∞`-integral elements (`hgen`) and `s ↦ s(1/T)` on `𝔽_q[u]` (`hev`), `fMap` maps the
`K`-pro-chart `proChart A K k[X]` into the `𝔽_q`-pro-chart at `∞`; **`primeInf`** (`locIdeal` of the chart
prime `P_∞`) is a boundary prime of `𝔽_q(T)` and, for `r` compatible with `ι`, **`mem_inertia_primeInf_iff`**:
`r σ ∈ I(primeInf) ↔ σ ∈ I(P_∞)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  Polynomial CurveCoh Places

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j (P1.infPt k) (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)
  (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]
  (ι : maxUnram A K ≃+* MF Fq)
  (hgen : ∀ a : Polynomial k, IsIntegral (Rinf Fq (RatFunc Fq)) (ι (algebraMap (Polynomial k) (maxUnram A K) a)))
  (hev : ∀ s : Fq[X], ι (algebraMap (Polynomial k) (maxUnram A K) (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s))

include hΦ in
theorem hS_inf : ∀ s ∈ SmInf K, s ∉ chartPrime K j (P1.infPt k) hΦ := by
  rintro _ ⟨P, hP, rfl⟩
  exact algebraMap_notMem_chartPrime_inf K j hΦ P hP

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

/-- The wild inertia `G_1 ≤ DL L`. -/
abbrev WL (L : FL k) : Subgroup (DL k L) :=
  (AbsWild.locData k (h0I k) (hkI k) L).ramFn.lower 1

theorem fL_mem_inertia {σ : Gal (GenBr.genPt k[X])} (hσ : σ ∈ GenPt.II k[X] (tInf k)) (L : FL k) :
    fL k L σ ∈ DL k L :=
  AbsWild.rst_mem_inertia_of_stab k (h0I k) (hkI k) (fun y => by
    have h5 := (GenPt.mem_II k[X] (tInf k) σ).1 hσ y
    rw [AbsWild.galB_conj_eq_smul] at h5
    exact h5) L

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcEx =====
section

/-!
# S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor

For a compactification `c` and `hcMapU c a n : H^n_c(X, F) →+ H^n_c(X, G)` (S4-EtArith-A):
`hcMapU_id`, `hcMapU_comp`, `hcMapU_zero`, `hcMapU_add`, `hcMapU_sum`.
(The long exact sequence is in `Def_RP_EtH2C_HcLes`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem hcMapU_id (F : EtSh Λ X) (n : ℕ) (x : c.Hc Λ Set.univ F n) : hcMapU Λ c (𝟙 F) n x = x := by
  rw [hcMapU_apply, Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact Ext.comp_mk₀_id x

theorem hcMapU_comp {F G H : EtSh Λ X} (a : F ⟶ G) (b : G ⟶ H) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c (a ≫ b) n x = hcMapU Λ c b n (hcMapU Λ c a n x) := by
  rw [hcMapU_apply, hcMapU_apply, hcMapU_apply, ext_comp_mk₀_comp_mk₀, ← Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem hcMapU_add {F G : EtSh Λ X} (a b : F ⟶ G) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c (a + b) n x = hcMapU Λ c a n x + hcMapU Λ c b n x := by
  rw [hcMapU_apply, hcMapU_apply, hcMapU_apply, Preadditive.add_comp, Preadditive.comp_add,
    Functor.map_add, Ext.mk₀_add, Ext.comp_add]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcL =====
section

/-!
# S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear

`hcMapU_smul'` and the bundled `hcMapUL c a n : H^n_c(X, F) →ₗ[Λ] H^n_c(X, G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLin

universe u

section Smul

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem hcMapU_smul' {F G : EtSh Λ X} (a : F ⟶ G) (r : Λ) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c (r • a) n x = r • hcMapU Λ c a n x := by
  rw [hcMapU_apply, hcMapU_apply, Linear.smul_comp, Linear.comp_smul,
    CategoryTheory.Functor.map_smul, Ext.mk₀_smul, Ext.comp_smul]

end Smul

end RamanujanPetersson.EtH2C

end

end


