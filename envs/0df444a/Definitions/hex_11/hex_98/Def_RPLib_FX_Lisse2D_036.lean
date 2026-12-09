-- Prove2me | Definitions.hex_11.hex_98.Def_RPLib_FX_Lisse2D_036
-- name    : RPLib_FX_Lisse2D_036
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:07:58.042365+00:00
-- url     : https://prove2.me/theorems/11988c54-2df4-581c-bbfe-42441dd33283
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 036
-- statement:
--   File 036 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
--   * `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
--   * `S4.Def_RP_Kummer_Ram`: S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations
--   * `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
--   * `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
--   * `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
--   * `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
--   * `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
--   * `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
--   * `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_CP4a_Lef`: S4-CP4a, part d2 (curve): the Lefschetz identity mod `l^n` for constant coefficients (Core B as a hypothesis)
--   * `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
--   * `S4.Def_RP_JacFrob_Sig`: S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`
--   * `S4.Def_RP_JacDivisors_L`: S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
--   * `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
--   * `S4.Def_RP_ThetaCube_Pull`: S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor
--   * `S4.Def_RP_CdOne_Trans`: S4-PD (3)(iii), part T: transport of `HypL` to `π₁^geo`
--   * `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
--   * `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
--   * `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
--   * `S4.Def_RP_CupDuality_GysD`: S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--   * `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
--   * `S4.Def_RP_GOS_B_Inst`: S4-GOS-B, part Inst: the cotrace data of a two-chart extension
--   * `S4.Def_RP_Swan_GlobC`: S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`
--   * `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
--   * `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
--   * `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
--   * `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
--   * `S4.Def_RP_Swan_GlobASF1`: S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)
--   * `S4.Def_RP_EtOrth_AsDat`: S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`
--   * `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_4a.hex_1a.Def_RPLib_FX_Lisse2D_027
import Definitions.hex_7a.hex_66.Def_RPLib_FX_Lisse2D_028
import Definitions.hex_ee.hex_77.Def_RPLib_FX_Lisse2D_030

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 036

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
* `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
* `S4.Def_RP_Kummer_Ram`: S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations
* `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
* `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
* `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
* `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
* `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
* `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
* `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_CP4a_Lef`: S4-CP4a, part d2 (curve): the Lefschetz identity mod `l^n` for constant coefficients (Core B as a hypothesis)
* `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
* `S4.Def_RP_JacFrob_Sig`: S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`
* `S4.Def_RP_JacDivisors_L`: S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
* `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
* `S4.Def_RP_ThetaCube_Pull`: S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor
* `S4.Def_RP_CdOne_Trans`: S4-PD (3)(iii), part T: transport of `HypL` to `π₁^geo`
* `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
* `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
* `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
* `S4.Def_RP_CupDuality_GysD`: S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
* `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
* `S4.Def_RP_GOS_B_Inst`: S4-GOS-B, part Inst: the cotrace data of a two-chart extension
* `S4.Def_RP_Swan_GlobC`: S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`
* `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
* `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
* `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
* `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
* `S4.Def_RP_Swan_GlobASF1`: S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)
* `S4.Def_RP_EtOrth_AsDat`: S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`
* `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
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

instance pi1geo_compactSpace : CompactSpace (pi1geo A K q) :=
  isCompact_iff_compactSpace.mp (pi1geo_isClosed A K q).isCompact

/-- `φ ∈ π₁(U)` is an (arithmetic) Frobenius lift: `φ x = x^q` on constants. -/
def IsFrobLift (φ : Pi1 A K) : Prop := ∀ x : maxUnram A K, IsConst q x → φ x = x ^ q

/-! ## Boundary points and their inertia -/

section Boundary

end Boundary

/-! ## Curve cohomology and the geometric Frobenius -/

section Cohomology

variable {A K} {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)] {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Pi1 A K) M)

/-- `H⁰(U ⊗ 𝔽̄_q, M)`. -/
abbrev curveH0 : Submodule Λ M := H0 ρ (pi1geo A K q)

/-- `H¹(U ⊗ 𝔽̄_q, M)` (continuous cohomology of `π₁^geo`). -/
abbrev curveH1 : Type := H1 ρ (pi1geo A K q)

/-- `H²_c(U ⊗ 𝔽̄_q, M) := M_{π₁^geo}` (review R2; the twist `(-1)` is carried by the Frobenius). -/
abbrev curveH2c : Type := H2c ρ (pi1geo A K q)

/-- GEOMETRIC Frobenius on `H⁰`: `F = T_{φ⁻¹}` for an arithmetic Frobenius lift `φ`. -/
def geomFrobH0 (φ : Pi1 A K) : curveH0 q ρ →ₗ[Λ] curveH0 q ρ := frobH0 ρ (pi1geo A K q) φ⁻¹

/-- GEOMETRIC Frobenius on `H¹`. -/
def geomFrobH1 (φ : Pi1 A K) : curveH1 q ρ →ₗ[Λ] curveH1 q ρ := frobH1 ρ (pi1geo A K q) φ⁻¹

/-- GEOMETRIC Frobenius on `H²_c = M_{π₁^geo}(-1)`: `q • ρ(φ⁻¹)`. -/
def geomFrobH2c (φ : Pi1 A K) : curveH2c q ρ →ₗ[Λ] curveH2c q ρ := frobH2c ρ (pi1geo A K q) φ⁻¹ (q : Λ)

/-! ## Lisse coefficients -/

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

-- ===== S4.Def_RP_Kummer_Const =====
section

/-!
# S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory

`K` of characteristic `p`, `q = p ^ e` (`e > 0`), `A` any ring with `K = Frac`-like algebra `A → K` (no hypothesis on
`A` is needed: constant extensions are unramified over every `A`).

* `constLevel K p k = K(roots of X^(p^k) - X)` is a finite Galois subextension of `K̄/K` with trivial inertia at every
  prime of the integral closure of `A` (`constLevel_mem_unramSet`): an inertia element `σ` moves a root `s` to a root,
  `σ s - s` is again a root (Frobenius is additive), hence `0` or a unit, and it lies in the prime;
* `mem_maxUnram_of_isConst`: every constant of `K̄` lies in `K_U = maxUnram A K`;
* `exists_zeta`: for `N` prime to `p` there is a primitive `N`-th root of unity `ζ ∈ K_U` which is a constant;
  `zeta_fixed`: `π₁^geo` fixes it; `frobLift_zeta`: an arithmetic Frobenius lift sends `ζ ↦ ζ ^ q`;
* `curveKummerEquiv`: `H¹(U ⊗ 𝔽̄, ZMod N) ≃ rad / (π₁^geo-fixed units)`, and `geomFrobH1_kclass`:
  `F [kchar α] = q • [kchar (φ⁻¹ α)]` for the GEOMETRIC Frobenius of `Def_RP_CurveCoh_Curve` (review R4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh Polynomial

noncomputable section

section Level

end Level

section Zeta

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {e : ℕ} (N : ℕ) [NeZero N]

variable {A K p N}

/-- An arithmetic Frobenius lift sends a constant primitive root `ζ` to `ζ ^ q`. -/
theorem frobLift_zeta {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ N) (hc : IsConst (p ^ e) ζ) {φ : Pi1 A K}
    (hφ : IsFrobLift A K (p ^ e) φ) : φ ζ = epow ζ ((p ^ e : ℕ) : ZMod N) := by
  rw [hφ ζ hc, epow, ZMod.val_natCast, pow_mod_N hζ]

end Zeta

section Curve

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {q N : ℕ} [NeZero N] {ζ : maxUnram A K}
  (hζ : IsPrimitiveRoot ζ N) (hζΓ : ∀ σ ∈ pi1geo A K q, σ ζ = ζ)

/-- **Geometric Frobenius on Kummer classes over the curve** (review R4): for an arithmetic Frobenius lift `φ`,
`F [kchar α] = q • [kchar (φ⁻¹ α)]`. -/
theorem geomFrobH1_kclass {φ : Pi1 A K} (hφ : φ ζ = epow ζ (q : ZMod N)) {q' : ZMod N}
    (hq : (q : ZMod N) * q' = 1) {α : (maxUnram A K)ˣ} (hα : α ∈ rad (pi1geo A K q) N) :
    geomFrobH1 q (triv K (maxUnram A K) N) φ (kclass hζ hζΓ hα) =
      (q : ZMod N) • kclass hζ hζΓ (rad_map φ⁻¹ hα) :=
  geomFrob_kclass hζ hζΓ φ hφ hq hα

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S3.RR_A =====
section

/-!
# Riemann-Roch, part A: the abstract repartition (adele) calculus

Weil's proof of Riemann-Roch (Stichtenoth, *Algebraic Function Fields and Codes*, ch. 1) with
repartitions whose entries lie in `F` itself (no completions).  Everything here is ABSTRACT:
a field `F` over a finite field `Fq` with a family `v : ι → Valuation F ℤᵐ⁰` of valuations
(the places) and degrees `deg : ι → ℕ`.  The axioms used are collected in `Data.Axioms`;
part C discharges them for function fields (`RamanujanPetersson.Places`).

All index bookkeeping is done with `AddSubgroup.relIndex` (unconditionally multiplicative,
`0` encodes an infinite index) and converted to `Module.finrank` only for `L(D)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

/-! ### Group-theoretic index lemmas -/

section Index

end Index

/-! ### Exponential helpers -/

/-! ### Abstract data -/

namespace Data

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! #### Divisors -/

/-! #### Balls, adeles and Riemann-Roch spaces -/

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

variable [Fintype Fq]

variable {d}

theorem rI_LD_mul (hd : d.Axioms0) {D D' : ι →₀ ℤ} (h : D ≤ D') :
    rI (d.LD D) (d.LD D') * rI (d.AD D ⊔ d.Fs) (d.AD D' ⊔ d.Fs) =
      Fintype.card Fq ^ (d.degD D' - d.degD D).toNat := by
  have := hd.nonempty
  rw [d.rI_LD, ← rI_split _ (d.AD_mono h), rI_AD_le hd h]

end Data

end RamanujanPetersson.RR


end

-- ===== S3.SB_GalA =====
section

/-!
# S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound

For a function field `E` over `Fq` that is Galois over `K = RatFunc Fq` with group `G`:
* `G` acts on `Rfin Fq E` (`galActRfin`), invariantly over `Fq[X]` (`isInvariant_poly`);
* an `L`-valued point `y` with `y ∘ g = Frob^m ∘ y` has a kernel `P` on which `g f ≡ f ^ (q ^ m)`
  (`valuation_twist_lt`), so twisted Stepanov bounds the number of such points
  (`card_twisted_le`): `N(g) ≤ ℓ0 (q ^ m + (2 g_E + 1) q ^ (m/2))`;
* if `ℓ0 ∣ m`, `N(g) = 0` unless `g` fixes the constant field (`fix_const_of_twist`).
-/

set_option autoImplicit false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

/-- Fixed points of the full Galois group in `Rfin` are polynomials. -/
theorem isInvariant_poly [IsGalois (RatFunc Fq) E] :
    Algebra.IsInvariant Fq[X] (Places.Rfin Fq E) (E ≃ₐ[RatFunc Fq] E) := by
  refine ⟨fun b hb => ?_⟩
  have hfix : ∀ g : E ≃ₐ[RatFunc Fq] E, g (b : E) = b := fun g => congrArg Subtype.val (hb g)
  have hmem : (b : E) ∈ (⊥ : IntermediateField (RatFunc Fq) E) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField (RatFunc Fq) E)]
    exact fun g => hfix g
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  have hint : IsIntegral Fq[X] c := by
    have h2 : IsIntegral Fq[X] (b : E) := b.2
    rw [← hc] at h2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom Fq[X] (RatFunc Fq) E)
      (algebraMap (RatFunc Fq) E).injective).mp h2
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨a, Subtype.ext ?_⟩
  rw [← hc, ← ha, ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) E]
  rfl

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_PicDescent_B4 =====
section

/-!
# S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field

`Ω` any field over the finite field `Fq` (`q = #Fq`).
* `frobPow Fq Ω n`: the `n`-th power of the arithmetic (`q`-power) Frobenius, `x ↦ x ^ q ^ n`.
* `Lc Fq Ω n`: its fixed field `{x | x ^ q ^ n = x}`; finite for `n ≠ 0`; when `Ω` is algebraically closed it has
  `q ^ n` elements and `[L_n : Fq] = n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Polynomial

section Frob

variable (Fq : Type*) [Field Fq] [Fintype Fq] (Ω : Type*) [Field Ω] [Algebra Fq Ω]

theorem finrank_Lc [IsAlgClosed Ω] {n : ℕ} (hn : n ≠ 0) : Module.finrank Fq (Lc Fq Ω n) = n := by
  have : NeZero n := ⟨hn⟩
  have h1 := Module.card_eq_pow_finrank (K := Fq) (V := Lc Fq Ω n)
  rw [Fintype.card_eq_nat_card, card_Lc Fq Ω hn] at h1
  exact (Nat.pow_right_injective Fintype.one_lt_card h1).symm

end Frob

section Ext

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

/-- The inclusion `L_n → F_n`. -/
noncomputable def LtoF (n : ℕ) : Lc Fq Ω n →+* Fc Fq F Ω n where
  toFun x := ⟨x, mem_Fc_of_mem_Lc x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable instance algebra_LF (n : ℕ) : Algebra (Lc Fq Ω n) (Fc Fq F Ω n) :=
  (LtoF Fq F Ω n).toAlgebra

theorem coe_algebraMap_LF {n : ℕ} (x : Lc Fq Ω n) :
    ((algebraMap (Lc Fq Ω n) (Fc Fq F Ω n) x : Fc Fq F Ω n) : Ω) = x := rfl

instance isScalarTower_LF (n : ℕ) : IsScalarTower Fq (Lc Fq Ω n) (Fc Fq F Ω n) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl

instance finiteDimensional_Fc (n : ℕ) [NeZero n] : FiniteDimensional F (Fc Fq F Ω n) := by
  have : Finite (Lc Fq Ω n : Set Ω) := finite_Lc Fq Ω n
  exact IntermediateField.finiteDimensional_adjoin fun x hx =>
    ((isSeparable_of_mem_Lc hx).tower_top F).isIntegral

instance isSeparable_Fc (n : ℕ) [NeZero n] : Algebra.IsSeparable F (Fc Fq F Ω n) :=
  (IntermediateField.isSeparable_adjoin_iff_isSeparable F Ω).2 fun _ hx =>
    (isSeparable_of_mem_Lc hx).tower_top F

theorem Fc_eq_adjoin (n : ℕ) [NeZero n] :
    Fc Fq F Ω n = IntermediateField.adjoin F {((pbL Fq Ω n).gen : Ω)} := by
  apply le_antisymm
  · rw [Fc, IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨f, -, hf⟩ := (pbL Fq Ω n).exists_eq_aeval ⟨y, hy⟩
    have hy' : y = aeval ((pbL Fq Ω n).gen : Ω) f := by
      have := congrArg (Lc Fq Ω n).val hf
      rw [← Polynomial.aeval_algHom_apply] at this
      exact this
    have h2 : aeval ((pbL Fq Ω n).gen : Ω) (f.map (algebraMap Fq F)) ∈
        IntermediateField.adjoin F {((pbL Fq Ω n).gen : Ω)} :=
      IntermediateField.algebra_adjoin_le_adjoin F _ (Polynomial.aeval_mem_adjoin_singleton F _)
    rw [Polynomial.aeval_map_algebraMap] at h2
    rw [hy']
    exact h2
  · exact IntermediateField.adjoin_simple_le_iff.2 (mem_Fc_of_mem_Lc (pbL Fq Ω n).gen.2)

section FF

variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The separating element `x` of `F`, inside `F_n`. -/
noncomputable def xc (n : ℕ) : Fc Fq F Ω n := algebraMap F (Fc Fq F Ω n) (RR.xF Fq F)

noncomputable instance algebra_polyF (n : ℕ) : Algebra (Lc Fq Ω n)[X] (Fc Fq F Ω n) :=
  (aeval (xc Fq F Ω n)).toRingHom.toAlgebra

theorem algebraMap_polyF {n : ℕ} (p : (Lc Fq Ω n)[X]) :
    algebraMap (Lc Fq Ω n)[X] (Fc Fq F Ω n) p = aeval (xc Fq F Ω n) p := rfl

instance isScalarTower_polyF (n : ℕ) :
    IsScalarTower (Lc Fq Ω n) (Lc Fq Ω n)[X] (Fc Fq F Ω n) :=
  IsScalarTower.of_algebraMap_eq fun a => (aeval_C (xc Fq F Ω n) a).symm

theorem transcendental_xF : Transcendental Fq (RR.xF Fq F) := by
  rw [transcendental_iff_injective]
  intro p p' h
  rw [RR.aeval_xF, RR.aeval_xF] at h
  exact FaithfulSMul.algebraMap_injective Fq[X] F h

end FF

end Ext

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_Ram =====
section

/-!
# S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations

* `ramificationIdx_eq_one`: every nonzero prime of `B_L` (`L ∈ unramSet A K`, `A` Dedekind with fraction field `K`, perfect
  residue fields at the maximal ideals) has ramification index `1` over `A` (trivial inertia, `Ideal.card_inertia_eq_ramificationIdxIn`).
* `dvd_log_valuation`: `M ≤ L` both in `unramSet`, `α ∈ L`, `α ^ N = a ∈ M`: `N ∣ log v(a)` at every prime `v` of
  `B_M` (tower `Ideal.ramificationIdx_tower` + `valuation_liesOver`).
* `dvd_log_valuation_of_mem_maxUnram`: the same for `α ∈ maxUnram A K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain

namespace RamanujanPetersson
namespace Kummer

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]

/-- **Kummer radicals in unramified extensions have `N`-divisible valuations.** -/
theorem dvd_log_valuation {M L : IntermediateField K (AlgebraicClosure K)} (hML : M ≤ L) (hM : M ∈ unramSet A K)
    (hL : L ∈ unramSet A K) (hperf : ∀ (p : Ideal A) [p.IsMaximal], PerfectField p.ResidueField)
    {N : ℕ} {α : AlgebraicClosure K} (hαL : α ∈ L) {a : M} (hα : α ^ N = (a : AlgebraicClosure K))
    [IsDedekindDomain (integralClosure A M)] [IsFractionRing (integralClosure A M) M]
    (v : HeightOneSpectrum (integralClosure A M)) : (N : ℤ) ∣ WithZero.log (v.valuation M a) := by
  have := hM.1
  have := hL.1
  have := hL.2.1
  have : IsFractionRing (integralClosure A L) L := integralClosure.isFractionRing_of_finite_extension (A := A) K L
  have : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain (A := A) (K := K) (L := L)
  letI : Algebra (integralClosure A M) (integralClosure A L) := (incl A K hML).toRingHom.toAlgebra
  letI : SMul (integralClosure A M) (integralClosure A L) := Algebra.toSMul
  letI : Algebra M L := (IntermediateField.inclusion hML).toRingHom.toAlgebra
  letI : Algebra (integralClosure A M) L :=
    ((algebraMap M L).comp (algebraMap (integralClosure A M) M)).toAlgebra
  have : @IsScalarTower (integralClosure A M) M L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : @IsScalarTower (integralClosure A M) (integralClosure A L) L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A (integralClosure A M) (integralClosure A L) :=
    IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext (Subtype.ext rfl))
  have : Module.IsTorsionFree (integralClosure A M) (integralClosure A L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : integralClosure A L => ((z : L) : AlgebraicClosure K)) h))
  have : Algebra.IsIntegral (integralClosure A M) (integralClosure A L) :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral (R := A) x).tower_top⟩
  have : Module.Flat (integralClosure A M) (integralClosure A L) := inferInstance
  obtain ⟨w, rfl⟩ := PicDescent.exists_under_eq (A := integralClosure A M) (B := integralClosure A L) v
  have he : w.asIdeal.ramificationIdx (integralClosure A M) = 1 := by
    have h1 := ramificationIdx_eq_one A hL hperf w.asIdeal w.ne_bot
    rw [Ideal.ramificationIdx_tower (R := A) (w.under (integralClosure A M)).asIdeal w.asIdeal] at h1
    exact Nat.dvd_one.1 ⟨_, h1.symm.trans (mul_comm _ _)⟩
  have he' : (w.under (integralClosure A M)).asIdeal.ramificationIdx' w.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (integralClosure A M)).ne_bot]
    exact he
  have hval := HeightOneSpectrum.valuation_liesOver L (w.under (integralClosure A M)) w a
  rw [he', pow_one] at hval
  have hαa : algebraMap M L a = (⟨α, hαL⟩ : L) ^ N := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact hα.symm
  rw [hval, hαa, map_pow, WithZero.log_pow]
  exact ⟨_, nsmul_eq_mul _ _⟩

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_Lev =====
section

/-!
# S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`

`A = Rfin(F)`, `K = F`, `F_m = Fc Fq F K̄ m ⊆ K̄ = AlgebraicClosure F`.

* `valuation_comap`: valuations are transported along a ring isomorphism of Dedekind domains that commutes with the maps to
  a common fraction field.
* `isIntegral_iff_mem_Rfin` (constant field extension `F'/F`): `x ∈ F'` is integral over `Rfin(F)` iff `x ∈ Rfin(F')`.
* `Fc_eq_constLevel`: `F_m = constLevel F p (e m)` when `#Fq = p ^ e`; `Fc_mem_unramSet`.
* `perfect_Rfin`: residue fields of `Rfin(F)` at maximal ideals are perfect (finite).
* `forall_dvd_ord_iff`: for `a ∈ F_m^×` and `N` invertible: `N ∣ ord_v a` at every finite place `v` of `F_m` iff every
  `N`-th root of `a` lies in `K_U = maxUnram (Rfin F) F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain
open scoped Polynomial

namespace RamanujanPetersson
namespace Kummer

noncomputable section

section Transport

end Transport

section Generic

open PicDescent Places

end Generic

section GenericLev

end GenericLev

section Lev

open PicDescent Places

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F} {p e : ℕ} [Fact p.Prime] [CharP F p]

theorem Fc_mem_unramSet (hq : Fintype.card Fq = p ^ e) (he : 0 < e) (m : ℕ) [NeZero m] :
    Fc Fq F (AlgebraicClosure F) m ∈ unramSet (Rfin Fq F) F := by
  rw [Fc_eq_constLevel hq (Nat.mul_pos he (NeZero.pos m))]
  exact constLevel_mem_unramSet (Rfin Fq F) (Nat.mul_pos he (NeZero.pos m))

end Lev

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_ParSuf =====
section

/-!
# S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary

* `map_shortExact_of_epi` (generic): a right adjoint keeps a short exact sequence short exact once the last map
  stays epi;
* `epi_push_stalk_range`: over `j u`, `j_* φ` is epi on stalks when `φ` is epi at `u` (`pushStkIso_natural`);
* `epi_push_stalk_bdry`: at a boundary point `s`, `(j_* g)_s̄` is epi once an `I_s`-fixed vector maps to `1`
  (`stalkEquivInert'`, `spHom'_natural`, every element of `(Λ_U)_η̄` is a multiple of `1`);
* **`epi_push`**: `j_* g` is epi when `g` is epi and every boundary point has an inertia-fixed lift of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParSuf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.SpPr

section Adj

end Adj

section Range

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- Over a point of `U`, `j_*` keeps stalk maps epi. -/
theorem epi_push_stalk_range {F F' : EtSh Λ U} (φ : F ⟶ F') (u : U)
    (hφ : Epi (((geomPtAt u).stalkF Λ).map φ)) :
    Epi (((geomPtAt (j u)).stalkF Λ).map ((push j Λ).map φ)) := by
  rw [(Iso.eq_comp_inv (PushStk.pushStkIso j u F')).2 (PushStk.pushStkIso_natural j u φ)]
  infer_instance

end Range

section Bdry

end Bdry

end RamanujanPetersson.EtCompact.ParSuf

end

end

-- ===== S4.Def_RP_PicDescent_C2 =====
section

/-!
# S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`

`F_n = Fc Fq F Ω n` over `L_n = Lc Fq Ω n` (`Ω` algebraically closed, `#L_n = q ^ n`).
* `numPoints_Fc`: `N_k(F_n) = N_{nk}(F)`.
* `classNumber_Fc`: for any multiset `c` with `N_m(F) = 1 + q^m - Σ c_i^m` (`m ≥ 1`),
  `#Pic⁰(F_n) = Π (1 - c_i ^ n)`.
* `Lpoly c n = Π (1 - c_i^n t)`, the `L`-polynomial of `F_n`; `classNumber_Fc_zeta`: with the zeta multiset of
  `F` (`|c_i| ≤ √q`, at most `2g` roots), `h_n = #Pic⁰(F_n) = L_n(1) = Π (1 - c_i ^ n)` for every `n ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Polynomial

section ClassNumber

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω] [IsAlgClosed Ω]

theorem card_Lc_fintype (n : ℕ) [NeZero n] :
    Fintype.card (Lc Fq Ω n) = Fintype.card Fq ^ n := by
  rw [← Nat.card_eq_fintype_card, card_Lc Fq Ω (NeZero.ne n)]

end ClassNumber

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_E1 =====
section

/-!
# S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools

* `hos_ext_ord`, `place_ext_ord`: a place is determined by its order function (and its side);
* `ringHom_ext_of_constExt`: a ring map out of `F' = L ⊗ F` is determined on `F` and on `L`;
* for `n ∣ N` (instance `Fact (n ∣ N)`): `Lc_le`, `Fc_le`, the inclusion algebras `L_n → L_N`, `F_n → F_N`,
  `L_n → F_N` with their towers, `pbLL : PowerBasis L_n L_N`, and
  **`isConstExt_pair hk : RR.IsConstExt L_n F_n L_N F_N (pbLL ..).basis`** (`F_N / F_n` is again a constant
  field extension, so all of parts C and D apply to it);
* Frobenius bookkeeping: `frobL_LL_apply` (`x ↦ x ^ (q ^ n)`), `frobL_pow_apply`, `frobL_algebraMap_LL`.
-/

set_option autoImplicit false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section ExtTools

end ExtTools

section Pair

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable {n N : ℕ}

variable {Fq F Ω} in
theorem Fc_le (hnN : n ∣ N) : Fc Fq F Ω n ≤ Fc Fq F Ω N :=
  IntermediateField.adjoin_le_iff.2 fun _ hx => mem_Fc_of_mem_Lc (Lc_le hnN hx)

noncomputable instance algLL [Fact (n ∣ N)] : Algebra (Lc Fq Ω n) (Lc Fq Ω N) :=
  (IntermediateField.inclusion (Lc_le (Fact.out : n ∣ N))).toRingHom.toAlgebra

noncomputable instance algFF [Fact (n ∣ N)] : Algebra (Fc Fq F Ω n) (Fc Fq F Ω N) :=
  (IntermediateField.inclusion (Fc_le (Fact.out : n ∣ N))).toRingHom.toAlgebra

noncomputable instance algLF [Fact (n ∣ N)] : Algebra (Lc Fq Ω n) (Fc Fq F Ω N) :=
  ((algebraMap (Lc Fq Ω N) (Fc Fq F Ω N)).comp (algebraMap (Lc Fq Ω n) (Lc Fq Ω N))).toAlgebra

variable [Fact (n ∣ N)]

theorem coe_algebraMap_LL (x : Lc Fq Ω n) : ((algebraMap (Lc Fq Ω n) (Lc Fq Ω N) x : Lc Fq Ω N) : Ω) = x :=
  rfl

instance tower_LFF : IsScalarTower (Lc Fq Ω n) (Fc Fq F Ω n) (Fc Fq F Ω N) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl

instance tower_LLF : IsScalarTower (Lc Fq Ω n) (Lc Fq Ω N) (Fc Fq F Ω N) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl

instance tower_FFF : IsScalarTower F (Fc Fq F Ω n) (Fc Fq F Ω N) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl

end Pair

section PairFF

end PairFF

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_E2 =====
section

/-!
# S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius

Wrappers over parts D and E1 whose only instance binders are `NeZero` and `Fact (n ∣ N)`, so that part E3 can use
them at `n = N` without instance diamonds (never apply a generic part-D lemma to a pair with `n = N`):
* `contractNN`, `conormNN`, `conNN` (conorm on `Pic`), `conNN_trans`, `conNN_self`, `conNN_injective`, `degPic_conNN`;
* `frobN N`: the arithmetic Frobenius of `L_N / Fq` acting on `Pic(F_N)`; `frobN_conNN` (compatibility);
* `actPic_rel`: the Frobenius of `L_N / L_n` acts on `Pic(F_N)` as `(frobN N)^[n]`;
  `exists_conNN_eq` (descent from level `N` to level `n`), `frobN_iterate_conNN`.
-/

set_option autoImplicit false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Generic

end Generic

section Levels

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

/-! ### Inclusions `F_n → F_N` -/

theorem coe_algebraMap_FF {n N : ℕ} [Fact (n ∣ N)] (x : Fc Fq F Ω n) :
    ((algebraMap (Fc Fq F Ω n) (Fc Fq F Ω N) x : Fc Fq F Ω N) : Ω) = x :=
  IntermediateField.coe_inclusion (Fc_le (Fact.out : n ∣ N)) x

theorem algebraMap_FFF {n N M : ℕ} [Fact (n ∣ N)] [Fact (N ∣ M)] [Fact (n ∣ M)] (x : Fc Fq F Ω n) :
    algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M) (algebraMap (Fc Fq F Ω n) (Fc Fq F Ω N) x) =
      algebraMap (Fc Fq F Ω n) (Fc Fq F Ω M) x :=
  Subtype.ext (by rw [coe_algebraMap_FF, coe_algebraMap_FF, coe_algebraMap_FF])

/-! ### Wrappers -/

section Pair

end Pair

/-! ### Transitivity and the identity -/

/-! ### Frobenius compatibility -/

/-! ### The Frobenius of `L_N / L_n` and descent -/

section Rel

end Rel

end Levels

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_InfMain =====
section

/-!
# S4-Kummer K5c: parabolic Kummer classes (main theorem)

Generic chart `R0` (Dedekind, fraction field `K`), boundary data `D` whose `B` is "nonzero prime of the pro-chart".
* `forall_dvd_congr_range`: the divisibility condition `N ∣ v(a)` does not depend on the Dedekind model of the integral
  closure of `R0` in `M`.
* `fixed_of_dvd`: `N ∣ v(a)` at all primes over `R0` ⇒ boundary inertia fixing `M` fixes every `N`-th root of `a`.
* `dvd_of_mem_maxUnram`: an `N`-th root of `a` unramified over `R0` ⇒ `N ∣ v(a)` at all primes over `R0`.
* `fixed_of_mem_curveH1par`: a parabolic Kummer class is fixed by the inertia of EVERY boundary prime.
* **`kclass_mem_curveH1par_iff`**: `kclass α ∈ H¹_par ↔ α ∈ maxUnram R0 K ↔ ∀ v over R0, N ∣ v(α ^ N)`.
* Curve instance (`R0 = Rinf`): `isIntegral_iff_mem_Rinf`, `perfect_Rinf`, `Fc_mem_unramSet_inf`, `fixed_of_mem_Fc`,
  **`kclass_mem_curveH1par_iff_ord`** (orders at the infinite places of the constant level `F_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

section GenericInf

end GenericInf

/-! ## The curve instance: `R0 = Rinf` -/

section GenericC

open PicDescent Places

end GenericC

section InfC

open PicDescent Places

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F} {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- Constant levels are unramified over `Rinf` too. -/
theorem Fc_mem_unramSet_inf (hq : Fintype.card Fq = p ^ e) (he : 0 < e) (m : ℕ) [NeZero m] :
    Fc Fq F (AlgebraicClosure F) m ∈ unramSet (Rinf Fq F) F := by
  rw [Fc_eq_constLevel hq (Nat.mul_pos he (NeZero.pos m))]
  exact constLevel_mem_unramSet (Rinf Fq F) (Nat.mul_pos he (NeZero.pos m))

end InfC

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_PicMap =====
section

/-!
# S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`

Session 10 (compiled). `Psi hk N α = [div(α ^ N) / N]`; parabolic radicals have `N ∣ ord` everywhere
(`dvd_ord_of_par`: finite places by Lev, infinite places by InfMain); `Psi_mul`, `Psi_congr` (depends only on the class),
`Psi_mem`, `mem_fixUnits_of_Psi_eq_zero` (kernel), `exists_Psi_eq` (surjective), `exists_kummerPicEquiv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial PicDescent Places

noncomputable section

section Generic

end Generic

section Curve

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

section PsiMap

variable {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- `π₁^geo`-fixed elements of `K_U` lie in a constant level `F_m`. -/
theorem exists_Fc_of_fixed (hq : Fintype.card Fq = p ^ e) (he : 0 < e) {x : maxUnram (Rfin Fq F) F}
    (hx : ∀ σ ∈ pi1geo (Rfin Fq F) F (Fintype.card Fq), σ x = x) :
    ∃ m : ℕ, 0 < m ∧ (x : AlgebraicClosure F) ∈ Fc Fq F (AlgebraicClosure F) m := by
  rw [hq] at hx
  obtain ⟨k, hk0, hkx⟩ := exists_constLevel_of_fixed he hx
  exact ⟨k, hk0, by rw [Fc_eq_constLevel hq (Nat.mul_pos he hk0)]; exact hkx⟩

theorem exists_Fc_of_rad (hq : Fintype.card Fq = p ^ e) (he : 0 < e) {N : ℕ} {α : (maxUnram (Rfin Fq F) F)ˣ}
    (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N) :
    ∃ m : ℕ, 0 < m ∧
      ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N ∈ Fc Fq F (AlgebraicClosure F) m := by
  obtain ⟨m, hm, h⟩ := exists_Fc_of_fixed hq he ((mem_rad _ _ α).1 hα)
  rw [SubmonoidClass.coe_pow] at h
  exact ⟨m, hm, h⟩

end PsiMap

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_Frob =====
section

/-!
# S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`

* `geomFrobH1_mem_curveH1par`: the geometric Frobenius preserves `H¹_par`.
* `piBar_toBar`, `divN_frobF`, `psiAt_frobF`: the arithmetic Frobenius `π` on `Pic(X̄)` and `[div(a)/N]`.
* `frobLift_Fc`: an arithmetic Frobenius lift `φ ∈ π₁(U)` restricts to `frobF` on every constant level `F_m`.
* `Psi_frob`: `Ψ(φ α) = π Ψ(α)`.
* `exists_kummerPicEquiv_frob` (**K5e**): `Φ : H¹_par ≃+ Pic⁰(X̄)[N]` with `Φ[kchar α] = Ψ α` and
  `π (Φ (F x)) = q • Φ x` for the geometric Frobenius `F` (the `μ_N⁻¹` twist, review R4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial PicDescent Places

noncomputable section

section Generic

end Generic

section ParFrob

end ParFrob

section DivFrob

end DivFrob

section FrobPic

end FrobPic

section Curve

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
theorem Fc_le_maxUnram (m : ℕ) [NeZero m] : Fc Fq F (AlgebraicClosure F) m ≤ maxUnram (Rfin Fq F) F := by
  rw [maxUnram_eq_sSup]; exact le_sSup (Fc_mem_unramSet hq he m)

section PsiFrob

variable {N : ℕ} [NeZero N]

include hq in
/-- An arithmetic Frobenius lift acts on a primitive `N`-th root of unity (`p ∤ N`) by `ζ ↦ ζ ^ q`. -/
theorem frobLift_zeta_card (hNF : (N : F) ≠ 0) {ζ : maxUnram (Rfin Fq F) F} (hζ : IsPrimitiveRoot ζ N)
    {φ : Pi1 (Rfin Fq F) F} (hφ : IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ) :
    φ ζ = epow ζ ((Fintype.card Fq : ℕ) : ZMod N) := by
  have hcop : Nat.Coprime (p ^ e) N := coprime_q F p N hNF
  have hcζ : IsConst (p ^ e) ζ := by
    rw [← hq]
    exact isConst_of_pow_eq Fintype.one_lt_card one_pos (by rw [hq]; exact hcop) (one_pow _) one_ne_zero
      hζ.pow_eq_one
  have hφ' : IsFrobLift (Rfin Fq F) F (p ^ e) φ := by rw [← hq]; exact hφ
  rw [hq]
  exact frobLift_zeta hζ hcζ hφ'

end PsiFrob

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CP4a_Lef =====
section

/-!
# S4-CP4a, part d2 (curve): the Lefschetz identity mod `l^n` for constant coefficients (Core B as a hypothesis)

* `free_of_picEquiv`, `free_curveH1par`: `H¹_par(Ū, ℤ/l^n) ≅ Pic⁰(X̄)[l^n]` is finite free over `ℤ/l^n`.
* `trace_frobH1c_curve`: `Tr(F^m | H¹_c(Ū, ℤ/l^n)) = #Fix(τ^m) - 1 + (1 + q^m - N_m)`, where `τ` is the
  permutation of the boundary `S` in any boundary-compatible geometric Frobenius `T_{φ⁻¹, τ, h}` (from the exact sequence `0 → H⁰ → ⊕_S Λ → H¹_c → H¹_par → 0`).
* `trace_geomFrobH2c_triv`: `Tr(F^m | H²_c(Ū, ℤ/l^n)) = q^m`.
* `lefschetz_triv`: `Tr(F^m | H²_c) - Tr(F^m | H¹_c) = N_m - #Fix(τ^m)` in `ℤ/l^n`, every `m ≥ 1`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer

section Lef

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {p e : ℕ} [Fact p.Prime] [CharP F p]
variable {N : ℕ} [NeZero N]

/-- **`Tr(F^m | H²_c(Ū, ℤ/N)) = q^m`**. -/
theorem trace_geomFrobH2c_triv (φ : Pi1 (Rfin Fq F) F) (m : ℕ) :
    LinearMap.trace (ZMod N) (curveH2c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N))
        (geomFrobH2c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) φ ^ m) =
      ((Fintype.card Fq : ℕ) : ZMod N) ^ m :=
  trace_frobH2c_triv (pi1geo (Rfin Fq F) F (Fintype.card Fq)) φ⁻¹ _ m

end Lef

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_FrobLift =====
section

/-!
# S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist

For a function field `F/𝔽_q` (`q = p ^ e`) with `constField = 𝔽_q`:
* `cast_ne_zero_of_not_dvd`, `isUnit_cast_Rfin`, `isUnit_cast_Rinf`: `N = l ^ n` with `l ∤ q` is a unit;
* `exists_zeta_geo`: a primitive `N`-th root of unity `ζ ∈ K_U` fixed by `π₁^geo`;
* `exists_zeta_level`: primitive `(q ^ a - 1)`-th roots of unity in `K_U`;
* `exists_frobLift`: there is `φ ∈ π₁(U)` with `φ x = x ^ q` on all constants (a compactness argument over the
  closed sets `T_m = {σ | σ x = x ^ q whenever x ^ (q ^ m) = x}`, each nonempty by lifting `frobF` on `F_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places PicDescent CurveCoh Kummer GalCover

noncomputable section

section FrobSet

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

theorem isClosed_frobSet (q m : ℕ) : IsClosed (frobSet (A := A) (K := K) q m) := by
  have hs : frobSet (A := A) (K := K) q m =
      ⋂ (x : maxUnram A K) (_ : x ^ q ^ m = x), {σ : Pi1 A K | σ x = x ^ q} := by
    ext σ
    simp only [frobSet, Set.mem_iInter, Set.mem_setOf_eq]
  rw [hs]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_setOf_apply_eq x (x ^ q)

end FrobSet

section Exist

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
theorem exists_zeta_geo {N : ℕ} [NeZero N] (hN : (N : F) ≠ 0) :
    ∃ ζ : maxUnram (Rfin Fq F) F, IsPrimitiveRoot ζ N ∧
      ∀ σ ∈ pi1geo (Rfin Fq F) F (Fintype.card Fq), σ ζ = ζ := by
  obtain ⟨ζ, hζ, hc⟩ := exists_zeta (Rfin Fq F) F p he N hN
  refine ⟨ζ, hζ, ?_⟩
  rw [hq]
  exact zeta_fixed hc

include he in
theorem exists_zeta_level : ∀ a, 0 < a → ∃ z : maxUnram (Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1) := by
  intro a ha
  have h1 : 1 < (p ^ e) ^ a := Nat.one_lt_pow ha.ne' (Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt)
  have : NeZero ((p ^ e) ^ a - 1) := ⟨by omega⟩
  have hN : (((p ^ e) ^ a - 1 : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_sub h1.le, Nat.cast_pow, Nat.cast_pow, CharP.cast_eq_zero, zero_pow he.ne', zero_pow ha.ne',
      Nat.cast_one, zero_sub, neg_ne_zero]
    exact one_ne_zero
  obtain ⟨ζ, hζ, -⟩ := exists_zeta (Rfin Fq F) F p he _ hN
  exact ⟨ζ, hζ⟩

end Exist

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacFrob_Sig =====
section

/-!
# S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`

* `Lc_le_kbar`, `Fc_le_Fbar`, `exists_lev_of_mem_kbar`, `exists_lev_of_mem_Fbar`: `k-bar = ⋃ L_{lev j}` and
  `F-bar = ⋃ F_{lev j}`; `Kc j` (the level `F_{lev j}` as an `F`-subalgebra of `Ω`) is directed, and
  `Kc i ≤ Kc j → i ≤ j` (degrees).
* `sig : F-bar ≃ₐ[F] F-bar`, glued from the level Frobenii `frobF` (`Subalgebra.iSupLift`):
  `coe_sig_of_mem` (on `F_{lev j}` it is `frobF` of that level) and `sig_algebraMap_kbar` (`c ↦ c ^ q` on `k-bar`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial RamanujanPetersson.PicDescent Places

section Lev

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

theorem Fc_le_Fbar (n : ℕ) [NeZero n] : Fc Fq F Ω n ≤ Fbar Fq F Ω :=
  IntermediateField.adjoin_le_iff.2 fun _ hx => mem_Fbar_of_mem_kbar (Lc_le_kbar Fq Ω n hx)

variable {Fq Ω} in
theorem exists_lev_of_mem_kbar {x : Ω} (hx : x ∈ kbar Fq Ω) : ∃ j, x ∈ Lc Fq Ω (lev j) := by
  have hint : IsIntegral Fq x := mem_algebraicClosure_iff'.1 hx
  have : FiniteDimensional Fq (IntermediateField.adjoin Fq {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : Finite (IntermediateField.adjoin Fq {x}) := Module.finite_of_finite Fq
  letI : Fintype (IntermediateField.adjoin Fq {x}) := Fintype.ofFinite _
  have hd : 0 < Module.finrank Fq (IntermediateField.adjoin Fq {x}) := Module.finrank_pos
  have h := congrArg Subtype.val (FiniteField.pow_card
    (⟨x, IntermediateField.mem_adjoin_simple_self Fq x⟩ : IntermediateField.adjoin Fq {x}))
  rw [SubmonoidClass.coe_pow, Module.card_eq_pow_finrank (K := Fq)] at h
  exact ⟨_, Lc_le (Nat.dvd_factorial hd (Nat.le_succ _)) (mem_Lc.2 h)⟩

theorem dir_Kc : Directed (· ≤ ·) (Kc Fq F Ω) :=
  Monotone.directed_le fun _ _ h _ hx => Fc_le (lev_dvd_lev h) hx

theorem Fbar_le_iSup : (Fbar Fq F Ω).toSubalgebra ≤ ⨆ j, Kc Fq F Ω j := by
  rw [Fbar_toSubalgebra]
  refine Algebra.adjoin_le fun x hx => ?_
  obtain ⟨j, hj⟩ := exists_lev_of_mem_kbar hx
  exact le_iSup (Kc Fq F Ω) j (mem_Fc_of_mem_Lc hj)

variable {Fq F Ω} in
theorem exists_lev_of_mem_Fbar {y : Ω} (hy : y ∈ Fbar Fq F Ω) : ∃ j, y ∈ Fc Fq F Ω (lev j) := by
  have h := Fbar_le_iSup Fq F Ω hy
  rw [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed (dir_Kc Fq F Ω), Set.mem_iUnion] at h
  exact h

end Lev

section Sig

end Sig

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacDivisors_L =====
section

/-!
# S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
For a dominant morphism `φ : X ⟶ Y` of integral locally Noetherian schemes with `Y` locally factorial,
a Weil divisor `D` on `Y` is locally `div f` (file K); `φ^* D` is locally `div (φ^* f)`.
* `ffMap_algebraMap`: `φ^*` on `K(Y)` restricts to the stalk maps.
* `exists_isUnit_of_ord_eq_zero`: `div g = 0` near a factorial point makes `g` a unit of the stalk.
* `pullback φ D`, `pullback_eq_div_of`, `pullback_div`, `pullback_add`, `pullback_neg`, `pullback_sub`,
  `pullback_mem_weilDivisors`, `pullback_linEquiv`, `pullback_id`, `pullback_comp` (translates are the case of
  automorphisms).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.IsogDegA

universe u

section

end

section
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- A rational function without zeros or poles near a factorial point is a unit of the stalk. -/
lemma exists_isUnit_of_ord_eq_zero (x : X) [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {g : X.functionField} (hg : g ≠ 0) (h : ∀ z : X, z ⤳ x → coheight z = 1 → Scheme.ord g z = 0) :
    ∃ u : X.presheaf.stalk x, IsUnit u ∧ algebraMap _ X.functionField u = g := by
  obtain ⟨a, ha⟩ := mem_range_algebraMap_stalk_of_ord_nonneg x g fun z hz h1 => (h z hz h1).ge
  obtain ⟨b, hb⟩ := mem_range_algebraMap_stalk_of_ord_nonneg x g⁻¹ fun z hz h1 => by
    rw [ord_inv' hg, h z hz h1]; rfl
  refine ⟨a, IsUnit.of_mul_eq_one b ?_, ha⟩
  apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hg]

end

section
variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y] (φ : X ⟶ Y) [IsDominant φ]

/-- Two local equations of the same divisor at `φ x` have pull-backs of the same order at `x`. -/
lemma ord_ffMap_eq (x : X) [UniqueFactorizationMonoid (Y.presheaf.stalk (φ x))]
    {f g : Y.functionField} (hf : f ≠ 0) (hg : g ≠ 0) {V : Set Y} (hV : IsOpen V) (hx : φ x ∈ V)
    (hfg : ∀ w ∈ V, div Y f w = div Y g w) :
    Scheme.ord ((ffMap φ).hom f) x = Scheme.ord ((ffMap φ).hom g) x := by
  obtain ⟨u, hu, hug⟩ := exists_isUnit_of_ord_eq_zero (φ x) (div_ne_zero hf hg)
    fun z hz _ => ord_eq_of_div_eq hf hg (hfg z (hz.mem_open hV hx))
  have e : (ffMap φ).hom f = (ffMap φ).hom g * algebraMap _ X.functionField (φ.stalkMap x u) := by
    rw [← ffMap_algebraMap, hug, ← map_mul, show g * (f / g) = f by field_simp]
  rw [e, Scheme.ord_mul (ffMap_ne_zero φ hg), ord_algebraMap_isUnit x (hu.map _), add_zero]
  rw [← ffMap_algebraMap, hug]
  exact ffMap_ne_zero φ (div_ne_zero hf hg)

end

section

end

section

end

section

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_ThetaSquare_CPull =====
section

/-!
# S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)

For `f : C ⟶ Y` between integral locally Noetherian schemes, `Y` locally factorial, and a Weil divisor `D` on `Y`
whose support avoids `ξ = f (η_C)` (`Avoid f D`), the local equations of `D` are units at `ξ`, so they pull back to
`K(C)` through the stalk map at `η_C`; `cpull f D` is the cycle `x ↦ ord_x (f^* (locEq D (f x)))`.
* `fpull f`: rational functions regular at `ξ` pulled back to `K(C)`; `fpull_algebraMap_at`: on `O_{Y, f x}` it is
  the stalk map at `x`.
* `cpull`, `cpull_apply`, `cpull_eq_of` (any local equation), `cpull_add`, `cpull_div`, `cpull_eq_zero_of` (off the
  support), `cpull_nonneg` and `cpull_pos` (effective divisors), `cpull_comp` (`f ≫ φ` with `φ` dominant).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaSquare

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.JacDivisors
  RamanujanPetersson.IsogDegA

universe u

section

end

section

end

section
variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

/-- A local equation of `D` at `f x` is a unit at `ξ`. -/
lemma exists_unit_of_isLocEq {D : AlgebraicCycle Y ℤ} (hA : Avoid f D) {x : C} {g : Y.functionField}
    (hg : IsLocEq D (f x) g) :
    ∃ u : Y.presheaf.stalk (f (genericPoint C)), IsUnit u ∧ algebraMap _ Y.functionField u = g := by
  obtain ⟨hg0, V, hV, hxV, hDV⟩ := hg
  obtain ⟨V', hV', hξ, hD0⟩ := hA
  have hξV : f (genericPoint C) ∈ V := (xi_specializes f x).mem_open hV hxV
  refine exists_isUnit_of_ord_eq_zero _ hg0 fun z hz _ => ?_
  show div Y g z = 0
  rw [← hDV z (hz.mem_open hV hξV)]
  exact hD0 z (hz.mem_open hV' hξ)

/-- Two local equations at `f x` give the same order at `x`. -/
lemma ord_fpull_eq_of {D : AlgebraicCycle Y ℤ} (hA : Avoid f D) {x : C} {g h : Y.functionField}
    (hg : IsLocEq D (f x) g) (hh : IsLocEq D (f x) h) :
    Scheme.ord (fpull f g) x = Scheme.ord (fpull f h) x := by
  obtain ⟨uh, huh, rfl⟩ := exists_unit_of_isLocEq f hA hh
  obtain ⟨hg0, V1, hV1, hx1, hD1⟩ := hg
  obtain ⟨hh0, V2, hV2, hx2, hD2⟩ := hh
  obtain ⟨w, hw, hwr⟩ := exists_isUnit_of_ord_eq_zero (f x) (div_ne_zero hg0 hh0)
    fun z hz _ => ord_eq_of_div_eq hg0 hh0
      ((hD1 z (hz.mem_open hV1 hx1)).symm.trans (hD2 z (hz.mem_open hV2 hx2)))
  have e : g = algebraMap _ Y.functionField uh * algebraMap _ Y.functionField w := by
    rw [hwr]
    field_simp
  rw [e, fpull_mul_at, Scheme.ord_mul (fpull_ne_zero f huh), ord_algebraMap_isUnit x (hw.map _), add_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ C.functionField)).mpr (hw.map _).ne_zero

end

section

end

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Pull =====
section

/-!
# S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor

For `f : C ⟶ Y` between integral locally Noetherian schemes with factorial stalks, `C` quasi-compact and
`f` quasi-compact, and an effective Weil divisor `D` of finite support on `Y` whose support avoids
`f (η_C)`, the ideal sheaf of the pulled-back divisor is the pulled-back ideal sheaf:
`effI (cpull f D) = (effI D).comap f` (`effI_cpull`).
* `gff_res`: the function-field image of a section is unchanged by restriction.
* `exists_span_eq`: two sections with the same orders along the codimension-one points of an open set
  generate the same ideal on an affine neighbourhood of any point.
* `isLocEq_of_chart`, `fpull_gff`: a chart generator of `effI D` is a local equation of `D`, and its pull-back.
* `exists_span_cpull`: near every point of `f⁻¹ U`, `effI (cpull f D)` is generated by the pull-back of a
  chart generator of `effI D` on `U`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory Order Topology RamanujanPetersson.JacDivisors
  RamanujanPetersson.IntersectB RamanujanPetersson.ThetaSquare

universe u

section Span

variable {X : Scheme.{u}} [IsIntegral X]

variable [IsLocallyNoetherian X]

/-- Two sections with the same orders along the codimension-one points of `W` generate the same
ideal on an affine neighbourhood of any point of `W`. -/
lemma exists_span_eq {W : X.Opens} [Nonempty W] {a b : Γ(X, W)}
    (ha : X.germToFunctionField W a ≠ 0) (hb : X.germToFunctionField W b ≠ 0)
    (hab : ∀ w ∈ W, coheight w = 1 →
      Scheme.ord (X.germToFunctionField W a) w = Scheme.ord (X.germToFunctionField W b) w)
    (x : X) [UniqueFactorizationMonoid (X.presheaf.stalk x)] (hx : x ∈ W) :
    ∃ W' : X.affineOpens, ∃ h : (W' : X.Opens) ≤ W, x ∈ (W' : X.Opens) ∧
      Ideal.span {X.presheaf.map (homOfLE h).op a} = Ideal.span {X.presheaf.map (homOfLE h).op b} := by
  obtain ⟨r, hr, hrA⟩ := exists_isUnit_of_ord_eq_zero x (div_ne_zero ha hb) fun z hz h1 =>
    ord_eq_of_div_eq ha hb (hab z (hz.mem_open W.isOpen hx) h1)
  obtain ⟨V₁, hx₁, s, hs⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V₂, hx₂, t, ht⟩ := X.presheaf.exists_germ_eq (↑hr.unit⁻¹ : X.presheaf.stalk x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((W ⊓ V₁ ⊓ V₂ : X.Opens) : Set X) from ⟨⟨hx, hx₁⟩, hx₂⟩) (W ⊓ V₁ ⊓ V₂).isOpen
  have h0 : V ≤ W := fun y hy => (hVle hy).1.1
  have h1 : V ≤ V₁ := fun y hy => (hVle hy).1.2
  have h2 : V ≤ V₂ := fun y hy => (hVle hy).2
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : Nonempty V₁ := ⟨⟨x, hx₁⟩⟩
  have : Nonempty V₂ := ⟨⟨x, hx₂⟩⟩
  have es : X.germToFunctionField V (X.presheaf.map (homOfLE h1).op s) = algebraMap _ _ r := by
    rw [gff_res h1 s, ← Scheme.algebraMap_germ_eq_germToFunctionField X hx₁, hs]
  have et : X.germToFunctionField V (X.presheaf.map (homOfLE h2).op t) =
      algebraMap _ _ (↑hr.unit⁻¹ : X.presheaf.stalk x) := by
    rw [gff_res h2 t, ← Scheme.algebraMap_germ_eq_germToFunctionField X hx₂, ht]
  have hu : IsUnit (X.presheaf.map (homOfLE h1).op s) := by
    refine isUnit_iff_exists_inv.mpr ⟨X.presheaf.map (homOfLE h2).op t,
      X.germToFunctionField_injective V ?_⟩
    rw [map_mul, map_one, es, et, ← map_mul, hr.mul_val_inv, map_one]
  have hab' : X.presheaf.map (homOfLE h0).op a =
      X.presheaf.map (homOfLE h1).op s * X.presheaf.map (homOfLE h0).op b := by
    refine X.germToFunctionField_injective V ?_
    rw [map_mul, es, hrA, gff_res h0 a, gff_res h0 b, div_mul_cancel₀ _ hb]
  refine ⟨⟨V, hV⟩, h0, hxV, ?_⟩
  show Ideal.span {X.presheaf.map (homOfLE h0).op a} = Ideal.span {X.presheaf.map (homOfLE h0).op b}
  rw [hab', Ideal.span_singleton_mul_left_unit hu]

end Span

section Pull

end Pull

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_CdOne_Trans =====
section

/-!
# S4-PD (3)(iii), part T: transport of `HypL` to `π₁^geo`

* `hypL_of_equiv`: `HypL` transports along an isomorphism of topological groups;
* `geoEquiv A K q : π₁^geo ≃* Gal(K_U / E₀)` with `E₀ = constFieldU A K q` the field generated by the constants
  (`fixingSubgroup_constFieldU`); it is a homeomorphism (`geoEquiv_continuous`, `geoEquiv_symm_continuous`:
  compact to Hausdorff);
* `hypL_pi1geo`: `HypL l Gal(K_U/E₀) → HypL l π₁^geo`;
* `exists_zeta_constFieldU`: `E₀` contains a primitive `N`-th root of unity (`N` prime to `p`);
* `AllC1 E₀ Ω`, `KumClosure l E₀ Ω`: the two field hypotheses of `hypL_of_field`, as named propositions;
* `hypL_pi1geo_of_field`: `HypL l π₁^geo` from `AllC1` and `KumClosure` for `K_U / E₀`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Tsen Topology RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer

section Geo

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- `E₀` contains a primitive `N`-th root of unity for `N` prime to `p`. -/
theorem exists_zeta_constFieldU {e : ℕ} (he : 0 < e) (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) :
    ∃ ζ : constFieldU A K (p ^ e), IsPrimitiveRoot ζ N := by
  obtain ⟨ζ, hζ, hc⟩ := Kummer.exists_zeta A K p he N hN
  have hmem : ζ ∈ constFieldU A K (p ^ e) := IntermediateField.subset_adjoin _ _ hc
  exact ⟨⟨ζ, hmem⟩, (IsPrimitiveRoot.map_iff_of_injective (ζ := (⟨ζ, hmem⟩ : constFieldU A K (p ^ e)))
    (f := (constFieldU A K (p ^ e)).val) Subtype.val_injective).1 hζ⟩

end Geo

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_PerfectCx_Pkg =====
section

/-!
# S4-PD (5), E3: the perfect complex as a Hattori–Stallings package

`PC Λ π Γ I = [A → E_Γ × A^S → Π_s E_s]` (`A = Λ[Gf]`, `E_Δ = Z¹(Δ; A)`) as the `ℕ`-indexed family consumed by
`HattoriStallings.lefschetz`, with its `Gf`-representations `ρPC`, projectivity (`isProj_ρPC`, from a Sylow subgroup:
`isProj_ρPC_of_sylow`), freeness and finiteness (`pc_free_finite`), the identifications `(PC i ⊗ M)_{Gf} ≅ K^i(M)`
(`pcIso0`, `pcIso1`, `pcIso2`) and the twisted trace formula (`lefschetz_PC`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings Representation TensorProduct IsLocalRing LinearMap

noncomputable section

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

section Hyps

end Hyps

section Iso

variable [Finite Λ] [Finite Gf] {M : Type} [AddCommGroup M] [Module Λ M] [Finite M] (τ : Representation Λ Gf M)

/-- `(P⁰ ⊗ M)_{Gf} ≃ M`. -/
def pcIso0 : Coinvariants ((ρPC Λ π Γ I 0).tprod τ) ≃ₗ[Λ] M := coinvA τ

end Iso

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LevProd =====
section

/-!
# S4-PD (4), E4B part 1: the product formula at a finite level

For a function field `F / Fq` (S3 setting) and a finite separable level `M / F` inside `F̄`, the places of `M` are
the primes of `B_M = integralClosure (Rfin Fq F) M` (finite) and `B∞_M = integralClosure (Rinf Fq F) M` (over `∞`).
* `valuation_equiv'`, `card_equiv'`: valuations and residue cardinalities are transported along a ring isomorphism of
  Dedekind domains with the same fraction field.
* `finEquivM`, `infEquivM`: `Rfin Fq M ≃+* B_M` and `Rinf Fq M ≃+* B∞_M` (same carrier in `M`).
* `dvd_sum_bdry` (residue sum at a level): if `N ∣ v_y(f)` at every finite place, every finite residue field has
  cardinality `(q^m)^k` and every boundary residue field has cardinality `q^m`, then `N ∣ Σ_w v_w(f)` over the
  boundary places. From the S3 product formula `degS_fin_add_degS_inf` for `M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Residue

noncomputable section

section Transport

end Transport

section Level

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (M : IntermediateField F (AlgebraicClosure F))

instance towerInfM : IsScalarTower (Places.Oinf Fq) (Places.Rinf Fq F) M :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (Places.Oinf Fq) F M,
      IsScalarTower.algebraMap_apply (Places.Rinf Fq F) F M]
    rfl

theorem mem_fin_iff (x : M) :
    x ∈ integralClosure Fq[X] M ↔ x ∈ integralClosure (Places.Rfin Fq F) M := by
  have : Algebra.IsIntegral Fq[X] (Places.Rfin Fq F) := ⟨fun x => integralClosure.isIntegral x⟩
  rw [mem_integralClosure_iff, mem_integralClosure_iff]
  exact ⟨fun h => h.tower_top, fun h => isIntegral_trans x h⟩

theorem mem_inf_iff (x : M) :
    x ∈ integralClosure (Places.Oinf Fq) M ↔ x ∈ integralClosure (Places.Rinf Fq F) M := by
  have : Algebra.IsIntegral (Places.Oinf Fq) (Places.Rinf Fq F) := ⟨fun x => integralClosure.isIntegral x⟩
  rw [mem_integralClosure_iff, mem_integralClosure_iff]
  exact ⟨fun h => h.tower_top, fun h => isIntegral_trans x h⟩

/-- `Rfin Fq M ≃+* integralClosure (Rfin Fq F) M` (same carrier). -/
def finEquivM : Places.Rfin Fq M ≃+* integralClosure (Places.Rfin Fq F) M where
  toFun x := ⟨x.1, (mem_fin_iff Fq M x.1).1 x.2⟩
  invFun y := ⟨y.1, (mem_fin_iff Fq M y.1).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable [FiniteDimensional F M] [Algebra.IsSeparable F M]

instance functionField_M : FunctionField Fq M := Module.Finite.trans F M

instance isSeparable_M : Algebra.IsSeparable (RatFunc Fq) M := Algebra.IsSeparable.trans (RatFunc Fq) F M

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResCos =====
section

/-!
# S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)

`π : G →* Gf`, `Γ ≤ G`, subgroups `I s`. The cover points are `CosT = Σ s, π(Γ) ⧸ π(Γ ∩ I s)` (left cosets), with lifts
`cosX t ∈ Γ` of the coset representatives (`cosX = 1` on the trivial coset).

* `cos_rep`: every `p ∈ π(Γ)` lies in exactly one coset `π(x_t) π(Γ ∩ I s)` over `s` (the `hrep` field of `ResDat`).
* `cos_cover`, `cos_disj`: for an action of `G` with `I s ≤ Stab(P s)`, every `γ • P s` (`γ ∈ Γ`) is `g • (x_t • P s)` with
  `g ∈ Γ ∩ ker π`, and such a `t` is unique when `Γ`-conjugate base points coincide and `Γ`-stabilisers lie in `I s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

section Cos

end Cos

section Act

variable {G Gf : Type} [Group G] [Group Gf] {π : G →* Gf} {Γ : Subgroup G} {S : Type} {I : S → Subgroup G}
  {X : Type} [MulAction G X] {P : S → X}

/-- **Cover**: `γ • P s` (`γ ∈ Γ`) is `g • (x_t • P s)` with `g ∈ Γ ∩ ker π`. -/
theorem cos_cover (hI : ∀ s, ∀ δ ∈ I s, δ • P s = P s) (s : S) {γ : G} (hγ : γ ∈ Γ) :
    ∃ t : CosT π Γ I, t.1 = s ∧ ∃ g ∈ Γ, π g = 1 ∧ γ • P s = g • (cosX π Γ I t • P s) := by
  obtain ⟨t, ⟨ht, hmem⟩, -⟩ := cos_rep (π := π) (Γ := Γ) (I := I) s (π γ) (Subgroup.mem_map_of_mem π hγ)
  obtain ⟨δ, hδ, hδπ⟩ := Subgroup.mem_map.1 hmem
  have hδΓ := (Subgroup.mem_inf.1 hδ).1
  have hδI := (Subgroup.mem_inf.1 hδ).2
  refine ⟨t, ht, γ * δ⁻¹ * (cosX π Γ I t)⁻¹,
    Γ.mul_mem (Γ.mul_mem hγ (Γ.inv_mem hδΓ)) (Γ.inv_mem (cosX_mem t)), ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, map_inv, hδπ]
    group
  · rw [smul_smul, inv_mul_cancel_right, mul_smul, hI s δ⁻¹ ((I s).inv_mem hδI)]

/-- **Disjointness**: the cover point is unique. -/
theorem cos_disj (hdisj : ∀ s s', ∀ u ∈ Γ, P s' = u • P s → s = s')
    (hstab : ∀ s, ∀ u ∈ Γ, u • P s = P s → u ∈ I s) (t t' : CosT π Γ I) {g : G} (hg : g ∈ Γ) (hgπ : π g = 1)
    (h : cosX π Γ I t' • P t'.1 = g • (cosX π Γ I t • P t.1)) : t = t' := by
  obtain ⟨s, q⟩ := t
  obtain ⟨s', q'⟩ := t'
  dsimp only at h
  set u := (cosX π Γ I ⟨s', q'⟩)⁻¹ * g * cosX π Γ I ⟨s, q⟩ with hu
  have huΓ : u ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (cosX_mem _)) hg) (cosX_mem _)
  have hP : P s' = u • P s := by
    rw [hu, mul_smul, mul_smul, ← h, inv_smul_smul]
  have hss : s = s' := hdisj s s' u huΓ hP
  subst hss
  have huI : u ∈ I s := hstab s u huΓ hP.symm
  have hrep := cos_rep (π := π) (Γ := Γ) (I := I) s (π (cosX π Γ I ⟨s, q⟩)) (cosX_map_mem _)
  refine hrep.unique ⟨rfl, ?_⟩ ⟨rfl, ?_⟩
  · rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  · refine Subgroup.mem_map.2 ⟨u, Subgroup.mem_inf.2 ⟨huΓ, huI⟩, ?_⟩
    rw [hu, map_mul, map_mul, map_inv, hgπ, mul_one]

end Act

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_CupDuality_GysD =====
section

/-!
# S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`

Route G (session 44). `Γ_L` (`fixLev`) fixes the constants of level `L`; these sets are closed, directed, and
`⋂ Γ_L = π₁^geo`, so by compactness some `Γ_L` lies in the open set `π₁^geo · N` (`exists_fixLev_sub`). Any `ψ`
acts on `𝔽_{q^L} ⊆ K_U` as a power `x ↦ x^{q^j}` (`exists_pow_lev`, CP4a's `exists_frob_pow_of_finite`), as does `φ^j`
for a Frobenius lift `φ`; hence `(φ^j)⁻¹ ψ ∈ Γ_L` and `ψ = φ^j γ n` (`exists_frobPow_mul`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace CupDuality

open Places PicDescent CurveCoh Kummer GalCover CP4a
open scoped Pointwise Polynomial

noncomputable section

section Gen

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

theorem isClosed_fixLev (q L : ℕ) : IsClosed (fixLev (A := A) (K := K) q L) := by
  have hs : fixLev (A := A) (K := K) q L =
      ⋂ (x : maxUnram A K) (_ : x ^ q ^ L = x), {σ : Pi1 A K | σ x = x} := by
    ext σ
    simp only [fixLev, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hs]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_setOf_apply_eq x x

/-- A Frobenius lift acts as `x ↦ x^{q^j}` through `φ^j` on the constants of level `L`. -/
theorem frob_pow_apply {q : ℕ} {φ : Pi1 A K} (hφ : IsFrobLift A K q φ) {L : ℕ} (hL : 0 < L) (j : ℕ) :
    ∀ x : maxUnram A K, x ^ q ^ L = x → (φ ^ j) x = x ^ q ^ j := by
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    have hxq : (x ^ q) ^ q ^ L = x ^ q := by rw [← pow_mul, mul_comm, pow_mul, hx]
    rw [pow_succ φ j, AlgEquiv.mul_apply, hφ x ⟨L, hL, hx⟩, ih _ hxq, ← pow_mul, pow_succ' q j]

/-- Compactness: some `Γ_L` lies in a given open neighbourhood of `π₁^geo`. -/
theorem exists_fixLev_sub (q : ℕ) {U : Set (Pi1 A K)} (hU : IsOpen U)
    (hsub : (pi1geo A K q : Set (Pi1 A K)) ⊆ U) : ∃ L, 0 < L ∧ fixLev (A := A) (K := K) q L ⊆ U := by
  let T : ℕ → Set (Pi1 A K) := fun m => fixLev q (m + 1) ∩ Uᶜ
  have hdir : Directed (· ⊇ ·) T := by
    intro i j
    have hpos : 1 ≤ (i + 1) * (j + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    refine ⟨(i + 1) * (j + 1) - 1, ?_, ?_⟩
    · show T _ ⊆ T _
      simp only [T, Nat.sub_add_cancel hpos]
      exact Set.inter_subset_inter_left _ (fixLev_mono _ _ _)
    · show T _ ⊆ T _
      simp only [T, Nat.sub_add_cancel hpos]
      rw [mul_comm]
      exact Set.inter_subset_inter_left _ (fixLev_mono _ _ _)
  have hclosed : ∀ m, IsClosed (T m) := fun m => (isClosed_fixLev _ _).inter hU.isClosed_compl
  have hempty : (Set.univ ∩ ⋂ m, T m) = ∅ := by
    refine Set.subset_empty_iff.1 fun σ hσ => ?_
    have hT : ∀ m, σ ∈ T m := Set.mem_iInter.1 hσ.2
    have hgeo : σ ∈ pi1geo A K q := (mem_pi1geo A K q σ).2 fun x hx => by
      obtain ⟨n, hn, hxn⟩ := hx
      exact (hT (n - 1)).1 x (by rw [Nat.sub_add_cancel hn]; exact hxn)
    exact (hT 0).2 (hsub hgeo)
  obtain ⟨m, hm⟩ := isCompact_univ.elim_directed_family_closed T hclosed hempty hdir
  refine ⟨m + 1, Nat.succ_pos m, fun σ hσ => ?_⟩
  by_contra hσU
  have h : σ ∈ Set.univ ∩ T m := ⟨trivial, hσ, hσU⟩
  rw [hm] at h
  exact h

end Gen

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- Every `ψ ∈ π₁(U)` acts on the constants of level `L` as a power of the `q`-Frobenius. -/
theorem exists_pow_lev (ψ : Pi1 (Rfin Fq F) F) (L : ℕ) [NeZero L] :
    ∃ j : ℕ, ∀ x : maxUnram (Rfin Fq F) F, x ^ Fintype.card Fq ^ L = x →
      ψ x = x ^ Fintype.card Fq ^ j := by
  let f : Lc Fq (maxUnram (Rfin Fq F) F) L →+* maxUnram (Rfin Fq F) F :=
    (Lc Fq (maxUnram (Rfin Fq F) F) L).val.toRingHom
  let g : Lc Fq (maxUnram (Rfin Fq F) F) L →+* maxUnram (Rfin Fq F) F := ψ.toAlgHom.toRingHom.comp f
  have hfg : ∀ a : Fq, f (algebraMap Fq (Lc Fq (maxUnram (Rfin Fq F) F) L) a) =
      g (algebraMap Fq (Lc Fq (maxUnram (Rfin Fq F) F) L) a) := by
    intro a
    have h1 : f (algebraMap Fq (Lc Fq (maxUnram (Rfin Fq F) F) L) a) =
        algebraMap Fq (maxUnram (Rfin Fq F) F) a := (Lc Fq (maxUnram (Rfin Fq F) F) L).val.commutes a
    rw [show g (algebraMap Fq (Lc Fq (maxUnram (Rfin Fq F) F) L) a) =
      ψ (f (algebraMap Fq (Lc Fq (maxUnram (Rfin Fq F) F) L) a)) from rfl, h1,
      IsScalarTower.algebraMap_apply Fq F (maxUnram (Rfin Fq F) F) a, AlgEquiv.commutes]
  obtain ⟨j, hj⟩ := exists_frob_pow_of_finite f g hfg
  refine ⟨j, fun x hx => ?_⟩
  exact hj ⟨x, mem_Lc.2 hx⟩

end S3

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelDat =====
section

/-!
# S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation

`j : Spec A ⟶ P¹` open, `G` lisse on `Spec A`, `X₁ := j_! j^* j_* G` (the first term of the boundary sequence),
`s : Λ_{P¹} ⟶ I/X₁` (`I` the injective hull `Injective.under X₁`), `E_s := pbSES s`:

* `isIso_res_cnt`, `aIso : j^* X₁ ≅ G`; `SU`, `hSU` (`0 → G → j^* E_s → Λ_U → 0`), `hP` (lisse), `hR`;
* `lift` (`w`, a lift of `1` at `η̄`), `eps` (a lift of `1` at a boundary point `b`), `vS` (`ψ⁻¹ 1 = v • γ`),
  `wb` (`w'_b := v • sp_b (unit_b ε_b)`), `gs_wb`, `wb_fix` (fixed by the inertia `I_b`);
* **`relD s ∈ H¹_c`**, the class of the relative data, and **`relD_eq`** (any lift `w` computes it).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem aIso_hom (G : EtSh Λ U) : (aIso j G).hom = (res j Λ).map (cnt j G) ≫ (resAdj j Λ).counit.app G := rfl

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

omit [IsAlgClosed k] in
theorem vS_spec : (((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).inv).hom (oneStalk Λ (genPt A)) =
    vS Λ j • (resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A))) :=
  Classical.choose_spec (FixLift.resUnit_stalk_span j (genPt A) _)

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

/-- `0 → G → j^* E_s → Λ_U → 0`. -/
abbrev SU : ShortComplex (EtSh Λ (Spec (CommRingCat.of A))) :=
  ShortComplex.mk ((aIso j G).inv ≫ (res j Λ).map (pbSES s).f)
    ((res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom)
    (by rw [Category.assoc, ← Functor.map_comp_assoc, ShortComplex.zero, Functor.map_zero, zero_comp, comp_zero])

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelAdd =====
section

/-!
# S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`

Everything is read off the images in the injective hull `I` (`φ_s := (j^* fst)_η̄`, `ι : G_η̄ → (j^* I)_η̄`, the
Galois operators `Top τ` on `(j^* I)_η̄`), then `RelAlg.relPair_eq_of`:

* generic: `stalk_lift`, `stalk_g_injective` (stalks of a short exact sequence);
* `iota`, `iota_injective`, `phi`, `phi_i`, `phi_f`, `Top`, `phi_fib`, `gam` (`ψ⁻¹ 1`), `lift_g`, `pi_phi`,
  **`exists_lift_of`** (a lift of `1` with prescribed image in `(j^* I)_η̄`), `pib_injective`, `pi_fst_apply`,
  `phi_wb`;
* **`relD_add`**: `Φ₀ (s₁ + s₂) = Φ₀ s₁ + Φ₀ s₂`; **`relD_comp_pi`**: `Φ₀ (t ≫ π) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (G) in
/-- `ι : G_η̄ → (j^* I)_η̄`. -/
abbrev iota : stalk Λ G (genPt A) →ₗ[Λ] stalk Λ ((res j Λ).obj (Injective.under (bdSC j G).X₁)) (genPt A) :=
  gs A ((aIso j G).inv ≫ (res j Λ).map (Injective.ι (bdSC j G).X₁))

omit [IsAlgClosed k] in
theorem iota_injective : Function.Injective (iota j G) := by
  have h1 : Mono ((res j Λ).map (Injective.ι (bdSC j G).X₁)) :=
    ((injPres_shortExact (bdSC j G).X₁).map_of_exact (res j Λ)).mono_f
  have h2 : Mono ((aIso j G).inv ≫ (res j Λ).map (Injective.ι (bdSC j G).X₁)) := mono_comp _ _
  exact (ModuleCat.mono_iff_injective _).1 ((mono_iff_stalk Λ _).1 h2 (genPt A))

variable (Λ) in
/-- `γ' := ψ⁻¹ 1 ∈ (j^* Λ)_η̄`. -/
abbrev gam : stalk Λ ((res j Λ).obj (unitSh Λ (P1 k))) (genPt A) :=
  (((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).inv).hom (oneStalk Λ (genPt A))

variable (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

/-- `φ_s := (j^* fst)_η̄`. -/
abbrev phi : stalk Λ ((res j Λ).obj (pbSES s).X₂) (genPt A) →ₗ[Λ]
    stalk Λ ((res j Λ).obj (Injective.under (bdSC j G).X₁)) (genPt A) :=
  gs A ((res j Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s))

omit [IsAlgClosed k] in
theorem lift_g (w : stalk Λ ((res j Λ).obj (pbSES s).X₂) (genPt A))
    (hw : gs A ((res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom) w = oneStalk Λ (genPt A)) :
    gs A ((res j Λ).map (pbSES s).g) w = gam Λ j :=
  (gs_inv_hom_apply A (resUnitIsoOf (Λ := Λ) j) _).symm.trans
    (congrArg (gs A (resUnitIsoOf (Λ := Λ) j).inv) ((gs_comp_apply A _ _ w).symm.trans hw))

variable (G) (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] in
/-- Galois operators on `(j^* I)_η̄`, indexed by `π₁` through a section of `Gal → π₁`. -/
abbrev Top (τ : Pi1 A K) : stalk Λ ((res j Λ).obj (Injective.under (bdSC j G).X₁)) (genPt A) →ₗ[Λ]
    stalk Λ ((res j Λ).obj (Injective.under (bdSC j G).X₁)) (genPt A) :=
  galRep Λ ((res j Λ).obj (Injective.under (bdSC j G).X₁)) (genPt A) (Function.surjInv (genToPi1_surjective A K) τ)

section Add

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelBd =====
section

/-!
# S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2

* `rr : j_* G ⟶ I` extends `ι` along `X₁ ↪ j_* G`; `rbar : Q ⟶ I/X₁`; `bdHom : bdSC ⟶ injPres`;
  **`bdδ_eq_cls`**: `bdδ (mk₀ q) = cls (q ≫ rbar)`;
* `isZero_res_bdQ`: `j^* Q = 0`; `gs_res_zero`;
* `g_bdStk`, `g_bdStk_apply`: `bdStkIso` inverts `(Q ← j_* G)_s̄`;
* `iota_cu`: `(j^* rr)_η̄ = ι ∘ (counit)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

universe u

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] in
/-- `(j^* rr)_η̄ = ι ∘ ε_η̄`. -/
theorem iota_cu (x : stalk Λ ((res j Λ).obj ((push j Λ).obj G)) (genPt A)) :
    iota j G (gs A (ParExt.cu j G) x) = gs A ((res j Λ).map (rr j G)) x := by
  have e : (res j Λ).map (cnt j G) ≫ ParExt.cu j G ≫ (aIso j G).inv = 𝟙 _ := by
    rw [← Category.assoc]
    exact (aIso j G).hom_inv_id
  have hcu : ParExt.cu j G ≫ (aIso j G).inv ≫ (res j Λ).map (cnt j G) = 𝟙 _ := by
    rw [← Category.assoc, IsIso.eq_inv_of_hom_inv_id e, IsIso.inv_hom_id]
  have hmor : ParExt.cu j G ≫ (aIso j G).inv ≫ (res j Λ).map (Injective.ι (bdSC j G).X₁) =
      (res j Λ).map (rr j G) := by
    rw [← rr_spec j G, Functor.map_comp]
    calc ParExt.cu j G ≫ (aIso j G).inv ≫ (res j Λ).map (bdSC j G).f ≫ (res j Λ).map (rr j G) =
        (ParExt.cu j G ≫ (aIso j G).inv ≫ (res j Λ).map (cnt j G)) ≫ (res j Λ).map (rr j G) := by
          simp only [Category.assoc]
      _ = (res j Λ).map (rr j G) := by rw [hcu, Category.id_comp]
  exact (gs_comp_apply A _ _ x).symm.trans (congrArg (fun φ => gs A φ x) hmor)

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_GOS_B_Inst =====
section

/-!
# S4-GOS-B, part Inst: the cotrace data of a two-chart extension

`ordDiv J`: the divisor `Q ↦ ord_Q J` of an ideal (`0` for `J = ⊥`).
`Cotrace.ofCharts`: for `Data` on `HOS A1 ⊕ HOS A2` (field `K`) and `HOS B1 ⊕ HOS B2` (field `L`) whose
valuations are the adic ones, and Dedekind charts `A_i → B_i` as in `Def_RP_GOS_B_Loc`, the `Cotrace` with
`pr = under`, `e = ramificationIdx'`, `d = ord (differentIdeal A_i B_i)`, `tr = Algebra.trace K L`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero RamanujanPetersson.RR
open scoped nonZeroDivisors

namespace RamanujanPetersson.GOS

section OrdDiv

end OrdDiv

section Builder

variable {Fq K L : Type*} [Field Fq] [Field K] [Field L] [Algebra Fq K] [Algebra Fq L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {A1 B1 A2 B2 : Type*}
  [CommRing A1] [IsDedekindDomain A1] [CommRing B1] [IsDedekindDomain B1] [Algebra A1 B1]
  [Module.IsTorsionFree A1 B1] [Algebra A1 K] [IsFractionRing A1 K] [Algebra A1 L] [IsScalarTower A1 K L]
  [Algebra B1 L] [IsFractionRing B1 L] [IsScalarTower A1 B1 L] [Module.Finite A1 B1]
  [IsIntegralClosure B1 A1 L] [Algebra.IsIntegral A1 B1]
  [CommRing A2] [IsDedekindDomain A2] [CommRing B2] [IsDedekindDomain B2] [Algebra A2 B2]
  [Module.IsTorsionFree A2 B2] [Algebra A2 K] [IsFractionRing A2 K] [Algebra A2 L] [IsScalarTower A2 K L]
  [Algebra B2 L] [IsFractionRing B2 L] [IsScalarTower A2 B2 L] [Module.Finite A2 B2]
  [IsIntegralClosure B2 A2 L] [Algebra.IsIntegral A2 B2]
variable {dK : Data Fq K (HeightOneSpectrum A1 ⊕ HeightOneSpectrum A2)}
  {dL : Data Fq L (HeightOneSpectrum B1 ⊕ HeightOneSpectrum B2)}

/-- The cotrace data of a two-chart extension. -/
def Cotrace.ofCharts (hK1 : ∀ P : HeightOneSpectrum A1, dK.v (Sum.inl P) = P.valuation K)
    (hK2 : ∀ P : HeightOneSpectrum A2, dK.v (Sum.inr P) = P.valuation K)
    (hL1 : ∀ Q : HeightOneSpectrum B1, dL.v (Sum.inl Q) = Q.valuation L)
    (hL2 : ∀ Q : HeightOneSpectrum B2, dL.v (Sum.inr Q) = Q.valuation L) : Cotrace dK dL where
  pr := Sum.map (HeightOneSpectrum.under A1) (HeightOneSpectrum.under A2)
  sec := Sum.map (fun P => (exists_under_eq A1 (K := K) (L := L) (B := B1) P).choose)
    (fun P => (exists_under_eq A2 (K := K) (L := L) (B := B2) P).choose)
  pr_sec P := by
    rcases P with P | P
    · exact congrArg Sum.inl (exists_under_eq A1 (K := K) (L := L) (B := B1) P).choose_spec
    · exact congrArg Sum.inr (exists_under_eq A2 (K := K) (L := L) (B := B2) P).choose_spec
  fib_finite P := by
    rcases P with P | P
    · apply ((finite_under_eq A1 (B := B1) P).image Sum.inl).subset
      rintro (Q | Q) hQ
      · exact ⟨Q, Sum.inl.inj hQ, rfl⟩
      · simp at hQ
    · apply ((finite_under_eq A2 (B := B2) P).image Sum.inr).subset
      rintro (Q | Q) hQ
      · simp at hQ
      · exact ⟨Q, Sum.inr.inj hQ, rfl⟩
  e := Sum.elim (fun Q => (Q.under A1).asIdeal.ramificationIdx' Q.asIdeal)
    (fun Q => (Q.under A2).asIdeal.ramificationIdx' Q.asIdeal)
  d := (ordDiv (differentIdeal A1 B1)).sumElim (ordDiv (differentIdeal A2 B2))
  d_nonneg Q := by
    rcases Q with Q | Q
    · exact ordDiv_nonneg _ Q
    · exact ordDiv_nonneg _ Q
  tr := Algebra.trace K L
  v_algebraMap Q c := by
    rcases Q with Q | Q
    · show dL.v (Sum.inl Q) _ = dK.v (Sum.inl (Q.under A1)) c ^ (Q.under A1).asIdeal.ramificationIdx' Q.asIdeal
      rw [hL1, hK1]; exact valuation_algebraMap_under A1 Q c
    · show dL.v (Sum.inr Q) _ = dK.v (Sum.inr (Q.under A2)) c ^ (Q.under A2).asIdeal.ramificationIdx' Q.asIdeal
      rw [hL2, hK2]; exact valuation_algebraMap_under A2 Q c
  trace_le P n y hy := by
    rcases P with P | P
    · rw [hK1]
      refine val_trace_le (B := B1) P n fun Q hQ => ?_
      have hu := (liesOver_iff_under_eq A1 P Q).1 hQ
      have h1 := hy (Sum.inl Q) (by show Sum.inl (Q.under A1) = Sum.inl P; rw [hu])
      rw [hL1] at h1
      simp only [Sum.elim_inl, Finsupp.sumElim_inl] at h1
      rwa [hu, ordDiv_apply (differentIdeal_ne_bot' (L := L) A1 K B1)] at h1
    · rw [hK2]
      refine val_trace_le (B := B2) P n fun Q hQ => ?_
      have hu := (liesOver_iff_under_eq A2 P Q).1 hQ
      have h1 := hy (Sum.inr Q) (by show Sum.inr (Q.under A2) = Sum.inr P; rw [hu])
      rw [hL2] at h1
      simp only [Sum.elim_inr, Finsupp.sumElim_inr] at h1
      rwa [hu, ordDiv_apply (differentIdeal_ne_bot' (L := L) A2 K B2)] at h1
  trace_sharp Q0 n := by
    classical
    rcases Q0 with Q0 | Q0
    · obtain ⟨y, hy, hTr⟩ := exists_val_trace_eq (K := K) (L := L) (Q0.under A1) Q0 ⟨rfl⟩ n
      refine ⟨y, ?_, ?_⟩
      · rintro (Q | Q) hQ
        · have hu : Q.under A1 = Q0.under A1 := Sum.inl.inj hQ
          have h1 := hy Q ((liesOver_iff_under_eq A1 _ Q).2 hu)
          rw [hL1]
          simp only [Sum.elim_inl, Finsupp.sumElim_inl]
          rw [hu, ordDiv_apply (differentIdeal_ne_bot' (L := L) A1 K B1)]
          by_cases hQQ : Q = Q0
          · subst hQQ
            rw [ordI_mul_asIdeal_self Q (differentIdeal_ne_bot' (L := L) A1 K B1)] at h1
            rw [Finsupp.single_eq_same]
            convert h1 using 2
            push_cast; ring
          · rw [ordI_mul_asIdeal_of_ne (differentIdeal_ne_bot' (L := L) A1 K B1) (Ne.symm hQQ)] at h1
            rw [Finsupp.single_apply, if_neg (fun h => hQQ (Sum.inl.inj h).symm), add_zero]
            exact h1
        · simp at hQ
      · show dK.v (Sum.inl (Q0.under A1)) _ = _
        rw [hK1]; exact hTr
    · obtain ⟨y, hy, hTr⟩ := exists_val_trace_eq (K := K) (L := L) (Q0.under A2) Q0 ⟨rfl⟩ n
      refine ⟨y, ?_, ?_⟩
      · rintro (Q | Q) hQ
        · simp at hQ
        · have hu : Q.under A2 = Q0.under A2 := Sum.inr.inj hQ
          have h1 := hy Q ((liesOver_iff_under_eq A2 _ Q).2 hu)
          rw [hL2]
          simp only [Sum.elim_inr, Finsupp.sumElim_inr]
          rw [hu, ordDiv_apply (differentIdeal_ne_bot' (L := L) A2 K B2)]
          by_cases hQQ : Q = Q0
          · subst hQQ
            rw [ordI_mul_asIdeal_self Q (differentIdeal_ne_bot' (L := L) A2 K B2)] at h1
            rw [Finsupp.single_eq_same]
            convert h1 using 2
            push_cast; ring
          · rw [ordI_mul_asIdeal_of_ne (differentIdeal_ne_bot' (L := L) A2 K B2) (Ne.symm hQQ)] at h1
            rw [Finsupp.single_apply, if_neg (fun h => hQQ (Sum.inr.inj h).symm), add_zero]
            exact h1
      · show dK.v (Sum.inr (Q0.under A2)) _ = _
        rw [hK2]; exact hTr
  resid P n z w hz hw := by
    rcases P with P | P
    · rw [hK1] at hz hw ⊢
      obtain ⟨c, hc⟩ := exists_sub_mul_val_le P n hz hw
      exact ⟨algebraMap A1 K c, by rw [HeightOneSpectrum.valuation_of_algebraMap]; exact P.intValuation_le_one c, hc⟩
    · rw [hK2] at hz hw ⊢
      obtain ⟨c, hc⟩ := exists_sub_mul_val_le P n hz hw
      exact ⟨algebraMap A2 K c, by rw [HeightOneSpectrum.valuation_of_algebraMap]; exact P.intValuation_le_one c, hc⟩
  approx P α E := by
    rcases P with P | P
    · obtain ⟨y, hy⟩ := exists_approx (finite_under_eq A1 (B := B1) P).toFinset
        (fun Q => α (Sum.inl Q)) (fun Q => E (Sum.inl Q))
      refine ⟨y, ?_⟩
      rintro (Q | Q) hQ
      · have hu : Q.under A1 = P := Sum.inl.inj hQ
        rw [hL1]; exact hy Q ((Set.Finite.mem_toFinset _).2 hu)
      · simp at hQ
    · obtain ⟨y, hy⟩ := exists_approx (finite_under_eq A2 (B := B2) P).toFinset
        (fun Q => α (Sum.inr Q)) (fun Q => E (Sum.inr Q))
      refine ⟨y, ?_⟩
      rintro (Q | Q) hQ
      · simp at hQ
      · have hu : Q.under A2 = P := Sum.inr.inj hQ
        rw [hL2]; exact hy Q ((Set.Finite.mem_toFinset _).2 hu)

end Builder

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Swan_GlobC =====
section

/-!
# S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`

For a finite separable `L / Fq(X)` the chart at infinity `infChart Fq L = integralClosure O_∞ L` is a Dedekind
domain, finite and free over `O_∞`, with finite residue rings (instances below, as in `S3-Places_B` for `Rinf`).
For a Galois cover `C : GalCover A` with function field `L`, a nonzero prime `P` of the chart gives local data
`C.infLocData Fq L P : LocData (infInertia P) L` (the `P`-adic valuation on `L` with the inertia group at `P`),
hence a ramification function `C.infRamFn` on the inertia group and the Swan conductor `C.swanInf ρ P` of a
representation `ρ` of the cover group at `P`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain Polynomial

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section InfChart

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] (L : Type) [Field L] [Algebra (RatFunc Fq) L]
  [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L]

instance infChart_free : Module.Free (Places.Oinf Fq) (infChart Fq L) :=
  IsIntegralClosure.module_free (Places.Oinf Fq) (RatFunc Fq) L _

end InfChart

section SwanInf

end SwanInf

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Lefschetz_OinfInt =====
section

/-!
# S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`

* `frobK`, `mem_range_of_pow_card`: the elements of `k` fixed by `x ↦ x^q` are those of `𝔽_q`.
* `conjPoly`, `exists_rationalize`: every `Q ≠ 0` in `k[X]` has a multiple `Q N = R` with `R ∈ 𝔽_q[X]`
  (`R = ∏_j Q^{σ^j}`, the norm).
* `isIntegral_of_mem_Oinf`: for any algebra `𝔽_q(X) → k(X)` extending `𝔽_q[X] → k[X]`, every `f ∈ O_∞(k)`
  is integral over `O_∞(𝔽_q)` (`f = P N / R` with `deg (P N) ≤ deg R`, a sum of constants times `X^n / R`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places

noncomputable section

section Frob

end Frob

section OinfInt

variable (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Algebra Fq k]
  [DecidableEq (RatFunc Fq)] [DecidableEq (RatFunc k)] [Algebra (RatFunc Fq) (RatFunc k)]
  (hι : ∀ p : Fq[X], algebraMap (RatFunc Fq) (RatFunc k) (algebraMap Fq[X] (RatFunc Fq) p) =
    algebraMap k[X] (RatFunc k) (p.map (algebraMap Fq k)))

include hι in
/-- **L4b core**: `O_∞(k)` is integral over `O_∞(𝔽_q)`. -/
theorem isIntegral_of_mem_Oinf (f : RatFunc k) (hf : f ∈ Oinf k) : IsIntegral (Oinf Fq) f := by
  classical
  by_cases h0 : f = 0
  · rw [h0]
    exact isIntegral_zero
  have hP0 : f.num ≠ 0 := RatFunc.num_ne_zero h0
  have hdeg : (f.num.natDegree : ℤ) - f.denom.natDegree ≤ 0 := by
    have h := (mem_Oinf_iff' k h0).1 hf
    rwa [← RatFunc.num_div_denom f, intDegree_div_polys k hP0 (RatFunc.denom_ne_zero f)] at h
  obtain ⟨N, R, hR0, hQN⟩ := exists_rationalize Fq k f.denom (RatFunc.denom_ne_zero f)
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQN
    exact hR0 (Polynomial.map_injective _ (algebraMap Fq k).injective (by rw [← hQN, Polynomial.map_zero]))
  have h3 : (f.denom * N).natDegree = R.natDegree := by
    rw [hQN, natDegree_map_eq_of_injective (algebraMap Fq k).injective R]
  have hQNdeg : (f.denom * N).natDegree = f.denom.natDegree + N.natDegree :=
    natDegree_mul (RatFunc.denom_ne_zero f) hN0
  have hA : ∀ p : k[X], p ≠ 0 → algebraMap k[X] (RatFunc k) p ≠ 0 := fun p hp =>
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 hp
  have hf' : f = algebraMap k[X] (RatFunc k) (f.num * N) /
      algebraMap k[X] (RatFunc k) (R.map (algebraMap Fq k)) := by
    rw [← hQN, map_mul, map_mul, mul_div_mul_right _ _ (hA N hN0), RatFunc.num_div_denom]
  rw [hf', as_sum_support_C_mul_X_pow (f.num * N), map_sum, Finset.sum_div]
  refine IsIntegral.sum _ fun n hn => ?_
  have hn' : n ≤ R.natDegree := by
    have h1 := le_natDegree_of_mem_supp n hn
    have h2 := natDegree_mul_le (p := f.num) (q := N)
    omega
  rw [map_mul, mul_div_assoc]
  refine IsIntegral.mul ?_ ?_
  · have hc : algebraMap k[X] (RatFunc k) (C ((f.num * N).coeff n)) =
        algebraMap k (RatFunc k) ((f.num * N).coeff n) := by
      rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [hc]
    exact isIntegral_const Fq k _
  · have hXn : algebraMap Fq[X] (RatFunc Fq) (X ^ n) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).2 (pow_ne_zero n X_ne_zero)
    have hRn : algebraMap Fq[X] (RatFunc Fq) R ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).2 hR0
    have hz : algebraMap Fq[X] (RatFunc Fq) (X ^ n) / algebraMap Fq[X] (RatFunc Fq) R ∈ Oinf Fq := by
      rw [mem_Oinf_iff' Fq (div_ne_zero hXn hRn), intDegree_div_polys Fq (pow_ne_zero n X_ne_zero) hR0,
        natDegree_X_pow]
      omega
    have hz' : algebraMap k[X] (RatFunc k) (X ^ n) / algebraMap k[X] (RatFunc k) (R.map (algebraMap Fq k)) =
        algebraMap (Oinf Fq) (RatFunc k) ⟨_, hz⟩ := by
      rw [IsScalarTower.algebraMap_apply (Oinf Fq) (RatFunc Fq) (RatFunc k)]
      show _ = algebraMap (RatFunc Fq) (RatFunc k)
        (algebraMap Fq[X] (RatFunc Fq) (X ^ n) / algebraMap Fq[X] (RatFunc Fq) R)
      rw [map_div₀, hι, hι, Polynomial.map_pow, Polynomial.map_X]
    rw [hz']
    exact isIntegral_algebraMap

end OinfInt

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrMax =====
section

/-!
# S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`

* `unram_normalClosure`: the normal closure `M` of `P` is unramified as soon as every automorphism of `K̄` with
  inertial restriction to `M` fixes `P` (conjugates of an inertia element are inertial at translated primes).
* `le_maxUnram_of_unrIn` (D2): for `E ⊆ K_U` finite over `K`, every finite Galois `L'/E` unramified over `A` lies in
  `K_U` (take `N ⊇ E` in `unramSet`, `M` = normal closure of `L' ⊔ N`).
* `mem_maxUnram_iff_of_sub`: `y ∈ maxUnram A E ↔ ι y ∈ maxUnram A K` for any `ι : Ē ≃ₐ[E] K̄` (D1 + D2).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section Max

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- (D2) For `E ⊆ K_U` finite over `K`, a finite Galois `L'/E` unramified over `A` lies in `K_U`. -/
theorem le_maxUnram_of_unrIn (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (hE : E ≤ maxUnram A K) (L' : IntermediateField E (AlgebraicClosure K))
    (hL' : UnrIn A E (AlgebraicClosure K) L') : ∀ z ∈ L', z ∈ maxUnram A K := by
  obtain ⟨N, hN, hEN⟩ := exists_unramSet_ge A K E hE
  have := hN.1
  have := hN.2.1
  have := hL'.1
  have := hL'.2.1
  have : FiniteDimensional K L' := Module.Finite.trans E L'
  have : FiniteDimensional K (L'.restrictScalars K) := inferInstanceAs (FiniteDimensional K L')
  have hsepP : L'.restrictScalars K ⊔ N ≤ separableClosure K (AlgebraicClosure K) :=
    sup_le (le_sepCl_of_unrIn A K hN hEN L') (le_separableClosure K _ N)
  have : Algebra.IsSeparable K (IntermediateField.normalClosure K ↥(L'.restrictScalars K ⊔ N) (AlgebraicClosure K)) := by
    rw [← le_separableClosure_iff]
    exact (IntermediateField.normalClosure_mono _ _ hsepP).trans
      (separableClosure.normalClosure_eq_self K _).le
  have hLM : ∀ x ∈ L', x ∈ IntermediateField.normalClosure K ↥(L'.restrictScalars K ⊔ N) (AlgebraicClosure K) := fun x hx =>
    IntermediateField.le_normalClosure _ ((le_sup_left : L'.restrictScalars K ≤ L'.restrictScalars K ⊔ N)
      ((IntermediateField.mem_restrictScalars K).2 hx))
  have hNM : N ≤ IntermediateField.normalClosure K ↥(L'.restrictScalars K ⊔ N) (AlgebraicClosure K) :=
    le_sup_right.trans (IntermediateField.le_normalClosure _)
  have hM : IntermediateField.normalClosure K ↥(L'.restrictScalars K ⊔ N) (AlgebraicClosure K) ∈ unramSet A K := by
    refine ⟨inferInstance, ⟨⟩, unram_normalClosure A K _ ?_⟩
    intro Q hQ ρ hρ
    have hfN := fix_of_unram A K hNM hN.2.2 Q ρ hρ
    have hfL := fix_of_unrIn A K L' hL' hLM Q ρ (fun x hx => hfN x (hEN hx)) hρ
    have hfix : ρ ∈ (L'.restrictScalars K ⊔ N).fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup]
      exact ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
          hfL x ((IntermediateField.mem_restrictScalars K).1 hx),
        (IntermediateField.mem_fixingSubgroup_iff _ _).2 hfN⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hfix
  intro z hz
  exact (mem_maxUnram_iff A K z).2 ⟨_, hM, hLM z hz⟩

end Max

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockGrp =====
section

/-!
# S4-Lefschetz, L3d3a: the block subgroup `H_ω`

For `g` whose inverse acts on constants as `x ↦ x ^ (q ^ m)` (e.g. `g = c0⁻¹ (φ⁻¹)^m`, `ginv_apply`), a finite
quotient `π : π₁ → Gf` and a primitive `((q^m)^|Gf| - 1)`-th root of unity `ζ` in `K_U`:
`blkH π g ζ hζ = {x | ∃ k : ℤ, π x = π g ^ k ∧ x ζ = g ^ k ζ}` is an open subgroup (`isOpen_blkH`) containing `g`
(`g_mem_blkH`) with `blkH ⊓ π₁^geo = π₁^geo ⊓ ker π` (`mem_blkH_geo_iff`), and it fixes `𝔽_{q^m}` (`blkH_fix`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh GalCover

section BlockGrp

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- A Frobenius lift acts on constants as `x ↦ x ^ (q ^ n)` through its `n`-th power. -/
theorem frob_pow_apply {q : ℕ} {φ : Pi1 A K} (hφ : IsFrobLift A K q φ) {x : maxUnram A K} (hx : IsConst q x)
    (n : ℕ) : (φ ^ n) x = x ^ (q ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one, AlgEquiv.one_apply]
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hφ x hx, ← pow_mul, ← pow_succ']

/-- For `g = c0⁻¹ (φ⁻¹)^m` (`c0` geometric, `φ` a Frobenius lift), `g⁻¹` acts on constants as `x ↦ x ^ (q ^ m)`. -/
theorem ginv_apply {q : ℕ} {φ c0 : Pi1 A K} (hφ : IsFrobLift A K q φ) (hc0 : c0 ∈ pi1geo A K q) (m : ℕ)
    (x : maxUnram A K) (hx : IsConst q x) : (c0⁻¹ * φ⁻¹ ^ m)⁻¹ x = x ^ (q ^ m) := by
  rw [mul_inv_rev, inv_inv, inv_pow, inv_inv, AlgEquiv.mul_apply, (mem_pi1geo A K q c0).1 hc0 x hx,
    frob_pow_apply hφ hx m]

end BlockGrp

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtCov =====
section

/-!
# S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points

* `exists_unramSet_fix`: a finite unramified Galois level `L` containing a finite set of `K_U`, whose fixer in
  `π₁(U)` lies in a given open subgroup; `fix_of_resPt_eq_one`, `pi_eq_of_resPt_eq`, `piBar` (`π` through
  `Gal(L/K)`), `piBar_resPt`.
* `isConj_of_isFrobPt`: two Frobenius elements at the same point are conjugate modulo an open normal subgroup.
* `kStar hq n`: the constants `x ∈ K_U` with `x ^ (q ^ n) = x` (a finite field with an `Fq`-algebra structure),
  `incStar` into the pro-chart.
* `exists_normFrob`: at every point `u` (with `Fr ∘ u = u`, finite image) there are a point `w` of the pro-chart over
  `u` and a Frobenius element `F` (`w ∘ F = Fr ∘ w`) with `w = ιS` on `kStar` (normalization by `φ ^ j`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtCovLevel

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K}

/-- `π` through `Gal(L/K)`, when `ker resPt ≤ ker π`. -/
def piBar {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (hker : ∀ σ, resPt A K hLU σ = 1 → π σ = 1) :
    (L ≃ₐ[K] L) →* Gf where
  toFun g := π (resPt_surjective A K hLU g).choose
  map_one' := hker _ (resPt_surjective A K hLU 1).choose_spec
  map_mul' g h := by
    rw [← map_mul]
    apply pi_eq_of_resPt_eq hLU π hker
    rw [map_mul, (resPt_surjective A K hLU _).choose_spec, (resPt_surjective A K hLU g).choose_spec,
      (resPt_surjective A K hLU h).choose_spec]

end PtCovLevel

section KStar

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable {k0 : Type} [Field k0] [Fintype k0] [Algebra k0 K] {p e : ℕ} [Fact p.Prime] [CharP K p]

/-- `k0 → kStar`. -/
def kStarMap (hq : Fintype.card k0 = p ^ e) (n : ℕ) : k0 →+* kStar A K hq n :=
  ((algebraMap K (maxUnram A K)).comp (algebraMap k0 K)).codRestrict (kStar A K hq n) fun c => by
    rw [mem_kStar, RingHom.comp_apply, ← map_pow, ← map_pow, FiniteField.pow_card_pow]

instance kStarAlgebra (hq : Fintype.card k0 = p ^ e) (n : ℕ) : Algebra k0 (kStar A K hq n) :=
  (kStarMap A K hq n).toAlgebra

theorem kStar_algebraMap_val (hq : Fintype.card k0 = p ^ e) (n : ℕ) (c : k0) :
    ((algebraMap k0 (kStar A K hq n) c : kStar A K hq n) : maxUnram A K) =
      algebraMap K (maxUnram A K) (algebraMap k0 K c) := rfl

theorem isIntegral_of_pow_eq {Q : ℕ} (hQ : 1 < Q) {x : maxUnram A K} (hx : x ^ Q = x) : IsIntegral A x := by
  refine ⟨X ^ Q - X, monic_X_pow_sub (lt_of_le_of_lt degree_X_le (by exact_mod_cast hQ)), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_X, hx, sub_self]

end KStar

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtE =====
section

/-!
# S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count

* `mem_range_thetaE_iff_fix`: `range thetaE` = the automorphisms of `K_U` fixing `E` pointwise;
* `resPt_mem_fix_iff`: `resPt x ∈ Gal(L/E) ↔ x` fixes `E`;
* `rfixE`: the `Gal(L/E)`-invariants of the integral closure of `R_fin` in `L`; `rfixEquiv : R_E ≃+* rfixE`;
* `kcInc`, `toStar`, `kappaE`: the constants of `E` in `K_U`, in `kStar`, in `rfixE`;
* `frob_apply_kStar`: a normalized Frobenius acts on `kStar` as `x ↦ x^Q`;
* `hGH_ptE`, `hcond_ptE`, `hRpG_ptE`, `hRpD_ptE`: the hypotheses of `card_fixed_blk_lift`;
* `card_pt_blk`: the `k_E`-points of `R_E` over a point `u` of `U` = `#{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section PtE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {K}

theorem resPt_mem_fix_iff {E L : IntermediateField K (AlgebraicClosure K)} (hEL : E ≤ L)
    (hLU : L ≤ maxUnram (Rfin Fq K) K) [Normal K L] (x : Pi1 (Rfin Fq K) K) :
    resPt (Rfin Fq K) K hLU x ∈ galLE hEL ↔
      ∀ y : maxUnram (Rfin Fq K) K, (y : AlgebraicClosure K) ∈ E → x y = y := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    have h1 := h ⟨(y : AlgebraicClosure K), hEL hy⟩ ((IntermediateField.mem_restrict hEL _).2 hy)
    have h2 := resPt_apply (Rfin Fq K) K hLU x ⟨(y : AlgebraicClosure K), hEL hy⟩
    rw [h1] at h2
    have h3 : IntermediateField.inclusion hLU ⟨(y : AlgebraicClosure K), hEL hy⟩ = y := Subtype.ext rfl
    rw [h3] at h2
    exact Subtype.ext h2.symm
  · intro h z hz
    apply Subtype.ext
    rw [resPt_apply]
    exact congrArg Subtype.val
      (h (IntermediateField.inclusion hLU z) ((IntermediateField.mem_restrict hEL z).1 hz))

section RFix

variable {E L : IntermediateField K (AlgebraicClosure K)} (hEL : E ≤ L)

theorem mem_rfixE_iff (b : integralClosure (Rfin Fq K) L) : b ∈ rfixE Fq hEL ↔ ∀ h : galLE hEL, h • b = b :=
  Iff.rfl

theorem rfixE_ext {c c' : rfixE Fq hEL}
    (h : (((c : integralClosure (Rfin Fq K) L) : L) : AlgebraicClosure K) =
      (((c' : integralClosure (Rfin Fq K) L) : L) : AlgebraicClosure K)) : c = c' :=
  Subtype.ext (Subtype.ext (Subtype.ext h))

theorem isIntegral_incl_ptE (x : Rfin Fq E) :
    IsIntegral (Rfin Fq K) (IntermediateField.inclusion hEL (x : E)) := by
  have h1 : IsIntegral Fq[X] (((IntermediateField.inclusion hEL).restrictScalars Fq[X]) (x : E)) :=
    IsIntegral.map ((IntermediateField.inclusion hEL).restrictScalars Fq[X]) x.2
  exact h1.tower_top

theorem isGaloisGroup_ptE [FiniteDimensional K L] [IsGalois K L] :
    IsGaloisGroup (L ≃ₐ[K] L) (Rfin Fq K) (integralClosure (Rfin Fq K) L) := by
  haveI : IsFractionRing (integralClosure (Rfin Fq K) L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := Rfin Fq K) K L
  exact IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (Rfin Fq K) (integralClosure (Rfin Fq K) L) K L

theorem faithfulSMul_rfixE : FaithfulSMul (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ h => Subtype.ext h

end RFix

section Hyp

variable {p e : ℕ} [Fact p.Prime] [CharP K p]
variable {E L : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [Algebra.IsSeparable K E]

variable (hEL : E ≤ L) [FiniteDimensional K L] [IsGalois K L]

/-- `ptRes` for `B = O_L` and `C = rfixE` (its instance arguments are fixed here, before `w` is supplied). -/
abbrev ptResE (Ω : Type) [Field Ω] :=
  ptRes (B := integralClosure (Rfin Fq K) L) (G := L ≃ₐ[K] L) (Ω := Ω) (rfixE Fq hEL)

end Hyp

end PtE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx =====
section

/-!
# S4-PD umbrella: the perfect complex and the cone in the S3 chart

Items (1)-(3) are `Def_RP_Tsen`, `Def_RP_TameInertia`, `Def_RP_CdOne`; item (5) (the perfect `Λ[Γ]`-complex, mod `l^m`)
is `Def_RP_PerfectCx_RedPC` and its imports. This file closes item (4) in the S3 chart (`U = Spec Rfin`, boundary over `∞`):
* `h2Equiv_S3`: for `ρ = τ ∘ π` (`π` cut out by a finite unramified `M`), the cone's `H²` is `H²_c = V_Γ`, and the
  cone Frobenius of `φ⁻¹` (`φ` a Frobenius lift, true boundary permutation) is `q • ρ(φ⁻¹)` (`= V_Γ(-1)`).
* **`h2Equiv_lisse`**: the same for every lisse `ρ` (finite `V`, open kernel).
* `cone_h3_eq_zero`: the cone's `H³ = Π_s H²(Γ ⊓ I_s, -)` vanishes.
Explicit hypotheses: `PicDivU` (`cd_l ≤ 1`) and `PicDivX` (residue surjectivity), as in `CdOne` / `Cone_Exist`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh Kummer CP4a Residue
open scoped Pointwise Polynomial

attribute [local instance] GalCover.grp GalCover.fG

section Gen

end Gen

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- A geometric element times a Frobenius lift is a Frobenius lift. -/
theorem isFrobLift_geo_mul {g φ : Pi1 (Places.Rfin Fq F) F}
    (hg : g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq))
    (hφ : IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq) φ) :
    IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq) (g * φ) := by
  intro x hx
  rw [AlgEquiv.mul_apply, hφ x hx]
  obtain ⟨n, hn, hxn⟩ := hx
  exact (mem_pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) g).1 hg _
    ⟨n, hn, by rw [← pow_mul, mul_comm (Fintype.card Fq), pow_mul, hxn]⟩

end S3

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_SwB =====
section

/-!
# S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`

S4-GOS-C states K4 with `swanQ` (S4-Swan's ramification function of the inertia local data on the `Rinf` chart,
base ring `Rinf Fq Fq(X)`), S4-Swan's `swanInf_Lpsi` is about `GalCover.swanInf` (inertia local data on
`infChart`, base ring `O_∞`). Both charts are `integralClosure O_∞ Mf`, the valuations and the chosen uniformizers
agree, and the two inertia groups agree; **`swanQ_eq_swanInf`** is the bridge for `coverOf Rfin Fq(X) Mf hM`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.EtPi1Geo

open Places GalCover GOS

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf]
  [IsGalois (RatFunc Fq) Mf] (hM : Mf ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

instance covM_algebra : Algebra (covM Fq hM).B Mf :=
  inferInstanceAs (Algebra (integralClosure (Rfin Fq (RatFunc Fq)) Mf) Mf)

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_Swan_GlobASF1 =====
section

/-!
# S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)

For Artin-Schreier generator data `h : C.IsASGen Fq L y f N` every `σ` of the cover group moves `y` by a
constant: `σ y = y + h.val σ` with `h.val σ ∈ Fq`. The map `h.val` is an injective additive character
(`h.char : C.G →* Multiplicative Fq`), bijective because `|G| = q`. For an additive character `ψ : Fq → k`
the rank-one character `h.lpsi ψ : σ ↦ ψ(σ y - y)` is the cover-level `L_ψ(f)`; for `ψ` nontrivial it has
`Sw_∞ = N` (`swanInf_lpsi`), and Katz's K4 holds for `ρ ⊗ L_ψ(f)` when `Sw_∞(ρ) < N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ASChar

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}
variable {Fq : Type} [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable {L : Type} [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L] [Fintype Fq]
variable {y : L} {f : RatFunc Fq} {N : ℕ}

theorem IsASGen.val_spec (h : C.IsASGen Fq L y f N) (σ : C.G) :
    σ • y = y + algebraMap (RatFunc Fq) L (algebraMap Fq (RatFunc Fq) (h.val σ)) :=
  (exists_smul_sub (C := C) h.eq σ).choose_spec

theorem IsASGen.val_mul (h : C.IsASGen Fq L y f N) (σ τ : C.G) :
    h.val (σ * τ) = h.val σ + h.val τ := by
  have h1 := h.val_spec (σ * τ)
  rw [mul_smul, h.val_spec τ, smul_add, smul_algebraMap_K C Fq L σ, h.val_spec σ, add_assoc] at h1
  have h2 : algebraMap (RatFunc Fq) L (algebraMap Fq (RatFunc Fq) (h.val (σ * τ))) =
      algebraMap (RatFunc Fq) L (algebraMap Fq (RatFunc Fq) (h.val σ + h.val τ)) := by
    rw [map_add, map_add]
    exact (add_left_cancel h1).symm
  exact ((algebraMap (RatFunc Fq) L).injective.comp (algebraMap Fq (RatFunc Fq)).injective) h2

theorem IsASGen.val_injective (h : C.IsASGen Fq L y f N) : Function.Injective h.val := by
  intro σ τ hστ
  have h1 : σ • y = τ • y := by rw [h.val_spec σ, h.val_spec τ, hστ]
  have h2 : (τ⁻¹ * σ) • y = y := by rw [mul_smul, h1, inv_smul_smul]
  exact (inv_mul_eq_one.1 (h.gen _ h2)).symm

end ASChar

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_EtOrth_AsDat =====
section

/-!
# S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`

For `f ∈ R_fin = 𝔽_q[T]` (`Rfin Fq (RatFunc Fq)`): the Artin-Schreier field **`asMf Fq f`** (`asField`, the splitting
field of `Y^q - Y + f`, finite Galois, unramified over `R_fin`, inside `K_U`), its Galois group with the restriction
**`asPi Fq f : π₁ ⟶ Gal(M_f/K)`** (surjective, open kernel, kernel = fixing group), the root **`asY Fq f`** in `M_f`, and
**`isASGen`**: `y` is an Artin-Schreier generator of the cover `covM` of degree `N` when `deg f = N ≥ 1`, `(N, q) = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

theorem asY_pow : asY Fq f ^ Fintype.card Fq =
    asY Fq f - algebraMap (RatFunc Fq) (asMf Fq f) (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) := by
  apply Subtype.ext
  show (asRoot Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) ^ Fintype.card Fq =
    asRoot Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f - algebraMap (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f)
  rw [root_pow_card Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (asRoot_mem Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f)]
  rfl

/-- Only the identity fixes the root `y` (all roots are `y + c`, `c ∈ 𝔽_q`). -/
theorem eq_one_of_fix (σ : asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) (hσ : σ (asY Fq f) = asY Fq f) : σ = 1 := by
  have hroots : ∀ z ∈ (asPoly Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f).rootSet (asMf Fq f), σ z = z := by
    intro z hz
    have hz' : (z : AlgebraicClosure (RatFunc Fq)) ∈
        (asPoly Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f).rootSet (AlgebraicClosure (RatFunc Fq)) := by
      rw [Polynomial.mem_rootSet] at hz ⊢
      refine ⟨hz.1, ?_⟩
      have := congrArg (fun w : asMf Fq f => (w : AlgebraicClosure (RatFunc Fq))) hz.2
      simpa [Polynomial.aeval_algHom_apply] using this
    obtain ⟨c, hc⟩ := root_sub_root Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
      (asRoot_mem Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) hz'
    have hzc : z = asY Fq f + algebraMap (RatFunc Fq) (asMf Fq f) (algebraMap Fq (RatFunc Fq) c) := by
      apply Subtype.ext
      simp only [IntermediateField.coe_add, IntermediateField.coe_algebraMap_apply]
      rw [← IsScalarTower.algebraMap_apply, hc]
      simp [asY]
    rw [hzc, map_add, AlgEquiv.commutes, hσ]
  have h := AlgHom.ext_of_adjoin_eq_top (s := (asPoly Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f).rootSet (asMf Fq f))
    (Polynomial.IsSplittingField.adjoin_rootSet _ _) (φ₁ := σ.toAlgHom) (φ₂ := AlgHom.id _ _) hroots
  exact AlgEquiv.ext fun x => by
    simpa using congrArg (fun φ : asMf Fq f →ₐ[RatFunc Fq] asMf Fq f => φ x) h

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_LineBC =====
section

/-!
# S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`

* `bcbcIso`: the iterated base change `(c ×_B S) ×_S Y` and `c ×_B Y` are isomorphic compactification data;
* **`lineBcIso`**: for a family `F` on `A¹_T × S` and a line `g : A¹_s ⟶ S` over `K`,
  `g^* R^q pr_! F ≅ R^q pr_! ((1 × g)^* F)` (S4-EtPBC-C3 `bcIsoBC` + `cptTr` along `bcbcIso`);
* `hcIsoOfIso`: `H^n_c` along an isomorphism of sheaves;
* **`fovLine_bc`**: `H⁰_c(A¹_s, g^* R¹ pr_! F) = 0` whenever `(1 × g)^* F ≅ L_ψ(P(T) + s·l(T)) ⊗ pr_T^* M`
  (FOV-LINE for `lineSh`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3

universe u

section BcBc

end BcBc

section Line

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)] (hg : g ≫ gS = A1.toSpecK K)

set_option backward.isDefEq.respectTransparency false in
theorem lineMap_eq :
    pullback.fst (pullback.snd (A1.toSpecK K) gS) g =
      (bcbcIso (A1.cpt K) gS g hg).eX.hom ≫ lineMap K gS g hg := by
  apply pullback.hom_ext
  · simp [lineMap]
    rw [bcbcIso_eX_fst]
  · simpa [lineMap, bcbcIso_eX_snd_assoc] using
      (pullback.condition (f := pullback.snd (A1.toSpecK K) gS) (g := g))

end Line

end RamanujanPetersson.EtOrth

end

end


