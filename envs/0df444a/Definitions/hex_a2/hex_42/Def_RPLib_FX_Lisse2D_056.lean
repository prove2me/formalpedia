-- Prove2me | Definitions.hex_a2.hex_42.Def_RPLib_FX_Lisse2D_056
-- name    : RPLib_FX_Lisse2D_056
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:16:48.571631+00:00
-- url     : https://prove2.me/theorems/a2423ae2-733c-5c79-99e7-11fc390631b0
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 056
-- statement:
--   File 056 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_PerfectCx_CxIso`: S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
--   * `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
--   * `S4.Def_RP_GOS_B_Seq`: S4-GOS-B, part Seq: the twisted Frobenius trace sequence of the perfect complex
--   * `S4.Def_RP_EtOrth_AsGeo`: S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`
--   * `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
--   * `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
--   * `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
--   * `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_GOS_C_LIFTb`: S4-GOS-C, part LIFTb: lifting the idempotent of a projective module
--   * `S4.Def_RP_GOS_C_LIFTc`: S4-GOS-C, part LIFTc: projective modules lift
--   * `S4.Def_RP_GOS_C_BETA`: S4-GOS-C, part BETA: the Brauer trace function `β`
--   * `S4.Def_RP_GOS_C_B2`: S4-GOS-C, part B2: Brauer's formula for `dim (P' ⊗ M)_G` and subgroup sums of `β`
--   * `S4.Def_RP_GOS_C_PCB`: S4-GOS-C, part PCB: Brauer's formula for the perfect complex `PC`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_28.Def_RPLib_FX_Lisse2D_040
import Definitions.hex_3c.hex_c9.Def_RPLib_FX_Lisse2D_042

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 056

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_PerfectCx_CxIso`: S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
* `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
* `S4.Def_RP_GOS_B_Seq`: S4-GOS-B, part Seq: the twisted Frobenius trace sequence of the perfect complex
* `S4.Def_RP_EtOrth_AsGeo`: S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`
* `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
* `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
* `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
* `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_GOS_C_LIFTb`: S4-GOS-C, part LIFTb: lifting the idempotent of a projective module
* `S4.Def_RP_GOS_C_LIFTc`: S4-GOS-C, part LIFTc: projective modules lift
* `S4.Def_RP_GOS_C_BETA`: S4-GOS-C, part BETA: the Brauer trace function `β`
* `S4.Def_RP_GOS_C_B2`: S4-GOS-C, part B2: Brauer's formula for `dim (P' ⊗ M)_G` and subgroup sums of `β`
* `S4.Def_RP_GOS_C_PCB`: S4-GOS-C, part PCB: Brauer's formula for the perfect complex `PC`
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

variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)]
  [IsScalarTower R0 K (maxUnram A K)]

variable {A K q R0} {S : Type} (D : BdryData A K q R0 S)

/-- The chosen correcting elements `h_s ∈ π₁^geo` for `ψ`. -/
def BdryData.frobH (ψ : Pi1 A K) : S → pi1geo A K q := (D.exists_compat ψ).choose_spec.choose

theorem BdryData.frob_compat (ψ : Pi1 A K) :
    BdryCompat (pi1geo A K q) D.inertia ψ (D.frobTau ψ) (D.frobH ψ) :=
  (D.exists_compat ψ).choose_spec.choose_spec

end Boundary

/-! ## Curve cohomology and the geometric Frobenius -/

section Cohomology

variable {A K} {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)]
  [IsScalarTower R0 K (maxUnram A K)] {S : Type}
  {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Pi1 A K) M)

/-- GEOMETRIC Frobenius on `⊕_s M^{I_s}`. -/
def geomFrobBdry (D : BdryData A K q R0 S) (φ : Pi1 A K) :
    bdryInv ρ (pi1geo A K q) D.inertia →ₗ[Λ] bdryInv ρ (pi1geo A K q) D.inertia :=
  frobBdry ρ (pi1geo A K q) D.inertia φ⁻¹ (D.frobTau φ⁻¹) (D.frobH φ⁻¹) (D.frob_compat φ⁻¹)

/-- GEOMETRIC Frobenius on `H¹_c`. -/
def geomFrobH1c (D : BdryData A K q R0 S) (φ : Pi1 A K) : curveH1c q ρ D →ₗ[Λ] curveH1c q ρ D :=
  frobH1c ρ (pi1geo A K q) D.inertia φ⁻¹ (D.frobTau φ⁻¹) (D.frobH φ⁻¹) (D.frob_compat φ⁻¹)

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

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {q : ℕ} {R0 : Type} [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)] {S : Type}
  {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Pi1 A K) M)
  (D : BdryData A K q R0 S)

/-- The geometric Frobenius preserves `H¹_par`. -/
theorem geomFrobH1_mem_curveH1par (φ : Pi1 A K) {x : curveH1 q ρ} (hx : x ∈ curveH1par q ρ D) :
    geomFrobH1 q ρ φ x ∈ curveH1par q ρ D := by
  have hx' : x ∈ LinearMap.range (h1cToH1 ρ (pi1geo A K q) D.inertia) := by
    rw [range_h1cToH1]; exact hx
  obtain ⟨y, rfl⟩ := hx'
  show _ ∈ H1par ρ (pi1geo A K q) D.inertia
  rw [← range_h1cToH1]
  exact ⟨geomFrobH1c q ρ D φ y, h1cToH1_frobH1c ρ (pi1geo A K q) D.inertia φ⁻¹ (D.frobTau φ⁻¹) (D.frobH φ⁻¹)
    (D.frob_compat φ⁻¹) y⟩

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
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

section PsiFrob

variable {N : ℕ} [NeZero N]

variable {ζ : maxUnram (Rfin Fq F) F} (hζ : IsPrimitiveRoot ζ N) (hζΓ : ∀ σ ∈ pi1geo (Rfin Fq F) F (Fintype.card Fq), σ ζ = ζ) {S : Type} (D : BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) S)

/-- `kchar (φ⁻¹ α)` is parabolic when `kchar α` is (`F [kchar α] = q • [kchar (φ⁻¹ α)]`, `q` invertible). -/
theorem kclass_rad_map_mem_par {φ : Pi1 (Rfin Fq F) F} (hφζ : φ ζ = epow ζ ((Fintype.card Fq : ℕ) : ZMod N))
    {q' : ZMod N} (hq' : ((Fintype.card Fq : ℕ) : ZMod N) * q' = 1) {α : (maxUnram (Rfin Fq F) F)ˣ}
    (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N) (hx : kclass hζ hζΓ hα ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D) :
    kclass hζ hζΓ (rad_map φ⁻¹ hα) ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D := by
  have hF := geomFrobH1_kclass hζ hζΓ hφζ hq' hα
  have h2 := Submodule.smul_mem _ q' (geomFrobH1_mem_curveH1par (triv F (maxUnram (Rfin Fq F) F) N) D φ hx)
  rw [hF, smul_smul, mul_comm, hq', one_smul] at h2
  exact h2

theorem geomFrob_kclass_par {φ : Pi1 (Rfin Fq F) F} (hφζ : φ ζ = epow ζ ((Fintype.card Fq : ℕ) : ZMod N))
    {q' : ZMod N} (hq' : ((Fintype.card Fq : ℕ) : ZMod N) * q' = 1) {α : (maxUnram (Rfin Fq F) F)ˣ}
    (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N) (hx : kclass hζ hζΓ hα ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D) :
    (⟨geomFrobH1 (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) φ (kclass hζ hζΓ hα),
        geomFrobH1_mem_curveH1par _ D φ hx⟩ : curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D) =
      Fintype.card Fq • (⟨kclass hζ hζΓ (rad_map φ⁻¹ hα), kclass_rad_map_mem_par hζ hζΓ D hφζ hq' hα hx⟩ : curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_nsmul]
  show geomFrobH1 (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) φ (kclass hζ hζΓ hα) =
    Fintype.card Fq • kclass hζ hζΓ (rad_map φ⁻¹ hα)
  rw [geomFrobH1_kclass hζ hζΓ hφζ hq' hα, Nat.cast_smul_eq_nsmul]

end PsiFrob

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_CxIso =====
section

/-!
# S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`

For a finite `Gf`-representation `τ` on `M` (pulled back to `G` along `π`), the coinvariants of the free model
`P = [A → E_Γ × A^S → Π_s E_s]` tensored with `M` are identified termwise with the cone complex
`K(M) = [M → Z¹(Γ; M) × M^S → Π_s Z¹(Γ ⊓ I s; M)]` (`coinvA`, `iso1`, `iso2`), and the identifications commute with
the differentials (`iso1_map_d0`, `iso2_map_d1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings Representation TensorProduct

noncomputable section

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)
  (hπ : IsOpen (π.ker : Set G))
  {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

variable [Finite Λ] [Finite Gf] [Finite M] {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
  (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)

variable (S) in
/-- `(P¹ ⊗ M)_{Gf} ≃ Z¹(Γ; M) × M^S`. -/
def iso1 [Fintype S] [DecidableEq S] :
    Coinvariants ((rho1 Λ π Γ S).tprod τ) ≃ₗ[Λ] Z1 (τ.comp π) Γ × (S → M) :=
  coinvProd τ (eRep π Γ) (repPi fun _ : S => rRep Λ Gf) ≪≫ₗ
    (tensorEquiv π Γ τ hΛ hall hπ).prodCongr
      (coinvPi τ (fun _ : S => rRep Λ Gf) ≪≫ₗ LinearEquiv.piCongrRight fun _ => coinvA τ)

/-- `(P² ⊗ M)_{Gf} ≃ Π_s Z¹(Γ ⊓ I s; M)`. -/
def iso2 [Fintype S] [DecidableEq S] :
    Coinvariants ((rho2 Λ π Γ I).tprod τ) ≃ₗ[Λ] ((s : S) → Z1 (τ.comp π) (Γ ⊓ I s)) :=
  coinvPi τ (fun s => eRep (Λ := Λ) π (Γ ⊓ I s)) ≪≫ₗ
    LinearEquiv.piCongrRight fun s => tensorEquiv π (Γ ⊓ I s) τ hΛ (hallI s) hπ

variable (S) in
theorem iso1_mk_tmul [Fintype S] [DecidableEq S] (p : Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) (m : M) :
    iso1 π Γ S hπ τ hΛ hall (Coinvariants.mk _ (p ⊗ₜ m)) =
      (Phi π Γ τ (Coinvariants.mk _ (p.1 ⊗ₜ m)), fun s => τ.asAlgebraHom (p.2 s) m) := rfl

theorem iso2_mk_tmul [Fintype S] [DecidableEq S] (p : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) (m : M) (s : S) :
    iso2 π Γ I hπ τ hΛ hallI (Coinvariants.mk _ (p ⊗ₜ m)) s = Phi π (Γ ⊓ I s) τ (Coinvariants.mk _ (p s ⊗ₜ m)) := rfl

/-- The degree-1 square: `iso2 ∘ (d¹ ⊗ M) = d¹_K ∘ iso1`. -/
theorem iso2_map_d1 [Fintype S] [DecidableEq S] (u : Coinvariants ((rho1 Λ π Γ S).tprod τ)) :
    iso2 π Γ I hπ τ hΛ hallI (Coinvariants.map _ _ ((d1I Λ π Γ I hπ).rTensor τ) u) =
      cx1 (τ.comp π) Γ I (isOpen_comp_ker π τ hπ) (iso1 π Γ S hπ τ hΛ hall u) := by
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ u
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul p m =>
    refine funext fun s => Subtype.ext (funext fun g => ?_)
    simp only [Coinvariants.map_mk, IntertwiningMap.rTensor_apply, iso1_mk_tmul, iso2_mk_tmul, Phi_mk_tmul,
      d1I_val_apply, cx1_apply, map_sub, LinearMap.sub_apply, act_single_mul, MonoidHom.comp_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem iso2_comp_d1 [Fintype S] [DecidableEq S] :
    (iso2 π Γ I hπ τ hΛ hallI).toLinearMap ∘ₗ Coinvariants.map _ _ ((d1I Λ π Γ I hπ).rTensor τ) =
      cx1 (τ.comp π) Γ I (isOpen_comp_ker π τ hπ) ∘ₗ (iso1 π Γ S hπ τ hΛ hall).toLinearMap :=
  LinearMap.ext (iso2_map_d1 π Γ I hπ τ hΛ hall hallI)

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Proj =====
section

/-!
# S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective

* `isProj_of_sylow_mod`: the `S4-HattoriStallings` Sylow criterion with the residue-field hypothesis stated in `P`
  itself: if every `x` with `s x - x ∈ ϖP` (`s ∈ S`) is a norm `∑ₛ s y` modulo `ϖP`, then `P` is projective;
* `exists_norm_add`: the norm step on `Λ[Gf]` (coefficients constant mod `ϖ` on the cosets `hS` come from the
  transversal truncation `trunc`);
* `norm_E`: the same norm step on cocycles (lift along `psi : (a, b) ↦ a·N_S + ϖ b`, `lift_of_values`);
* `proj_E`: **E2(b)**, `E` is projective over `Λ[Gf]` (given `H² = 0` on `Γ` and finiteness of `E`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra IsLocalRing TensorProduct

noncomputable section

section Mod

end Mod

section Norm

end Norm

section Cocycles

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

variable [Finite Gf] (S : Subgroup Gf) [Fintype S]

/-- **E2(b)**: `E = Z¹(Γ; Λ[Gf])` is projective over `Λ[Gf]` (`S` an `l`-subgroup of index prime to `l`, e.g. a
Sylow subgroup; `H² = 0` on `Γ`; `E` finite). -/
theorem proj_E [IsLocalRing Λ] [Finite Λ] [Fintype Gf] {ϖ : Λ} (hϖ : maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ}
    (hn : ϖ ^ n = 0) (hn' : ∀ m < n, ϖ ^ m ≠ 0) {l N : ℕ} [Fact l.Prime] [CharP (ResidueField Λ) l]
    (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hall : H2All Λ G Γ l N) (hπ : IsOpen (π.ker : Set G))
    [Module.Finite Λ (Z1 (regRep Λ π) Γ)] (hS : IsPGroup l S) (hindex : ¬ l ∣ S.index) :
    HattoriStallings.IsProj (eRep (Λ := Λ) π Γ) := by
  haveI := free_E π Γ hϖ hn hn' hΛ hall hπ
  haveI : Finite (ResidueField Λ) := Finite.of_surjective _ (residue_surjective (R := Λ))
  exact isProj_of_sylow_mod hϖ l S hS hindex fun x hx => norm_E π Γ S hΛ hall hπ x hx

end Cocycles

end

end PerfectCx
end RamanujanPetersson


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

variable [IsLocalRing Λ] [Finite Λ] {ϖ : Λ} (hϖ : maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ}
  (hn : ϖ ^ n = 0) (hn' : ∀ m < n, ϖ ^ m ≠ 0) {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
  (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N) (hπ : IsOpen (π.ker : Set G))
  [Module.Finite Λ (Z1 (regRep Λ π) Γ)] [∀ s, Module.Finite Λ (Z1 (regRep Λ π) (Γ ⊓ I s))]

include hϖ hn hn' hΛ hall hallI hπ in
/-- Projectivity of all terms from an `ℓ`-Sylow subgroup `Q` of `Gf` (E2(b), `proj_E`). -/
theorem isProj_ρPC_of_sylow [Fintype Gf] [Fact l.Prime] [CharP (ResidueField Λ) l] (Q : Subgroup Gf) [Fintype Q]
    (hQ : IsPGroup l Q) (hindex : ¬ l ∣ Q.index) : ∀ i, IsProj (ρPC Λ π Γ I i) :=
  isProj_ρPC π Γ I (proj_E π Γ Q hϖ hn hn' hΛ hall hπ hQ hindex)
    (fun s => proj_E π (Γ ⊓ I s) Q hϖ hn hn' hΛ (hallI s) hπ hQ hindex)

end Hyps

section Iso

variable [Finite Λ] [Finite Gf] {M : Type} [AddCommGroup M] [Module Λ M] [Finite M] (τ : Representation Λ Gf M)
  {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)
  (hπ : IsOpen (π.ker : Set G))

/-- `(P¹ ⊗ M)_{Gf} ≃ Z¹(Γ; M) × M^S`. -/
def pcIso1 [Fintype S] [DecidableEq S] :
    Coinvariants ((ρPC Λ π Γ I 1).tprod τ) ≃ₗ[Λ] Z1 (τ.comp π) Γ × (S → M) :=
  iso1 π Γ S hπ τ hΛ hall

/-- `(P² ⊗ M)_{Gf} ≃ Π_s Z¹(Γ ⊓ I s; M)`. -/
def pcIso2 [Fintype S] [DecidableEq S] :
    Coinvariants ((ρPC Λ π Γ I 2).tprod τ) ≃ₗ[Λ] ((s : S) → Z1 (τ.comp π) (Γ ⊓ I s)) :=
  iso2 π Γ I hπ τ hΛ hallI

end Iso

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_FrobIso =====
section

/-!
# S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula

The cone Frobenius (`frob1`, `frob2` of `Def_RP_PerfectCx_Frob`) preserves `ker d¹` (`frobKer`), where it is the
`twistc` operator of `CurveCoh_Pair` (`kerEquivZ1c_frobKer`), so it induces `frobH1c` on `H¹_c` (`frobH1c_kerEquiv`);
it also induces `frobH2K` on `H²(K) = coker d¹`. On the perfect complex `PC` the Frobenius `frobPC` is
`Gf`-equivariant (`frobPC_equiv`) and the identifications `(PC i ⊗ M)_{Gf} ≅ K^i(M)` carry `frobPC i ⊗ id` to the
cone Frobenius with coefficients `τ ∘ π` (`pcIso0_frob`, `pcIso1_frob`, `pcIso2_frob`). Hence (`lefschetz_frob`)
`Tr(F | M) - Tr(F | K¹(M)) + Tr(F | K²(M)) = Σ_c L(frobPC)[c] · Tr(τ(c)⁻¹ | M)` (SGA 4½, *Rapport*).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings Representation TensorProduct

noncomputable section

section H

end H

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)
  (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

variable [Finite Λ] [Fintype Gf] {M : Type} [AddCommGroup M] [Module Λ M] [Finite M] (τ : Representation Λ Gf M) {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N) (hπ : IsOpen (π.ker : Set G))

theorem iso2_frob_mk [Fintype S] [DecidableEq S] (p : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) (m : M) :
    iso2 π Γ I hπ τ hΛ hallI (Coinvariants.mk _ (frob2 (regRep Λ π) Γ I ψ t h hI p ⊗ₜ m)) =
      frob2 (τ.comp π) Γ I ψ t h hI (iso2 π Γ I hπ τ hΛ hallI (Coinvariants.mk _ (p ⊗ₜ m))) := by
  refine funext fun s => Subtype.ext (funext fun g => ?_)
  simp only [iso2_mk_tmul, Phi_mk_tmul, frob2_apply, regRep_apply, act_single_mul, MonoidHom.comp_apply]

end Model

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Top =====
section

/-!
# S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact

* `cokRep f`, `cokMk f`: the representation on `coker f` for an intertwining map `f`, and `W → coker f`.
* `coinvCokEquiv`: `((W ⊗ M)_G) / im (V ⊗ M)_G ≃ (coker f ⊗ M)_G` (right exactness of `(· ⊗ M)_G`).
* `topEquiv`: for the perfect complex, `H²(K(M)) = coker d¹_K ≃ (C ⊗ M)_{Gf}` with `C := coker d¹` on `P`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra Representation TensorProduct

noncomputable section

section RExact

end RExact

section Top

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)
  (hπ : IsOpen (π.ker : Set G)) {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)
  [Finite Λ] [Finite Gf] [Finite M] {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
  (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)

include hall in
theorem map_iso2_range_d1 [Fintype S] [DecidableEq S] :
    (LinearMap.range (Coinvariants.map _ _ ((d1I Λ π Γ I hπ).rTensor τ))).map
        (iso2 π Γ I hπ τ hΛ hallI).toLinearMap =
      LinearMap.range (cx1 (τ.comp π) Γ I (isOpen_comp_ker π τ hπ)) := by
  rw [← LinearMap.range_comp, iso2_comp_d1 π Γ I hπ τ hΛ hall hallI,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

end Top

end

end PerfectCx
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

end PtCovLevel

section KStar

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable {k0 : Type} [Field k0] [Fintype k0] [Algebra k0 K] {p e : ℕ} [Fact p.Prime] [CharP K p]

theorem smul_algebraMap_proChart (σ : Pi1 A K) (a : A) :
    σ • algebraMap A (proChart A K A) a = algebraMap A (proChart A K A) a := by
  refine Subtype.ext ?_
  show σ (algebraMap A (maxUnram A K) a) = algebraMap A (maxUnram A K) a
  rw [IsScalarTower.algebraMap_apply A K (maxUnram A K), AlgEquiv.commutes]

end KStar

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Seq =====
section

/-!
# S4-GOS-B, part Seq: the twisted Frobenius trace sequence of the perfect complex

`pcSeq Λ π Γ I ψ t h hI g m = Σ_{i<3} (-1)^i Tr(ρPC_i(g⁻¹) ∘ F_i^m)` (`F = frobPC`).

* `prodMap_pow'`; `pcSeq_eq_trace`: `pcSeq` is one trace on `PC₀ × (PC₁ × PC₂)`;
* **`pcSeq_rec`**: a monic linear recurrence of order `finrank (PC₀ × (PC₁ × PC₂))` (Cayley–Hamilton);
* **`pcSeq_periodic`**: `pcSeq` is periodic in `m` when `Λ` is finite and every `F_i` is injective.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open PerfectCx CurveCoh

section PC

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)
  (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

theorem pcSeq_rec [Nontrivial Λ] [∀ i, Module.Free Λ (PC Λ π Γ I i)] [∀ i, Module.Finite Λ (PC Λ π Γ I i)]
    (g : Gf) :
    ∃ c : Fin (Module.finrank Λ (PC Λ π Γ I 0 × (PC Λ π Γ I 1 × PC Λ π Γ I 2))) → Λ, ∀ k,
      pcSeq Λ π Γ I ψ t h hI g (k + Module.finrank Λ (PC Λ π Γ I 0 × (PC Λ π Γ I 1 × PC Λ π Γ I 2))) =
        ∑ j, c j * pcSeq Λ π Γ I ψ t h hI g (k + j) := by
  obtain ⟨c, hc⟩ := trace_rec_of_charpoly (R := Λ)
    ((ρPC Λ π Γ I 0 g⁻¹).prodMap ((-ρPC Λ π Γ I 1 g⁻¹).prodMap (ρPC Λ π Γ I 2 g⁻¹)))
    ((frobPC Λ π Γ I ψ t h hI 0).prodMap ((frobPC Λ π Γ I ψ t h hI 1).prodMap (frobPC Λ π Γ I ψ t h hI 2)))
  exact ⟨c, fun k => by simp only [pcSeq_eq_trace]; exact hc k⟩

end PC

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtOrth_AsGeo =====
section

/-!
# S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`

For any field `k ⊇ 𝔽_q` of characteristic `p` and `f ∈ k[X]` of degree `N ≥ 1` with `p ∤ N`, the Artin-Schreier
value `asVal f : π₁(k[X]) → 𝔽_q` is **surjective** (`asVal_surjective`). Proof (trace trick): if the range `H` is
proper, some `a ≠ 0` has `Tr(a·H) = 0` (`exists_trace_vanish`); then `w = Σ_{i<n} (a y)^{p^i}` is fixed by `π₁`, so
`w ∈ FK`, integral over `k[X]`, hence `w ∈ k[X]` with `w^p - w = -a f`, impossible for degree reasons
(`not_as_poly`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open ArtinSchreier

section Dual

end Dual

section Deg

end Deg

section Geo

variable (Fq : Type) [Field Fq] [Fintype Fq] (p : ℕ) [Fact p.Prime] [CharP Fq p]
  (k : Type) [Field k] [Algebra Fq k]
  (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

/-- The trace-trick element `w = Σ_{i<n} (a y)^{p^i}`. -/
abbrev wT (n : ℕ) (a : Fq) (f : k[X]) : maxUnram k[X] FK :=
  ∑ i ∈ Finset.range n, (cU Fq k[X] FK a * asRootU Fq k[X] FK f) ^ (p ^ i)

theorem wT_isIntegral (n : ℕ) (a : Fq) (f : k[X]) : IsIntegral k[X] (wT Fq p k FK n a f) := by
  refine IsIntegral.sum _ fun i _ => IsIntegral.pow (IsIntegral.mul (isIntegral_cU Fq k FK a) ?_) _
  exact isIntegral_of_root Fq k[X] FK (maxUnram k[X] FK) (asRootU Fq k[X] FK f) (asRoot_mem Fq k[X] FK f)

end Geo

end RamanujanPetersson.EtOrth

end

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

instance covM_isScalarTower : IsScalarTower (Rfin Fq (RatFunc Fq)) (covM Fq hM).B Mf :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_GOS_B_Cov =====
section

/-!
# S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)

`M` finite Galois over `K = RatFunc 𝔽_q`, `G = Gal(M/K)`:
* `rfinEquiv`: `R_fin(M) ≃ O_M` (the integral closure of `R_fin(K)` in `M` used by S4-Lefschetz), `G`-equivariant
  (`rfinEquiv_smul`);
* `hun_rfin`: every prime of `R_fin(M)` has trivial inertia if `M` is unramified over `R_fin(K)`;
  **`hfin_of_unram`** (O4u): the `hfin` hypothesis of `chiPC_eq_Phi_of`;
* `iotaG`: `Gal(M/K) →* Gf` with `iotaG (resPt σ) = π σ` (O8b), injective; surjective if `π` is.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz

section Cov

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))) [FiniteDimensional (RatFunc Fq) M]
  [IsGalois (RatFunc Fq) M]

variable {M} (hMU : M ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

theorem resPt_eq_one_iff (σ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
    resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup := by
  have h := resPt_mem_fix_iff (Fq := Fq) (K := RatFunc Fq) (le_refl M) hMU σ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h1 y hy
    have h2 := h.1 (by rw [h1]; exact one_mem _)
    exact h2 y ((IntermediateField.mem_restrict hMU y).1 hy)
  · intro h1
    have h2 := h.2 fun y hy => h1 y ((IntermediateField.mem_restrict hMU y).2 hy)
    rw [IntermediateField.mem_fixingSubgroup_iff] at h2
    ext y
    have h3 := h2 y ((IntermediateField.mem_restrict (le_refl M) y).2 y.2)
    rw [AlgEquiv.one_apply]
    exact congrArg Subtype.val h3

end Cov

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtPi1Geo_DescM =====
section

/-!
# S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension

`F = Frac A'` of characteristic `p`, `FK ⊇ F` generated by constants, `FK` acting on `F̄ = AlgebraicClosure F`.
**`mem_maxUnram_of_unrIn_const`**: every finite Galois `L/FK` inside `F̄`, unramified over `A'`, lies in
`maxUnram A' F`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Descent

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra FK (AlgebraicClosure F)] [IsScalarTower F FK (AlgebraicClosure F)]

set_option maxHeartbeats 1000000 in
/-- **Descent**: a finite Galois extension of `FK` unramified over `A'` lies in `maxUnram A' F`. -/
theorem mem_maxUnram_of_unrIn_const (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (L : IntermediateField FK (AlgebraicClosure F)) (hL : UnrIn A' FK (AlgebraicClosure F) L)
    {z : AlgebraicClosure F} (hz : z ∈ L) : z ∈ maxUnram A' F := by
  classical
  have hcF : CharP FK p := charP_of_injective_algebraMap (algebraMap F FK).injective p
  have hcW : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap (algebraMap F _).injective p
  obtain ⟨hfd, hgal, hunr⟩ := hL
  obtain ⟨α, rfl⟩ := exists_eq_adjoin_simple L
  have hαi : IsIntegral FK α :=
    (isIntegral_iff (S := FK⟮α⟯) (x := AdjoinSimple.gen FK α)).1 (Algebra.IsIntegral.isIntegral _)
  -- roots of the minimal polynomial lie in `FK⟮α⟯`
  have hroots : ∀ β, β ∈ (minpoly FK α).aroots (AlgebraicClosure F) → β ∈ FK⟮α⟯ := fun β hβ => by
    let τ0 := (algHomAdjoinIntegralEquiv FK hαi).symm ⟨β, hβ⟩
    have h1 : τ0 (AdjoinSimple.gen FK α) = β := algHomAdjoinIntegralEquiv_symm_apply_gen FK hαi _
    have h2 : τ0.fieldRange = FK⟮α⟯ := AlgHom.fieldRange_of_normal τ0
    have h3 : β ∈ τ0.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, h1⟩
    rwa [h2] at h3
  have hrep : ∀ y, y ∈ FK⟮α⟯ → ∃ h : FK[X], aeval α h = y := fun y hy => exists_aeval_eq hαi hy
  choose! hpol hhpol using hrep
  set R0 := ((minpoly FK α).aroots (AlgebraicClosure F)).toFinset with hR0
  set T : Finset FK := (minpoly FK α).coeffs ∪ (hpol z).coeffs ∪ R0.biUnion (fun β => (hpol β).coeffs) with hT
  obtain ⟨ζ, hζ, hTζ⟩ := exists_const_of_finset p hgen T
  set E : IntermediateField F (AlgebraicClosure F) := F⟮algebraMap FK (AlgebraicClosure F) ζ⟯ with hE
  obtain ⟨n, hn, hpow⟩ := hζ.map (algebraMap FK (AlgebraicClosure F))
  have hEc : ∀ c ∈ T, algebraMap FK (AlgebraicClosure F) c ∈ E := fun c hc => algebraMap_mem_adjoin (hTζ c hc)
  have hEmax : E ≤ maxUnram A' F := adjoin_simple_le_iff.2
    (Kummer.mem_maxUnram_of_isConst A' (K := F) (p := p) one_pos (by rw [pow_one]; exact ⟨n, hn, hpow⟩))
  have hEfd : FiniteDimensional F E := adjoin.finiteDimensional (isIntegral_of_pow_eq_self p hn hpow)
  have hEFK : ∀ e ∈ E, ∃ c : FK, algebraMap FK (AlgebraicClosure F) c = e := fun e he => by
    have hle : E ≤ (⊥ : IntermediateField FK (AlgebraicClosure F)).restrictScalars F :=
      adjoin_simple_le_iff.2 (mem_bot.2 ⟨ζ, rfl⟩)
    exact mem_bot.1 (hle he)
  have hEL : E ≤ (FK⟮α⟯).restrictScalars F := fun e he => by
    obtain ⟨c, rfl⟩ := hEFK e he
    exact (FK⟮α⟯).algebraMap_mem c
  -- the minimal polynomial over `E`
  obtain ⟨μ', hμ'⟩ := exists_map_eq E (minpoly FK α) fun c hc => hEc c (by simp [hT, hc])
  have haev : ∀ (h : FK[X]) (h' : Polynomial E), h'.map (algebraMap E (AlgebraicClosure F)) =
      h.map (algebraMap FK (AlgebraicClosure F)) → ∀ y : AlgebraicClosure F, aeval y h' = aeval y h :=
      fun h h' hh y => by
    rw [aeval_def, eval₂_eq_eval_map, hh, ← eval₂_eq_eval_map, ← aeval_def]
  have hμ'α : aeval α μ' = 0 := by rw [haev _ μ' hμ' α, minpoly.aeval]
  have hμ'0 : μ' ≠ 0 := fun h => by
    have h1 := hμ'
    rw [h, Polynomial.map_zero, eq_comm, Polynomial.map_eq_zero] at h1
    exact minpoly.ne_zero hαi h1
  have hαE : IsIntegral E α := (show IsAlgebraic E α from ⟨μ', hμ'0, hμ'α⟩).isIntegral
  have hmemE : ∀ y, y ∈ FK⟮α⟯ → (∀ c ∈ (hpol y).coeffs, c ∈ T) → y ∈ E⟮α⟯ := fun y hy hc => by
    rw [← hhpol y hy]
    exact aeval_mem_of_coeffs (E⟮α⟯) (mem_adjoin_simple_self E α) _ fun c hc' =>
      (E⟮α⟯).algebraMap_mem ⟨_, hEc c (hc c hc')⟩
  have hzE : z ∈ E⟮α⟯ := hmemE z hz fun c hc => by simp [hT, hc]
  have hrootE : ∀ β ∈ R0, β ∈ E⟮α⟯ := fun β hβ =>
    hmemE β (hroots β (Multiset.mem_toFinset.1 hβ)) fun c hc => by
      simp only [hT, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨β, hβ, hc⟩
  -- `E⟮α⟯ / E` is Galois
  have hsepμ : (minpoly FK α).Separable := by
    rw [← minpoly_gen]; exact IsGalois.separable FK _
  have hsep : μ'.Separable := by
    rw [← separable_map (algebraMap E (AlgebraicClosure F)), hμ', separable_map]; exact hsepμ
  have hroot' : μ'.rootSet (AlgebraicClosure F) ⊆ E⟮α⟯ := fun β hβ => by
    obtain ⟨-, hβ0⟩ := (mem_rootSet.1 hβ)
    rw [haev _ μ' hμ' β] at hβ0
    exact hrootE β (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨minpoly.ne_zero hαi, hβ0⟩))
  have hadj : adjoin E (μ'.rootSet (AlgebraicClosure F)) = E⟮α⟯ :=
    le_antisymm (adjoin_le_iff.2 hroot') (adjoin_simple_le_iff.2 (subset_adjoin _ _ (mem_rootSet.2 ⟨hμ'0, hμ'α⟩)))
  have hspl : (μ'.map (algebraMap E (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have := adjoin_rootSet_isSplittingField hspl
  have hg0 : IsGalois E (adjoin E (μ'.rootSet (AlgebraicClosure F))) := IsGalois.of_separable_splitting_field hsep
  have hg : IsGalois E (E⟮α⟯) := hadj ▸ hg0
  refine le_maxUnram_of_unrIn A' F E hEmax (E⟮α⟯) ⟨adjoin.finiteDimensional hαE, hg, ?_⟩ z hzE
  -- unramified: an inertia element `σ` extends to an inertial `τ ∈ Gal(FK⟮α⟯/FK)`
  have hL'L : ∀ y ∈ E⟮α⟯, y ∈ FK⟮α⟯ := by
    have h1 : E⟮α⟯ ≤ extendScalars hEL :=
      adjoin_simple_le_iff.2 ((mem_extendScalars hEL).2 (mem_adjoin_simple_self FK α))
    exact fun y hy => (mem_extendScalars hEL).1 (h1 hy)
  intro Q' hQ'
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  let B := integralClosure A' (FK⟮α⟯)
  let B' := integralClosure A' (E⟮α⟯)
  let ι' : B' →+* B :=
    { toFun := fun b => ⟨⟨((b : E⟮α⟯) : AlgebraicClosure F), hL'L _ (b : E⟮α⟯).2⟩,
        (isIntegral_coe_iff (FK⟮α⟯) _).2 ((isIntegral_coe_iff (E⟮α⟯) _).1 b.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι'inj : Function.Injective ι' := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun b : B => ((b : FK⟮α⟯) : AlgebraicClosure F)) h))
  letI : Algebra B' B := ι'.toAlgebra
  haveI : Algebra.IsIntegral B' B :=
    ⟨fun x => isIntegral_of_algebraMap_comp (R := A') (S := B') (T := B) (fun _ => rfl) (integralClosure.isIntegral x)⟩
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q' (⊥ : Ideal B) (by
    rw [Ideal.comap_bot_of_injective (algebraMap B' B) hι'inj]; exact bot_le)
  -- `β = σ α` and the extension `τ`
  set g' := AdjoinSimple.gen E α
  set β : AlgebraicClosure F := ((σ g' : E⟮α⟯) : AlgebraicClosure F) with hβdef
  have hβ : aeval β (minpoly FK α) = 0 := by
    have h0 : aeval g' μ' = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      show (E⟮α⟯).val (aeval g' μ') = 0
      rw [← aeval_algHom_apply]
      exact hμ'α
    have h1 : aeval (σ g') μ' = 0 := by
      rw [show σ g' = σ.toAlgHom g' from rfl, aeval_algHom_apply, h0, map_zero]
    have h2 : aeval β μ' = 0 := by
      rw [hβdef, show ((σ g' : E⟮α⟯) : AlgebraicClosure F) = (E⟮α⟯).val (σ g') from rfl, aeval_algHom_apply, h1,
        map_zero]
    rwa [haev _ μ' hμ' β] at h2
  have hβm : β ∈ (minpoly FK α).aroots (AlgebraicClosure F) := mem_aroots.2 ⟨minpoly.ne_zero hαi, hβ⟩
  let τ0 : FK⟮α⟯ →ₐ[FK] AlgebraicClosure F := (algHomAdjoinIntegralEquiv FK hαi).symm ⟨β, hβm⟩
  have hτ0g : τ0 (AdjoinSimple.gen FK α) = β := algHomAdjoinIntegralEquiv_symm_apply_gen FK hαi _
  let τ : FK⟮α⟯ ≃ₐ[FK] FK⟮α⟯ := τ0.restrictNormal' (FK⟮α⟯)
  have hτ : ∀ y, ((τ y : FK⟮α⟯) : AlgebraicClosure F) = τ0 y := fun y =>
    AlgHom.restrictNormal_commutes τ0 (FK⟮α⟯) y
  -- `τ0` and `σ` agree on `E⟮α⟯`
  let incl : E⟮α⟯ →+* FK⟮α⟯ := ((E⟮α⟯).val : E⟮α⟯ →+* AlgebraicClosure F).codRestrict (FK⟮α⟯)
    fun y => hL'L _ y.2
  have hEfix : ∀ e : E, τ0 (incl (algebraMap E (E⟮α⟯) e)) = algebraMap E (AlgebraicClosure F) e := fun e => by
    obtain ⟨c, hc⟩ := hEFK e e.2
    have h1 : incl (algebraMap E (E⟮α⟯) e) = algebraMap FK (FK⟮α⟯) c := Subtype.ext hc.symm
    rw [h1, AlgHom.commutes]
    exact hc
  let φ2 : E⟮α⟯ →ₐ[E] AlgebraicClosure F :=
    { (τ0 : FK⟮α⟯ →+* AlgebraicClosure F).comp incl with commutes' := hEfix }
  have hφ : (E⟮α⟯).val.comp (σ : E⟮α⟯ →ₐ[E] E⟮α⟯) = φ2 := by
    refine (adjoin.powerBasis hαE).algHom_ext ?_
    rw [adjoin.powerBasis_gen]
    show ((σ g' : E⟮α⟯) : AlgebraicClosure F) = τ0 (incl g')
    rw [show incl g' = AdjoinSimple.gen FK α from Subtype.ext rfl, hτ0g]
  have hagree : ∀ y : E⟮α⟯, τ0 (incl y) = ((σ y : E⟮α⟯) : AlgebraicClosure F) := fun y =>
    (DFunLike.congr_fun hφ y).symm
  -- `τ` is inertial at `Q`
  have hτQ : τ ∈ Q.inertia (FK⟮α⟯ ≃ₐ[FK] FK⟮α⟯) := by
    refine AddSubgroup.mem_inertia.2 fun x => ?_
    have hyL : ((x : FK⟮α⟯) : AlgebraicClosure F) ∈ FK⟮α⟯ := (x : FK⟮α⟯).2
    set y := ((x : FK⟮α⟯) : AlgebraicClosure F) with hydef
    have hy := hhpol y hyL
    obtain ⟨ζx, hζx, hTx⟩ := exists_const_of_finset p hgen (hpol y).coeffs
    obtain ⟨m, hm, hpowx⟩ := hζx.map (algebraMap FK (AlgebraicClosure F))
    have hyM : y ∈ adjoin (E⟮α⟯) {algebraMap FK (AlgebraicClosure F) ζx} := by
      set M := adjoin (E⟮α⟯) {algebraMap FK (AlgebraicClosure F) ζx}
      have hFM : ∀ f : F, algebraMap F (AlgebraicClosure F) f ∈ M := fun f =>
        M.algebraMap_mem (⟨algebraMap F (AlgebraicClosure F) f, (E⟮α⟯).algebraMap_mem (algebraMap F E f)⟩ : E⟮α⟯)
      have hζM : algebraMap FK (AlgebraicClosure F) ζx ∈ M := mem_adjoin_simple_self _ _
      have hζi : IsIntegral F ζx := isIntegral_of_pow_eq_self p (R := F) hm
        ((algebraMap FK (AlgebraicClosure F)).injective (by rw [map_pow]; exact hpowx))
      rw [← hy]
      refine aeval_mem_of_coeffs M ((adjoin (E⟮α⟯) _).algebraMap_mem g') _ fun c hc => ?_
      obtain ⟨r, hr⟩ := exists_aeval_eq hζi (hTx c hc)
      rw [← hr, ← IsScalarTower.toAlgHom_apply F FK (AlgebraicClosure F), ← aeval_algHom_apply,
        IsScalarTower.toAlgHom_apply]
      exact aeval_mem_of_coeffs M hζM r fun f _ => hFM f
    haveI : FiniteDimensional E (E⟮α⟯) := adjoin.finiteDimensional hαE
    haveI : FiniteDimensional F (E⟮α⟯) := Module.Finite.trans E (E⟮α⟯)
    haveI : IsScalarTower A' F (E⟮α⟯) := IsScalarTower.of_algebraMap_eq fun a =>
      Subtype.ext (IsScalarTower.algebraMap_apply A' F (AlgebraicClosure F) a)
    haveI : IsIntegrallyClosed B' := integralClosure.isIntegrallyClosedOfFiniteExtension F
    haveI : IsFractionRing B' (E⟮α⟯) := integralClosure.isFractionRing_of_finite_extension F _
    haveI : CharP (E⟮α⟯) p := charP_of_injective_algebraMap (algebraMap F (E⟮α⟯)).injective p
    have hyi : IsIntegral B' y := isIntegral_of_algebraMap_comp (R := A') (S := B') (T := AlgebraicClosure F)
      (fun a => (IsScalarTower.algebraMap_apply A' (E⟮α⟯) (AlgebraicClosure F) a).symm)
      ((isIntegral_coe_iff (FK⟮α⟯) _).1 x.2)
    have hyB' := mem_adjoin_of_pow_eq_self p (L' := E⟮α⟯) (R := B') hm hpowx hyM hyi
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hyB'
    obtain ⟨f, hf⟩ := (AlgHom.mem_range _).1 hyB'
    let ζB : B := ⟨⟨algebraMap FK (AlgebraicClosure F) ζx, (FK⟮α⟯).algebraMap_mem ζx⟩,
      (isIntegral_coe_iff (FK⟮α⟯) _).2 (isIntegral_of_pow_eq_self p hm hpowx)⟩
    let cB : B →+* AlgebraicClosure F := ((FK⟮α⟯).val : FK⟮α⟯ →+* AlgebraicClosure F).comp
      (B.val : B →+* FK⟮α⟯)
    have hx : x = (f.map ι').eval ζB := by
      apply Subtype.ext; apply Subtype.ext
      show y = cB ((f.map ι').eval ζB)
      rw [eval_map, hom_eval₂, ← hf, aeval_def]
      rfl
    rw [hx]
    refine sub_mem_of_eval_map ι' (MulSemiringAction.toRingHom _ B τ) (MulSemiringAction.toRingHom _ B' σ)
      (fun b => ?_) Q (fun b => ?_) f ζB ?_
    · apply Subtype.ext; apply Subtype.ext
      show ((τ (incl (b : E⟮α⟯)) : FK⟮α⟯) : AlgebraicClosure F) = ((σ (b : E⟮α⟯) : E⟮α⟯) : AlgebraicClosure F)
      rw [hτ, hagree]
    · have h1 : σ • b - b ∈ Q' := AddSubgroup.mem_inertia.1 hσ b
      rw [← hQc] at h1
      exact h1
    · apply Subtype.ext; apply Subtype.ext
      show ((τ (algebraMap FK (FK⟮α⟯) ζx) : FK⟮α⟯) : AlgebraicClosure F) = algebraMap FK (AlgebraicClosure F) ζx
      rw [hτ, AlgHom.commutes]
  have hτ1 : τ = 1 := by
    rw [hunr Q hQ] at hτQ
    exact Subgroup.mem_bot.1 hτQ
  have hβα : β = α := by
    rw [← hτ0g, ← hτ (AdjoinSimple.gen FK α), hτ1]
    rfl
  have hσg : σ g' = g' := Subtype.ext hβα
  apply AlgEquiv.coe_toAlgHom_injective
  refine (adjoin.powerBasis hαE).algHom_ext ?_
  rw [adjoin.powerBasis_gen]
  exact hσg

end Descent

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_FunB =====
section

/-!
# S4-EtPi1, O8 (part 2): functoriality of `π₁`

`A → A'`, `K → K'` compatible, `ι : K̄ →ₐ[K] K̄'`.

* `jι : K_U(A) →ₐ[K] K_U(A')` (`map_mem_maxUnram`);
* `pi1Fun ι : π₁(A') →* π₁(A)`, `σ ↦ σ|_{K_U(A)}` (restriction to the normal subextension `jι(K_U(A))`),
  characterized by `jι (pi1Fun ι σ y) = σ (jι y)` (`pi1Fun_apply`, `pi1Fun_eq_iff`);
* `pi1Fun_continuous`; `pi1Fun_mem_pi1geo` (geometric to geometric); `pi1Fun_isFrobLift` (Frobenius lifts to
  Frobenius lifts); `pi1Fun_comp` (composition along `A → A' → A''`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open GalCover CurveCoh

noncomputable section

section FunB

variable {A K A' K' : Type} [CommRing A] [Field K] [Algebra A K]
  [CommRing A'] [Field K'] [Algebra A' K'] [Algebra K K'] [Algebra A A'] [Algebra A K']
  [IsScalarTower A K K'] [IsScalarTower A A' K']
  (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K')

theorem pi1Fun_continuous : Continuous (pi1Fun (A := A) (A' := A') ι) := by
  refine continuous_of_continuousAt_one (pi1Fun ι) ?_
  intro s hs
  rw [map_one] at hs
  rw [Filter.mem_map]
  obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff K (maxUnram A K) s).1 hs
  have := hF
  let b := Module.finBasis K F
  let W : Set (Pi1 A' K') := ⋂ i, (fixElt A' K' (jι ι (b i : maxUnram A K)) : Set (Pi1 A' K'))
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => fixElt_isOpen A' K' _
  have h1 : (1 : Pi1 A' K') ∈ W := Set.mem_iInter.2 fun i => (fixElt A' K' _).one_mem
  refine Filter.mem_of_superset (hW.mem_nhds h1) ?_
  intro σ hσ
  have hσ' : ∀ i, pi1Fun ι σ (b i : maxUnram A K) = (b i : maxUnram A K) := by
    intro i
    have h : σ (jι ι (b i : maxUnram A K)) = jι ι (b i : maxUnram A K) := Set.mem_iInter.1 hσ i
    exact jι_injective ι ((pi1Fun_apply ι σ _).trans h)
  apply hFs
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hlin : (pi1Fun ι σ).toLinearMap ∘ₗ F.val.toLinearMap = F.val.toLinearMap :=
    b.ext fun i => hσ' i
  exact LinearMap.congr_fun hlin ⟨x, hx⟩

end FunB

section Comp

end Comp

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Cmp =====
section

/-!
# S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification

`A'` a domain with fraction field `F` (characteristic `p`), `FK ⊇ F` algebraic and generated by constants
(`hgen`), `AK` an `A'`-algebra integral over `A'` with `AK → FK` (e.g. `A'_K = K ⊗ A'`, `FK = Frac A'_K`).
* `phiFK : FK →ₐ[F] F̄`, `iotaK : F̄ ≃ₐ[F] F̄K` (`FK`-linear for `phiFK`);
* `jι` (S4-EtPi1) is bijective (`jK_surjective`, by the descent `mem_maxUnram_of_unrIn_const`);
  **`iota : maxUnram AK FK ≃ₐ[F] maxUnram A' F`** its inverse, `iota_algebraMap` (`ι` is `phiFK` on `FK`);
* **`cmp : Pi1 AK FK ≃ₜ* pi1geo A' F q`** (`q = p ^ e`, `FK` containing the constants of `F̄K`: `hcl`),
  **`cmp_apply`**: `cmp g x = iota (g (iota.symm x))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Cmp

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

variable (q : ℕ)

omit hp [IsDomain A'] [IsFractionRing A' F] [CharP F p] [Algebra.IsIntegral A' AK] in
theorem pi1Fun_mem_pi1geo_K (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (σ : Pi1 AK FK) :
    EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom σ ∈ pi1geo A' F q := by
  refine (mem_pi1geo A' F q _).2 fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := hq
  have hx' : IsConst p x := (isConst_pow_iff p he x).1 hx
  have hx2 : IsConst p (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom x) :=
    hx'.map (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom)
  obtain ⟨c, hc⟩ := hcl _ (hx2.map (maxUnram AK FK).val)
  have h1 : EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom x = algebraMap FK (maxUnram AK FK) c :=
    Subtype.ext hc.symm
  apply EtPi1.jι_injective (A := A') (A' := AK) (iotaK F FK).toAlgHom
  rw [EtPi1.pi1Fun_apply, h1, AlgEquiv.commutes]

/-- `π₁(AK) → π₁^geo(A')`, `σ ↦ ι σ ι⁻¹`. -/
def cmpHom (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Pi1 AK FK →* pi1geo A' F q :=
  (EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom).codRestrict (pi1geo A' F q)
    (pi1Fun_mem_pi1geo_K p A' F FK AK q hq hcl)

theorem cmpHom_coe (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (σ : Pi1 AK FK) :
    (cmpHom p A' F FK AK q hq hcl σ : Pi1 A' F) = EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom σ :=
  rfl

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_C_LIFTb =====
section

/-!
# S4-GOS-C, part LIFTb: lifting the idempotent of a projective module

For `Λ → Λ'` onto with kernel `t Λ`, `t ^ N = 0`, a free finite `Λ'`-module `Y'` with basis `b` and a projective
(Higman) `Λ'`-representation `σ'`: **`exists_idem_lift`** gives an equivariant section `s'` of `pMap σ' b` and an
equivariant idempotent `e` of the free permutation module `G × ι → Λ` with `red ∘ e = (s' ∘ pMap) ∘ red`
(lift `s' ∘ pMap` equivariantly, then correct it to an idempotent by `1 - (1 - x ^ n) ^ n`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings

attribute [local instance] leftAct

section Int

end Int

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {G : Type} [Group G] [Fintype G]
  {Y' : Type} [AddCommGroup Y'] [Module Λ' Y'] [Module.Free Λ' Y'] {ι : Type} [Fintype ι]

/-- **Lifting the idempotent of a projective module** to an equivariant idempotent over `Λ`. -/
theorem exists_idem_lift (t : Λ) (hsurj : Function.Surjective (algebraMap Λ Λ'))
    (hker : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = t * s) {N : ℕ} (htN : t ^ N = 0)
    (b : Module.Basis ι Λ' Y') {σ' : Representation Λ' G Y'} (hσ' : IsProj σ') :
    ∃ (e : Module.End Λ (G × ι → Λ)) (s' : Y' →ₗ[Λ'] (G × ι → Λ')),
      IsIdempotentElem e ∧ (∀ g, Commute e (permRep Λ G (G × ι) g)) ∧
      IsEquivariant σ' (permRep Λ' G (G × ι)) s' ∧ pMap σ' b ∘ₗ s' = LinearMap.id ∧
      red (G × ι) ∘ₗ e = ((s' ∘ₗ pMap σ' b).restrictScalars Λ) ∘ₗ red (G × ι) := by
  obtain ⟨E', hE'⟩ := hσ'
  obtain ⟨s', hs'e, hs'⟩ := exists_equivariant_lift hE' (pMap_equivariant σ' b) (pMap_surjective σ' b)
    (isEquivariant_id (ρ := σ'))
  set eb : Module.End Λ' (G × ι → Λ') := s' ∘ₗ pMap σ' b with heb
  have hebi : IsIdempotentElem eb := by
    show (s' ∘ₗ pMap σ' b) ∘ₗ (s' ∘ₗ pMap σ' b) = s' ∘ₗ pMap σ' b
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (pMap σ' b), hs', LinearMap.id_comp]
  set eL : Module.End Λ (G × ι → Λ') := eb.restrictScalars Λ with heL
  have heLi : IsIdempotentElem eL := LinearMap.ext fun f => LinearMap.congr_fun hebi.eq f
  have hebe : IsEquivariant (permRep Λ' G (G × ι)) (permRep Λ' G (G × ι)) eb := fun g =>
    LinearMap.ext fun f => by
      have h1 := LinearMap.congr_fun (pMap_equivariant σ' b g) f
      have h2 := LinearMap.congr_fun (hs'e g) (pMap σ' b f)
      simp only [heb, LinearMap.comp_apply] at h1 h2 ⊢
      rw [h1, h2]
  have hu : IsEquivariant (permRep Λ G (G × ι)) (permRepM Λ G (G × ι) Λ') (eL ∘ₗ red (G × ι)) := fun g =>
    LinearMap.ext fun f => LinearMap.congr_fun (hebe g) (red (G × ι) f)
  obtain ⟨EF, hEF⟩ := isProj_permRep (R := Λ) (G := G) (X := G × ι) (fun g x hx => leftAct_free g x hx)
  obtain ⟨x, hxe, hx⟩ := exists_equivariant_lift hEF (red_equivariant (G × ι)) (red_surjective hsurj _) hu
  have hred : ∀ f, ∃ y, ((x - x ^ 2 : Module.End Λ (G × ι → Λ))) f = t • y := fun f => by
    refine red_ker hker _ _ ?_
    have h := LinearMap.congr_fun (int_sub (a := x) (b := x ^ 2) hx (int_pow hx 2)) f
    rw [LinearMap.comp_apply] at h
    rw [h, pow_two, heLi.eq, sub_self, LinearMap.zero_comp, LinearMap.zero_apply]
  have hnil : (x - x ^ 2) ^ (N + 1) = 0 := LinearMap.ext fun f => by
    obtain ⟨y, hy⟩ := pow_apply_mem_smul hred (N + 1) f
    rw [hy, pow_succ, htN, zero_mul, zero_smul, LinearMap.zero_apply]
  have hc : ∀ g, Commute x (permRep Λ G (G × ι) g) := fun g => hxe g
  refine ⟨1 - (1 - x ^ (N + 1)) ^ (N + 1), s', isIdempotentElem_one_sub_one_sub_pow_pow x _ hnil,
    fun g => (Commute.one_left _).sub_left (((Commute.one_left _).sub_left ((hc g).pow_left _)).pow_left _),
    hs'e, hs', ?_⟩
  have h := int_sub int_one (int_pow (int_sub int_one (int_pow hx (N + 1))) (N + 1))
  rw [h, heLi.pow_succ_eq, heLi.one_sub.pow_succ_eq, sub_sub_cancel]

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_LIFTc =====
section

/-!
# S4-GOS-C, part LIFTc: projective modules lift

**`exists_proj_lift`**: for `Λ → Λ'` onto with kernel `t Λ`, `t ^ N = 0`, `Λ` local, every projective (Higman)
representation `σ'` on a free finite `Λ'`-module `Y'` has a *lift*: a free finite `Λ`-module `X` with a projective
representation `ρ` and an equivariant `Λ`-linear surjection `f : X → Y'` with `ker f ⊆ t • X`
(`X` = range of the lifted idempotent of `exists_idem_lift`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings

attribute [local instance] leftAct

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {G : Type} [Group G] [Fintype G]
  {Y' : Type} [AddCommGroup Y'] [Module Λ' Y'] [Module.Free Λ' Y'] [Module Λ Y'] [IsScalarTower Λ Λ' Y']
  {ι : Type} [Fintype ι]

/-- **Projective modules lift** along `Λ → Λ'` (nilpotent kernel `t Λ`, `Λ` local). -/
theorem exists_proj_lift [IsLocalRing Λ] (t : Λ) (hsurj : Function.Surjective (algebraMap Λ Λ'))
    (hker : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = t * s) {N : ℕ} (htN : t ^ N = 0)
    (b : Module.Basis ι Λ' Y') {σ' : Representation Λ' G Y'} (hσ' : IsProj σ') :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module Λ X) (_ : Module.Free Λ X) (_ : Module.Finite Λ X)
      (ρ : Representation Λ G X) (f : X →ₗ[Λ] Y'), IsProj ρ ∧ Function.Surjective f ∧
      (∀ x, f x = 0 → ∃ y, x = t • y) ∧ (∀ g x, f (ρ g x) = σ' g (f x)) := by
  obtain ⟨e, s', hei, hec, -, hs', hred⟩ := exists_idem_lift t hsurj hker htN b hσ'
  have hfix : ∀ x : LinearMap.range e, e x = x := fun x => by
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp x.2
    rw [← hy, ← Module.End.mul_apply, hei.eq]
  have hri : e.rangeRestrict ∘ₗ (LinearMap.range e).subtype = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (hfix x)
  have hi : IsEquivariant (rangeRep (permRep Λ G (G × ι)) e hec) (permRep Λ G (G × ι))
      (LinearMap.range e).subtype := fun _ => LinearMap.ext fun _ => rfl
  have hr : IsEquivariant (permRep Λ G (G × ι)) (rangeRep (permRep Λ G (G × ι)) e hec) e.rangeRestrict :=
    fun g => LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun (hec g).eq y)
  have hF := isProj_permRep (R := Λ) (G := G) (X := G × ι) (fun g x hx => leftAct_free g x hx)
  obtain ⟨hfree, hfin⟩ := free_finite_of_retract (P := G × ι → Λ) hri
  set f : LinearMap.range e →ₗ[Λ] Y' :=
    ((pMap σ' b).restrictScalars Λ) ∘ₗ red (G × ι) ∘ₗ (LinearMap.range e).subtype with hf
  refine ⟨LinearMap.range e, inferInstance, inferInstance, hfree, hfin, rangeRep (permRep Λ G (G × ι)) e hec, f,
    IsProj.retract hF hi hr hri, fun y => ?_, fun x hx => ?_, fun g x => ?_⟩
  · obtain ⟨z, hz⟩ := red_surjective (Λ := Λ) hsurj (G × ι) (s' y)
    refine ⟨e.rangeRestrict z, ?_⟩
    have h := LinearMap.congr_fun hred z
    simp only [LinearMap.comp_apply] at h
    simp only [hf, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.coe_subtype,
      LinearMap.codRestrict_apply, LinearMap.rangeRestrict]
    rw [h, LinearMap.restrictScalars_apply, LinearMap.comp_apply, hz, ← LinearMap.comp_apply (pMap σ' b) s',
      hs', LinearMap.id_apply, ← LinearMap.comp_apply (pMap σ' b) s', hs', LinearMap.id_apply]
  · have h0 : red (Λ' := Λ') (G × ι) (x : G × ι → Λ) = 0 := by
      have h := LinearMap.congr_fun hred (x : G × ι → Λ)
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at h
      rw [← hfix x, h]
      have hx' : pMap σ' b (red (G × ι) (x : G × ι → Λ)) = 0 := hx
      rw [hx', map_zero]
    obtain ⟨z, hz⟩ := red_ker hker (G × ι) _ h0
    refine ⟨e.rangeRestrict z, Subtype.ext ?_⟩
    rw [← hfix x, hz, map_smul]
    rfl
  · show pMap σ' b (red (G × ι) (permRep Λ G (G × ι) g (x : G × ι → Λ))) =
      σ' g (pMap σ' b (red (G × ι) (x : G × ι → Λ)))
    rw [← LinearMap.comp_apply (red (G × ι)), red_equivariant (G × ι) g, LinearMap.comp_apply]
    exact LinearMap.congr_fun (pMap_equivariant σ' b g) _

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_BETA =====
section

/-!
# S4-GOS-C, part BETA: the Brauer trace function `β`

* `isProj_of_card_unit`: `|G|` a unit ⇒ every representation is projective (Higman element `|G|⁻¹ • 1`);
* `isProj_tprod`: `P` projective ⇒ `P ⊗ M` projective;
* `resRep τ`: a `Λ'`-representation viewed as a `Λ`-representation;
* **`IsBeta t l τ β`**: `β g = 0` for `l`-singular `g`; for `l`-regular `g`, `β g` is the trace of `g` on every free
  finite lift of `τ|⟨g⟩` to `Λ` (well defined by C0);
* **`exists_beta`**: such a `β` exists (projective lifts of `τ|⟨g⟩` exist by LIFT, `|⟨g⟩|` a unit in `Λ'`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings

section Gen

end Gen

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {G : Type} [Group G]
  {M : Type} [AddCommGroup M] [Module Λ' M] [Module Λ M] [IsScalarTower Λ Λ' M]

/-- **Existence of the Brauer trace function.** -/
theorem exists_beta [Fintype G] [IsLocalRing Λ] [Nontrivial Λ'] [Module.Free Λ' M] [Module.Finite Λ' M]
    (t : Λ) (hsurj : Function.Surjective (algebraMap Λ Λ')) (hker : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = t * s)
    {N : ℕ} (htN : t ^ N = 0) {l : ℕ} (hl' : ∀ n : ℕ, ¬ l ∣ n → IsUnit (n : Λ')) (τ : Representation Λ' G M) :
    ∃ β : G → Λ, IsBeta t l τ β := by
  classical
  have key : ∀ g : G, ∃ b : Λ, (l ∣ orderOf g → b = 0) ∧ (¬ l ∣ orderOf g → ∀ (X : Type) [AddCommGroup X]
      [Module Λ X] [Module.Free Λ X] [Module.Finite Λ X] (ρ : Representation Λ (Subgroup.zpowers g) X)
      (f : X →ₗ[Λ] M), Function.Surjective f → (∀ x, f x = 0 → ∃ y, x = t • y) →
      (∀ c x, f (ρ c x) = τ c (f x)) → LinearMap.trace Λ X (ρ ⟨g, Subgroup.mem_zpowers g⟩) = b) := by
    intro g
    by_cases hg : l ∣ orderOf g
    · exact ⟨0, fun _ => rfl, fun h => absurd hg h⟩
    · obtain ⟨X, i1, i2, i3, i4, ρ, f, hρ, hfs, hfk, hfe⟩ :=
        exists_proj_lift t hsurj hker htN (Module.Free.chooseBasis Λ' M) (isProj_zpowers hl' τ g hg)
      refine ⟨LinearMap.trace Λ X (ρ ⟨g, Subgroup.mem_zpowers g⟩), fun h => absurd h hg, ?_⟩
      intro _ X₂ _ _ _ _ ρ₂ f₂ hs₂ hk₂ he₂
      exact (trace_eq_of_lifts hρ htN (σ := resRep (τ.comp (Subgroup.zpowers g).subtype))
        (fun c => LinearMap.ext fun x => hfe c x) (fun c => LinearMap.ext fun x => he₂ c x)
        hfs hs₂ hfk hk₂ _).symm
  choose β hβ using key
  exact ⟨β, hβ⟩

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_B2 =====
section

/-!
# S4-GOS-C, part B2: Brauer's formula for `dim (P' ⊗ M)_G` and subgroup sums of `β`

`Λ → Λ'` onto with kernel `t Λ`, `t ^ N = 0`, `Λ` local with `l ^ n = 0`; `|C|` a unit in `Λ'` when `l ∤ |C|`.
* **`brauer_B2`**: for `P'` projective over `Λ'[G]` with a free lift `ρP` on `P`, any `M` and any Brauer trace
  function `β` of `M` (`IsBeta`): `|G| · dim (P' ⊗ M)_G = Σ_g Tr(g | P) β(g)` in `Λ`;
* **`sum_beta_subgroup`**: for `H ≤ G` with `l ∤ |H|`: `Σ_{h ∈ H} β h = |H| · dim (M|_H)_H`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings Representation TensorProduct

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {G : Type} [Group G] [Fintype G]
  [IsLocalRing Λ] [Nontrivial Λ']
  {M : Type} [AddCommGroup M] [Module Λ' M] [Module Λ M] [IsScalarTower Λ Λ' M] [Module.Free Λ' M]
  [Module.Finite Λ' M]

/-- **Brauer's formula** `|G| dim (P' ⊗ M)_G = Σ_g Tr(g | P) β(g)`. -/
theorem brauer_B2 (t : Λ) (hsurj : Function.Surjective (algebraMap Λ Λ')) (ht : algebraMap Λ Λ' t = 0)
    (hker : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = t * s) {N : ℕ} (htN : t ^ N = 0) {l n : ℕ} (hl : l.Prime)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) (hl' : ∀ m : ℕ, ¬ l ∣ m → IsUnit (m : Λ'))
    {P : Type} [AddCommGroup P] [Module Λ P] [Module.Free Λ P] [Module.Finite Λ P]
    {P' : Type} [AddCommGroup P'] [Module Λ' P'] [Module Λ P'] [IsScalarTower Λ Λ' P'] [Module.Free Λ' P']
    [Module.Finite Λ' P'] {ρP : Representation Λ G P} {σP : Representation Λ' G P'} (hσP : IsProj σP)
    (τ : Representation Λ' G M) (fP : P →ₗ[Λ] P') (hfP : Function.Surjective fP)
    (hkP : ∀ x, fP x = 0 → ∃ y, x = t • y) (heP : ∀ g x, fP (ρP g x) = σP g (fP x))
    {β : G → Λ} (hβ : IsBeta t l τ β) :
    (Fintype.card G : Λ) * (Module.finrank Λ' (Coinvariants (σP.tprod τ)) : Λ) =
      ∑ g, LinearMap.trace Λ P (ρP g) * β g := by
  classical
  obtain ⟨X, _, _, _, _, ρ, f, hρ, hfs, hfk, hfe⟩ := exists_proj_lift t hsurj hker htN
    (Module.Free.chooseBasis Λ' (P' ⊗[Λ'] M)) (isProj_tprod (τ := τ) hσP)
  rw [finrank_coinv_lift t hsurj ht hρ hfs hfk hfe, ← sum_trace_eq_card_mul_finrank hρ]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : l ∣ orderOf g
  · rw [trace_eq_zero_of_dvd_orderOf hρ hl hΛ g hg, (hβ g).1 hg, mul_zero]
  set C := Subgroup.zpowers g
  obtain ⟨Mt, _, _, _, _, ρM, fM, -, hfMs, hfMk, hfMe⟩ :=
    exists_proj_lift t hsurj hker htN (Module.Free.chooseBasis Λ' M) (isProj_zpowers hl' τ g hg)
  obtain ⟨T, hT, hTs, hTk⟩ := exists_tensor_lift t hsurj ht hker fP hfP hkP fM hfMs hfMk
  have hβg := (hβ g).2 hg Mt ρM fM hfMs hfMk hfMe
  obtain ⟨E, hE⟩ := hρ
  have hres : IsProj (ρ.comp C.subtype) := ⟨_, isHigman_res hE C⟩
  have key := trace_eq_of_lifts (G := C) hres htN (σ := resRep ((σP.tprod τ).comp C.subtype))
    (ρ₂ := Representation.tprod (ρP.comp C.subtype) ρM) (f₁ := f) (f₂ := T) (fun c => LinearMap.ext fun x => hfe c x)
    (fun c => TensorProduct.ext' fun p m => by
      simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul, hT, resRep_apply,
        MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype]
      rw [heP, hfMe]
      try rfl)
    hfs hTs hfk hTk ⟨g, Subgroup.mem_zpowers g⟩
  have hg' : ρ g = (ρ.comp C.subtype) ⟨g, Subgroup.mem_zpowers g⟩ := rfl
  rw [hg', key, Representation.tprod_apply, LinearMap.trace_tensorProduct', hβg]
  try rfl

/-- **Subgroup sums of `β`**: `Σ_{h ∈ H} β h = |H| dim (M|_H)_H` for `l ∤ |H|`. -/
theorem sum_beta_subgroup (t : Λ) (hsurj : Function.Surjective (algebraMap Λ Λ')) (ht : algebraMap Λ Λ' t = 0)
    (hker : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = t * s) {N : ℕ} (htN : t ^ N = 0) {l : ℕ}
    (hl' : ∀ m : ℕ, ¬ l ∣ m → IsUnit (m : Λ')) (τ : Representation Λ' G M) {β : G → Λ}
    (hβ : IsBeta t l τ β) (H : Subgroup G) [Fintype H] (hH : ¬ l ∣ Fintype.card H) :
    ∑ h : H, β h = (Fintype.card H : Λ) * (Module.finrank Λ' (Coinvariants (τ.comp H.subtype)) : Λ) := by
  classical
  obtain ⟨MH, _, _, _, _, ρH, fH, hρH, hfs, hfk, hfe⟩ := exists_proj_lift t hsurj hker htN
    (Module.Free.chooseBasis Λ' M) (isProj_of_card_unit (ρ := τ.comp H.subtype) (hl' _ hH))
  rw [finrank_coinv_lift t hsurj ht hρH hfs hfk hfe, ← sum_trace_eq_card_mul_finrank hρH]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hle : Subgroup.zpowers (h : G) ≤ H := (Subgroup.zpowers_le (H := H)).mpr h.2
  have hreg : ¬ l ∣ orderOf (h : G) := fun hd => hH (hd.trans (by
    rw [Subgroup.orderOf_coe]; exact orderOf_dvd_card))
  have hb := (hβ h).2 hreg MH (ρH.comp (Subgroup.inclusion hle)) fH hfs hfk (fun c x => hfe (Subgroup.inclusion hle c) x)
  rw [← hb]
  try rfl

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_PCB =====
section

/-!
# S4-GOS-C, part PCB: Brauer's formula for the perfect complex `PC`

For `Λ → Λ'` onto with kernel `ϖ Λ` (`ϖ ^ N = 0`, `Λ` finite local, `l ^ n = 0` in `Λ`) and the `H²`-vanishing
inputs of `RedPC`, the reductions `redA`, `red1`, `red2` lift `PC Λ'` to `PC Λ`. **`brauer_PC`**: if every `ρPC Λ' i`
is projective, then for any `Λ'`-representation `τ` on a free finite `M` and any Brauer trace function `β`,
`|Gf| · Σ_i (-1)^i dim (PC Λ' i ⊗ M)_{Gf} = Σ_g chiPC Λ g · β g` in `Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings Representation PerfectCx CurveCoh

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {Gf : Type} [Group Gf] [Fintype Gf]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) [IsLocalRing Λ] [Nontrivial Λ'] [Finite Λ]
  {M : Type} [AddCommGroup M] [Module Λ' M] [Module Λ M] [IsScalarTower Λ Λ' M] [Module.Free Λ' M]
  [Module.Finite Λ' M]

/-- **Brauer's formula for the perfect complex.** -/
theorem brauer_PC {ϖ : Λ} (hsurj : Function.Surjective (algebraMap Λ Λ')) (ht : algebraMap Λ Λ' ϖ = 0)
    (hk : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = ϖ * s) {N : ℕ} (hϖN : ϖ ^ N = 0) {l n : ℕ} (hl : l.Prime)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) (hl' : ∀ m : ℕ, ¬ l ∣ m → IsUnit (m : Λ'))
    (hall : H2All Λ G Γ l n) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l n) (hπ : IsOpen (π.ker : Set G))
    [hF : ∀ i, Module.Free Λ (PC Λ π Γ I i)] [hT : ∀ i, Module.Finite Λ (PC Λ π Γ I i)]
    [hF' : ∀ i, Module.Free Λ' (PC Λ' π Γ I i)] [hT' : ∀ i, Module.Finite Λ' (PC Λ' π Γ I i)]
    (hρ' : ∀ i, IsProj (ρPC Λ' π Γ I i)) (τ : Representation Λ' Gf M) {β : Gf → Λ} (hβ : IsBeta ϖ l τ β) :
    (Fintype.card Gf : Λ) * ((∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i *
      (Module.finrank Λ' (Coinvariants ((ρPC Λ' π Γ I i).tprod τ)) : ℤ) : ℤ) : Λ) =
      ∑ g, chiPC Λ π Γ I g * β g := by
  classical
  haveI : Module.Free Λ (MonoidAlgebra Λ Gf) := hF 0
  haveI : Module.Finite Λ (MonoidAlgebra Λ Gf) := hT 0
  haveI : Module.Free Λ (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) := hF 1
  haveI : Module.Finite Λ (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) := hT 1
  haveI : Module.Free Λ ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) := hF 2
  haveI : Module.Finite Λ ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) := hT 2
  haveI : Module.Free Λ' (MonoidAlgebra Λ' Gf) := hF' 0
  haveI : Module.Finite Λ' (MonoidAlgebra Λ' Gf) := hT' 0
  haveI : Module.Free Λ' (Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf)) := hF' 1
  haveI : Module.Finite Λ' (Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf)) := hT' 1
  haveI : Module.Free Λ' ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s)) := hF' 2
  haveI : Module.Finite Λ' ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s)) := hT' 2
  have h0 : (Fintype.card Gf : Λ) * (Module.finrank Λ' (Coinvariants ((ρPC Λ' π Γ I 0).tprod τ)) : Λ) =
      ∑ g, LinearMap.trace Λ (PC Λ π Γ I 0) (ρPC Λ π Γ I 0 g) * β g :=
    brauer_B2 ϖ hsurj ht hk hϖN hl hΛ hl' (P := MonoidAlgebra Λ Gf) (P' := MonoidAlgebra Λ' Gf)
      (ρP := rRep Λ Gf) (σP := rRep Λ' Gf) (hρ' 0) τ (redA Λ Λ' Gf) (redA_surjective hsurj) (redA_ker hk)
      (fun g x => redA_rRep g x) hβ
  have h1 : (Fintype.card Gf : Λ) * (Module.finrank Λ' (Coinvariants ((ρPC Λ' π Γ I 1).tprod τ)) : Λ) =
      ∑ g, LinearMap.trace Λ (PC Λ π Γ I 1) (ρPC Λ π Γ I 1 g) * β g :=
    brauer_B2 ϖ hsurj ht hk hϖN hl hΛ hl' (P := Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf))
      (P' := Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf)) (ρP := rho1 Λ π Γ S) (σP := rho1 Λ' π Γ S)
      (hρ' 1) τ (red1 Λ Λ' π Γ) (red1_surjective π Γ hsurj hΛ hall hπ) (red1_ker π Γ hk hΛ hall hπ)
      (fun g x => red1_rho1 π Γ g x) hβ
  have h2 : (Fintype.card Gf : Λ) * (Module.finrank Λ' (Coinvariants ((ρPC Λ' π Γ I 2).tprod τ)) : Λ) =
      ∑ g, LinearMap.trace Λ (PC Λ π Γ I 2) (ρPC Λ π Γ I 2 g) * β g :=
    brauer_B2 ϖ hsurj ht hk hϖN hl hΛ hl' (P := (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s))
      (P' := (s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s)) (ρP := rho2 Λ π Γ I) (σP := rho2 Λ' π Γ I)
      (hρ' 2) τ (red2 Λ Λ' π Γ I) (red2_surjective π Γ I hsurj hΛ hallI hπ) (red2_ker π Γ I hk hΛ hallI hπ)
      (fun g x => red2_rho2 π Γ I g x) hβ
  have hchi : ∀ g, chiPC Λ π Γ I g = LinearMap.trace Λ (PC Λ π Γ I 0) (ρPC Λ π Γ I 0 g) -
      LinearMap.trace Λ (PC Λ π Γ I 1) (ρPC Λ π Γ I 1 g) +
      LinearMap.trace Λ (PC Λ π Γ I 2) (ρPC Λ π Γ I 2 g) := fun g => by
    simp only [chiPC, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  calc (Fintype.card Gf : Λ) * ((∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i *
        (Module.finrank Λ' (Coinvariants ((ρPC Λ' π Γ I i).tprod τ)) : ℤ) : ℤ) : Λ)
      = (Fintype.card Gf : Λ) * (Module.finrank Λ' (Coinvariants ((ρPC Λ' π Γ I 0).tprod τ)) : Λ) -
        (Fintype.card Gf : Λ) * (Module.finrank Λ' (Coinvariants ((ρPC Λ' π Γ I 1).tprod τ)) : Λ) +
        (Fintype.card Gf : Λ) * (Module.finrank Λ' (Coinvariants ((ρPC Λ' π Γ I 2).tprod τ)) : Λ) := by
        push_cast [Finset.sum_range_succ, Finset.sum_range_zero]
        ring
    _ = ∑ g, chiPC Λ π Γ I g * β g := by
        rw [h0, h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun g _ => by rw [hchi g]; ring

end RamanujanPetersson.GOS

end

end


