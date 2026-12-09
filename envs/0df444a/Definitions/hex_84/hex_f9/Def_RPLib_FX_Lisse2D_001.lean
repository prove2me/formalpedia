-- Prove2me | Definitions.hex_84.hex_f9.Def_RPLib_FX_Lisse2D_001
-- name    : RPLib_FX_Lisse2D_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:37:23.012718+00:00
-- url     : https://prove2.me/theorems/84f9f314-c56a-5656-a890-6212a36251e1
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 001
-- statement:
--   File 001 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
--   * `S4.Def_RP_Kummer_Gal`: S4-Kummer, part 1: Kummer characters for a subgroup of a Galois group (generic field theory)
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
--   * `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
--   * `S3.SB_Count`: Twisted orbit counting (obligation E2, abstract part)
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
--   * `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
--   * `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
--   * `S3.SB_GalB`: S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`
--   * `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
--   * `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
--   * `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
--   * `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
--   * `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
--   * `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
--   * `S4.Def_RP_PicDescent_B3`: S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`
--   * `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
--   * `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
--   * `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
--   * `S4.Def_RP_PicDescent_D2`: S4-PicDescent, part D2: unramified Dedekind extensions, generic
--   * `S4.Def_RP_Kummer_Ram`: S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations
--   * `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
--   * `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
--   * `S4.Def_RP_Kummer_Inf`: S4-Kummer K5c: Kummer classes at the boundary (generic core)
--   * `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
--   * `S4.Def_RP_CP4a_Trans`: S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues
--   * `S4.Def_RP_CP4a_Bres`: S4-CP4a, part e3a: the constant residue map of a boundary prime
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
--   * `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
--   * `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
--   * `S4.Def_RP_CoreA_Ord`: S4-CoreA part O1: the l-part of the order of an automorphism of an elementary abelian l-group
--   * `S4.Def_RP_CoreA_Fin`: S4-CoreA part F1: `A[l]` is finite
--   * `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
--   * `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
--   * `S4.Def_RP_CoreA_Basis`: S4-CoreA part S2a: compatible bases of `G[l^N]` for a divisible `l`-primary group
--   * `S4.Def_RP_CoreA_Tate`: S4-CoreA part S2b: the Tate module coordinates and the matrix of an endomorphism
--   * `S4.Def_RP_JacAlg_Kernel`: Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)
--   * `S4.Def_RP_CoreA_Grow`: S4-CoreA part S4: growth of `det (1 - X ^ (l ^ j))` for `X ≡ 1 mod l ^ 2`
--   * `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
--   * `S4.Def_RP_CoreA_ValZ`: S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`
--   * `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
--   * `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
--   * `S4.Def_RP_CoreA_Pic`: S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`
--   * `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
--   * `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_CP4a_Bridge`: S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)
--   * `S4.Def_RP_CP4a_TrExact`: S4-CP4a, part d1: traces are additive along short exact sequences of free modules
--   * `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
--   * `S4.Def_RP_CP4a_Lift`: S4-CP4a, part f4: inertia lifting (`BdryLift`) holds
--   * `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
--   * `S4.Def_RP_ArtinSchreier_Field`: S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
--   * `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_10.hex_39.Def_RPLib_FX_EtLpsi_001
import Definitions.hex_b1.hex_6a.Def_RPLib_FX_EtPBC_010

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 001

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
* `S4.Def_RP_Kummer_Gal`: S4-Kummer, part 1: Kummer characters for a subgroup of a Galois group (generic field theory)
* `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
* `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
* `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
* `S3.SB_Count`: Twisted orbit counting (obligation E2, abstract part)
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.Places_C`: 8. Functions without poles are constants
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
* `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
* `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
* `S3.SB_GalB`: S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`
* `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
* `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
* `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
* `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
* `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
* `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
* `S4.Def_RP_PicDescent_B3`: S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`
* `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
* `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
* `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
* `S4.Def_RP_PicDescent_D2`: S4-PicDescent, part D2: unramified Dedekind extensions, generic
* `S4.Def_RP_Kummer_Ram`: S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations
* `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
* `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
* `S4.Def_RP_Kummer_Inf`: S4-Kummer K5c: Kummer classes at the boundary (generic core)
* `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
* `S4.Def_RP_CP4a_Trans`: S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues
* `S4.Def_RP_CP4a_Bres`: S4-CP4a, part e3a: the constant residue map of a boundary prime
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
* `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
* `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
* `S4.Def_RP_CoreA_Ord`: S4-CoreA part O1: the l-part of the order of an automorphism of an elementary abelian l-group
* `S4.Def_RP_CoreA_Fin`: S4-CoreA part F1: `A[l]` is finite
* `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
* `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
* `S4.Def_RP_CoreA_Basis`: S4-CoreA part S2a: compatible bases of `G[l^N]` for a divisible `l`-primary group
* `S4.Def_RP_CoreA_Tate`: S4-CoreA part S2b: the Tate module coordinates and the matrix of an endomorphism
* `S4.Def_RP_JacAlg_Kernel`: Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)
* `S4.Def_RP_CoreA_Grow`: S4-CoreA part S4: growth of `det (1 - X ^ (l ^ j))` for `X ≡ 1 mod l ^ 2`
* `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
* `S4.Def_RP_CoreA_ValZ`: S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`
* `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
* `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
* `S4.Def_RP_CoreA_Pic`: S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`
* `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
* `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_CP4a_Bridge`: S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)
* `S4.Def_RP_CP4a_TrExact`: S4-CP4a, part d1: traces are additive along short exact sequences of free modules
* `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
* `S4.Def_RP_CP4a_Lift`: S4-CP4a, part f4: inertia lifting (`BdryLift`) holds
* `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
* `S4.Def_RP_ArtinSchreier_Field`: S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
* `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
-/

set_option autoImplicit false

-- ===== S3.Places_A =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs -/

section CardQuot

variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Infinite S]

/-- `I ↦ Nat.card (S ⧸ I)` is multiplicative on an infinite Dedekind domain. -/
theorem cardQuot_mul' (I J : Ideal S) :
    Submodule.cardQuot (I * J) = Submodule.cardQuot I * Submodule.cardQuot J :=
  UniqueFactorizationMonoid.multiplicative_of_coprime Submodule.cardQuot I J
    (Submodule.cardQuot_bot _ _)
    (fun {I J} hI => by simp [Ideal.isUnit_iff.mp hI, Ideal.mul_top])
    (fun {I} i hI =>
      have : Ideal.IsPrime I := Ideal.isPrime_of_prime hI
      cardQuot_pow_of_prime hI.ne_zero)
    fun {I J} hIJ => cardQuot_mul_of_coprime <| Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.isUnit_iff.mp
        (hIJ (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right)))

end CardQuot

section NormCard

end NormCard

section PolyCard

variable {Fq : Type*} [Field Fq] [Fintype Fq]

theorem card_polyQuot {g : Fq[X]} (hg : g ≠ 0) :
    Nat.card (Fq[X] ⧸ Ideal.span {g}) = Fintype.card Fq ^ g.natDegree := by
  let pb := AdjoinRoot.powerBasis hg
  have : Module.Finite Fq (AdjoinRoot g) := pb.finite
  have h1 := Module.natCard_eq_pow_finrank (K := Fq) (V := AdjoinRoot g)
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, Nat.card_eq_fintype_card (α := Fq)] at h1
  exact h1

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

variable (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]

/-- The valuation ring of `Fq(x)` at `x = ∞`: `{f : deg num f ≤ deg den f}`. -/
abbrev Oinf : ValuationSubring (RatFunc Fq) := (RatFunc.inftyValuation Fq).valuationSubring

theorem inftyValuation_eq_exp {f : RatFunc Fq} (hf : f ≠ 0) :
    RatFunc.inftyValuation Fq f = WithZero.exp f.intDegree := by
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero Fq hf]

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

end Generic

end RamanujanPetersson.Places

end

end

-- ===== S4.Def_RP_GalCover =====
section

/-!
# S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

namespace GalCover

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-! ## Constants, the geometric subgroup, Frobenius on constants -/

section Constants

variable (Fq : Type) [Field Fq] [Algebra Fq A] [Algebra Fq C.B] [IsScalarTower Fq A C.B]

/-- The constant field of the cover: the algebraic closure of `Fq` in `B`. -/
noncomputable abbrev constField : Subalgebra Fq C.B := integralClosure Fq C.B

end Constants

/-! ## Morphisms of covers -/

/-! ## Etale Galois extensions have trivial inertia (bridge `ofEtale`) -/

section Etale

end Etale

end GalCover

/-! ## The etale fundamental group and the finite-quotient bridge -/

section Pi1

section Bridge

end Bridge

end Pi1

/-! ## Charts over other base rings: the infinity chart and boundary places (review R5) -/

namespace GalCover

section Charts

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)
variable (K L : Type) [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra C.B L]
  [IsFractionRing C.B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A C.B L]
  [MulSemiringAction C.G L] [SMulDistribClass C.G C.B L]

/-- The cover group is a Galois group of the function-field extension `L/K`. -/
theorem isGaloisGroup_frac : IsGaloisGroup C.G K L := IsGaloisGroup.to_isFractionRing C.G A C.B K L

end Charts

/-! ### The two charts of a base curve inside `𝔸¹`: finite (`Fq[X]`) and infinity (`O_∞`) -/

section CurveCharts

open Polynomial

end CurveCharts

end GalCover

end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_Gal =====
section

/-!
# S4-Kummer, part 1: Kummer characters for a subgroup of a Galois group (generic field theory)

Setting: fields `K ⊆ E`, ANY subgroup `Γ ≤ Gal(E/K)` (later `π₁(U ⊗ F̄) ≤ π₁(U)`, with `E = K_U`), `N ≠ 0` and a
primitive `N`-th root of unity `ζ ∈ E` fixed by `Γ`.

* `epow ζ k = ζ ^ k` for `k : ZMod N`, `dlog` its inverse on `μ_N`;
* `rad Γ N`: the Kummer radicals, units `α` with `α ^ N` fixed by `Γ`;
* `kchar hζ α : Γ → ZMod N`, `σ α = ζ ^ (kchar α σ) α` (`kchar_spec`);
* `kchar_mul` / `kchar_mul_left`: additive in `σ` and in `α`; `kchar_eq_zero_iff`: `kchar α = 0 ↔ Γ fixes α`;
* `isLocallyConstant_kchar` (`E/K` integral, Krull topology);
* `exists_kchar_eq`: EVERY locally constant additive character `Γ → ZMod N` is a Kummer character (Hilbert 90 at a
  finite level, by Dedekind's independence of the finitely many `K`-embeddings `L₁ → E`; no normality needed);
* `kchar_conj`: equivariance, `kchar (φ α) σ = w * kchar α (φ⁻¹ σ φ)` when `φ ζ = ζ ^ w` and `φ` normalises `Γ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

noncomputable section

/-! ## Powers of `ζ` indexed by `ZMod N` and the discrete logarithm -/

section DLog

variable {E : Type} [Field E] {N : ℕ} [NeZero N] {ζ : E}

theorem epow_ne_zero (hζ : IsPrimitiveRoot ζ N) (a : ZMod N) : epow ζ a ≠ 0 :=
  pow_ne_zero _ (hζ.ne_zero (NeZero.ne N))

theorem epow_pow (hζ : IsPrimitiveRoot ζ N) (w k : ZMod N) : epow ζ w ^ k.val = epow ζ (w * k) := by
  unfold epow
  rw [← pow_mul, ZMod.val_mul, pow_mod_N hζ]

end DLog

/-! ## Kummer radicals and Kummer characters -/

section Radicals

end Radicals

section Radicals2

/-! ## Surjectivity: every locally constant character is a Kummer character (Hilbert 90) -/

end Radicals2

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_Pair =====
section

/-!
# S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)

Setting (S4_DESIGN section 3, reviews R2/R5/R19):
* a topological group `G` (later `π₁(U)`), a normal subgroup `Γ` (later `π₁(U ⊗ F̄)`, the geometric fundamental
  group), a representation `ρ` of `G` on `M` over ANY commutative ring `k` (review END-2, decision R19), and a family
  `I : S → Subgroup G` (later the inertia groups at the geometric boundary points `s ∈ X̄ \ Ū`, review R5).

Definitions:
* `H0 = M^Γ`;
* `H1` = LOCALLY CONSTANT (continuous, `M` discrete) 1-cocycles on `Γ` modulo coboundaries; part 2 shows it is the
  colimit of the finite-level `H¹` over open normal subgroups (covers);
* `H1c` = `H¹` of the mapping cone of `C^*(Γ, M) → ⊕_s C^*(I_s ∩ Γ, M)`: pairs `(c, b)` of a cocycle `c` and boundary
  trivialisations `b_s` with `c g = g • b_s - b_s` on `I_s ∩ Γ`, modulo `(d m, (m)_s)`;
* `H2c` = the coinvariants `M_Γ` (definition kept by review R2; the Tate twist `(-1)` enters the Frobenius as a scalar);
* the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0`, `H¹_par = ker (H¹ → ⊕_s H¹(I_s ∩ Γ))`;
* the operators `T_ψ` (`ψ ∈ G`): `(T_ψ c)(g) = ρ(ψ) c(ψ⁻¹ g ψ)`. The GEOMETRIC Frobenius is `F = T_{φ⁻¹}` for an
  arithmetic Frobenius lift `φ`; on `H2c` it is `q • ρ(φ⁻¹)` (geometric Frobenius acts on `ℤ/lⁿ(-1)` by `q`).
  All operators commute with the maps of the exact sequence.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G)

/-! ## Degree 0 and degree 1 -/

/-- `H⁰ := M^Γ`, the invariants of the geometric group. -/
def H0 : Submodule k M := Representation.invariants (ρ.comp Γ.subtype)

theorem mem_H0 (m : M) : m ∈ H0 ρ Γ ↔ ∀ g : Γ, ρ g m = m := Iff.rfl

theorem Z1_one {c : Γ → M} (hc : c ∈ Z1 ρ Γ) : c 1 = 0 := by
  have h := hc.2 1 1
  simpa using h

/-! ## The cone: compactly supported `H¹` -/

variable {S : Type} (I : S → Subgroup G)

/-- Relative 1-cocycles of the pair `(Γ, {I_s})`: degree-1 cocycles of the mapping cone of
`C^*(Γ, M) → ⊕_s C^*(I_s ∩ Γ, M)`, i.e. a cocycle `c` with boundary trivialisations `b_s`. -/
def Z1c : Submodule k ((Γ → M) × (S → M)) where
  carrier := {p | p.1 ∈ Z1 ρ Γ ∧ ∀ (s : S) (g : Γ), (g : G) ∈ I s → p.1 g = ρ g (p.2 s) - p.2 s}
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨(Z1 ρ Γ).add_mem hp hq, fun s g hg => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hp' s g hg, hq' s g hg, map_add]
    abel
  zero_mem' := ⟨(Z1 ρ Γ).zero_mem, fun s g _ => by simp⟩
  smul_mem' := by
    rintro a p ⟨hp, hp'⟩
    refine ⟨(Z1 ρ Γ).smul_mem a hp, fun s g hg => ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hp' s g hg, map_smul, smul_sub]

/-- `⊕_s M^{I_s}` (only `I_s ∩ Γ` matters). -/
def bdryInv : Submodule k (S → M) where
  carrier := {b | ∀ (s : S) (g : Γ), (g : G) ∈ I s → ρ g (b s) = b s}
  add_mem' := by
    intro b b' hb hb' s g hg
    simp [hb s g hg, hb' s g hg]
  zero_mem' := fun s g _ => by simp
  smul_mem' := by
    intro a b hb s g hg
    simp [hb s g hg]

/-- Cocycles that are coboundaries on every `I_s ∩ Γ` (unramified at the boundary). -/
def Z1par : Submodule k (Γ → M) where
  carrier := {c | c ∈ Z1 ρ Γ ∧ ∀ s : S, ∃ b : M, ∀ g : Γ, (g : G) ∈ I s → c g = ρ g b - b}
  add_mem' := by
    rintro c d ⟨hc, hc'⟩ ⟨hd, hd'⟩
    refine ⟨(Z1 ρ Γ).add_mem hc hd, fun s => ?_⟩
    obtain ⟨b, hb⟩ := hc' s
    obtain ⟨b', hb'⟩ := hd' s
    refine ⟨b + b', fun g hg => ?_⟩
    simp only [Pi.add_apply, hb g hg, hb' g hg, map_add]
    abel
  zero_mem' := ⟨(Z1 ρ Γ).zero_mem, fun s => ⟨0, fun g _ => by simp⟩⟩
  smul_mem' := by
    rintro a c ⟨hc, hc'⟩
    refine ⟨(Z1 ρ Γ).smul_mem a hc, fun s => ?_⟩
    obtain ⟨b, hb⟩ := hc' s
    exact ⟨a • b, fun g hg => by simp [hb g hg, smul_sub]⟩

/-! ## The maps of the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0` -/

/-! ## Frobenius operators -/

section Frob

variable [IsTopologicalGroup G] [hΓ : Γ.Normal]

/-- Conjugation `g ↦ ψ⁻¹ g ψ` on the normal subgroup `Γ`. -/
def conjΓ (ψ : G) (g : Γ) : Γ := ⟨ψ⁻¹ * g * ψ, by simpa using hΓ.conj_mem (g : G) g.2 ψ⁻¹⟩

variable {S : Type} (I : S → Subgroup G)

/-- The compatibility of a Frobenius lift with the boundary: `ψ⁻¹ (I_s ∩ Γ) ψ ⊆ h_s I_{τ s} h_s⁻¹`. -/
def BdryCompat (ψ : G) (τ : S → S) (h : S → Γ) : Prop :=
  ∀ (s : S) (g : Γ), (g : G) ∈ I s → (h s : G)⁻¹ * (ψ⁻¹ * g * ψ) * h s ∈ I (τ s)

/-- `H²_c := M_Γ`, the coinvariants (definition kept by review R2; S4-PD proves it is the cone's `H²`). -/
abbrev H2c : Type := Representation.Coinvariants (ρ.comp Γ.subtype)

/-! ### Frobenius commutes with the exact sequence -/

end Frob

/-! ## Sanity: constant coefficients -/

section Constant

end Constant

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_H1 =====
section

/-!
# S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action

Setting of part 1 (`Def_RP_Kummer_Gal`): fields `K ⊆ E` with `E/K` integral, `Γ ≤ Gal(E/K)`, a primitive `N`-th root
of unity `ζ` fixed by `Γ`. Cohomology is the locally constant cohomology of `Def_RP_CurveCoh_Pair` with TRIVIAL
coefficients `ZMod N` (`triv K E N`).

* `B1_triv_eq_bot`, `H1mk_triv_injective`: with trivial coefficients there are no coboundaries;
* `kclass hζ hζΓ hα : H1 (triv K E N) Γ`: the class of the Kummer character of a radical `α`;
* `kummerEquiv`: **Kummer theory**, `rad Γ N / (Γ-fixed units) ≃* H¹(Γ, ZMod N)`;
* `frobH1_kclass`: for `ψ` with `ψ ζ = ζ ^ w'` (and `Γ` normal), `T_ψ [kchar α] = w • [kchar (ψ α)]` when `w w' = 1`;
* `geomFrob_kclass`: for an ARITHMETIC Frobenius `φ ζ = ζ ^ q`, the GEOMETRIC Frobenius `F = T_{φ⁻¹}` acts by
  `F [kchar α] = q • [kchar (φ⁻¹ α)]`: on `H¹(Γ, ZMod N) = (Kummer group) ⊗ μ_N^{⊗ -1}` the twist is the scalar `q`
  (review R4: eigenvalues `q / ω_i`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh

noncomputable section

section Triv

variable (K E : Type) [Field K] [Field E] [Algebra K E] (N : ℕ)

/-- Trivial `ZMod N` coefficients for `Gal(E/K)`. -/
abbrev triv : Representation (ZMod N) (E ≃ₐ[K] E) (ZMod N) :=
  Representation.trivial (ZMod N) (E ≃ₐ[K] E) (ZMod N)

end Triv

section Classes

end Classes

section Frob

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsIntegral K E] {N : ℕ} [NeZero N] {Γ : Subgroup (E ≃ₐ[K] E)} [hΓ : Γ.Normal]

theorem conj_mem_of_normal (ψ : E ≃ₐ[K] E) : ∀ σ ∈ Γ, ψ⁻¹ * σ * ψ ∈ Γ := fun σ hσ => by
  simpa using hΓ.conj_mem σ hσ ψ⁻¹

end Frob

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_Const =====
section

/-!
# S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients

* `(⊕_s M^{I_s}) / H⁰ ↪ H¹_c` (exactness), and it is an isomorphism when `H¹_par = 0`;
* constant coefficients (`Γ` acts trivially, e.g. the constant sheaf `Λ = ℤ/lⁿ` or `O/λⁿ` on `U_j`):
  `H⁰ = M`, `H²_c = M` (before the Tate twist), `M^{S ∖ {s₀}} ↪ H¹_c`, and `H¹_c ≅ M^{S ∖ {s₀}}` when `H¹_par = 0`
  (for `U ⊆ ℙ¹`, `H¹_par = H¹(ℙ¹) = 0` is supplied by S4-Kummer); for `M = Λ` this is free of rank `#S - 1`.
Everything is over an arbitrary commutative ring `k` (review END-2, decision R19).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}

/-! ## Constant coefficients -/

section Constant

theorem coinvariantsKer_eq_bot (htriv : ∀ g : Γ, ρ g = 1) :
    Representation.Coinvariants.ker (ρ.comp Γ.subtype) = ⊥ := by
  rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
  rintro _ ⟨⟨g, x⟩, rfl⟩
  show ρ (g : G) x - x = 0
  rw [htriv g, Module.End.one_apply, sub_self]

end Constant

end

end CurveCoh
end RamanujanPetersson


end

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

/-- `x` is a constant of level `q`: `x ∈ 𝔽_{qⁿ}` for some `n ≥ 1`. -/
def IsConst {L : Type} [Field L] (q : ℕ) (x : L) : Prop := ∃ n : ℕ, 0 < n ∧ x ^ q ^ n = x

section Geo

/-! ## Boundary points and their inertia -/

section Boundary

end Boundary

/-! ## Curve cohomology and the geometric Frobenius -/

section Cohomology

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

/-- In a field, `y ^ n = y`, `y ≠ 0`, `1 ≤ n` give `y ^ (n - 1) = 1`. -/
theorem pow_pred_eq_one {F : Type} [Field F] {y : F} {n : ℕ} (hn : 1 ≤ n) (hy : y ^ n = y) (h0 : y ≠ 0) :
    y ^ (n - 1) = 1 := by
  have h : y ^ (n - 1) * y = 1 * y := by rw [← pow_succ, Nat.sub_add_cancel hn, hy, one_mul]
  exact mul_right_cancel₀ h0 h

section Level

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- The constant level `K(𝔽_{p^k}) = K(roots of X^(p^k) - X)` inside `K̄`. -/
def constLevel (k : ℕ) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (((X : K[X]) ^ (p ^ k) - X).rootSet (AlgebraicClosure K))

variable {K p}

theorem one_lt_pow_p {k : ℕ} (hk : 0 < k) : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.out.one_lt

end Level

section Zeta

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {e : ℕ} (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0)

include hN in
theorem coprime_q : Nat.Coprime (p ^ e) N := by
  have h : ¬ p ∣ N := fun h => hN ((CharP.cast_eq_zero_iff K p N).2 h)
  exact Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h)

end Zeta

section Curve

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S3.SB_Count =====
section

/-!
# Twisted orbit counting (obligation E2, abstract part)

`G` acts on an `Fq`-algebra `B` by `Fq`-algebra automorphisms, `A → B` with `B^G = A` (`Algebra.IsInvariant`),
`L` a finite field and `φ : L →ₐ[Fq] L`. For `y : B →ₐ[Fq] L` and `g : G` put `twist y g = y ∘ g`.
Main result `sum_card_twisted_eq`:
  `Σ_g #{y | y ∘ g = φ ∘ y} = |G| · #{z : A →ₐ[Fq] L | φ ∘ z = z, z lifts to B}`.
The proof uses only the transitivity of `G` on the lifts of a fixed `z` (`exists_twist_eq`, from Mathlib's
`exists_smul_of_under_eq` and `Ideal.Quotient.stabilizerHom_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise

namespace RamanujanPetersson.ZetaSB

section Abstract

variable {Fq : Type*} [CommRing Fq]
variable {B : Type*} [CommRing B] [Algebra Fq B]
variable {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G Fq B]
variable {L : Type*} [Field L] [Algebra Fq L]

/-- `y ∘ g`. -/
noncomputable def twist (y : B →ₐ[Fq] L) (g : G) : B →ₐ[Fq] L :=
  y.comp (MulSemiringAction.toAlgHom Fq B g)

variable (A : Type*) [CommRing A] [Algebra Fq A] [Algebra A B] [IsScalarTower Fq A B]

/-- Restriction of a point of `B` to `A`. -/
noncomputable def res (y : B →ₐ[Fq] L) : A →ₐ[Fq] L := y.comp (IsScalarTower.toAlgHom Fq A B)

end Abstract

end RamanujanPetersson.ZetaSB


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

/-- Relative index of two submodules, as additive subgroups. -/
noncomputable def rI {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (H K : Submodule R V) : ℕ :=
  H.toAddSubgroup.relIndex K.toAddSubgroup

theorem inf_toAddSubgroup' {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (H K : Submodule R V) :
    (H ⊓ K).toAddSubgroup = H.toAddSubgroup ⊓ K.toAddSubgroup := rfl

/-- `[H' : H] = [H' ∩ K : H ∩ K] [H' + K : H + K]` for `H ≤ H'` in an abelian group. -/
theorem relIndex_split {G : Type*} [AddCommGroup G] {H H' : AddSubgroup G} (K : AddSubgroup G)
    (h : H ≤ H') :
    H.relIndex H' = (H ⊓ K).relIndex (H' ⊓ K) * (H ⊔ K).relIndex (H' ⊔ K) := by
  have h1 : H ≤ H ⊔ (H' ⊓ K) := le_sup_left
  have h2 : H ⊔ (H' ⊓ K) ≤ H' := sup_le h inf_le_left
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2]
  congr 1
  · rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right H (H' ⊓ K),
      ← AddSubgroup.inf_relIndex_right (H ⊓ K) (H' ⊓ K)]
    congr 1
    ext x
    simp only [AddSubgroup.mem_inf]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, c⟩, b, c⟩
    · rintro ⟨⟨a, c⟩, b, _⟩; exact ⟨a, b, c⟩
  · have hmod : H ⊔ (H' ⊓ K) = H' ⊓ (H ⊔ K) := by
      apply le_antisymm
      · exact sup_le (le_inf h le_sup_left) (inf_le_inf_left _ le_sup_right)
      · intro x hx
        rw [AddSubgroup.mem_inf] at hx
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hx2
        have hb' : b ∈ H' := by simpa using H'.sub_mem hx1 (h ha)
        exact AddSubgroup.mem_sup.2 ⟨a, ha, b, AddSubgroup.mem_inf.2 ⟨hb', hb⟩, rfl⟩
    rw [hmod, AddSubgroup.inf_relIndex_left, ← AddSubgroup.relIndex_sup_left H' (H ⊔ K)]
    congr 1
    apply le_antisymm
    · exact sup_le (sup_le (h.trans le_sup_left) le_sup_right) le_sup_left
    · exact sup_le le_sup_right (le_sup_right.trans le_sup_left)

/-- `|K| = |H| [K : H]` for `H ≤ K`. -/
theorem card_mul_relIndex {G : Type*} [AddCommGroup G] {H K : AddSubgroup G} (h : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  have := (H.addSubgroupOf K).card_mul_index
  rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv] at this
  exact this

end Index

/-! ### Exponential helpers -/

theorem exp_mul_le_exp_iff {a b : ℤ} {x : ℤᵐ⁰} : exp a * x ≤ exp b ↔ x ≤ exp (b - a) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← exp_log hx, ← exp_add, exp_le_exp, exp_le_exp]; omega

theorem pow_eq_pow_mul {q a b : ℕ} (hq : 1 < q) {r : ℕ} (h : q ^ a * r = q ^ b) :
    a ≤ b ∧ r = q ^ (b - a) := by
  have hab : a ≤ b := (Nat.pow_dvd_pow_iff_le_right hq).1 ⟨r, h.symm⟩
  refine ⟨hab, ?_⟩
  have hpos : 0 < q ^ a := pow_pos (by omega) a
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h, ← pow_add, Nat.add_sub_cancel' hab]

/-! ### Abstract data -/

/-- Abstract data for Riemann-Roch: valuations `v i` on `F` (the places), trivial on `Fq`,
with degrees `deg i`, such that a nonzero `f` has `v i f ≠ 1` for finitely many `i`. -/
structure Data (Fq F ι : Type*) [Field Fq] [Field F] [Algebra Fq F] where
  v : ι → Valuation F ℤᵐ⁰
  deg : ι → ℕ
  v_algebraMap : ∀ i (c : Fq), c ≠ 0 → v i (algebraMap Fq F c) = 1
  finite_ne_one : ∀ f : F, f ≠ 0 → {i | v i f ≠ 1}.Finite

namespace Data

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! #### Divisors -/

/-! #### Balls, adeles and Riemann-Roch spaces -/

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

variable [Fintype Fq]

variable {d}

theorem one_lt_q : 1 < Fintype.card Fq := Fintype.one_lt_card

end Data

end RamanujanPetersson.RR


end

-- ===== S3.SB_Core =====
section

/-!
# Stepanov-Bombieri, abstract core (twisted form)

For abstract Riemann-Roch data `d : Data Fq F ι` (RR_A/RR_B), a ring endomorphism `τ` of `F`
moving the valuations along a permutation `π` of the places, a place `P0` with `deg P0 = ℓ(0)`
(rational over the constant field) and `Q0 = p ^ k` (`p` the characteristic of `F`): every
finite set `T` of places such that `τ f ≡ f ^ (Q0 ^ 2)` at `P` for every `P`-integral `f` satisfies
`Q0 * Σ_{P ∈ T, P ≠ P0} deg P ≤ ℓ(0) * (Q0 (Q0 - 1) + Q0 ^ 2 B)`
as soon as `ℓ(0) B ≥ ℓ(0) Q0 + 2g` and `(g + ℓ(0)) ^ 2 < ℓ(0) ^ 2 Q0`.

Proof (Bombieri): `f_a` (`a ∈ S`) elements of `L((Q0-1) P0)` with pairwise distinct pole orders
`a < Q0` at `P0`; the additive map `g ↦ Σ f_a ^ Q0 τ(g_a)` from `L(B P0) ^ S` to
`L(Q0 (Q0-1) P0 + B π(P0))` has a nonzero kernel element (counting); then
`H = Σ f_a ^ Q0 g_a ^ (Q0 ^ 2) = (Σ f_a g_a ^ Q0) ^ Q0` is nonzero (distinct valuations at `P0`),
has its poles at `P0` only and vanishes to order `≥ Q0` on `T`; `deg div H = 0` gives the bound.
No linearity of `τ` over `Fq` is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.ZetaSB

open RR

/-! ### Arithmetic in `ℤᵐ⁰` and `ℤ` -/

theorem lt_exp_iff_le_exp_sub_one {x : ℤᵐ⁰} {n : ℤ} : x < exp n ↔ x ≤ exp (n - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = exp k := ⟨log x, (exp_log hx).symm⟩
    rw [exp_lt_exp, exp_le_exp]; omega

theorem pow_le_exp_mul {x : ℤᵐ⁰} {n : ℤ} (h : x ≤ exp n) (k : ℕ) :
    x ^ k ≤ exp ((k : ℤ) * n) := by
  calc x ^ k ≤ (exp n) ^ k := pow_le_pow_left' h k
    _ = exp ((k : ℤ) * n) := by rw [← exp_nsmul, nsmul_eq_mul]

theorem lt_one_of_pow_lt_one {x : ℤᵐ⁰} {k : ℕ} (h : x ^ k < 1) : x < 1 := by
  by_contra hx
  push Not at hx
  exact absurd h (not_lt.2 (one_le_pow_of_one_le' hx k))

/-- `Q0 a + Q0 ^ 2 s = Q0 b + Q0 ^ 2 t` with `a, b < Q0` forces `a = b`. -/
theorem eq_of_mul_add_sq_eq {Q0 a b : ℕ} (hQ : 0 < Q0) (ha : a < Q0) (hb : b < Q0) {s t : ℤ}
    (h : (Q0 : ℤ) * a + (Q0 : ℤ) ^ 2 * s = (Q0 : ℤ) * b + (Q0 : ℤ) ^ 2 * t) : a = b := by
  have hQ' : (0 : ℤ) < Q0 := by exact_mod_cast hQ
  have h1 : (a : ℤ) - b = Q0 * (t - s) := by
    have : (Q0 : ℤ) * ((a : ℤ) - b) = Q0 * (Q0 * (t - s)) := by linear_combination h
    exact mul_left_cancel₀ hQ'.ne' this
  have h2 : (a : ℤ) - b = 0 :=
    Int.eq_zero_of_abs_lt_dvd ⟨t - s, h1⟩ (by rw [abs_lt]; constructor <;> omega)
  omega

/-! ### Divisor helpers -/

section Core

variable {Fq F ι : Type*} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F]

theorem sum_single_apply [DecidableEq ι] (s : Finset ι) (c : ℤ) (i : ι) :
    (∑ P ∈ s, Finsupp.single P c) i = if i ∈ s then c else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem single_sub_one_le (P : ι) (n : ℤ) : Finsupp.single P (n - 1) ≤ Finsupp.single P n := by
  classical
  rw [Finsupp.le_def]
  intro i
  simp only [Finsupp.single_apply]
  split_ifs <;> omega

/-! ### Elements with distinct pole orders at `P0` -/

/-! ### The twisted Stepanov-Bombieri bound -/

end Core

end RamanujanPetersson.ZetaSB


end

-- ===== S3.Places_B =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 4. Function fields over `Fq`: the two rings of places -/

section FunctionFieldSetup

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

instance isScalarTower_ratFunc : IsScalarTower Fq (RatFunc Fq) F :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply Fq Fq[X] F, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) F,
      ← IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq)]

/-! ### Norm bridge -/

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

end Divisors

/-! ## 6. The full constant field -/

section ConstantField

end ConstantField

/-! ## 7. Places of bounded degree; points with values in finite extensions of `Fq` -/

section FiniteFields

end FiniteFields

section PointCount

end PointCount

section FunctionFieldCount

end FunctionFieldCount

end RamanujanPetersson.Places

end

end

-- ===== S3.Places_C =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 8. Functions without poles are constants -/

section Valuation

variable {S : Type*} [CommRing S] [IsDedekindDomain S] {K : Type*} [Field K] [Algebra S K]
  [IsFractionRing S K]

theorem valuation_le_one_of_neg_log_nonneg (P : HeightOneSpectrum S) {f : K}
    (h : 0 ≤ -WithZero.log (P.valuation K f)) : P.valuation K f ≤ 1 := by
  by_cases hf : f = 0
  · simp [hf]
  have hv : P.valuation K f ≠ 0 := by simpa using hf
  rw [← WithZero.exp_log hv, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem neg_log_nonneg_of_valuation_le_one (P : HeightOneSpectrum S) {f : K}
    (h : P.valuation K f ≤ 1) : 0 ≤ -WithZero.log (P.valuation K f) := by
  by_cases hf : f = 0
  · simp [hf]
  have hv : P.valuation K f ≠ 0 := by simpa using hf
  rw [← WithZero.exp_log hv, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

/-- The ultrametric inequality for `ord = -log v`. -/
theorem min_neg_log_le_neg_log_add (P : HeightOneSpectrum S) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : f + g ≠ 0) :
    min (-WithZero.log (P.valuation K f)) (-WithZero.log (P.valuation K g)) ≤
      -WithZero.log (P.valuation K (f + g)) := by
  have h := Valuation.map_add (P.valuation K) f g
  have hv1 : P.valuation K f ≠ 0 := by simpa using hf
  have hv2 : P.valuation K g ≠ 0 := by simpa using hg
  have hv3 : P.valuation K (f + g) ≠ 0 := by simpa using hfg
  rw [← WithZero.exp_log hv1, ← WithZero.exp_log hv2, ← WithZero.exp_log hv3, le_max_iff,
    WithZero.exp_le_exp, WithZero.exp_le_exp] at h
  rcases h with h | h
  · exact min_le_of_left_le (by omega)
  · exact min_le_of_right_le (by omega)

end Valuation

section NoPoles

end NoPoles

/-! ## 9. Degree-one places of a constant field extension -/

section ConstantFieldExtension

end ConstantFieldExtension

end RamanujanPetersson.Places

end

end

-- ===== S3.RR_C =====
section

/-!
# Riemann-Roch, part C: the concrete instance for function fields

The abstract axioms of `RR_A` (`Data.Axioms`) hold for the places of a function field
`F / Fq` (unit S3-Places): the local index `[ball (n+1) : ball n] = q ^ deg P` (generic
Dedekind lemma `relIndex_ballG`), the product formula, `L(0)` = constants, and the Riemann
input with `B` the pole divisor of `x` and `C` the pole divisor of an integral basis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.RR

/-! ### The local index at a place of a Dedekind domain -/

section LocalIndex

variable {S : Type*} [CommRing S] [IsDedekindDomain S] {K : Type*} [Field K] [Algebra S K]
  [IsFractionRing S K]

/-- The additive subgroup `{f | v_P f ≤ exp n}`. -/
def ballG (P : HeightOneSpectrum S) (n : ℤ) : AddSubgroup K where
  carrier := {f | P.valuation K f ≤ exp n}
  add_mem' {a b} ha hb := ((P.valuation K).map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    show P.valuation K (-a) ≤ exp n
    rw [Valuation.map_neg]; exact ha

theorem le_exp_neg_one_iff {x : ℤᵐ⁰} : x ≤ exp (-1) ↔ x < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = exp k := ⟨log x, (exp_log hx).symm⟩
    rw [exp_le_exp, show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_lt_exp]; omega

theorem exists_valuation_eq_exp (P : HeightOneSpectrum S) (k : ℤ) :
    ∃ c : K, P.valuation K c = exp k := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
  have h1 : ∀ m : ℕ, P.valuation K (π ^ m) = exp (-(m : ℤ)) := fun m => by
    rw [map_pow, hπ, ← exp_nsmul]; congr 1; simp
  have h2 : ∀ m : ℕ, P.valuation K (π⁻¹ ^ m) = exp (m : ℤ) := fun m => by
    rw [map_pow, map_inv₀, hπ, ← exp_neg, ← exp_nsmul]; congr 1; simp
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  exacts [⟨_, h2 m⟩, ⟨_, h1 m⟩]

end LocalIndex

/-! ### The data of a function field -/

section FunctionField

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

theorem log_nonpos_iff' {v : ℤᵐ⁰} (hv : v ≠ 0) : log v ≤ 0 ↔ v ≤ 1 := by
  conv_rhs => rw [← exp_log hv]
  rw [show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_le_exp]

theorem log_nonneg_iff' {v : ℤᵐ⁰} (hv : v ≠ 0) : 0 ≤ log v ↔ 1 ≤ v := by
  conv_rhs => rw [← exp_log hv]
  rw [show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_le_exp]

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The separating element `x`. -/
noncomputable def xF : F := algebraMap Fq[X] F X

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S3.RR_D =====
section

/-!
# Riemann-Roch, part D: the pole-divisor family and constant field extensions

For the separating element `x` with pole divisor `B`, `L(n B) = Rfin ∩ x ^ n Rinf`
(`mem_LF_poleB`). For a constant field extension `F' / L` of `F / Fq` (given in coordinates by an
`Fq`-basis `c` of `L`: the images of `c` form an `F`-basis of `F'`, both rings of integers are spanned
coordinatewise, and `x` is kept), `ℓ'(n B') = ℓ(n B)` for every `n`; hence `ℓ'(0) = ℓ(0)`,
`deg B' = deg B`, the genus is invariant (`IsConstExt.genusF_eq`) and a full constant field stays full.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.RR

theorem mem_range_iff_valuation_le_one {S : Type*} [CommRing S] [IsDedekindDomain S] {K : Type*}
    [Field K] [Algebra S K] [IsFractionRing S K] (f : K) :
    f ∈ (algebraMap S K).range ↔ ∀ P : HeightOneSpectrum S, P.valuation K f ≤ 1 := by
  refine ⟨?_, HeightOneSpectrum.mem_integers_of_valuation_le_one K f⟩
  rintro ⟨r, rfl⟩ P
  exact P.valuation_le_one r

section PoleFamily

end PoleFamily

section ConstantFieldExtension

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (L : Type*) [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable (F' : Type*) [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

variable {Fq L}
variable {ι : Type*} [Fintype ι]

/-- The coordinate map `(f_j) ↦ Σ f_j c_j`. -/
noncomputable def coordMap (c : Module.Basis ι Fq L) : (ι → F) →ₗ[Fq] F' where
  toFun f := ∑ j, f j • algebraMap L F' (c j)
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.smul_sum, smul_assoc]

end ConstantFieldExtension

end RamanujanPetersson.RR


end

-- ===== S3.SB_Transport =====
section

/-!
# Transport of places along automorphisms of a function field (obligation O1)

`σ : F ≃ₐ[RatFunc Fq] F` restricts to ring automorphisms of `Rfin` and `Rinf`, hence permutes the
places (`placeMap σ`), preserving degrees and valuations: `v_{σ P} (σ f) = v_P f`. These are the
hypotheses `hτ`, `hπ` of `twisted_stepanov` (SB_Core) for `τ = σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

/-- Elements of `ℤᵐ⁰` below `1` are determined by their comparisons with `exp (-n)`. -/
theorem le_of_forall_le_exp_neg {x y : ℤᵐ⁰} (hy : y ≤ 1)
    (h : ∀ n : ℕ, y ≤ exp (-(n : ℤ)) → x ≤ exp (-(n : ℤ))) : x ≤ y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · by_contra hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx le_rfl
    obtain ⟨a, rfl⟩ : ∃ a : ℤ, x = exp a := ⟨_, (exp_log hx0).symm⟩
    have h1 := h (1 - a).toNat zero_le
    rw [exp_le_exp] at h1
    omega
  · obtain ⟨b, rfl⟩ : ∃ b : ℤ, y = exp b := ⟨_, (exp_log hy0).symm⟩
    have hl : b ≤ 0 := by rw [← exp_zero, exp_le_exp] at hy; exact hy
    have h1 := h (-b).toNat (by rw [Int.toNat_of_nonneg (by omega), neg_neg])
    rwa [Int.toNat_of_nonneg (by omega), neg_neg] at h1

section Generic

variable {S : Type*} [CommRing S] [IsDedekindDomain S]
variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]

theorem equiv_asIdeal (e : S ≃+* S) (P : HeightOneSpectrum S) :
    (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal = P.asIdeal.map e := by
  rw [← Ideal.comap_symm]; rfl

end Generic

section FF

end FF

end RamanujanPetersson.ZetaSB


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

instance smulCommClass_gal_poly : SMulCommClass (E ≃ₐ[RatFunc Fq] E) Fq[X] E where
  smul_comm g a x := by
    change g (a • x) = a • g x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) E,
      AlgEquiv.commutes]

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_GalB =====
section

/-!
# S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`

* `finrank_dvd_of_fixed` (B0): a finite field embedded in `L` with image fixed by `x ↦ x ^ (q ^ m)` has
  degree dividing `m`;
* `exists_algHom_comp_eq`, `exists_lift` (B2): `Fq`-points of `R` lift to `S` (integral, free of finite rank)
  when `m * (rank)! ∣ [L : Fq]`;
* `card_fixed_poly_ge` (B1): at least `q ^ m` points `Fq[X] → L` are fixed by `Frob^m`;
* group and constant-field facts used in the assembly.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.ZetaSB

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- (B0) A finite field embedded in `L` with image fixed by `x ↦ x ^ (q ^ m)` has degree dividing `m`. -/
theorem finrank_dvd_of_fixed {κ L : Type*} [Field κ] [Algebra Fq κ] [Finite κ] [Field L] [Algebra Fq L]
    (χ : κ →ₐ[Fq] L) (m : ℕ) (hχ : ∀ x, χ x ^ (Fintype.card Fq ^ m) = χ x) :
    finrank Fq κ ∣ m := by
  have h : ∀ x : κ, x ^ (Fintype.card Fq ^ m) = x := fun x => by
    have := hχ x
    rw [← map_pow] at this
    exact (χ : κ →+* L).injective this
  have h1 : FiniteField.frobeniusAlgHom Fq κ ^ m = 1 := by
    refine AlgHom.ext fun x => ?_
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply]
    exact h x
  rw [← FiniteField.orderOf_frobeniusAlgHom Fq κ]
  exact orderOf_dvd_of_pow_eq_one h1

/-- Abstract lifting: an embedding `κ → L` extends along `κ → κ'` when `[κ' : Fq] ∣ [L : Fq]`. -/
theorem exists_algHom_comp_eq {κ κ' L : Type*} [Field κ] [Field κ'] [Field L] [Algebra Fq κ] [Algebra Fq κ']
    [Algebra Fq L] [Finite L] [Module.Finite Fq κ'] (ι : κ →ₐ[Fq] κ') (z : κ →ₐ[Fq] L)
    (h : finrank Fq κ' ∣ finrank Fq L) : ∃ ψ : κ' →ₐ[Fq] L, ψ.comp ι = z := by
  letI : Algebra κ κ' := ι.toRingHom.toAlgebra
  letI : Algebra κ L := z.toRingHom.toAlgebra
  haveI : IsScalarTower Fq κ κ' := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  haveI : IsScalarTower Fq κ L := IsScalarTower.of_algebraMap_eq fun c => (z.commutes c).symm
  haveI : Module.Finite Fq L := Module.Finite.of_finite
  haveI : Module.Finite Fq κ := Module.Finite.of_injective (ι.toLinearMap) (ι : κ →+* κ').injective
  have h1 := Module.finrank_mul_finrank Fq κ κ'
  have h2 := Module.finrank_mul_finrank Fq κ L
  have hpos : 0 < finrank Fq κ := Module.finrank_pos
  have hd : finrank κ κ' ∣ finrank κ L := by
    rw [← h1, ← h2] at h
    exact (Nat.mul_dvd_mul_iff_left hpos).mp h
  obtain ⟨ψ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
  exact ⟨ψ.restrictScalars Fq, AlgHom.ext fun x => ψ.commutes x⟩

/-- The images of an `R`-basis of `S` span a residue field of `S` over a residue field of `R`. -/
theorem span_basis_quot_eq_top {R S k k' : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Free R S]
    [Module.Finite R S] [Field k] [CommRing k'] (π : R →+* k) (π' : S →+* k') (hπ' : Function.Surjective π')
    (ι : k →+* k') (hcomm : ∀ r, ι (π r) = π' (algebraMap R S r)) :
    letI := ι.toAlgebra
    Submodule.span k (Set.range fun i => π' (Module.Free.chooseBasis R S i)) = ⊤ := by
  letI := ι.toAlgebra
  classical
  set b := Module.Free.chooseBasis R S
  rw [eq_top_iff]
  rintro x -
  obtain ⟨s, rfl⟩ := hπ' x
  rw [← b.sum_repr s, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← hcomm]
  have := Submodule.smul_mem (Submodule.span k (Set.range fun i => π' (b i))) (π (b.repr s i))
    (Submodule.subset_span ⟨i, rfl⟩)
  rw [Algebra.smul_def] at this
  exact this

/-- (B1) At least `q ^ m` points `Fq[X] → L` are fixed by `φ = Frob^m` when `m ∣ [L : Fq]`. -/
theorem card_fixed_poly_ge (p : ℕ) [Fact p.Prime] [CharP Fq p] {L : Type*} [Field L] [Algebra Fq L] [Finite L]
    [Fintype (Fq[X] →ₐ[Fq] L)] [DecidableEq (Fq[X] →ₐ[Fq] L)] (m : ℕ) (hm : m ≠ 0)
    (hL : m ∣ finrank Fq L) (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m)) :
    Fintype.card Fq ^ m ≤ (Finset.univ.filter fun z : Fq[X] →ₐ[Fq] L => φ.comp z = z).card := by
  classical
  haveI : NeZero m := ⟨hm⟩
  let Lm := FiniteField.Extension Fq p m
  letI : Fintype Lm := Fintype.ofFinite Lm
  obtain ⟨χ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := Fq) (K := Lm) (L := L)
    (by rw [FiniteField.finrank_extension]; exact hL)
  have hcard : Fintype.card Lm = Fintype.card Fq ^ m := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  let f : Lm → (Fq[X] →ₐ[Fq] L) := fun c => Polynomial.aeval (χ c)
  calc Fintype.card Fq ^ m = (Finset.univ : Finset Lm).card := by rw [Finset.card_univ, hcard]
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn f (fun c _ => ?_) (fun c _ c' _ h => ?_)
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Polynomial.algHom_ext ?_⟩
        rw [AlgHom.comp_apply, Polynomial.aeval_X, hφ, ← map_pow, ← hcard, FiniteField.pow_card]
      · have := congrArg (fun z : Fq[X] →ₐ[Fq] L => z X) h
        simp only [f, Polynomial.aeval_X] at this
        exact (χ : Lm →+* L).injective this

/-- In a finite group, `|H| ≤ |A| · |H ∩ ker ρ|`. -/
theorem card_le_mul_card_inf_ker {G A : Type*} [Group G] [Group A] [Finite G] [Finite A] (ρ : G →* A)
    (H : Subgroup G) : Nat.card H ≤ Nat.card A * Nat.card (H ⊓ ρ.ker : Subgroup G) := by
  let ρ' := ρ.comp H.subtype
  have h1 : Nat.card ρ'.ker * Nat.card ρ'.range = Nat.card H := by
    rw [← Subgroup.index_ker]; exact Subgroup.card_mul_index _
  have h2 : Nat.card ρ'.range ≤ Nat.card A := Subgroup.card_le_card_group _
  have h3 : Nat.card ρ'.ker = Nat.card (H ⊓ ρ.ker : Subgroup G) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, Subgroup.mem_inf.mpr ⟨x.1.2, MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp x.2)⟩⟩
        invFun := fun x => ⟨⟨x.1, (Subgroup.mem_inf.mp x.2).1⟩,
          MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp (Subgroup.mem_inf.mp x.2).2)⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  rw [← h1, h3, mul_comm]
  exact Nat.mul_le_mul_right _ h2

/-- Polynomials integral over the constants are constant. -/
theorem eq_C_of_isIntegral {p : Fq[X]} (h : IsIntegral Fq p) : p = C (p.coeff 0) := by
  obtain ⟨f, hf, hfp⟩ := h
  have hcomp : f.comp p = 0 := by rw [Polynomial.comp, ← Polynomial.algebraMap_eq]; exact hfp
  have hdeg : f.natDegree * p.natDegree = 0 := by rw [← Polynomial.natDegree_comp, hcomp, natDegree_zero]
  have hf0 : f.natDegree ≠ 0 := by
    intro h0
    have h1 : f = 1 := (Polynomial.Monic.natDegree_eq_zero hf).mp h0
    rw [h1, Polynomial.one_comp] at hcomp
    exact one_ne_zero hcomp
  have h2 : p.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hdeg with h | h
    · exact absurd h hf0
    · exact h
  exact Polynomial.eq_C_of_natDegree_eq_zero h2

end Generic

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_GalC =====
section

/-!
# S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`, group `G`, `Hs = Gal(E/F)` as the fixing subgroup of `ι F`):
* `constRes : G →* Aut(k'/Fq)` (restriction to the constant field `k'` of `E`) has range of size `ℓ0 = [k' : Fq]`
  (`card_gal_eq : |G| = ℓ0 |ker|`), and `|Hs| ≤ ℓ0 |Hs ⊓ ker|`;
* the `F`-side count `Σ_{h ∈ Hs} N(h) ≤ |Hs| · N_m(F)` and the `K`-side count `|G| q ^ m ≤ Σ_{g ∈ G} N(g)`;
* `lower_bound_core`: `q ^ m ≤ N_m(F) + |G| (2 g_E + 1) q ^ (m/2)` when `q ^ m = Q0 ^ 2` is large and `E` has a
  place of degree `ℓ0`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

/-- The counting inequality behind the lower bound (pure bookkeeping). -/
theorem count_assembly {G : Type*} [Fintype G] (N : G → ℕ) (pH p0 : G → Prop) [DecidablePred pH]
    [DecidablePred p0] (ℓ0 Q c NF : ℕ) (hU : ∀ g, N g ≤ ℓ0 * (Q + c)) (h0 : ∀ g, ¬ p0 g → N g = 0)
    (hG : Fintype.card G * Q ≤ ∑ g, N g)
    (hH : ∑ g ∈ Finset.univ.filter pH, N g ≤ (Finset.univ.filter pH).card * NF)
    (hG0 : Fintype.card G = ℓ0 * (Finset.univ.filter p0).card)
    (hH0 : (Finset.univ.filter pH).card ≤ ℓ0 * (Finset.univ.filter fun g => pH g ∧ p0 g).card) :
    (Finset.univ.filter pH).card * Q ≤ (Finset.univ.filter pH).card * NF + Fintype.card G * c := by
  classical
  have hab : (Finset.univ.filter p0).card = (Finset.univ.filter fun g => pH g ∧ p0 g).card +
      (Finset.univ.filter fun g => p0 g ∧ ¬ pH g).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter p0) pH, Finset.filter_filter,
      Finset.filter_filter]
    have e : (Finset.univ.filter fun g => p0 g ∧ pH g) = Finset.univ.filter fun g => pH g ∧ p0 g :=
      Finset.filter_congr fun g _ => and_comm
    rw [e]
  have key : ∀ g, N g ≤ (if pH g then N g else 0) + (if p0 g ∧ ¬ pH g then ℓ0 * (Q + c) else 0) := by
    intro g
    by_cases h1 : pH g
    · simp [h1]
    · by_cases h2 : p0 g
      · simp [h1, h2, hU g]
      · simp [h1, h2, h0 g h2]
  have hsum : ∑ g, N g ≤ ∑ g ∈ Finset.univ.filter pH, N g +
      (Finset.univ.filter fun g => p0 g ∧ ¬ pH g).card * (ℓ0 * (Q + c)) := by
    calc ∑ g, N g ≤ ∑ g, ((if pH g then N g else 0) + (if p0 g ∧ ¬ pH g then ℓ0 * (Q + c) else 0)) :=
          Finset.sum_le_sum fun g _ => key g
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [hG0, hab] at hG ⊢
  generalize (Finset.univ.filter pH).card = H at *
  generalize (Finset.univ.filter fun g => pH g ∧ p0 g).card = b at *
  generalize (Finset.univ.filter fun g => p0 g ∧ ¬ pH g).card = a at *
  generalize (∑ g ∈ Finset.univ.filter pH, N g) = SH at *
  generalize (∑ g, N g) = S at *
  nlinarith [Nat.mul_le_mul_right Q hH0, Nat.zero_le (ℓ0 * b * c)]

section FF

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_ClosA =====
section

/-!
# S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension

`K = RatFunc Fq`. `GalE0 Fq F` is the splitting field of the minimal polynomial of a primitive element of `F / K`;
`GalE Fq F n` is the splitting field over `GalE0` of `X ^ (q ^ (n+1)) - X`. Both carry the function-field instance
list; `GalE Fq F n` is Galois over `K` and `closureEmb Fq F n : F →ₐ[K] GalE Fq F n`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

/-- Towers compose: `A → B → C` and `A, B → C → D` give `A → B → D`. -/
theorem isScalarTower_of_towers (A B C D : Type*) [CommSemiring A] [CommSemiring B] [CommSemiring C]
    [Semiring D] [Algebra A B] [Algebra A C] [Algebra B C] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower A C D] [IsScalarTower B C D] [IsScalarTower A B C] : IsScalarTower A B D :=
  IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq A C D, IsScalarTower.algebraMap_eq B C D,
      IsScalarTower.algebraMap_eq A B C, RingHom.comp_assoc])

section Closure

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- A primitive-element power basis of `F / K`. -/
noncomputable abbrev primPB : PowerBasis (RatFunc Fq) F :=
  Field.powerBasisOfFiniteOfSeparable (RatFunc Fq) F

end Closure

end RamanujanPetersson.ZetaSB


end

-- ===== S3.Zeta_A =====
section

/-!
# S3-ZetaSB, O5 part A: effective divisors and the Newton identity

`A_n` = number of effective divisors of degree `n` (finite: they are supported on the places of degree `≤ n`).
Newton identity (the coefficientwise form of `t Z'(t) = Z(t) · Σ_m N_m t^m`):
`n A_n = Σ_{m=1}^n N_m A_{n-m}`, proved by the bijection `D ↦ D - k P` (no infinite products).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.ZetaSB

open Places

section Eff

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

theorem sum_reindex_mul (n d : ℕ) (hd : 0 < d) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (if k * d ≤ n then f (k * d) else 0) =
      ∑ m ∈ Finset.Icc 1 n, (if d ∣ m then f m else 0) := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have himg : (Finset.Icc 1 n).filter (fun m => d ∣ m) =
      ((Finset.Icc 1 n).filter fun k => k * d ≤ n).image (· * d) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, c, rfl⟩
      have hc : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; omega
        · exact h
      exact ⟨c, ⟨⟨hc, le_trans (Nat.le_mul_of_pos_left c hd) h2⟩, by rw [mul_comm]; exact h2⟩,
        mul_comm c d⟩
    · rintro ⟨k, ⟨⟨h1, _⟩, h3⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), h3⟩, Dvd.intro_left k rfl⟩
  rw [himg, Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hd h]

end Eff

end RamanujanPetersson.ZetaSB


end

-- ===== S3.Zeta_C =====
section

/-!
# S3-ZetaSB, O5 part C: the power-series argument

* `powerSum_of_newton` (abstract): a sequence `a` with `a 0 = 1`, the Newton identity
  `(k + 1) a_{k+1} = Σ_{j=0}^{k} b_{j+1} a_{k-j}` and the recurrence `a_{k+2} + Q a_k = (1 + Q) a_{k+1}` for
  `k + 2 ≥ K` has `b_k = 1 + Q^k - Σ_i c_i^k` (`k ≥ 1`) for a multiset `c ⊆ ℂ` with at most `K - 1` elements.
  Proof: `P := (1 - X)(1 - Q X) Σ a_k X^k` is a polynomial of degree `< K` with `P(0) = 1`, so
  `P = Π (1 - c_i X)` over `ℂ`; compare the logarithmic derivatives `P' = P · G` (no logarithms, no inverses).
* `numPoints_powerSum`: for a function field with full constant field, with `δ = delta Fq F`,
  `N_{δk} = δ (1 + q^{δk} - Σ_i c_i^k)` for all `k ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.ZetaSB

section PS

open PowerSeries

/-- The power series `Σ_{i ≥ 0} (Σ_j c_j^{i+1}) X^i`. -/
noncomputable def psumSeries (c : Multiset ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun i => (c.map (· ^ (i + 1))).sum

theorem coeff_succ_one_sub_mul (r : ℂ) (f : PowerSeries ℂ) (n : ℕ) :
    coeff (n + 1) ((1 - C r * X) * f) = coeff (n + 1) f - r * coeff n f := by
  rw [show (1 - C r * X) * f = f - C r * (X * f) by ring, map_sub, coeff_C_mul, coeff_succ_X_mul]

theorem coeff_zero_one_sub_mul (r : ℂ) (f : PowerSeries ℂ) :
    coeff 0 ((1 - C r * X) * f) = coeff 0 f := by
  rw [show (1 - C r * X) * f = f - C r * (X * f) by ring, map_sub, coeff_C_mul, coeff_zero_X_mul, mul_zero,
    sub_zero]

theorem deriv_one_sub (r : ℂ) : derivative ℂ (1 - C r * X) = -C r := by
  rw [map_sub, Derivation.leibniz, derivative_X, derivative_C, Derivation.map_one_eq_zero, smul_zero, add_zero,
    smul_eq_mul, mul_one, zero_sub]

theorem coe_prod_one_sub (c : Multiset ℂ) :
    (((c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod : Polynomial ℂ) : PowerSeries ℂ) =
      (c.map fun r => 1 - C r * X).prod := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons r c ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, ih, Multiset.map_cons, Multiset.prod_cons]
    congr 1
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_one, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      Polynomial.coe_X]

/-- Over `ℂ`, a polynomial with constant coefficient `1` is `Π (1 - c_i X)`. -/
theorem exists_factor (p : Polynomial ℂ) (hp : p.coeff 0 = 1) :
    ∃ c : Multiset ℂ, Multiset.card c = p.natDegree ∧
      p = (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod := by
  have hroots : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hne : p ≠ 0 := by
    rintro rfl
    simp at hp
  have h0 : ∀ r ∈ p.roots, r ≠ 0 := by
    intro r hr h
    subst h
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hp] at hr
    exact one_ne_zero hr
  refine ⟨p.roots.map (·⁻¹), by rw [Multiset.card_map, hroots], ?_⟩
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hX : ∀ r ∈ p.roots, (Polynomial.X - Polynomial.C r) =
      Polynomial.C (-r) * (1 - Polynomial.C r⁻¹ * Polynomial.X) := by
    intro r hr
    rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ (h0 r hr)]
    simp only [Polynomial.C_neg, Polynomial.C_1]
    ring
  rw [Multiset.map_congr rfl hX, Multiset.prod_map_mul] at hfac
  have hC : (p.roots.map fun r => Polynomial.C (-r)).prod = Polynomial.C (p.roots.map fun r => -r).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [hC] at hfac
  set R := (p.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod with hRdef
  have hR0 : R.coeff 0 = 1 := by
    rw [hRdef, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have hlc : p.leadingCoeff * (p.roots.map fun r => -r).prod = 1 := by
    have h := congrArg (fun q : Polynomial ℂ => q.coeff 0) hfac
    simp only [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, hR0, hp, mul_one] at h
    exact h
  rw [Multiset.map_map]
  calc p = Polynomial.C p.leadingCoeff * (Polynomial.C (p.roots.map fun r => -r).prod * R) := hfac.symm
    _ = R := by rw [← mul_assoc, ← Polynomial.C_mul, hlc, Polynomial.C_1, one_mul]
    _ = _ := by rw [hRdef]; rfl

end PS

section Concrete

open Polynomial Places RR

end Concrete

end RamanujanPetersson.ZetaSB


end

-- ===== S3.ExpSum =====
section

/-!
# Exponential polynomials: uniqueness, growth and sign lemmas

Unit S3-ExpSum of the Ramanujan-Petersson project. Import Mathlib only.

For `s : Finset ℂ` and `c : ℂ → ℂ` the exponential polynomial is `m ↦ ∑ z ∈ s, c z * z ^ m`.

* (a) `expSum_coeff_eq_zero` (the exact statement of S4_DESIGN.md §6 (III)),
  `expSum_coeff_eq_zero_of_ne_zero` (0 allowed in `s`), arithmetic-progression form
  `expSum_ap_coeff_eq_zero` (grouped coefficients).
* (b) `norm_le_of_expSum_isBigO`, its converse `expSum_comp_isBigO`, the iff `expSum_isBigO_iff`,
  arithmetic-progression form `norm_le_of_expSum_isBigO_ap` (grouped coefficients; the ungrouped
  single-residue form is false, see `sanity_ap_cancel`).
* (c) multisets: `powerSum_eq_sum_count`, `count_eq_of_powerSum_eq`, `multiset_eq_of_powerSum_eq`,
  signed integer form `count_sub_eq_of_trace_identity` (`n(λ) - e(λ) = h1(λ) - h2(λ)`).
* (d) sign forms: `coeff_eq_zero_of_nonneg(_ap)`, `sign_form(_ap)`, `sign_form_int`,
  `multiset_norm_le_of_powerSum_isBigO(_ap)`, and the N4 matching conclusion
  `multiset_norm_le_of_trace_identity(_ap)` (S4_DESIGN.md §6 (IV), both k ≥ 3 and k = 2).

Method: the isolation polynomial `∏_{w ∈ s, w ≠ z₀} (X - w)` (the Vandermonde argument in
polynomial form) turns a finite combination of shifts of the sequence into `c z₀ P(z₀) z₀ ^ m`.
-/

set_option autoImplicit false

open Filter Asymptotics Polynomial

namespace RamanujanPetersson.ExpSum

/-! ### The isolation polynomial -/

/-- `isoPoly s z₀ = ∏_{w ∈ s, w ≠ z₀} (X - w)`. -/
noncomputable def isoPoly (s : Finset ℂ) (z₀ : ℂ) : ℂ[X] :=
  ∏ w ∈ s.erase z₀, (X - C w)

/-- Evaluating a polynomial against an exponential polynomial is a finite combination of shifts. -/
theorem sum_mul_eval_mul_pow (s : Finset ℂ) (c : ℂ → ℂ) (P : ℂ[X]) (m : ℕ) :
    ∑ z ∈ s, c z * P.eval z * z ^ m =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ∑ z ∈ s, c z * z ^ (m + k) := by
  simp_rw [eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
  ring

/-! ### (a) Vanishing -/

/-- Regrouping an exponential polynomial along the progression `d * N + r` by the fibres of
`z ↦ z ^ d`. -/
theorem expSum_ap_eq (s : Finset ℂ) (c : ℂ → ℂ) (d r N : ℕ) :
    ∑ z ∈ s, c z * z ^ (d * N + r) =
      ∑ v ∈ s.image (· ^ d), (∑ w ∈ s with w ^ d = v, c w * w ^ r) * v ^ N := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image (· ^ d)) (g := fun z : ℂ => z ^ d)
    (fun z hz => Finset.mem_image_of_mem _ hz) (fun z => c z * z ^ (d * N + r))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← (Finset.mem_filter.1 hw).2, pow_add, pow_mul]
  ring

/-! ### (b) Growth -/

theorem norm_le_of_pow_isBigO {z : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h : (fun m : ℕ => z ^ m) =O[atTop] (fun m : ℕ => R ^ m)) : ‖z‖ ≤ R := by
  by_contra hlt
  rw [not_le] at hlt
  have hz : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlt
    exact absurd hR (not_le.2 hlt)
  have h1 : (fun m : ℕ => R ^ m) =o[atTop] (fun m : ℕ => ‖z‖ ^ m) :=
    isLittleO_pow_pow_of_lt_left hR hlt
  have h2 : (fun m : ℕ => ‖z‖ ^ m) =O[atTop] (fun m : ℕ => z ^ m) := by
    simpa only [norm_pow] using (isBigO_refl (fun m : ℕ => z ^ m) atTop).norm_left
  have h3 : (fun m : ℕ => z ^ m) =o[atTop] (fun m : ℕ => z ^ m) :=
    h.trans_isLittleO (h1.trans_isBigO h2)
  exact isLittleO_irrefl (Eventually.of_forall fun m => pow_ne_zero m hz).frequently h3

/-! ### (d) Sign forms -/

/-! ### (c) Multisets and integer multiplicities -/

theorem powerSum_eq_sum_count (A : Multiset ℂ) (m : ℕ) :
    (A.map (· ^ m)).sum = ∑ z ∈ A.toFinset, (A.count z : ℂ) * z ^ m := by
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]

/-- Extending `∑ z ∈ s, e z * z ^ m` to a superset `T` by zero coefficients. -/
theorem sum_eq_sum_ite_of_subset (s T : Finset ℂ) (hsT : s ⊆ T) (e : ℂ → ℤ) (m : ℕ) :
    ∑ z ∈ s, (e z : ℂ) * z ^ m = ∑ z ∈ T, ((if z ∈ s then e z else 0 : ℤ) : ℂ) * z ^ m := by
  rw [← Finset.sum_subset hsT fun z _ hz => by simp [hz]]
  exact Finset.sum_congr rfl fun z hz => by simp [hz]

/-! ### Sanity checks -/

end RamanujanPetersson.ExpSum


end

-- ===== S4.Def_RP_PicDescent_A =====
section

/-!
# S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`

* `Pic Fq F := Divisor Fq F ⧸ princ Fq F`, `degPic`, `Pic0 Fq F := ker degPic`.
* `exists_deg_one` (**F. K. Schmidt**, from S3-ZetaSB's `delta_eq_one`): with full constant field there is a
  divisor of degree `1`.
* `finite_Pic0`, `card_Pic0_eq_hcl`: `Pic⁰` is finite and its order is the number of classes of any degree
  `N ≥ 2g - 1`; `card_Pic0_mul`: `A_N (q - 1) = h (q ^ (N + 1 - g) - 1)` with `h = #Pic⁰`.
* `prod_eq_of_newton` (abstract power-series lemma) and **`classNumber_eq_prod`**: for EVERY multiset `c ⊆ ℂ` with
  `N_m = 1 + q^m - Σ_i c_i^m` for all `m ≥ 1`, `#Pic⁰(F) = Π_i (1 - c_i)`, i.e. `h = L(1)`.
* `classNumber_zeta`: the same together with S3-ZetaSB's `zeta_shape` (`#c ≤ 2g`, `‖c_i‖ ≤ √q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places RR ZetaSB

section PS

open PowerSeries

/-- Uniqueness for the linear differential equation `W' = W · H` over `ℂ`. -/
theorem eq_of_derivative_eq_mul (W1 W2 H : PowerSeries ℂ) (h1 : derivative ℂ W1 = W1 * H)
    (h2 : derivative ℂ W2 = W2 * H) (h0 : coeff 0 W1 = coeff 0 W2) : W1 = W2 := by
  obtain ⟨D, hD⟩ : ∃ D : PowerSeries ℂ, D = W1 - W2 := ⟨_, rfl⟩
  have hDd : derivative ℂ D = D * H := by
    rw [hD, map_sub, h1, h2]
    ring
  have hc : ∀ n, coeff n D = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [hD, map_sub, h0, sub_self]
      · have h := congrArg (coeff n) hDd
        rw [coeff_derivative, coeff_mul, Finset.sum_eq_zero (fun p hp => by
          rw [ih p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega), zero_mul])] at h
        have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        exact (mul_eq_zero.mp h).resolve_right hn
  have : D = 0 := PowerSeries.ext fun n => by rw [hc n, map_zero]
  rw [hD] at this
  exact sub_eq_zero.mp this

theorem natDegree_prod_one_sub_le (c : Multiset ℂ) :
    (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod.natDegree ≤ Multiset.card c := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons r c ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : (1 - Polynomial.C r * Polynomial.X).natDegree ≤ 1 := by compute_degree
    omega

end PS

section Pic

end Pic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_B1 =====
section

/-!
# S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`

`L / Fq` a finite field extension with an `Fq`-basis `c`.
* `polyCoord c P j ∈ Fq[X]`: the coordinate polynomials of `P ∈ L[X]`, `Σ_j P_j c_j = P`, `deg P_j ≤ deg P`.
* `exists_map_dvd`: every nonzero `q ∈ L[X]` divides a nonzero `d ∈ Fq[X]` (`L[X]` is integral over `Fq[X]`).
* `ratMap : Fq(x) →+* L(x)`, `ratMap_mem_Oinf` (it maps `O_∞(Fq)` into `O_∞(L)`).
* `exists_Oinf_coord`: every `a ∈ O_∞(L)` is `Σ_j g_j c_j` with `g_j ∈ O_∞(Fq)`, i.e. `O_∞(L) = L ⊗ O_∞(Fq)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places Polynomial

section Coord

theorem alg_ne_zero {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0) :
    algebraMap K[X] (RatFunc K) p ≠ 0 := by
  rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {ι : Type*} [Fintype ι]

/-- The `j`-th coordinate polynomial of `P ∈ L[X]` for an `Fq`-basis `c` of `L`. -/
noncomputable def polyCoord (c : Module.Basis ι Fq L) (P : L[X]) (j : ι) : Fq[X] :=
  P.sum fun i a => monomial i (c.repr a j)

/-- Every nonzero `q ∈ L[X]` divides some nonzero `d ∈ Fq[X]`. -/
theorem exists_map_dvd {q : L[X]} (hq : q ≠ 0) :
    ∃ d : Fq[X], d ≠ 0 ∧ q ∣ d.map (algebraMap Fq L) := by
  let _ : Algebra Fq[X] L[X] := Polynomial.algebra Fq L
  have : Module.Finite Fq L := Module.Finite.of_finite
  have hint : IsIntegral Fq[X] q :=
    Polynomial.isIntegral_iff_isIntegral_coeff.mpr fun n => Algebra.IsIntegral.isIntegral _
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.comap_ne_bot_of_integral_mem hq (Ideal.mem_span_singleton_self q) hint)
  exact ⟨d, hd0, Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hd)⟩

variable (Fq L) in
/-- The ring map `Fq(x) → L(x)`. -/
noncomputable def ratMap : RatFunc Fq →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap Fq L))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap Fq L).injective))

end Coord

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_B2 =====
section

/-!
# S4-PicDescent, part B2: a generic constant field extension in coordinates

Setting of `RR.IsConstExt`: `F / Fq` a function field with full constant field (`constField Fq F = ⊥`),
`L / Fq` a finite extension with a power basis `pb`, and `F' / L` a function field with compatible maps
`F → F'`, `L → F'`, the same separating element (`hx`) and `[F' : F] = [L : Fq]` (`hdim`).
* `compat_poly`, `compat_rat`: the maps `Fq[x] → L[x] → F'` and `Fq(x) → L(x) → F'` factor through `F`.
* `natDegree_minpoly`: the image `α'` of `pb.gen` keeps its degree over `F` (coefficients of a factor of
  `μ` are algebraic over `Fq`, hence constants).
* `basisF`: the images of `pb.basis` form an `F`-basis of `F'`; `trace_algebraMap_L`:
  `Tr_{F'/F} (a) = Tr_{L/Fq} (a)` for `a ∈ L`.
* `coord_eq_trace`: coordinates are traces against the trace-dual basis `dualB pb`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places Polynomial RR

section Compat

end Compat

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

variable (pb : PowerBasis Fq L)

/-- The trace-dual basis of `pb.basis`. -/
noncomputable def dualB : Module.Basis (Fin pb.dim) Fq L :=
  haveI := pb.finite
  (Algebra.traceForm Fq L).dualBasis (traceForm_nondegenerate Fq L) pb.basis

end Generic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_B3 =====
section

/-!
# S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`

In the setting of part B2 (`hk : constField Fq F = ⊥`, `hdim : [F' : F] = [L : Fq]`, same `x`):
* `isIntegral_Rfin_poly`, `isIntegral_Rinf_Oinf`: `L[x]` and `O_∞(L)` are integral over the rings `Rfin`,
  `Rinf` of `F` inside `F'`;
* `fin_iff`, `inf_iff`: an element `Σ f_j c_j` is integral over `L[x]` (resp. `O_∞(L)`) iff every `f_j` is
  integral over `Fq[x]` (resp. `O_∞(Fq)`) (trace-dual coordinates, `Algebra.isIntegral_trace`);
* `isConstExt`: hence `RR.IsConstExt Fq F L F' pb.basis`; `genusF_eq`, `constField_eq_bot`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places Polynomial RR

/-- Integrality over `R` through an intermediate ring `A` whose image is integral over `R`. -/
theorem isIntegral_of_forall_algebraMap {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R B] [Algebra A B] (h : ∀ a : A, IsIntegral R (algebraMap A B a)) {z : B}
    (hz : IsIntegral A z) : IsIntegral R z := by
  let φ : A →+* integralClosure R B := (algebraMap A B).codRestrict (integralClosure R B) h
  have h1 : IsIntegral (integralClosure R B) (RingHom.id B z) :=
    hz.map_of_comp_eq φ (RingHom.id B) (RingHom.ext fun _ => rfl)
  exact isIntegral_trans z h1

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

/-- Elements of `L` are integral over any subring `R` of `F` containing `Fq`. -/
theorem isIntegral_L {R : Type*} [CommRing R] [Algebra R F] [Algebra R F'] [IsScalarTower R F F']
    (φ : Fq →+* R) (hφ : ∀ r, algebraMap R F (φ r) = algebraMap Fq F r) (a : L) :
    IsIntegral R (algebraMap L F' a) := by
  refine (Algebra.IsIntegral.isIntegral (R := Fq) a).map_of_comp_eq φ (algebraMap L F')
    (RingHom.ext fun r => ?_)
  simp only [RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply R F F', hφ, ← IsScalarTower.algebraMap_apply Fq F F',
    ← IsScalarTower.algebraMap_apply Fq L F']

end Generic

end RamanujanPetersson.PicDescent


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

/-- The `n`-th power of the arithmetic (`q`-power) Frobenius of `Ω` over `Fq`. -/
noncomputable def frobPow (n : ℕ) : Ω →ₐ[Fq] Ω := FiniteField.frobeniusAlgHom Fq Ω ^ n

/-- `X ^ q ^ n - X`. -/
noncomputable def galPoly (n : ℕ) : Fq[X] := X ^ Fintype.card Fq ^ n - X

end Frob

section Ext

section FF

end FF

end Ext

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_C1 =====
section

/-!
# S4-PicDescent, part C1: the rings of a constant field extension are tensor products

For a constant field extension `F' / L` of `F / Fq` in the coordinates of `RR.IsConstExt`, the rings
of places are `Rfin L F' ≃ L ⊗[Fq] Rfin Fq F` and `Rinf L F' ≃ L ⊗[Fq] Rinf Fq F` (`tensorEquiv`, one
generic statement for both rings). Hence `B_1(F') = N_m(F)` with `m = [L : Fq]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial TensorProduct

namespace RamanujanPetersson.PicDescent

open Polynomial

section TensorIso

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']

variable (Fq L F F' A) in
/-- `l ⊗ a ↦ l a`, from `L ⊗[Fq] A` to `F'`. -/
noncomputable def tensorMap : L ⊗[Fq] A →ₐ[L] F' :=
  Algebra.TensorProduct.lift (Algebra.ofId L F')
    ((IsScalarTower.toAlgHom Fq F F').comp (IsScalarTower.toAlgHom Fq A F))
    (fun _ _ => Commute.all _ _)

theorem exists_sum_tmul (c : Module.Basis ι Fq L) (t : L ⊗[Fq] A) :
    ∃ a : ι → A, t = ∑ j, c j ⊗ₜ a j := by
  obtain ⟨b, rfl⟩ := TensorProduct.eq_repr_basis_left c t
  exact ⟨b, Finsupp.sum_fintype _ _ (fun _ => TensorProduct.tmul_zero _ _)⟩

end TensorIso

section Instances

end Instances

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D1 =====
section

/-!
# S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension

Generic setting of C1 (`F'` with an `F`-basis `c'_j = algebraMap L F' (c j)`, `c` an `Fq`-basis of `L`).
* `fieldEquiv : L ⊗[Fq] F ≃ₐ[L] F'`; `gal τ : F' ≃ₐ[F] F'` acts by `τ ⊗ id`; `galHom` is an injective group hom;
  `gal_algebraMap_L : gal τ l' = (τ l)'`.
* `mem_range_of_forall_gal`: the fixed field of all `gal τ` is `F` (Artin, `[F' : F] = [L : Fq] = #Gal(L/Fq)`).
* On a ring `A' ≃ L ⊗ A` (C1 `tensorEquiv`): `galA' τ` with `algebraMap_galA'`, `galA'Hom`, `toA' : A → A'`,
  `exists_toA'_eq` (fixed elements of `A'` come from `A`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

namespace RamanujanPetersson.PicDescent

section Galois

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))

theorem hcF (f : ι → F) : (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap F' F').range ↔
    ∀ j, f j ∈ (algebraMap F F).range :=
  ⟨fun _ j => ⟨f j, rfl⟩, fun _ => ⟨_, rfl⟩⟩

include hli hsp in
theorem finrank_F' : Module.finrank F F' = Module.finrank Fq L := by
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Module.finrank_eq_card_basis c]

/-- `f' = Σ_j (d_j f) • c'_j` where `1 = Σ d_j c_j`. -/
theorem algebraMap_F_eq_sum (f : F) :
    algebraMap F F' f = ∑ j, (algebraMap Fq F (c.repr 1 j) * f) • algebraMap L F' (c j) := by
  conv_lhs => rw [← mul_one (algebraMap F F' f), ← map_one (algebraMap L F'), ← c.sum_repr 1]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def (c.repr 1 j) (c j), Algebra.smul_def (algebraMap Fq F (c.repr 1 j) * f)]
  simp only [map_mul, ← IsScalarTower.algebraMap_apply]
  ring

section Rings

end Rings

end Galois

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D2 =====
section

/-!
# S4-PicDescent, part D2: unramified Dedekind extensions, generic

* `A → B` Dedekind, finite, torsion free, formally unramified (`B ≅ A ⊗ L` for a separable `L`):
  every place `w` of `B` has ramification index `1` over `w.under A`, so
  `valuation_under : (w.under A).valuation K x = w.valuation L x'` (orders agree);
  the fibre over `v` is finite and nonempty, `Σ_{w | v} f(w|v) = [B : A]`, `#(A/v)^f = #(B/w)`.
* `pullH σ w = σ⁻¹(w)` for a ring automorphism `σ` of `B`: `valuation_pullH`
  (`(σ⁻¹ w).valuation x = w.valuation (σ x)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section Unram

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B] [Algebra.IsIntegral A B]

theorem ramificationIdx'_under [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B]
    (w : HeightOneSpectrum B) : (w.under A).asIdeal.ramificationIdx' w.asIdeal = 1 := by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (w.under A).asIdeal w.asIdeal (w.under A).ne_bot]
  exact Ideal.ramificationIdx_eq_one w.asIdeal A

theorem finite_under (v : HeightOneSpectrum A) : {w : HeightOneSpectrum B | w.under A = v}.Finite := by
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal B).preimage
    (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ h => HeightOneSpectrum.ext h).subset ?_
  intro w hw
  refine ⟨w.isPrime, ⟨?_⟩⟩
  have hw' : w.under A = v := hw
  rw [← hw']
  rfl

theorem exists_under_eq (v : HeightOneSpectrum A) : ∃ w : HeightOneSpectrum B, w.under A = v := by
  obtain ⟨Q, -, hQ, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) v.asIdeal ⊥ (by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1
      (Module.isTorsionFree_iff_algebraMap_injective.1 inferInstance)]
    exact bot_le)
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQv, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1
      (Module.isTorsionFree_iff_algebraMap_injective.1 inferInstance)]
  exact ⟨⟨Q, hQ, hQ0⟩, HeightOneSpectrum.ext hQv⟩

/-- `#(A / v)^f = #(B / w)`. -/
theorem card_quot_pow [Module.Finite A B] (w : HeightOneSpectrum B) :
    Nat.card (A ⧸ (w.under A).asIdeal) ^ w.asIdeal.inertiaDeg A = Nat.card (B ⧸ w.asIdeal) := by
  have h := Ideal.cardQuot_pow_inertiaDeg (w.under A).asIdeal w.asIdeal
  rwa [Submodule.cardQuot_apply, Submodule.cardQuot_apply] at h

end Unram

section Equiv

end Equiv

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

theorem algebraMap_integralClosure_injective (L : IntermediateField K (AlgebraicClosure K)) :
    Function.Injective (algebraMap A (integralClosure A L)) := by
  intro a b h
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  exact hinj (by simpa using congrArg Subtype.val h)

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_Fix =====
section

/-!
# S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels

`pi1geo A K q` (automorphisms of `K_U` fixing every constant) has fixed field `⋃_k K(𝔽_{p^k}) ∩ K_U`
(infinite Galois correspondence on `K_U / K`):

* `fixed_iff_mem_constLevel`: `x ∈ K_U` is fixed by `π₁^geo` iff `x ∈ constLevel K p k` for some `k > 0`;
* `mem_rad_pi1geo_iff`: `α ∈ rad π₁^geo N` iff `α ^ N` lies in some constant level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh Polynomial

noncomputable section

/-- `y ^ b ^ n = y` implies `y ^ b ^ (n * j) = y`. -/
theorem pow_pow_mul_eq {L : Type*} [Monoid L] {y : L} {b n : ℕ} (h : y ^ b ^ n = y) (j : ℕ) :
    y ^ b ^ (n * j) = y := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

/-- Generic: an automorphism fixing a set fixes the field it generates. -/
theorem mem_fixingSubgroup_adjoin' {K E : Type*} [Field K] [Field E] [Algebra K E] {S : Set E}
    {σ : E ≃ₐ[K] E} (h : ∀ x ∈ S, σ x = x) : σ ∈ (IntermediateField.adjoin K S).fixingSubgroup := by
  have hle : IntermediateField.adjoin K S ≤
      IntermediateField.fixedField (_root_.fixingSubgroup (E ≃ₐ[K] E) S) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (_root_.mem_fixingSubgroup_iff _).1 hf x hx
  exact (IntermediateField.le_iff_le _ _).1 hle ((_root_.mem_fixingSubgroup_iff _).2 h)

section Fix

end Fix

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_PicDescent_D3 =====
section

/-!
# S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`

Setting of D1 section `Rings` plus an algebra `A → A'` compatible with `F → F'`.
* `algebraMap_A_A'`: `algebraMap A A' = toA'`; `eAB : A ⊗[Fq] L ≃ₐ[A] A'`.
* `moduleFree`, `moduleFinite`, `finrank_A_A'` (`= [L : Fq]`), `formallyUnramified`, `isTorsionFree`.
* `galAct`: `Gal(L/Fq)` acts on `A'` by `galA'`; `smulCommClass`, `isInvariant` (fixed ring `A`),
  `exists_pullH_of_under_eq`: `Gal(L/Fq)` is transitive on the places of `A'` over a place of `A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct Pointwise
open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section Pair

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L] {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F'] {ι : Type*} [Fintype ι] {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F] {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F'] (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F')) [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']

include hA hA' in
theorem algebraMap_A_A'_injective : Function.Injective (algebraMap A A') := by
  intro a b h
  apply hA
  apply (algebraMap F F').injective
  rw [← IsScalarTower.algebraMap_apply A F F', ← IsScalarTower.algebraMap_apply A F F',
    IsScalarTower.algebraMap_apply A A' F', IsScalarTower.algebraMap_apply A A' F' b, h]

theorem finite_gal [Finite L] : Finite (L ≃ₐ[Fq] L) :=
  Finite.of_injective (fun τ : L ≃ₐ[Fq] L => (τ : L → L)) DFunLike.coe_injective

end Pair

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_Inf =====
section

/-!
# S4-Kummer K5c: Kummer classes at the boundary (generic core)

`R0` is a chart of the boundary (for curves `R0 = Rinf`), `proChart A K R0` its integral closure in `K_U`.
* `mem_curveH1par_iff` (a): with trivial `ZMod N` coefficients, `kclass α ∈ H¹_par` iff `α` is fixed by the geometric
  boundary inertia `I_s ∩ π₁^geo`.
* `fixed_of_bdry_inertia` (b-core): an inertia element of the pro-chart fixing a finite level `M` fixes every `N`-th
  root of `a ∈ M` with `I^N (a) = 1` over `R0` (restriction to a finite level + `fixed_of_inertia`).
* `inertia_le_pi1geo`: boundary inertia fixes the constants (it lies in `π₁^geo`).
* `BdryLift` (explicit TRUE hypothesis: inertia groups surject under restriction) and `mem_maxUnram_of_fixed`
  (c-core): an element of `K_U` fixed by all boundary inertia lies in the maximal extension unramified over `R0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

/-! ## (a) Parabolic Kummer classes -/

section Par

end Par

/-! ## Restriction of pro-chart inertia to finite levels -/

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] (R0 : Type) [CommRing R0] [Algebra R0 K]

variable {R0}

theorem exists_restrict {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    (g : Pi1 A K) : ∃ τ : L ≃ₐ[K] L, ∀ y : L, ((τ y : L) : AlgebraicClosure K) =
      ((g (IntermediateField.inclusion hLU y) : maxUnram A K) : AlgebraicClosure K) := by
  letI : Algebra L (maxUnram A K) := (IntermediateField.inclusion hLU).toAlgebra
  haveI : IsScalarTower K L (maxUnram A K) := IsScalarTower.of_algHom (IntermediateField.inclusion hLU)
  exact ⟨g.restrictNormal L, fun y => congrArg Subtype.val (AlgEquiv.restrictNormal_commutes g L y)⟩

/-- The inertia group of the zero ideal is trivial (the integral closure generates `E`). -/
theorem eq_one_of_mem_inertia_bot {E : IntermediateField K (AlgebraicClosure K)}
    [IsFractionRing (integralClosure R0 E) E] {τ : E ≃ₐ[K] E}
    (hτ : τ ∈ (⊥ : Ideal (integralClosure R0 E)).inertia (E ≃ₐ[K] E)) : τ = 1 := by
  have hfix : ∀ y : integralClosure R0 E, τ (y : E) = y := fun y => by
    have h' : τ • y - y ∈ (⊥ : Ideal (integralClosure R0 E)) := AddSubgroup.mem_inertia.1 hτ y
    rw [Ideal.mem_bot] at h'
    exact congrArg Subtype.val (sub_eq_zero.1 h')
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨y, d, -, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure R0 E) x
  rw [AlgEquiv.one_apply, map_div₀]
  exact congrArg₂ (· / ·) (hfix y) (hfix d)

end Chart

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CP4a_Res =====
section

/-!
# S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants

For a nonzero prime `Q` of the pro-chart `B = proChart A K R0` with finite residue ring `R0 ⧸ (Q ∩ R0)` of order a
power of `q = p^e`, and assuming `K_U` contains primitive `(q^a - 1)`-th roots of unity for every `a ≥ 1`:

* `constSub`: the constants of `K_U` that lie in `B` form a subring;
* `const_eq_of_sub_mem`: two constants congruent mod a proper ideal are equal;
* `exists_const_sub_mem`: every element of `B` is congruent mod `Q` to a constant;
* `resEquiv`: so `constSub ≃+* B ⧸ Q`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

theorem isConst_pow_mul {L : Type} [Monoid L] {x : L} {Q n : ℕ} (h : x ^ Q ^ n = x) (k : ℕ) :
    x ^ Q ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

section Field

end Field

section Res

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  (p e : ℕ) [hp : Fact p.Prime] [CharP K p]

theorem charP_maxUnram : CharP (maxUnram A K) p :=
  charP_of_injective_algebraMap (algebraMap K (maxUnram A K)).injective p

variable {A K R0 p e}

/-- In a field integral over a finite field of order `Q ^ d` (`d ≠ 0`), every element satisfies `y ^ Q ^ a = y`
for some `a ≥ 1`. -/
theorem exists_pow_eq_self_of_integral {k L : Type} [Field k] [Field L] [Algebra k L] [Finite k]
    [Algebra.IsIntegral k L] {Q d : ℕ} (hcard : Nat.card k = Q ^ d) (hd0 : d ≠ 0) (y : L) :
    ∃ a, 0 < a ∧ y ^ Q ^ a = y := by
  classical
  let E := IntermediateField.adjoin k {y}
  haveI : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  haveI : Finite E := Module.finite_of_finite k
  letI : Fintype E := Fintype.ofFinite E
  letI : Fintype k := Fintype.ofFinite k
  have hcE : Fintype.card E = Q ^ (d * Module.finrank k E) := by
    rw [Module.card_eq_pow_finrank (K := k) (V := E), ← Nat.card_eq_fintype_card, hcard, pow_mul]
  have hr : 0 < Module.finrank k E := Module.finrank_pos
  refine ⟨d * Module.finrank k E, Nat.mul_pos (Nat.pos_of_ne_zero hd0) hr, ?_⟩
  have hpow := FiniteField.pow_card (⟨y, IntermediateField.mem_adjoin_simple_self k y⟩ : E)
  rw [hcE] at hpow
  exact congrArg Subtype.val hpow

end Res

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Trans =====
section

/-!
# S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues

* `isInvariant_proChart`: `(proChart A K R0)^{π₁(U)} = R0` (`R0` integrally closed with fraction field `K`).
* `exists_smul_of_under_eq'`: `π₁(U)` is transitive on the primes of the pro-chart over a prime of `R0` (profinite).
* `exists_stab_of_algEquiv`: the stabilizer of `Q` surjects onto `Aut((B ⧸ Q)/(R0 ⧸ Q ∩ R0))`.
* `exists_pi1geo_smul`: two primes `Q, Q'` (finite residue rings of `q`-power order) on which every `r ∈ R0` has the
  same constant residue are conjugate under `π₁^geo`.
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section Trans

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]

theorem mul_inv_smul_of_smul_eq {G α : Type*} [Group G] [MulAction G α] {σ δ : G} {x : α} (h : δ • x = x) :
    (σ * δ⁻¹) • x = σ • x := by
  rw [mul_smul, inv_smul_eq_iff.2 h.symm]

end Trans

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Bres =====
section

/-!
# S4-CP4a, part e3a: the constant residue map of a boundary prime

* `exists_frob_pow_of_finite`: two embeddings of a finite field `k ⊇ k0` into a field that agree on `k0`
  differ by a power of the `#k0`-Frobenius.
* `bres Q hQ : R0 →+* K_U`: `r ↦` the constant congruent to `r` modulo the boundary prime `Q` (via `resEquiv`),
  with `bres_spec`, `bres_eq`, `bres_isConst`, `bres_ker`, `bres_const`.
* Transport: `bres_smul` (`bres (σ Q) = σ ∘ bres Q`), `bres_geo` (`π₁^geo` does not change it), `bres_frob_pow`
  (`bres (φ^j Q) = Frob_q^j ∘ bres Q` for a Frobenius lift `φ`).
* `bres_conj`: equal residue maps force `π₁^geo`-conjugate primes (`exists_pi1geo_smul`).
* `exists_bres_eq`: every `k0`-compatible `χ : R0 →+* K_U` with nonzero kernel is `bres Q` of a boundary prime
  (lying over, `exists_frob_pow_of_finite`, then `φ^j`).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section FinFrob

/-- Two embeddings of a finite field `k ⊇ k0` into a field that agree on `k0` differ by a power of the
`#k0`-Frobenius. -/
theorem exists_frob_pow_of_finite {k0 k M : Type} [Field k0] [Fintype k0] [Field k] [Finite k] [Algebra k0 k]
    [Field M] (f g : k →+* M) (hfg : ∀ a : k0, f (algebraMap k0 k a) = g (algebraMap k0 k a)) :
    ∃ j : ℕ, ∀ x, g x = f x ^ (Fintype.card k0 ^ j) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have hn1 : 1 < Fintype.card k := Fintype.one_lt_card
  have hX : (X ^ Fintype.card k - X : M[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero M hn1
  have hroot : ∀ (u : k →+* M) (x : k), u x ∈ (X ^ Fintype.card k - X : M[X]).roots.toFinset := by
    intro u x
    rw [Multiset.mem_toFinset, mem_roots hX, IsRoot.def, eval_sub, eval_pow, eval_X, ← map_pow,
      FiniteField.pow_card, sub_self]
  have hsub : Finset.univ.image f ⊆ (X ^ Fintype.card k - X : M[X]).roots.toFinset := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact hroot f x
  have hcard : (X ^ Fintype.card k - X : M[X]).roots.toFinset.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
    calc _ ≤ Multiset.card (X ^ Fintype.card k - X : M[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ Fintype.card k - X : M[X]).natDegree := card_roots' _
      _ = Fintype.card k := FiniteField.X_pow_card_sub_X_natDegree_eq M hn1
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hg : ∀ x, ∃ y, f y = g x := by
    intro x
    have h := hroot g x
    rw [← heq] at h
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h
    exact ⟨y, hy⟩
  choose h hh using hg
  let hA : k →ₐ[k0] k :=
    { toFun := h
      map_one' := f.injective (by rw [hh, map_one, map_one])
      map_mul' := fun x y => f.injective (by rw [hh, map_mul, map_mul, hh, hh])
      map_zero' := f.injective (by rw [hh, map_zero, map_zero])
      map_add' := fun x y => f.injective (by rw [hh, map_add, map_add, hh, hh])
      commutes' := fun a => f.injective (by rw [hh, hfg]) }
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgHom_pow k0 k).2 hA
  refine ⟨j.1, fun x => ?_⟩
  have hx : (FiniteField.frobeniusAlgHom k0 k ^ j.1) x = hA x := DFunLike.congr_fun hj x
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at hx
  rw [← hh x]
  change f (hA x) = _
  rw [← hx, map_pow]

end FinFrob

section Bres

end Bres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Bdry =====
section

/-!
# S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)

* `trueTau D ψ`, `trueH D ψ`, `trueTau_spec` (`ψ⁻¹ • P s = h_s • P (τ s)`), `trueCompat`: the boundary permutation of
  `ψ` WITH its defining property (`BdryData.frobTau` is a bare choice without it).
* `sres D s := bres (P s)`: injective (`sres_injective`); `sres (τ s) = (sres s)^q` for `ψ = φ⁻¹` (`sres_trueTau`).
* `iterate_trueTau_eq_iff`: `τ^m s = s ↔ sres s` has values in `𝔽_{q^m}`.
* `levelField k0 M m` (`x^{q^m} = x`), `card_levelField`, `finrank_levelField` (`= m`).
* `card_fix_eq`: `#{s | τ^m s = s} = #Hom_{k0}(R0, 𝔽_{q^m})`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section True

end True

section Level

variable (k0 M : Type) [Field k0] [Fintype k0] [Field M] [Algebra k0 M]

/-- `𝔽_{q^m}` inside `M`: the solutions of `x^{q^m} = x`, `q = #k0`. -/
def levelField (m : ℕ) : IntermediateField k0 M :=
  Subalgebra.toIntermediateField (AlgHom.equalizer (FiniteField.frobeniusAlgHom k0 M ^ m) (AlgHom.id k0 M))
    (fun x hx => by
      rw [AlgHom.mem_equalizer] at hx ⊢
      rw [map_inv₀, hx]
      rfl)

end Level

section Sres

end Sres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CoreA_ZInt =====
section

/-!
# S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function

For a function field `F / Fq` with full constant field, `q = #Fq`, `g = genusF Fq F`, `A_n = numEff Fq F n`, and
ANY multiset `c ⊆ ℂ` with `N_m = 1 + q^m - Σ_i c_i^m` (`m ≥ 1`):
* `prod_eq_zeta_F` (Z1): `Π_i (1 - c_i X) = (1 - X)(1 - q X) Σ_n A_n X^n` in `ℂ⟦X⟧`;
* `exists_int_poly` (Z1): `Π_i (1 - c_i X)` has integer coefficients;
* `numEff_top'` (Z2): `(q - 1) A_{2g-2} = h (q^(g-1) - 1) + q^g - q^(g-1)` (`g ≥ 1`, `h = #Pic⁰`), from Riemann-Roch:
  a class of degree `2g - 2` has `ℓ = g` if it is canonical and `ℓ = g - 1` otherwise;
* **`card_eq_two_genus`** (Z2): if moreover `#c ≤ 2g`, then `#c = 2g`, `Π_i c_i = q^g`, and `Π_i (1 - c_i X)` is the
  image of an integer polynomial.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.CoreA

open Places RR ZetaSB PicDescent

section PS

open PowerSeries

theorem map_mk_int (A : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk A) = PowerSeries.mk fun k => (A k : ℂ) := by
  ext k
  simp [coeff_map]

end PS

section Concrete

end Concrete

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CP4a_Newton =====
section

/-!
# S4-CP4a, part b: Newton's identity for matrices over any commutative ring

For a square matrix `A` over a commutative ring `R`, with `C = charpolyRev A = det (1 - X A)`:
* `coe_derivative_charpolyRev`: `C' = - C · Σ_k tr(A^(k+1)) X^k` in `R⟦X⟧` (log-derivative / Jacobi at all points;
  proof: `det (1 - (t + X) A) = det (1 - t A) det (1 + X M')` over `R⟦t⟧[X]`, `M' = -(1 - t A)⁻¹ A`).
* `coe_derivative_prod_one_sub`: the same for `Π_i (1 - c_i X)` and the power sums `Σ_i c_i^(k+1)`.
* `trace_pow_eq_of_charpolyRev_eq`: equal `charpolyRev` gives equal traces of all positive powers.
* `exists_trace_pow_eq_sum_pow`: if `charpolyRev A = L` and `Π (1 - c_i X) = L` for one integer polynomial `L`,
  then `tr(A^(k+1))` and `Σ c_i^(k+1)` are the images of one integer `s k`.
-/

set_option autoImplicit false

open Polynomial Matrix

namespace RamanujanPetersson.CP4a

section Mat

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The geometric series `Σ_k X^k A^k` as a matrix of power series. -/
noncomputable def geomMat (A : Matrix n n R) : Matrix n n (PowerSeries R) :=
  fun i j => PowerSeries.mk fun k => (A ^ k) i j

theorem coe_charpolyRev (A : Matrix n n R) :
    ((A.charpolyRev : R[X]) : PowerSeries R) =
      det (1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C) := by
  rw [charpolyRev, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h] <;> ring

/-- The same for a product `Π_i (1 - c_i X)`: `P' = -P · Σ_k (Σ_i c_i^(k+1)) X^k`. -/
theorem coe_derivative_prod_one_sub (c : Multiset R) :
    ((derivative (c.map fun r => 1 - Polynomial.C r * X).prod : R[X]) : PowerSeries R) =
      -(((c.map fun r => 1 - Polynomial.C r * X).prod : R[X]) : PowerSeries R) *
        PowerSeries.mk fun k => (c.map (· ^ (k + 1))).sum := by
  induction c using Multiset.induction_on with
  | empty =>
    have : (PowerSeries.mk fun _ => (0 : R)) = 0 := by ext; simp
    simp [this]
  | cons a c ih =>
    have key : (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun k => a ^ (k + 1)) =
        PowerSeries.C a := by
      refine PowerSeries.ext fun k => ?_
      rcases k with _ | k
      · simp
      · rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
        simp [pow_succ]
        ring
    have hmk : (PowerSeries.mk fun k => ((a ::ₘ c).map (· ^ (k + 1))).sum) =
        PowerSeries.mk (fun k => a ^ (k + 1)) + PowerSeries.mk fun k => (c.map (· ^ (k + 1))).sum := by
      ext k; simp
    rw [Multiset.map_cons, Multiset.prod_cons, derivative_mul, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_mul, ih, hmk]
    simp only [derivative_sub, derivative_one, derivative_C_mul_X, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, zero_sub, Polynomial.coe_neg] at *
    linear_combination (((c.map fun r => 1 - Polynomial.C r * X).prod : R[X]) : PowerSeries R) * key

/-- Log-derivative cancellation: if `P(0) = 1`, the series `S` with `P' = -P S` is unique. -/
theorem logDeriv_unique {P : R[X]} (hP : P.coeff 0 = 1) {S₁ S₂ : PowerSeries R}
    (h₁ : ((derivative P : R[X]) : PowerSeries R) = -(P : PowerSeries R) * S₁)
    (h₂ : ((derivative P : R[X]) : PowerSeries R) = -(P : PowerSeries R) * S₂) : S₁ = S₂ := by
  have hu : IsUnit (P : PowerSeries R) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hP]
    exact isUnit_one
  have h := h₁.symm.trans h₂
  rw [neg_mul, neg_mul, neg_inj] at h
  exact hu.mul_left_cancel h

end Mat

section Transfer

/-- An integer polynomial with constant term `1` has integer "power sums" `s` with `L' = -L · Σ s_k X^k`. -/
theorem exists_powerSums (L : ℤ[X]) (hL : L.coeff 0 = 1) :
    ∃ s : ℕ → ℤ, ((derivative L : ℤ[X]) : PowerSeries ℤ) = -(L : PowerSeries ℤ) * PowerSeries.mk s := by
  have hu : IsUnit (L : PowerSeries ℤ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hL]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hu
  refine ⟨fun k => PowerSeries.coeff k (-((↑(u⁻¹) : PowerSeries ℤ) * ((derivative L : ℤ[X]) : PowerSeries ℤ))), ?_⟩
  have : (PowerSeries.mk fun k => PowerSeries.coeff k (-((↑(u⁻¹) : PowerSeries ℤ) * ((derivative L : ℤ[X]) : PowerSeries ℤ)))) =
      -((↑(u⁻¹) : PowerSeries ℤ) * ((derivative L : ℤ[X]) : PowerSeries ℤ)) := by ext; simp
  rw [this, ← hu, mul_neg, neg_mul, neg_neg, ← mul_assoc, Units.mul_inv, one_mul]

theorem map_powerSums {R : Type*} [CommRing R] (L : ℤ[X]) (s : ℕ → ℤ)
    (hs : ((derivative L : ℤ[X]) : PowerSeries ℤ) = -(L : PowerSeries ℤ) * PowerSeries.mk s) :
    ((derivative (L.map (Int.castRingHom R)) : R[X]) : PowerSeries R) =
      -((L.map (Int.castRingHom R) : R[X]) : PowerSeries R) * PowerSeries.mk fun k => (s k : R) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) hs
  rw [map_mul, map_neg, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe,
    ← Polynomial.derivative_map] at h
  rw [h]
  congr 2

end Transfer

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_FE =====
section

/-!
# S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius

* `zeta_RH_FE` (function fields with full constant field): the inverse zeta roots `c` (S3-ZetaSB `zeta_shape`)
  satisfy `#c = 2g`, `‖c_i‖ = √q` (RH equality, from `Π c_i = q^g` of CoreA `card_eq_two_genus`), `0 ∉ c`,
  `conj c = c`, the functional equation `{q / c_i} = {c_i}`, and `Π (X - c_i)` is the image of a monic `P0 ∈ ℤ[X]`.
* `det_mul_charpolyRev_of_mul_eq`: `G M = q` gives `det M · det(1 - X G) = (-1)^d · χ_M(q X)`.
* `exists_trace_pow_frob` (review R4): if `χ_M = P0`, `P0 = Π (X - c_i)` over `ℂ`, `{q / c_i} = {c_i}` and
  `G M = q` with `q` a unit, then `tr(M^(k+1))`, `tr(G^(k+1))` and `Σ c_i^(k+1)` are one integer `s k`.
  (`M` = arithmetic Frobenius `π` on `T_l`, `G = q π⁻¹` = geometric Frobenius on `H^1`.)
-/

set_option autoImplicit false

open Polynomial Matrix

namespace RamanujanPetersson.CP4a

section Alg

/-- Nonnegative reals `≤ B` whose product is `B^#r` all equal `B`. -/
theorem eq_of_prod_eq_pow (B : ℝ) (hB : 0 < B) (r : Multiset ℝ) (h0 : ∀ x ∈ r, 0 ≤ x)
    (hle : ∀ x ∈ r, x ≤ B) :
    0 ≤ r.prod ∧ r.prod ≤ B ^ Multiset.card r ∧ (r.prod = B ^ Multiset.card r → ∀ x ∈ r, x = B) := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha0 := h0 a (Multiset.mem_cons_self a s)
    have haB := hle a (Multiset.mem_cons_self a s)
    obtain ⟨hs0, hsB, hseq⟩ := ih (fun x hx => h0 x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hle x (Multiset.mem_cons_of_mem hx))
    have hBk : 0 < B ^ Multiset.card s := pow_pos hB _
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ]
    refine ⟨mul_nonneg ha0 hs0, ?_, ?_⟩
    · calc a * s.prod ≤ B * B ^ Multiset.card s := mul_le_mul haB hsB hs0 hB.le
        _ = _ := mul_comm _ _
    · intro heq x hx
      have h1 : (B - a) * B ^ Multiset.card s + a * (B ^ Multiset.card s - s.prod) = 0 := by
        linear_combination -1 * heq
      have h2 : 0 ≤ (B - a) * B ^ Multiset.card s := mul_nonneg (by linarith) hBk.le
      have h3 : 0 ≤ a * (B ^ Multiset.card s - s.prod) := mul_nonneg ha0 (by linarith)
      have h4 : (B - a) * B ^ Multiset.card s = 0 := by linarith
      have haeq : a = B := by
        rcases mul_eq_zero.mp h4 with h | h
        · linarith
        · exact absurd h hBk.ne'
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact haeq
      · rw [haeq] at heq
        exact hseq (mul_left_cancel₀ hB.ne' (heq.trans (mul_comm _ _))) x hx

theorem norm_multiset_prod_eq (c : Multiset ℂ) : ‖c.prod‖ = (c.map (‖·‖)).prod := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [norm_mul, ih]

variable {K : Type*} [Field K]

theorem prod_one_sub_ne_zero (A : Multiset K) : (A.map fun a => 1 - Polynomial.C a * X).prod ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp [Polynomial.eval_multiset_prod] at this

/-- `reflect` is an involution at a fixed degree bound. -/
theorem reflect_reflect {R : Type*} [Semiring R] (N : ℕ) (f : R[X]) : (f.reflect N).reflect N = f := by
  ext i
  rw [coeff_reflect, coeff_reflect, revAt_invol]

/-- `X^d Π (1/X - c_i) = Π (1 - c_i X)`, `d = #c`. -/
theorem reflect_prod_X_sub_C {R : Type*} [CommRing R] [IsDomain R] (c : Multiset R) :
    ((c.map fun r => X - Polynomial.C r).prod).reflect (Multiset.card c) =
      (c.map fun r => 1 - Polynomial.C r * X).prod := by
  induction c using Multiset.induction_on with
  | empty => simp [reflect_one]
  | cons a s ih =>
    have h1 : reflect 1 (X - Polynomial.C a : R[X]) = 1 - Polynomial.C a * X := by
      rw [reflect_sub, reflect_C, ← pow_one (X : R[X]), reflect_monomial]
      simp
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm,
      reflect_mul _ _ (natDegree_X_sub_C_le a) (natDegree_multiset_prod_X_sub_C_eq_card s).le, h1, ih,
      Multiset.map_cons, Multiset.prod_cons]

/-- Functional equation as a polynomial identity: if `{q / c_i} = {c_i}` and `0 ∉ c`, then
`Π (q X - c_i) = (Π (-c_i)) · Π (1 - c_i X)`. -/
theorem comp_prod_X_sub_C (c : Multiset K) (q : K) (h0 : (0 : K) ∉ c) :
    (c.map fun r => X - Polynomial.C r).prod.comp (Polynomial.C q * X) =
      Polynomial.C (c.map fun r => -r).prod *
        ((c.map fun x => q / x).map fun r => 1 - Polynomial.C r * X).prod := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := fun h => h0 (h ▸ Multiset.mem_cons_self a s)
    have hs : (0 : K) ∉ s := fun h => h0 (Multiset.mem_cons_of_mem h)
    have key : (Polynomial.C q * X - Polynomial.C a : K[X]) =
        Polynomial.C (-a) * (1 - Polynomial.C (q / a) * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul]
      have : -a * (q / a) = -q := by field_simp
      rw [this, Polynomial.C_neg, Polynomial.C_neg]
      ring
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_comp, sub_comp, X_comp, C_comp]
    rw [ih hs, key, Polynomial.C_mul]
    ring

/-- With `‖c_i‖ = √q` and conjugation-stable roots, `{q / c_i} = {c_i}`. -/
theorem fe_of_norm (c : Multiset ℂ) (q : ℝ) (hq : 0 < q) (hnorm : ∀ x ∈ c, ‖x‖ = Real.sqrt q)
    (hconj : c.map (starRingEnd ℂ) = c) : c.map (fun x => (q : ℂ) / x) = c := by
  conv_rhs => rw [← hconj]
  apply Multiset.map_congr rfl
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h
    have := hnorm x hx
    rw [h, norm_zero] at this
    exact (Real.sqrt_pos.mpr hq).ne' this.symm
  have h2 : (starRingEnd ℂ) x * x = (q : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm x hx, Real.sq_sqrt hq.le]
  rw [div_eq_iff hx0]
  exact h2.symm

end Alg

section Mat

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- `G M = q` gives `det M · det(1 - X G) = (-1)^d χ_M(q X)`. -/
theorem det_mul_charpolyRev_of_mul_eq (M G : Matrix n n R) (q : R) (hGM : G * M = q • 1) :
    Polynomial.C M.det * G.charpolyRev =
      (-1) ^ Fintype.card n * M.charpoly.comp (Polynomial.C q * X) := by
  have e1 : (1 - (X : R[X]) • G.map Polynomial.C) * M.map Polynomial.C =
      -((Polynomial.C q * X) • (1 : Matrix n n R[X]) - M.map Polynomial.C) := by
    rw [sub_mul, one_mul, smul_mul_assoc, ← Matrix.map_mul, hGM]
    ext i j : 1
    by_cases h : i = j <;> simp [h, Matrix.one_apply] <;> ring
  have e2 : M.charpoly.comp (Polynomial.C q * X) =
      det ((Polynomial.C q * X) • (1 : Matrix n n R[X]) - M.map Polynomial.C) := by
    change Polynomial.compRingHom (Polynomial.C q * X) (det (charmatrix M)) = _
    rw [RingHom.map_det]
    congr 1
    ext i j : 1
    by_cases h : i = j <;> simp [h, charmatrix_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [e2, ← det_neg, ← e1, det_mul, charpolyRev, mul_comm, ← RingHom.mapMatrix_apply, RingHom.map_det]
  rfl

end Mat

section Concrete

open Places RR ZetaSB

end Concrete

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CoreA_Ord =====
section

/-!
# S4-CoreA part O1: the l-part of the order of an automorphism of an elementary abelian l-group

`V` finite with `l • V = 0`, `T` bijective additive, `#V = l ^ D`. Then some `N ≥ 1` has `T^[N] = id` and
`v_l(N) ≤ ⌈log_l D⌉` (`Nat.clog l D`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

open Polynomial

theorem exists_pow_eq_one_padicValNat_le {l : ℕ} [hl : Fact l.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod l) V] [Finite V] [Nontrivial V] (f : Module.End (ZMod l) V) (hT : Function.Bijective f) {D : ℕ}
    (hD : Nat.card V = l ^ D) :
    ∃ N : ℕ, 0 < N ∧ f ^ N = 1 ∧ padicValNat l N ≤ Nat.clog l D := by
  classical
  have hfu : IsUnit f := (Module.End.isUnit_iff f).mpr hT
  have : Finite (Module.End (ZMod l) V) :=
    Finite.of_injective (fun g : Module.End (ZMod l) V => (g : V → V)) DFunLike.coe_injective
  have : Finite (Module.End (ZMod l) V)ˣ := Finite.of_injective Units.val Units.val_injective
  have : CharP (Module.End (ZMod l) V) l := charP_of_injective_algebraMap' (ZMod l) l
  set u := hfu.unit with hu
  set n := Nat.card (Module.End (ZMod l) V)ˣ with hn
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  obtain ⟨a, M, hM, hnM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 l hl.out.ne_one
  have hM0 : M ≠ 0 := by rintro rfl; exact hM (dvd_zero l)
  have hun : u ^ n = 1 := pow_card_eq_one'
  set U : Module.End (ZMod l) V := f ^ M with hU
  have hUa : U ^ (l ^ a) = 1 := by
    have h1 : ((u ^ n : (Module.End (ZMod l) V)ˣ) : Module.End (ZMod l) V) = 1 := by rw [hun]; rfl
    rw [Units.val_pow_eq_pow_val, hnM] at h1
    rw [hU, ← pow_mul, mul_comm]
    simpa [hu] using h1
  have hnil : IsNilpotent (U - 1) := by
    refine ⟨l ^ a, ?_⟩
    rw [sub_pow_char_pow_of_commute l a (Commute.one_right U), hUa, one_pow, sub_self]
  have : Module.Finite (ZMod l) V := Module.Finite.of_finite
  have hfin : Module.finrank (ZMod l) V = D := by
    let _ : Fintype V := Fintype.ofFinite V
    have hc : Fintype.card V = Fintype.card (ZMod l) ^ Module.finrank (ZMod l) V := Module.card_eq_pow_finrank
    rw [← Nat.card_eq_fintype_card, hD, ZMod.card] at hc
    exact (Nat.pow_right_injective hl.out.two_le hc).symm
  have hzero : (U - 1) ^ D = 0 := by
    have hch := IsNilpotent.charpoly_eq_X_pow_finrank hnil
    have hcay := LinearMap.aeval_self_charpoly (U - 1)
    rw [hch, hfin, map_pow, aeval_X] at hcay
    exact hcay
  set k := Nat.clog l D with hk
  have hDk : D ≤ l ^ k := Nat.le_pow_clog hl.out.one_lt D
  have hUk : U ^ (l ^ k) = 1 := by
    have h0 : (U - 1) ^ (l ^ k) = 0 := pow_eq_zero_of_le hDk hzero
    rw [sub_pow_char_pow_of_commute l k (Commute.one_right U), one_pow] at h0
    exact sub_eq_zero.mp h0
  refine ⟨M * l ^ k, Nat.mul_pos (Nat.pos_of_ne_zero hM0) (pow_pos hl.out.pos k), ?_, ?_⟩
  · rw [pow_mul, ← hU, hUk]
  · rw [padicValNat.mul hM0 (pow_ne_zero _ hl.out.ne_zero), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hM, zero_add]

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Fin =====
section

/-!
# S4-CoreA part F1: `A[l]` is finite

`pi : A →+ A` with every point periodic, `#Fix(pi^m) = l ^ nu m` for `m ≥ 1`, and
`nu m ≤ C + e * v_l(m)`. Then `A[l]` is finite (with an explicit bound).
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

/-- Growth helper: `t * t ≤ 4 * 2 ^ t`. -/
theorem sq_le_four_mul_two_pow (t : ℕ) : t * t ≤ 4 * 2 ^ t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> norm_num
    · rw [pow_succ]
      nlinarith

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Val =====
section

/-!
# S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field

`K` a normed field with an ultrametric norm, `l` prime with `0 < ‖l‖ < 1`.
* `norm_pow_sub_one_eq`: `‖x - 1‖ < ‖n‖ → ‖x ^ n - 1‖ = ‖n‖ ‖x - 1‖`.
* `exists_norm_pow_sub_one_eq`: for `β` with no `β ^ N = 1` (`N ≥ 1`) and some `‖β ^ M - 1‖ < 1`, there are
  `d0 ≥ 1`, `r > 0` with `‖β ^ (d0 n) - 1‖ = r ‖n‖` for all `n ≥ 1` and `r ‖N‖ ≤ ‖β ^ N - 1‖` for all `N ≥ 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

open Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_eq_one_of_norm_sub_one_lt_one {x : K} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have hx : x = (x - 1) + 1 := by ring
  have hne : ‖x - 1‖ ≠ ‖(1 : K)‖ := by rw [norm_one]; exact h.ne
  rw [hx, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, max_eq_right h.le]

theorem norm_geom_sum_le_one {x : K} (hx : ‖x‖ = 1) (n : ℕ) : ‖∑ i ∈ range n, x ^ i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    (fun i _ => by rw [norm_pow, hx, one_pow])

omit [IsUltrametricDist K] in
theorem geom_sum_eq_natCast_add (x : K) (n : ℕ) :
    ∑ i ∈ range n, x ^ i = (n : K) + ∑ i ∈ range n, (x ^ i - 1) := by
  rw [sum_sub_distrib]; simp

theorem norm_natCast_eq_one_of_not_dvd {l : ℕ} (hl : l.Prime) (hl1 : ‖(l : K)‖ < 1) {n : ℕ}
    (hn : ¬ l ∣ n) : ‖(n : K)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K n) (not_lt.mp fun hlt => ?_)
  obtain ⟨u, v, huv⟩ : IsCoprime (l : ℤ) (n : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hl.coprime_iff_not_dvd.mpr hn)
  have h1 : (u : K) * (l : K) + (v : K) * (n : K) = 1 := by
    have := congrArg (Int.cast : ℤ → K) huv
    push_cast at this
    exact this
  have hlt1 : ‖(u : K) * (l : K) + (v : K) * (n : K)‖ < 1 := by
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one K u)
        (norm_nonneg _) hl1
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one K v)
        (norm_nonneg _) hlt
  rw [h1, norm_one] at hlt1
  exact lt_irrefl _ hlt1

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Div =====
section

/-!
# S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`

`A` with every element killed by a power of `l` and `A[l]` finite. There is `k0` with
`l^k0 A = l^(k0+j) A` for all `j`; `D := l^k0 A` is divisible, `A = A[l^k0] + D`, `A ⧸ D` is finite,
every `A[l^k]` is finite, and `A[l] ⊆ D` forces `D = A`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

/-- `x ↦ n • x` as an additive endomorphism. -/
def smulHom (A : Type*) [AddCommGroup A] (n : ℕ) : A →+ A where
  toFun x := n • x
  map_zero' := smul_zero n
  map_add' x y := smul_add n x y

variable {A : Type*} [AddCommGroup A]

/-- The chain `A[l] ∩ l^k A` stabilizes. -/
theorem exists_stable_torsion {l : ℕ} (hfin : {x : A | l • x = 0}.Finite) :
    ∃ k0 : ℕ, ∀ j : ℕ, ∀ y : A, l • y = 0 → (∃ a, l ^ k0 • a = y) → ∃ b, l ^ (k0 + j) • b = y := by
  let S : ℕ → Set A := fun k => {y | l • y = 0} ∩ {y | ∃ a, l ^ k • a = y}
  have hSfin : ∀ k, (S k).Finite := fun k => hfin.subset Set.inter_subset_left
  have hanti : ∀ k j, S (k + j) ⊆ S k := fun k j y ⟨hy, a, ha⟩ =>
    ⟨hy, l ^ j • a, by rw [← ha, smul_smul, ← pow_add, add_comm]⟩
  obtain ⟨k0, hk0⟩ : ∃ k0, (S k0).ncard = sInf (Set.range fun k => (S k).ncard) :=
    Nat.sInf_mem (Set.range_nonempty _)
  refine ⟨k0, fun j y hy hya => ?_⟩
  have hle : (S k0).ncard ≤ (S (k0 + j)).ncard := by
    rw [hk0]; exact Nat.sInf_le ⟨k0 + j, rfl⟩
  have heq := Set.eq_of_subset_of_ncard_le (hanti k0 j) hle (hSfin k0)
  have hmem : y ∈ S (k0 + j) := by rw [heq]; exact ⟨hy, hya⟩
  exact hmem.2

section Stable

variable {l k0 : ℕ}
  (hk0 : ∀ j : ℕ, ∀ y : A, l • y = 0 → (∃ a, l ^ k0 • a = y) → ∃ b, l ^ (k0 + j) • b = y)
include hk0

/-- `l^k0 A ⊆ l^(k0+1) A` on elements killed by `l^m`. -/
theorem range_subset_succ (m : ℕ) : ∀ x : A, l ^ m • x = 0 → (∃ a, l ^ k0 • a = x) →
    ∃ b, l ^ (k0 + 1) • b = x := by
  induction m with
  | zero =>
    intro x hx _
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul] at hx
    rw [hx, smul_zero]
  | succ m ih =>
    intro x hx ⟨a, ha⟩
    have hy : l • (l ^ m • x) = 0 := by rw [smul_smul, ← pow_succ']; exact hx
    obtain ⟨c, hc⟩ := hk0 (m + 1) (l ^ m • x) hy ⟨l ^ m • a, by rw [← ha, smul_smul, smul_smul, mul_comm]⟩
    obtain ⟨b, hb⟩ := ih (x - l ^ (k0 + 1) • c)
      (by rw [smul_sub, smul_smul, ← pow_add, show m + (k0 + 1) = k0 + (m + 1) by ring, hc, sub_self])
      ⟨a - l • c, by rw [smul_sub, smul_smul, ← pow_succ, ha]⟩
    exact ⟨b + c, by rw [smul_add, hb, sub_add_cancel]⟩

end Stable

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Basis =====
section

/-!
# S4-CoreA part S2a: compatible bases of `G[l^N]` for a divisible `l`-primary group

`G` divisible by `l` with `#G[l] = l ^ s`. A basis `b1` of `G[l]` (integer coordinates) lifts to compatible
families `tateBasis N` (`l • tateBasis (N+1) = tateBasis N`, `tateBasis 0 = 0`, `tateBasis 1 = b1`), and
`c ↦ ∑ c i • tateBasis N i` maps `ℤ ^ s` onto `G[l^N]` with kernel `l^N ℤ ^ s`. Also: compatible integer
sequences have `l`-adic limits.
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

section Lift

variable {l : ℕ} [hl : Fact l.Prime]

/-- A compatible integer sequence has an `l`-adic limit. -/
theorem exists_padicInt_compat (a : ℕ → ℤ) (ha : ∀ N, ((l ^ N : ℕ) : ℤ) ∣ a (N + 1) - a N) :
    ∃ z : ℤ_[l], ∀ N, PadicInt.toZModPow N z = (a N : ZMod (l ^ N)) := by
  have hchain : ∀ k j, ((l ^ k : ℕ) : ℤ) ∣ a (k + j) - a k := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : ((l ^ k : ℕ) : ℤ) ∣ ((l ^ (k + j) : ℕ) : ℤ) := by
        exact_mod_cast pow_dvd_pow l (Nat.le_add_right k j)
      have e : a (k + (j + 1)) - a k = (a (k + j) - a k) + (a (k + j + 1) - a (k + j)) := by
        rw [show k + (j + 1) = k + j + 1 by ring]; ring
      rw [e]
      exact dvd_add ih (h1.trans (ha (k + j)))
  let f : ∀ k : ℕ, Polynomial ℤ →+* ZMod (l ^ k) := fun k =>
    Polynomial.eval₂RingHom (Int.castRingHom _) (a k : ZMod (l ^ k))
  have hf : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow l hk) (ZMod (l ^ k1))).comp (f k2) = f k1 := by
    intro k1 k2 hk
    apply Polynomial.ringHom_ext
    · intro c
      exact RingHom.congr_fun (RingHom.ext_int
        (((ZMod.castHom (pow_dvd_pow l hk) (ZMod (l ^ k1))).comp (f k2)).comp Polynomial.C)
        ((f k1).comp Polynomial.C)) c
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [RingHom.comp_apply, ZMod.castHom_apply]
      simp only [f, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [ZMod.cast_intCast (pow_dvd_pow l hk)]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (dvd_sub_comm.mp (hchain k1 j))
  refine ⟨PadicInt.lift hf Polynomial.X, fun N => ?_⟩
  have := congrArg (fun g => g Polynomial.X) (PadicInt.lift_spec hf N)
  simpa [f] using this

end Lift

variable {G : Type*} [AddCommGroup G] {l : ℕ}

/-- Compatible lifts of a family `b1` along multiplication by `l`. -/
noncomputable def tateBasis (hdiv : ∀ y : G, ∃ z, l • z = y) {s : ℕ} (b1 : Fin s → G) : ℕ → Fin s → G
  | 0 => 0
  | 1 => b1
  | (N + 2) => fun i => Classical.choose (hdiv (tateBasis hdiv b1 (N + 1) i))

section Basis

end Basis

/-- An elementary abelian `l`-group of order `l ^ s` has an integer-coordinate basis. -/
theorem exists_basis_aux [hl : Fact l.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod l) V] [Finite V] {s : ℕ}
    (hs : Nat.card V = l ^ s) :
    ∃ b : Fin s → V, (∀ d : Fin s → ℤ, ∑ i, d i • b i = 0 → ∀ i, (l : ℤ) ∣ d i) ∧
      (∀ x : V, ∃ d : Fin s → ℤ, ∑ i, d i • b i = x) := by
  classical
  have : Module.Finite (ZMod l) V := Module.Finite.of_finite
  have hfr : Module.finrank (ZMod l) V = s := by
    let _ : Fintype V := Fintype.ofFinite V
    have hc : Fintype.card V = Fintype.card (ZMod l) ^ Module.finrank (ZMod l) V := Module.card_eq_pow_finrank
    rw [← Nat.card_eq_fintype_card, hs, ZMod.card] at hc
    exact (Nat.pow_right_injective hl.out.two_le hc).symm
  let B := Module.finBasisOfFinrankEq (ZMod l) V hfr
  have hz : ∀ d : Fin s → ℤ, ∑ i, ((d i : ZMod l)) • B i = ∑ i, d i • B i := fun d =>
    Finset.sum_congr rfl (fun i _ => Int.cast_smul_eq_zsmul _ _ _)
  refine ⟨fun i => B i, fun d hd i => ?_, fun x => ?_⟩
  · have h0 : ∑ i, ((d i : ZMod l)) • B i = 0 := by rw [hz]; exact hd
    have := Fintype.linearIndependent_iff.mp B.linearIndependent (fun i => (d i : ZMod l)) h0 i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  · refine ⟨fun i => ((B.repr x i).val : ℤ), ?_⟩
    rw [← hz]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (B.sum_repr x)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Tate =====
section

/-!
# S4-CoreA part S2b: the Tate module coordinates and the matrix of an endomorphism

With `tateBasis` from S2a, `tateMap N : (Fin s → ZMod (l^N)) →+ G` is injective with range `G[l^N]`.
Every additive endomorphism `φ` of `G` has a unique matrix `M` over `ℤ_[l]` with
`φ (tateMap N c) = tateMap N (M.map (toZModPow N) *ᵥ c)` for all `N` (`IsTateMat`); this is compatible with
`1`, products, differences and powers.
-/

set_option autoImplicit false

open scoped Matrix

namespace RamanujanPetersson.CoreA

variable {G : Type*} [AddCommGroup G] {l : ℕ}

section Tate

variable {s : ℕ} (b1 : Fin s → G)

theorem exists_intCast {N : ℕ} (cb : Fin s → ZMod (l ^ N)) :
    ∃ c : Fin s → ℤ, cb = fun i => (c i : ZMod (l ^ N)) :=
  ⟨fun i => (cb i).cast, funext fun i => (ZMod.intCast_zmod_cast _).symm⟩

end Tate

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_JacAlg_Kernel =====
section

/-!
# Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)

* `card_quotient_range` (K1): for `f` an endomorphism of a free finite `ℤ_l`-module with `det f ≠ 0`,
  `#(M ⧸ f M) = l ^ v_l(det f)` (Smith normal form over the PID `ℤ_l`).
* `card_ker_mod` (K2): for a matrix `B` over `ℤ_l` with `det B ≠ 0` and `N ≥ v_l(det B)`, the kernel of
  `B mod l^N` on `(ℤ/l^N)^n` has `l ^ v_l(det B)` elements. With `A[l^N] ≅ (ℤ/l^N)^n` this is
  `#Ker(b on A[l^∞]) = |det T_l b|_l⁻¹` (Milne p.52).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Matrix Module

variable {l : ℕ} [hl : Fact l.Prime]

theorem card_quot_span_pow (n : ℕ) :
    Nat.card (ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ n}) = l ^ n := by
  rw [← PadicInt.ker_toZModPow, Nat.card_congr
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow n))).toEquiv,
    Nat.card_zmod]

theorem valuation_prod {ι : Type*} (s : Finset ι) (a : ι → ℤ_[l]) (ha : ∀ i ∈ s, a i ≠ 0) :
    (∏ i ∈ s, a i).valuation = ∑ i ∈ s, (a i).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, PadicInt.valuation_mul (ha j (by simp))
      (Finset.prod_ne_zero_iff.mpr fun i hi => ha i (by simp [hi])),
      ih fun i hi => ha i (by simp [hi])]

variable {M : Type*} [AddCommGroup M] [Module ℤ_[l] M] [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M]

theorem injective_of_det_ne_zero (f : M →ₗ[ℤ_[l]] M) (hf : LinearMap.det f ≠ 0) :
    Function.Injective f := by
  classical
  let b := Module.Free.chooseBasis ℤ_[l] M
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  by_contra hne
  have hv : (⇑(b.repr x) : _ → ℤ_[l]) ≠ 0 := fun h =>
    hne (b.repr.map_eq_zero_iff.mp (Finsupp.coe_eq_zero.mp h))
  have h1 : (LinearMap.toMatrix b b f) *ᵥ (b.repr x) = 0 := by
    rw [LinearMap.toMatrix_mulVec_repr, hx, map_zero, Finsupp.coe_zero]
  have h2 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv, h1⟩
  rw [LinearMap.det_toMatrix] at h2
  exact hf h2

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_CoreA_Grow =====
section

/-!
# S4-CoreA part S4: growth of `det (1 - X ^ (l ^ j))` for `X ≡ 1 mod l ^ 2`

In any ring, `X = 1 + l^2 • F` gives `X ^ (l^j) - 1 = (l^j • (1 + l • U)) * (X - 1)` (geometric sums only, no
binomial theorem). For matrices over `ℤ_[l]` this yields
`v det (1 - X ^ (l^j)) = v det (1 - X) + s * j`.
-/

set_option autoImplicit false

open scoped Matrix

open Finset

namespace RamanujanPetersson.CoreA

section Ring

variable {R : Type*} [Ring R] (l : ℕ)

theorem pow_eq_one_add_nsmul {a : ℕ} {Y F : R} (hY : Y = 1 + (l ^ a) • F) (k : ℕ) :
    ∃ Fk : R, Y ^ k = 1 + (l ^ a) • Fk := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨Fk, hk⟩ := ih
    refine ⟨F + Fk + Fk * ((l ^ a) • F), ?_⟩
    rw [pow_succ, hk, hY]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, smul_add]
    abel

end Ring

section Matrix

variable (l : ℕ) [hl : Fact l.Prime] {s : ℕ}

theorem det_one_add_nsmul (U : Matrix (Fin s) (Fin s) ℤ_[l]) :
    (1 + l • U).det ≠ 0 ∧ (1 + l • U).det.valuation = 0 := by
  have hl0 : (l : ZMod (l ^ 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [pow_one])
  haveI : Fact (1 < l ^ 1) := ⟨by rw [pow_one]; exact hl.out.one_lt⟩
  have h0 : ∀ V : Matrix (Fin s) (Fin s) (ZMod (l ^ 1)), l • V = 0 := by
    intro V
    ext i j
    simp [nsmul_eq_mul, hl0]
  have hmap : PadicInt.toZModPow 1 (1 + l • U).det = 1 := by
    rw [RingHom.map_det, map_add, map_one, map_nsmul, h0, add_zero, Matrix.det_one]
  have hne : (1 + l • U).det ≠ 0 := by
    intro h
    rw [h, map_zero] at hmap
    exact zero_ne_one hmap
  refine ⟨hne, ?_⟩
  by_contra hv
  have hmem := (PadicInt.mem_span_pow_iff_le_valuation _ hne 1).mpr (by omega)
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker] at hmem
  rw [hmem] at hmap
  exact zero_ne_one hmap

/-- A matrix that is `1` modulo `l ^ k` has the form `1 + l^k • F`. -/
theorem exists_eq_one_add_nsmul (A : Matrix (Fin s) (Fin s) ℤ_[l]) (k : ℕ)
    (hA : A.map (PadicInt.toZModPow k) = 1) : ∃ F : Matrix (Fin s) (Fin s) ℤ_[l], A = 1 + (l ^ k) • F := by
  have h : ∀ i j, ∃ f : ℤ_[l], (A - 1) i j = (l : ℤ_[l]) ^ k * f := by
    intro i j
    have hmem : (A - 1) i j ∈ RingHom.ker (PadicInt.toZModPow (p := l) k) := by
      rw [RingHom.mem_ker, Matrix.sub_apply, map_sub]
      have h1 := congrFun (congrFun hA i) j
      rw [Matrix.map_apply] at h1
      rw [h1, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
    exact hmem
  choose F hF using h
  refine ⟨Matrix.of F, ?_⟩
  ext i j
  have := hF i j
  rw [Matrix.sub_apply] at this
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul, Nat.cast_pow, ← this]
  abel

end Matrix

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Rank =====
section

/-!
# S4-CoreA part Rank: helpers for the main assembly

`D = n • A` with the restriction `endD pi n` of `pi`; fixed points of `pi ^ m` on `D` versus `A`
(`#Fix_D ≤ #Fix_A ≤ #Fix_D * #A[n]`); the `l`-rank of an elementary abelian group; a common period
killing `A[l^k]`; and the rank identity `s = e` from the growth of fixed-point counts.
-/

set_option autoImplicit false

open scoped Matrix

namespace RamanujanPetersson.CoreA

variable {A : Type*} [AddCommGroup A]

theorem iterate_nsmul (pi : A →+ A) (m k : ℕ) (x : A) : pi^[m] (k • x) = k • pi^[m] x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_nsmul, ih]

/-- An elementary abelian `l`-group has order a power of `l`. -/
theorem exists_card_eq_pow_aux {l : ℕ} [Fact l.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod l) V]
    [Finite V] : ∃ s, Nat.card V = l ^ s := by
  have : Module.Finite (ZMod l) V := Module.Finite.of_finite
  let _ : Fintype V := Fintype.ofFinite V
  have hc : Fintype.card V = Fintype.card (ZMod l) ^ Module.finrank (ZMod l) V := Module.card_eq_pow_finrank
  exact ⟨Module.finrank (ZMod l) V, by rw [Nat.card_eq_fintype_card, hc, ZMod.card]⟩

/-- A common period of `pi` on the finite set `A[l^k]`. -/
theorem exists_period_torsion {l : ℕ} (pi : A →+ A) (hper : ∀ x : A, ∃ m, 0 < m ∧ pi^[m] x = x) (k : ℕ)
    (hfin : {x : A | l ^ k • x = 0}.Finite) : ∃ m0, 0 < m0 ∧ ∀ x : A, l ^ k • x = 0 → pi^[m0] x = x := by
  classical
  choose per hper0 hper1 using hper
  refine ⟨∏ x ∈ hfin.toFinset, per x, Finset.prod_pos (fun x _ => hper0 x), fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem per (hfin.mem_toFinset.mpr hx)
  rw [hc]
  exact Function.IsPeriodicPt.mul_const (f := pi) (hper1 x) c

section Mat

end Mat

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_ValZ =====
section

/-!
# S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`

`K` an algebraically closed ultrametric normed field of characteristic `0` with `‖l‖ < 1` (e.g. `PadicAlgCl l`).
`c ⊆ ℂ` a multiset with `Π_i c_i = Q` (`l ∤ Q`) and `Π_i (1 - c_i X)` the image of an integer polynomial `L`.
Let `P := reflect (#c) L`, so `P ↦ Π_i (X - c_i)` in `ℂ[X]`; `P` is monic over `ℤ`. Its roots `β_i` in `K` satisfy
`‖β_i‖ = 1`, `‖β_i ^ M - 1‖ < 1` for some `M ≥ 1` (pigeonhole on `X ^ k %ₘ P` mod `l`), and
`Π_i (1 - β_i ^ N) = Res(P, 1 - X ^ N) = Π_i (1 - c_i ^ N)` (resultant transfer).
* **`valuation_growth`**: for `h : ℕ → ℕ` with `h N = Π_i (1 - c_i ^ N) ≠ 0` (`N ≥ 1`):
  `v_l(h N) ≤ C₀ + #c v_l(N)`, and `v_l(h (d l^j)) = C' + #c j` for all `d` divisible by some `d0 ≥ 1`.
* `valuation_growth_padic`: the same with `K = PadicAlgCl l` and `Q = q ^ g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CoreA

open Polynomial

section Ultra

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_aeval_int_le_one (S : ℤ[X]) {x : K} (hx : ‖x‖ ≤ 1) : ‖aeval x S‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => ?_)
  rw [zsmul_eq_mul, norm_mul, norm_pow]
  exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one K _) (by positivity)
    (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_le_one_of_monic {P : ℤ[X]} (hP : P.Monic) {x : K} (hx : aeval x P = 0) : ‖x‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have hsum : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, (P.coeff i : K) * x ^ i := by
    have h1 := hx
    rw [hP.as_sum] at h1
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, algebraMap_int_eq,
      Int.coe_castRingHom] at h1
    exact eq_neg_of_add_eq_zero_left h1
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · rw [h0] at hsum
    simp at hsum
  obtain ⟨n, hn⟩ : ∃ n, P.natDegree = n + 1 := ⟨P.natDegree - 1, by omega⟩
  have hle : ‖x ^ P.natDegree‖ ≤ ‖x‖ ^ n := by
    rw [hsum, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i hi => ?_)
    rw [norm_mul, norm_pow]
    have hi' : i ≤ n := by rw [Finset.mem_range] at hi; omega
    calc ‖(P.coeff i : K)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ n :=
          mul_le_mul (IsUltrametricDist.norm_intCast_le_one K _) (pow_le_pow_right₀ h.le hi')
            (by positivity) zero_le_one
      _ = ‖x‖ ^ n := one_mul _
  rw [norm_pow, hn, pow_succ] at hle
  have hpos : 0 < ‖x‖ ^ n := pow_pos (by linarith) n
  nlinarith

theorem norm_multiset_prod_map {ι : Type*} (s : Multiset ι) (f : ι → K) :
    ‖(s.map f).prod‖ = (s.map fun i => ‖f i‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [norm_mul, ih]

end Ultra

section Res

theorem prod_roots_one_sub_pow {F : Type*} [Field F] {P : ℤ[X]} (hP : P.Monic)
    (hs : (P.map (Int.castRingHom F)).Splits) (N : ℕ) :
    ((P.map (Int.castRingHom F)).roots.map fun β => 1 - β ^ N).prod =
      ((resultant P (1 - X ^ N) P.natDegree N : ℤ) : F) := by
  have hdeg : ((1 : ℤ[X]) - X ^ N).natDegree ≤ N := (natDegree_sub_le _ _).trans (by simp)
  have h := resultant_eq_prod_eval (P.map (Int.castRingHom F)) (((1 : ℤ[X]) - X ^ N).map (Int.castRingHom F))
    N (natDegree_map_le.trans hdeg) hs
  rw [hP.natDegree_map, resultant_map_map, (hP.map _).leadingCoeff, one_pow, one_mul, eq_intCast] at h
  rw [h]
  congr 1
  refine Multiset.map_congr rfl (fun β _ => ?_)
  simp

theorem reflect_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) : reflect 1 (1 - C a * X) = X - C a := by
  rw [reflect_sub, show (1 : R[X]) = C 1 * X ^ 0 by simp, show C a * X = C a * X ^ 1 by simp,
    reflect_C_mul_X_pow, reflect_C_mul_X_pow, revAt_le (by norm_num), revAt_le (by norm_num)]
  simp

end Res

section Main

end Main

/-- `‖l‖ < 1` in `PadicAlgCl l`. -/
theorem norm_prime_padicAlgCl_lt_one (l : ℕ) [hl : Fact l.Prime] : ‖(l : PadicAlgCl l)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have h1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have h2 : ((1 / (l : NNReal) : NNReal) : ℝ) = 1 / (l : ℝ) := by simp
  rw [h2, div_lt_one (by linarith)]
  exact h1

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_PicDescent_H90 =====
section

/-!
# S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields

* `pnorm τ u i = Π_{j<i} τ^j u` (partial norms); `pnorm τ u k` is the norm when `τ` has order `k`.
* `hilbert90_cyclic`: for an automorphism `τ` of order `k > 0` of a field `E`, `pnorm τ u k = 1` implies
  `u = τ g / g` for some `g ≠ 0` (Dedekind independence of the characters `τ^i`, `i < k`).
* `pnorm_frob_eq_norm`, `exists_pnorm_frob_eq`: for finite fields `L / K` with the arithmetic Frobenius
  `x ↦ x^q`, `pnorm` is the field norm, and it is surjective onto `K` (this is `Br(F_q) = 0` in the form
  the descent needs).
-/

set_option autoImplicit false

namespace RamanujanPetersson.PicDescent

section Hilbert90

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Partial norms `Π_{j<i} τ^j u`. -/
noncomputable def pnorm (τ : E ≃ₐ[K] E) (u : E) (i : ℕ) : E := ∏ j ∈ Finset.range i, (τ ^ j) u

end Hilbert90

section FiniteNorm

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

theorem orderOf_frob : orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L :=
  FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L

end FiniteNorm

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D5 =====
section

/-!
# S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension

For `h : RR.IsConstExt Fq F L F' c` with `constField Fq F = ⊥`, `π = frobL Fq L` the ARITHMETIC Frobenius `x ↦ x ^ q`
of `L / Fq` (review R4), acting on `F' = L ⊗ F` by `frobF h = π ⊗ id`, on divisors by `actD h π` and on classes by
`actPic h π`:
* `conormPic h : Pic Fq F →+ Pic L F'`, `degPic_conormPic` (degree preserved), `actPic_conormPic` (image is fixed);
* `conormPic_injective` (Hilbert 90 for `L / Fq`, `hilbert90_cyclic`);
* `exists_conormPic_eq`: every `π`-fixed class comes from `F` (Hilbert 90 for `F' / F` plus surjectivity of the norm
  `L^× → Fq^×`, i.e. `Br(Fq) = 0`, `exists_pnorm_frob_eq`);
* **`picEquiv h hk : Pic Fq F ≃+ fixedPic h`** (`Pic(F) = Pic(F')^π`) and
  **`pic0Equiv h hk : Pic0 Fq F ≃+ (fixedPic h ⊓ Pic0 L F')`** (`Pic⁰(F) = Pic⁰(F')^π`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Toolkit

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem pow_apply_of_fixed (σ : E ≃ₐ[K] E) {x : E} (hx : σ x = x) (n : ℕ) : (σ ^ n) x = x := by
  induction n with
  | zero => rw [pow_zero, AlgEquiv.one_apply]
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]

end Toolkit

section Frob

variable (Fq L : Type*) [Field Fq] [Fintype Fq] [Field L] [Fintype L] [Algebra Fq L]

/-- The arithmetic Frobenius `x ↦ x ^ q` of `L / Fq`. -/
noncomputable abbrev frobL : L ≃ₐ[Fq] L := FiniteField.frobeniusAlgEquivOfAlgebraic Fq L

theorem finrank_pos' : 0 < Module.finrank Fq L := Module.finrank_pos

end Frob

section Descent

/-! ### Places and divisors -/

/-! ### The Frobenius on `F'` -/

/-! ### `Pic` -/

end Descent

end RamanujanPetersson.PicDescent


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

/-- `L_n(t) = Π_i (1 - c_i^n t)`. -/
noncomputable def Lpoly (c : Multiset ℂ) (n : ℕ) : ℂ[X] := (c.map fun z => 1 - C (z ^ n) * X).prod

section ClassNumber

end ClassNumber

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_E3 =====
section

/-!
# S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers

`X̄ = F̄ ⊗ K` is modelled inside `Ω` (algebraically closed) as the union of the constant field extensions
`F_n = Fc Fq F Ω n`; the levels `lev j = (j+1)!` are cofinal for divisibility.
* `PicBar Ω hk`: the direct limit of `Pic(F_{lev j})` along the conorm maps `tr` (= `conNN`), i.e. `Pic(X̄)`;
* `piBar`: the arithmetic Frobenius `π` (`x ↦ x ^ q` on the constants) acting on `Pic(X̄)`;
* `degBar`, `PicBar0 = ker degBar` (`Pic⁰(X̄)`);
* `toBar m : Pic(F_m) →+ Pic(X̄)`, injective, with image `fixedBar m = Pic(X̄)^(π^m)`:
  **`picBarEquiv m : Pic(F_m) ≃+ Pic(X̄)^(π^m)`**, **`pic0BarEquiv m : Pic⁰(F_m) ≃+ Pic⁰(X̄)^(π^m)`**;
* the base level: `picBaseEquiv : Pic(F) ≃+ Pic(X̄)^π`, `pic0BaseEquiv : Pic⁰(F) ≃+ Pic⁰(X̄)^π`;
* `classNumber_bar`: `#Pic⁰(X̄)^(π^m) = h_m = L_m(1) = Π (1 - ω_i ^ m)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

/-- The levels `(j+1)!`, cofinal for divisibility. -/
def lev (j : ℕ) : ℕ := Nat.factorial (j + 1)

section Bar

/-! ### The arithmetic Frobenius on `Pic(X̄)` -/

/-! ### Degree and `Pic⁰(X̄)` -/

/-! ### `Pic(F_m) → Pic(X̄)` and descent -/

section Descent

/-! ### The base level `m = 1` and class numbers -/

end Descent

end Bar

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_CoreA_Pic =====
section

/-!
# S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`

`A = Pic(X̄)[l^∞]` (`AddCommGroup.primaryComponent`, automatically inside `Pic⁰(X̄)`: `primary_le_PicBar0`),
`π = piBar` restricted to it (`piA`). The fixed points of `π ^ m` on `A` are the `l`-primary part of
`Pic⁰(X̄)^(π^m) = Pic⁰(X_m)`, of order `l ^ v_l(h_m)` (`card_fix_piA`, from `card_primaryComponent`).
With `card c = 2g`, `Π c_i = q^g` (`card_eq_two_genus`) and the valuation growth of `h_m = Π (1 - c_i^m)`
(`valuation_growth_padic`), the abstract `tate_rank` gives **`tate_rank_Pic`**: `T_l` of the divisible part of
`A` is free of rank `2g` over `ℤ_[l]`, with the Frobenius matrix `M`, `v det (1 - M^n)` equal to `v_l(h_n)` up to the
bounded contribution of the finite part `Phi = A ⧸ D`, and `Phi = 0 ↔ A` divisible `↔ #A[l] = l ^ 2g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial Matrix

namespace RamanujanPetersson.CoreA

/-- The `l`-primary part of a finite abelian group has order `l ^ v_l(#G)`. -/
theorem card_primaryComponent {G : Type*} [AddCommGroup G] [Finite G] (l : ℕ) [hl : Fact l.Prime] :
    Nat.card (AddCommGroup.primaryComponent G l) = l ^ padicValNat l (Nat.card G) := by
  set T := AddCommGroup.primaryComponent G l
  have hT0 : Nat.card T ≠ 0 := Nat.card_pos.ne'
  have hT := Nat.eq_prime_pow_of_unique_prime_dvd hT0 (p := l) fun {d} hd hdvd => by
    have := Fact.mk hd
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' d hdvd
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp y.2
    have h1 : l ^ k • y = 0 := Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact hk)
    have h2 := addOrderOf_dvd_of_nsmul_eq_zero h1
    rw [hy] at h2
    exact (Nat.prime_dvd_prime_iff_eq hd hl.out).mp (hd.dvd_of_dvd_pow h2)
  obtain ⟨a, ha⟩ : ∃ a, Nat.card T = l ^ a := ⟨_, hT⟩
  have hQ : ¬ l ∣ Nat.card (G ⧸ T) := by
    intro h
    obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card' l h
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    have h1 : ((l • y : G) : G ⧸ T) = 0 := by
      rw [QuotientAddGroup.mk_nsmul, ← hz]
      exact addOrderOf_nsmul_eq_zero _
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp ((QuotientAddGroup.eq_zero_iff _).mp h1)
    have h2 : (y : G ⧸ T) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
      (AddCommGroup.mem_primaryComponent.mpr ⟨k + 1, by rw [pow_succ, mul_smul, hk]⟩)
    rw [h2, addOrderOf_zero] at hz
    exact hl.out.one_lt.ne hz
  have hQ0 : Nat.card (G ⧸ T) ≠ 0 := Nat.card_pos.ne'
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup T, padicValNat.mul hQ0 hT0,
    padicValNat.eq_zero_of_not_dvd hQ, zero_add, ha, padicValNat.prime_pow]

open Places ZetaSB PicDescent RR

section Pic

section Descent

end Descent

end Pic

end RamanujanPetersson.CoreA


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

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] (R0 : Type) [CommRing R0] [IsDedekindDomain R0]
  [Algebra R0 K] [IsFractionRing R0 K]

/-- The divisibility condition is independent of the Dedekind model `B` of the integral closure of `R0` in `M`. -/
theorem forall_dvd_congr_range {M : IntermediateField K (AlgebraicClosure K)}
    [IsDedekindDomain (integralClosure R0 M)] [IsFractionRing (integralClosure R0 M) M]
    {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra B M] [IsFractionRing B M]
    (hB : ∀ x : M, IsIntegral R0 x ↔ x ∈ (algebraMap B M).range) (n : ℤ) (a : M) :
    (∀ v : HeightOneSpectrum B, n ∣ WithZero.log (v.valuation M a)) ↔
      ∀ v : HeightOneSpectrum (integralClosure R0 M), n ∣ WithZero.log (v.valuation M a) := by
  have hBinj : Function.Injective (algebraMap B M) := IsFractionRing.injective B M
  have hrange : (integralClosure R0 M).toSubring = (algebraMap B M).range :=
    Subring.ext fun x => hB x
  let e1 : integralClosure R0 M ≃+* (algebraMap B M).range := RingEquiv.subringCongr hrange
  let e2 : B ≃+* (algebraMap B M).range := RingEquiv.ofBijective (algebraMap B M).rangeRestrict
    ⟨fun x y hxy => hBinj (congrArg Subtype.val hxy), RingHom.rangeRestrict_surjective _⟩
  let eR : integralClosure R0 M ≃+* B := e1.trans e2.symm
  have heR : ∀ x, algebraMap B M (eR x) = algebraMap (integralClosure R0 M) M x := fun x =>
    congrArg Subtype.val (e2.apply_symm_apply (e1 x))
  have heR' : ∀ b, algebraMap (integralClosure R0 M) M (eR.symm b) = algebraMap B M b := fun b => by
    rw [← heR, RingEquiv.apply_symm_apply]
  constructor
  · intro hv v
    have h1 := hv (HeightOneSpectrum.comap (eR.symm : B →+* integralClosure R0 M) eR.symm.surjective v)
    rwa [valuation_comap eR.symm heR' v] at h1
  · intro hv v
    have h1 := hv (HeightOneSpectrum.comap (eR : integralClosure R0 M →+* B) eR.surjective v)
    rwa [valuation_comap eR heR v] at h1

end GenericInf

/-! ## The curve instance: `R0 = Rinf` -/

section GenericC

open PicDescent Places

end GenericC

section InfC

open PicDescent Places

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

theorem pow_mod_eq_of_pow_eq_one {L : Type*} [Monoid L] {u : L} {M : ℕ} (hM : u ^ M = 1) (k : ℕ) :
    u ^ (k % M) = u ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k M]
  rw [pow_add, pow_mul, hM, one_pow, mul_one]

theorem coprime_pow_sub_one {r m : ℕ} (hr : 0 < r) (hm : 0 < m) : Nat.Coprime r (r ^ m - 1) := by
  have h1 : 1 ≤ r ^ m := Nat.one_le_pow _ _ hr
  have h2 : Nat.Coprime (r ^ m - 1) (r ^ m - 1 + 1) :=
    Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  rw [Nat.sub_add_cancel h1] at h2
  exact (h2.coprime_dvd_right (dvd_pow_self r hm.ne')).symm

theorem coe_unit_ne_zero {A K : Type} [CommRing A] [Field K] [Algebra A K] (α : (maxUnram A K)ˣ) :
    ((α : maxUnram A K) : AlgebraicClosure K) ≠ 0 := by
  exact_mod_cast α.ne_zero

end Generic

section Curve

section PsiMap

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

theorem units_map_aut_inv {K E : Type} [Field K] [Field E] [Algebra K E] (φ : E ≃ₐ[K] E) (α : Eˣ) :
    Units.map (φ : E →* E) (Units.map ((φ⁻¹ : E ≃ₐ[K] E) : E →* E) α) = α :=
  Units.ext (φ.apply_symm_apply (α : E))

theorem exists_inv_of_coprime {r N : ℕ} (hcop : Nat.Coprime r N) : ∃ q' : ZMod N, (r : ZMod N) * q' = 1 :=
  ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod N)ˣ), by rw [← ZMod.coe_unitOfCoprime _ hcop, Units.mul_inv]⟩

end Generic

section ParFrob

end ParFrob

section DivFrob

end DivFrob

section FrobPic

end FrobPic

section Curve

section PsiFrob

end PsiFrob

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CP4a_Bridge =====
section

/-!
# S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)

* `tatePicN`: the CoreA Tate coordinates at level `n` as a map `(ℤ/l^n)^s → Pic⁰(X̄)[l^n]`; bijective when
  `A = Pic(X̄)[l^∞]` is divisible (CB1), and `π` acts by `M mod l^n` (`tatePic_frob`).
* `CoreBHyp`: Core B (CB1 + CB2) as an explicit `Prop`: `A` is `l`-divisible, and every CoreA Tate matrix of `π`
  has characteristic polynomial `Π (X - ω_i) ∈ ℤ[X]` for the zeta roots `ω`.
* `trace_of_picEquiv`: for any `ZMod (l^n)`-module `H` with an additive `Φ : H ≃ Pic⁰(X̄)[l^n]` such that
  `π (Φ (f x)) = q Φ x`, `Tr(f^m | H) = 1 + q^m - N_m` (via `exists_tateEquivN`, `coords_key`, `trace_pow_of_coords`).
* `trace_frobPar` (review R4): with the F-equivariant Kummer isomorphism `H¹_par ≃ Pic⁰(X̄)[l^n]` (S4-Kummer),
  `Tr(F^m | H¹_par(Ū, ℤ/l^n)) = 1 + q^m - N_m` for the geometric Frobenius `F`, all `m ≥ 1`.
-/

set_option autoImplicit false

open Polynomial Matrix

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer

section LinAlg

variable {R : Type*} [CommRing R] {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

theorem conj_pow' (e : M₁ ≃ₗ[R] M₂) (f : Module.End R M₁) (m : ℕ) : e.conj (f ^ m) = e.conj f ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, LinearEquiv.conj_id]; rfl
  | succ m ih => rw [pow_succ, Module.End.mul_eq_comp, LinearEquiv.conj_comp, ih, pow_succ, Module.End.mul_eq_comp]

theorem toLin'_pow' {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n R) (m : ℕ) :
    Matrix.toLin' (G ^ m) = Matrix.toLin' G ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
  | succ m ih => rw [pow_succ, Matrix.toLin'_mul, ih, pow_succ, Module.End.mul_eq_comp]

end LinAlg

section Abstract

variable {H : Type*} [AddCommGroup H] {L : ℕ} [Module (ZMod L) H] {s : ℕ}

/-- Transport of `π (Φ (f x)) = q Φ x` and `π (E v) = E (Mn v)` to coordinates: `Mn (Ψ (f x)) = q Ψ x`. -/
theorem coords_key {X G : Type*} [AddCommGroup X] [AddCommGroup G] {P : AddSubgroup G}
    (Φ : X ≃+ P) (E : (Fin s → ZMod L) ≃+ P) (f : X → X) (π : G →+ G) (Mn : Matrix (Fin s) (Fin s) (ZMod L))
    (q : ℕ) (hΦ : ∀ x, π (Φ (f x) : G) = q • (Φ x : G)) (hE : ∀ v, π (E v : G) = (E (Mn *ᵥ v) : G)) (x : X) :
    Mn *ᵥ (Φ.trans E.symm) (f x) = (q : ZMod L) • (Φ.trans E.symm) x := by
  rw [Nat.cast_smul_eq_nsmul]
  apply E.injective
  apply Subtype.ext
  rw [← hE, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, map_nsmul, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply, AddSubgroup.coe_nsmul]
  exact hΦ x

end Abstract

section Tate

end Tate

section Frob

end Frob

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_TrExact =====
section

/-!
# S4-CP4a, part d1: traces are additive along short exact sequences of free modules

`trace_eq_add_of_exact`: for `0 → P → M → Q → 0` exact (`P`, `Q` finite free over a commutative ring) and
compatible endomorphisms `fP, f, fQ`, `Tr f = Tr fP + Tr fQ` (the sequence splits since `Q` is projective; in the
split coordinates `f` is block upper triangular, and the off-diagonal block has trace `0`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.CP4a

variable {R : Type*} [CommRing R] {P M Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]

/-- A short exact sequence `0 → P → M → Q → 0` with `Q` projective splits: `P × Q ≃ M`. -/
theorem exists_split_of_exact [Module.Projective R Q] (i : P →ₗ[R] M) (π : M →ₗ[R] Q)
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : LinearMap.range i = LinearMap.ker π) :
    ∃ e : (P × Q) ≃ₗ[R] M, (∀ p, e (p, 0) = i p) ∧ ∀ x, π x = (e.symm x).2 := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hs' : ∀ q, π (s q) = q := fun q => LinearMap.congr_fun hs q
  have hπi : ∀ p, π (i p) = 0 := fun p => LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self i p)
  have he0 : Function.Bijective (i.coprod s) := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr ?_
      rintro ⟨p, q⟩ h
      rw [LinearMap.coprod_apply] at h
      have hq : q = 0 := by
        have h1 := congrArg π h
        rwa [map_add, hπi, hs', zero_add, map_zero] at h1
      subst hq
      rw [map_zero, add_zero] at h
      rw [(injective_iff_map_eq_zero i).mp hi p h]
      rfl
    · intro x
      have hx : x - s (π x) ∈ LinearMap.range i := by
        rw [hex, LinearMap.mem_ker, map_sub, hs', sub_self]
      obtain ⟨p, hp⟩ := hx
      exact ⟨(p, π x), by rw [LinearMap.coprod_apply, hp, sub_add_cancel]⟩
  refine ⟨LinearEquiv.ofBijective _ he0, fun p => ?_, fun x => ?_⟩
  · rw [LinearEquiv.ofBijective_apply, LinearMap.coprod_apply, map_zero, add_zero]
  · obtain ⟨y, rfl⟩ := (LinearEquiv.ofBijective _ he0).surjective x
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.ofBijective_apply, LinearMap.coprod_apply, map_add, hπi, hs',
      zero_add]

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Les =====
section

/-!
# S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)

* `trace_les` / `trace_les_pow`: for an exact `0 → H₀ → B → C → P → 0` with compatible endomorphisms
  (`H₀`, `B / H₀`, `P` finite free), `Tr(f_C^m) = Tr(f_B^m) - Tr(f_{H₀}^m) + Tr(f_P^m)`.
* `trace_funLeft`: the trace of `b ↦ b ∘ σ` on `S → R` is `#{s | σ s = s}`.
* Constant coefficients (`Representation.trivial k G k`, generic profinite-style `G`, `Γ`, boundary `I`):
  `trace_frobH0_triv` (`= 1`), `trace_frobBdry_triv` (`= #Fix(τ^m)`), `trace_frobH2c_triv` (`= χ^m`),
  `trace_frobH1c_triv`: `Tr(F^m | H¹_c) = #Fix(τ^m) - 1 + Tr(F^m | H¹_par)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.CP4a

open CurveCoh

section Abstract

variable {R : Type*} [CommRing R]

theorem pow_apply_comm {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (g : M₁ →ₗ[R] M₂) (f₁ : Module.End R M₁) (f₂ : Module.End R M₂) (h : ∀ x, f₂ (g x) = g (f₁ x))
    (m : ℕ) (x : M₁) : (f₂ ^ m) (g x) = g ((f₁ ^ m) x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [pow_succ, Module.End.mul_apply, h, ih, pow_succ, Module.End.mul_apply]

theorem conj_pow_les {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (f : Module.End R M₁) (m : ℕ) : e.conj (f ^ m) = e.conj f ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, LinearEquiv.conj_id]; rfl
  | succ m ih => rw [pow_succ, Module.End.mul_eq_comp, LinearEquiv.conj_comp, ih, pow_succ, Module.End.mul_eq_comp]

theorem exact_codRestrict {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (p : Submodule R M₃)
    (hp : ∀ x, g x ∈ p) (h : Function.Exact f g) : Function.Exact f (LinearMap.codRestrict p g hp) := fun y => by
  rw [← h y, Subtype.ext_iff]
  exact Iff.rfl

theorem surjective_codRestrict {M₂ M₃ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (g : M₂ →ₗ[R] M₃) (p : Submodule R M₃) (hp : ∀ x, g x ∈ p) (h : LinearMap.range g = p) :
    Function.Surjective (LinearMap.codRestrict p g hp) := by
  rintro ⟨y, hy⟩
  rw [← h] at hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  exact ⟨x, rfl⟩

theorem funLeft_pow {S : Type*} (σ : S → S) (m : ℕ) :
    LinearMap.funLeft R R σ ^ m = LinearMap.funLeft R R σ^[m] := by
  induction m with
  | zero => exact LinearMap.ext fun _ => rfl
  | succ m ih =>
    rw [pow_succ', ih, Function.iterate_succ, LinearMap.funLeft_comp]
    rfl

/-- **Permutation trace**: `Tr(b ↦ b ∘ σ | S → R) = #{s | σ s = s}`. -/
theorem trace_funLeft {S : Type*} [Fintype S] [DecidableEq S] (σ : S → S) :
    LinearMap.trace R (S → R) (LinearMap.funLeft R R σ) =
      ((Finset.univ.filter fun s => σ s = s).card : R) := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R S), LinearMap.toMatrix_eq_toMatrix', Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix'_apply, LinearMap.funLeft_apply, Pi.single_apply]
  rw [Finset.sum_boole]

theorem trace_one_of_equiv {M₁ : Type*} [AddCommGroup M₁] [Module R M₁] (e : M₁ ≃ₗ[R] R) :
    LinearMap.trace R M₁ 1 = 1 := by
  have := Module.Free.of_equiv e.symm
  have := Module.Finite.equiv e.symm
  rw [LinearMap.trace_one, e.finrank_eq]
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [Module.finrank_self, Nat.cast_one]

/-- Arithmetic of the Lefschetz combination `Tr(H²_c) - Tr(H¹_c)`. -/
theorem lefschetz_combine (q Nm fix m : ℕ) {t2 t1 : R} (h2 : t2 = (q : R) ^ m)
    (h1 : t1 = (fix : R) - 1 + (((1 + (q : ℤ) ^ m - (Nm : ℤ)) : ℤ) : R)) : t2 - t1 = (Nm : R) - (fix : R) := by
  rw [h2, h1]
  push_cast
  ring

end Abstract

section Pair

end Pair

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Lift =====
section

/-!
# S4-CP4a, part f4: inertia lifting (`BdryLift`) holds

* `exists_mul_mem_inertia` (abstract, profinite): if `H` acts on `B` with invariants `A'` and `g₁` acts trivially on
  `A' / (P ∩ A')`, then some `g₁ h` (`h ∈ H`) lies in the inertia group of `P`.
* `exists_prime_comap_eq`: lying over along an injective integral algebra map.
* `bdryLift`: `BdryLift A K R0` for every chart ring `R0`: inertia groups of finite levels `L ≤ K_U` at nonzero primes
  are restrictions of inertia groups of boundary primes of the pro-chart.
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section AbsLift

variable {G B A' : Type*} [Group G] [CommRing B] [MulSemiringAction G B] [TopologicalSpace G]
  (H : Subgroup G) [CommRing A'] [Algebra A' B] [SMulCommClass H A' B] [Algebra.IsInvariant A' B H]
  [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul H B]

/-- **Abstract inertia lifting**: if `g₁` acts trivially on `A' / (P ∩ A')` (`A' = B^H`, `H` profinite), then
`g₁ h ∈ I(P)` for some `h ∈ H`. -/
theorem exists_mul_mem_inertia (P : Ideal B) [hP : P.IsPrime] (g1 : G)
    (hg1 : ∀ a : A', g1 • algebraMap A' B a - algebraMap A' B a ∈ P) :
    ∃ h : H, ∀ b : B, (g1 * (h : G)) • b - b ∈ P := by
  have hmem : ∀ a : A', g1 • algebraMap A' B a ∈ P ↔ algebraMap A' B a ∈ P := by
    intro a
    constructor
    · intro h
      have h2 := P.sub_mem h (hg1 a)
      rwa [sub_sub_cancel] at h2
    · intro h
      have h2 := P.add_mem (hg1 a) h
      rwa [sub_add_cancel] at h2
  haveI : (g1⁻¹ • P).IsPrime := Ideal.IsPrime.smul g1⁻¹
  have hunder : P.under A' = (g1⁻¹ • P).under A' := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap]
    rw [Ideal.mem_inv_pointwise_smul_iff, hmem]
  obtain ⟨h1, hh1⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := H) P (g1⁻¹ • P) hunder
  have hh1' : ((h1 : G) • P) = g1⁻¹ • P := by
    rw [hh1]
    rfl
  have hstab : (g1 * (h1 : G)) • P = P := by
    rw [mul_smul, hh1', smul_inv_smul]
  have hin : ∀ x, (g1 * (h1 : G)) • x ∈ P ↔ x ∈ P := by
    intro x
    constructor
    · intro hx
      have h' : (g1 * (h1 : G)) • x ∈ (g1 * (h1 : G)) • P := by rw [hstab]; exact hx
      have h'' := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 h'
      rwa [inv_smul_smul] at h''
    · intro hx
      have h' := Ideal.smul_mem_pointwise_smul (g1 * (h1 : G)) x P hx
      rwa [hstab] at h'
  have hPP : P = P.map (MulSemiringAction.toRingEquiv G B (g1 * (h1 : G)) : B →+* B) := by
    ext x
    change x ∈ P ↔ x ∈ Ideal.map (MulSemiringAction.toRingEquiv G B (g1 * (h1 : G))) P
    rw [Ideal.mem_map_of_equiv]
    constructor
    · intro hx
      refine ⟨(g1 * (h1 : G))⁻¹ • x, (hin _).1 ?_, smul_inv_smul (g1 * (h1 : G)) x⟩
      rwa [smul_inv_smul]
    · rintro ⟨y, hy, rfl⟩
      exact (hin y).2 hy
  have hg2a : ∀ a : A', (g1 * (h1 : G)) • algebraMap A' B a - algebraMap A' B a ∈ P := by
    intro a
    have h := smul_algebraMap (A := B) h1 a
    have h' : (g1 * (h1 : G)) • algebraMap A' B a = g1 • algebraMap A' B a := by
      rw [mul_smul]
      exact congrArg (g1 • ·) h
    rw [h']
    exact hg1 a
  let σ0 : (B ⧸ P) ≃+* (B ⧸ P) := Ideal.quotientEquiv P P (MulSemiringAction.toRingEquiv G B (g1 * (h1 : G))) hPP
  have hσ0 : ∀ b, σ0 (Ideal.Quotient.mk P b) = Ideal.Quotient.mk P ((g1 * (h1 : G)) • b) := fun b => rfl
  let σ : (B ⧸ P) ≃ₐ[A' ⧸ P.under A'] (B ⧸ P) := AlgEquiv.ofRingEquiv (f := σ0) (fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change σ0 (Ideal.Quotient.mk P (algebraMap A' B a)) = Ideal.Quotient.mk P (algebraMap A' B a)
    rw [hσ0]
    exact Ideal.Quotient.eq.2 (hg2a a))
  obtain ⟨⟨h2, hh2⟩, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) (P.under A') P σ
  have key : ∀ b, Ideal.Quotient.mk P (h2 • b) = Ideal.Quotient.mk P ((g1 * (h1 : G)) • b) := by
    intro b
    have h3 : Ideal.Quotient.mk P (h2 • b) = σ (Ideal.Quotient.mk P b) := by
      rw [← hσ]
      rfl
    rw [h3]
    rfl
  refine ⟨h1 * h2⁻¹, fun b => ?_⟩
  have h3 := Ideal.Quotient.eq.1 (key (h2⁻¹ • b))
  rw [smul_inv_smul] at h3
  have h4 : (g1 * ((h1 * h2⁻¹ : H) : G)) • b = (g1 * (h1 : G)) • (h2⁻¹ • b) := by
    show (g1 * ((h1 : G) * ((h2⁻¹ : H) : G))) • b = (g1 * (h1 : G)) • (((h2⁻¹ : H) : G) • b)
    rw [← mul_assoc, mul_smul]
  rw [h4]
  have h5 := P.neg_mem h3
  rwa [neg_sub] at h5

end AbsLift

section AbsLiftFix

end AbsLiftFix

/-- Lying over along an injective `R0`-algebra map into an integral `R0`-algebra. -/
theorem exists_prime_comap_eq {R0 R S : Type*} [CommRing R0] [CommRing R] [CommRing S] [Algebra R0 R]
    [Algebra R0 S] [Algebra.IsIntegral R0 S] (f : R →ₐ[R0] S) (hf : Function.Injective f) (Q : Ideal R)
    [Q.IsPrime] : ∃ P : Ideal S, P.IsPrime ∧ P.comap f = Q := by
  letI : Algebra R S := f.toRingHom.toAlgebra
  haveI : IsScalarTower R0 R S := IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  haveI : Algebra.IsIntegral R S := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := R0) x).tower_top⟩
  obtain ⟨P, -, hP, hPQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal S) (by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot] at hx
    have hx0 : x = 0 := hf (by rw [map_zero]; exact hx)
    rw [hx0]
    exact Q.zero_mem)
  exact ⟨P, hP, hPQ⟩

section Concrete

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

/-- A Frobenius-type lift: every `τ ∈ Gal(L/K)` extends to `π₁(U)`. -/
theorem exists_lift_level {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    (τ : L ≃ₐ[K] L) : ∃ g1 : Pi1 A K, ∀ y : L,
      g1 (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU (τ y) := by
  letI : Algebra L (maxUnram A K) := (IntermediateField.inclusion hLU).toAlgebra
  haveI : IsScalarTower K L (maxUnram A K) := IsScalarTower.of_algHom (IntermediateField.inclusion hLU)
  exact ⟨τ.liftNormal (maxUnram A K), fun y => AlgEquiv.liftNormal_commutes τ (maxUnram A K) y⟩

end Concrete

end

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

theorem pow_pow_iter {M : Type*} [Monoid M] {x : M} {n : ℕ} (h : x ^ n = x) (b : ℕ) : x ^ n ^ b = x := by
  induction b with
  | zero => rw [pow_zero, pow_one]
  | succ b ih => rw [pow_succ, pow_mul, ih, h]

end FrobSet

section Exist

end Exist

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_ArtinSchreier_Field =====
section

/-!
# S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace ArtinSchreier

section Basic

variable (Fq : Type) [Field Fq] [Fintype Fq]

/-- In a field containing `F_q`, the solutions of `z^q = z` are the elements of `F_q`. -/
theorem exists_algebraMap_eq_of_pow_card {F : Type} [Field F] [Algebra Fq F] {z : F}
    (hz : z ^ Fintype.card Fq = z) : ∃ c : Fq, algebraMap Fq F c = z := by
  classical
  by_contra h
  push_neg at h
  set P : F[X] := X ^ Fintype.card Fq - X with hPdef
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F (one_lt_card Fq)
  have hdeg : P.natDegree = Fintype.card Fq :=
    FiniteField.X_pow_card_sub_X_natDegree_eq F (one_lt_card Fq)
  have hroot : ∀ w : F, w ^ Fintype.card Fq = w → w ∈ P.roots.toFinset := by
    intro w hw
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, hPdef]
    simp [hw]
  have hsub : insert z (Finset.univ.image (algebraMap Fq F)) ⊆ P.roots.toFinset := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | ⟨c, -, rfl⟩
    · exact hroot _ hz
    · exact hroot _ (by rw [← map_pow, FiniteField.pow_card])
  have hz' : z ∉ Finset.univ.image (algebraMap Fq F) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact h
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hz', Finset.card_image_of_injective _ (algebraMap Fq F).injective,
    Finset.card_univ] at hcard
  have h2 := (Multiset.toFinset_card_le P.roots).trans (card_roots' P)
  omega

end Basic

section Field

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]

/-- The Artin-Schreier polynomial `X^q - X + f`: its roots `y` satisfy `y - y^q = f`
(Katz's sign-changed Artin-Schreier map `x ↦ x - x^q`). -/
noncomputable def asPoly (f : A) : K[X] := X ^ Fintype.card Fq - X + C (algebraMap A K f)

theorem cast_card_eq_zero : ((Fintype.card Fq : ℕ) : K) = 0 := by
  rw [← map_natCast (algebraMap Fq K), FiniteField.cast_card_eq_zero, map_zero]

theorem asPoly_ne_zero (f : A) : asPoly Fq A K f ≠ 0 := by
  intro h
  have := congrArg natDegree h
  rw [asPoly, natDegree_add_C, FiniteField.X_pow_card_sub_X_natDegree_eq K (one_lt_card Fq),
    natDegree_zero] at this
  exact (Nat.zero_lt_of_lt (one_lt_card Fq)).ne' this

theorem asPoly_separable (f : A) : (asPoly Fq A K f).Separable := by
  refine ⟨0, -1, ?_⟩
  have hd : derivative (asPoly Fq A K f) = -1 := by
    simp [asPoly, derivative_X_pow, cast_card_eq_zero Fq K]
  rw [hd]
  ring

/-- The splitting field of `X^q - X + f` inside `K̄`. -/
noncomputable def asField (f : A) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K ((asPoly Fq A K f).rootSet (AlgebraicClosure K))

instance asField_isSplittingField (f : A) :
    (asPoly Fq A K f).IsSplittingField K (asField Fq A K f) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance asField_finiteDimensional (f : A) : FiniteDimensional K (asField Fq A K f) :=
  IsSplittingField.finiteDimensional _ (asPoly Fq A K f)

instance asField_isGalois (f : A) : IsGalois K (asField Fq A K f) :=
  IsGalois.of_separable_splitting_field (asPoly_separable Fq A K f)

end Field

end ArtinSchreier
end RamanujanPetersson


end

-- ===== S4.Def_RP_ArtinSchreier =====
section

/-!
# S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)

For `f ∈ A` the roots `y` of `X^q - X + f` (`y - y^q = f`) lie in `K_U` (part 1), and `σ ↦ σ y - y ∈ F_q`
is a continuous character `asChar : π₁(U) → F_q`. At an arithmetic Frobenius of a closed point `P` its value is
`-Tr_{k(P)/F_q}(f mod P)`; at the geometric Frobenius it is `+Tr` (Katz's `ψ(Tr f(x))`).
`L_ψ(f)` is the rank-one lisse sheaf `σ ↦ ψ(asVal σ)`; its eigenvalues are `q`-th roots of unity,
so it is pure of weight `0`. Coefficients: any commutative ring, e.g. `Z_l[ζ_p]` with `ψ_q = ψ ∘ Tr_{F_q/F_p}`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace ArtinSchreier

section Char

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]

theorem sub_pow_card {R : Type} [CommRing R] [Algebra Fq R] (a b : R) :
    (a - b) ^ Fintype.card Fq = a ^ Fintype.card Fq - b ^ Fintype.card Fq := by
  have hF : ∀ x : R, FiniteField.frobeniusAlgHom Fq R x = x ^ Fintype.card Fq := fun _ => rfl
  rw [← hF, map_sub, hF, hF]

theorem natDegree_asPoly (f : A) : (asPoly Fq A K f).natDegree = Fintype.card Fq := by
  rw [asPoly, natDegree_add_C, FiniteField.X_pow_card_sub_X_natDegree_eq K (one_lt_card Fq)]

theorem exists_root (f : A) : ∃ y, y ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K) := by
  have hdeg : (asPoly Fq A K f).degree ≠ 0 := by
    rw [degree_eq_natDegree (asPoly_ne_zero Fq A K f), natDegree_asPoly]
    exact_mod_cast (Nat.zero_lt_of_lt (one_lt_card Fq)).ne'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (AlgebraicClosure K)
    (algebraMap K (AlgebraicClosure K)).injective _ hdeg
  exact ⟨y, mem_rootSet.2 ⟨asPoly_ne_zero Fq A K f, hy⟩⟩

/-- A chosen root of `X^q - X + f` in `K̄`. -/
noncomputable def asRoot (f : A) : AlgebraicClosure K := (exists_root Fq A K f).choose

theorem asRoot_mem (f : A) : asRoot Fq A K f ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K) :=
  (exists_root Fq A K f).choose_spec

/-- The constants `F_q` inside `K_U`. -/
noncomputable def cU (c : Fq) : maxUnram A K := algebraMap K (maxUnram A K) (algebraMap Fq K c)

theorem coe_cU (c : Fq) : (cU Fq A K c : AlgebraicClosure K) = algebraMap Fq (AlgebraicClosure K) c := by
  show algebraMap K (AlgebraicClosure K) (algebraMap Fq K c) = _
  rw [← IsScalarTower.algebraMap_apply]

theorem cU_injective : Function.Injective (cU Fq A K) :=
  (algebraMap K (maxUnram A K)).injective.comp (algebraMap Fq K).injective

theorem cU_add (c d : Fq) : cU Fq A K (c + d) = cU Fq A K c + cU Fq A K d := by
  simp only [cU, map_add]

theorem map_cU (σ : Pi1 A K) (c : Fq) : σ (cU Fq A K c) = cU Fq A K c := σ.commutes _

end Char

section Trace

end Trace

section Sheaf

end Sheaf

section Zeta

end Zeta

end ArtinSchreier
end RamanujanPetersson


end


