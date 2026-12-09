-- Prove2me | Definitions.hex_54.hex_34.Def_RPLib_FX_Lisse2D_013
-- name    : RPLib_FX_Lisse2D_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:43:04.947057+00:00
-- url     : https://prove2.me/theorems/5434064e-8d1c-5dc0-8ac1-8fd6c1591c90
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 013
-- statement:
--   File 013 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
--   * `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
--   * `S3.SB_Count`: Twisted orbit counting (obligation E2, abstract part)
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
--   * `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
--   * `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
--   * `S4.Def_RP_PicDescent_D2`: S4-PicDescent, part D2: unramified Dedekind extensions, generic
--   * `S4.Def_RP_CoreA_Fin`: S4-CoreA part F1: `A[l]` is finite
--   * `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
--   * `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
--   * `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
--   * `S4.Def_RP_CoreA_ValZ`: S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`
--   * `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
--   * `S4.Def_RP_JacRRFam_C`: Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains
--   * `S4.Def_RP_IsogDegA_Fib1`: S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
--   * `S4.Def_RP_IsogDegA_Fib2`: S4-IsogDegA, file Fib2: generic fibre count, part 2 (lower bound via going-up, exact count)
--   * `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
--   * `S4.Def_RP_JacSymA_B`: S4-JacSymA, file B: the `k`-points of the chart `Sym^g X` (lemma L8 of S4_COREB_ROUTE.md)
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacLaw_Pres`: S4-JacLaw, file O4b: the Δ-ratio presentation of `B ⧸ (s)`
--   * `S4.Def_RP_JacLaw_MonPts`: S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division
--   * `S4.Def_RP_JacLaw_Bridge`: S4-JacLaw, file O10a: open immersions from maps that are inverse at points
--   * `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
--   * `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
--   * `S4.Def_RP_JacChunkA_Val`: Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid
--   * `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
--   * `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
--   * `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
--   * `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
--   * `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
--   * `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
--   * `S4.Def_RP_JacSymB_ExistAlg`: S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)
--   * `S4.Def_RP_DegPoly`: Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)
--   * `S4.Def_RP_IsogDegA_FF`: S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)
--   * `S4.Def_RP_JacDivisors_M`: S4-JacDivisors M (O14, step E1: rational maps into proper targets are defined in codimension one)
--   * `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
--   * `S4.Def_RP_IsogDegA_Trans`: S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`
--   * `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
--   * `S4.Def_RP_IntersectA_Fam`: S4-IntersectA, file Fam: the family of translated intersections over `A^g`
--   * `S4.Def_RP_IntersectB_Aff`: S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)
--   * `S4.Def_RP_IntersectB_Gen`: S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)
--   * `S4.Def_RP_JacDivisors_N`: S4-JacDivisors N (O14, steps E6-E7: a prime divisor through `Δ x` meets any morphism in codimension one)
--   * `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
--   * `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
--   * `S4.Def_RP_JacDivisors_F`: S4-JacDivisors F (O8: finite free resolutions)
--   * `S4.Def_RP_IntersectB_Prime`: S4-IntersectB, file Prime: prime divisors as locally principal ideal sheaves (O6)
--   * `S4.Def_RP_IntersectB_Form2`: S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)
--   * `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
--   * `S4.Def_RP_IntersectC_Len`: S4-IntersectC, file Len: length under a finite flat endomorphism (L35, O2)
--   * `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
--   * `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
--   * `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
--   * `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_DerT`: S4-IsogDegB, tangent vectors over a `k`-tower (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IntersectC_Dense`: S4-IntersectC, file Dense: translates of a separating divisor are dense (L36, O7)
--   * `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
--   * `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
--   * `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
--   * `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
--   * `S4.Def_RP_JacAlg_Res`: Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)
--   * `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
--   * `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
--   * `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
--   * `S4.Def_RP_PerfectCx_Z1Ex`: S4-PD (5), E2.1: locally constant 1-cocycles are exact under `H² = 0`
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
--   * `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
--   * `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
--   * `S4.Def_RP_Swan_LocQb`: S4-Swan (K2), part 9: the quotient formula `v(σ ϖH - ϖH) = ∑_{h ∈ H} v(σ h ϖ - ϖ)`
--   * `S4.Def_RP_TameInertia_Pole`: Tame inertia, part Pole: a pole element of order `≡ 1 mod N` (S4-PD item (2), T4)
--   * `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
--   * `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
--   * `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
--   * `S4.Def_RP_Lefschetz_PtBlk`: S4-Lefschetz, L5c2: the block point count (generic)
--   * `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
--   * `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
--   * `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
--   * `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
--   * `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
--   * `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
--   * `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
--   * `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
--   * `S4.Def_RP_Lefschetz_ZFin2`: S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_GOS_B_Hank`: S4-GOS-B, part Hank: an integer sequence with monic recurrences of bounded order modulo every `l ^ n`
--   * `S4.Def_RP_GOS_C_EUL`: S4-GOS-C, part EUL: the Euler characteristic of the perfect complex is `h²_c - h¹_c`
--   * `S4.Def_RP_EtOrth_GosAvg`: S4-EtOrth, part 13a (COUNT, generic): invariants versus coinvariants, `dim H²_c`
--   * `S4.Def_RP_EtLpsi_Sum`: S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`
--   * `S4.Def_RP_EtOrth_LFib`: S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`
--   * `S4.Def_RP_EtOrth_FovRel`: S4-EtOrth, part 8: FOV-REL in degrees `≤ 1`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_c8.hex_80.Def_RPLib_FX_Lisse2D_009
import Definitions.hex_57.hex_d7.Def_RPLib_FX_Lisse2D_010
import Definitions.hex_1a.hex_60.Def_RPLib_FX_Lisse2D_011

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 013

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
* `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
* `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
* `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
* `S3.SB_Count`: Twisted orbit counting (obligation E2, abstract part)
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
* `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
* `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
* `S4.Def_RP_PicDescent_D2`: S4-PicDescent, part D2: unramified Dedekind extensions, generic
* `S4.Def_RP_CoreA_Fin`: S4-CoreA part F1: `A[l]` is finite
* `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
* `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
* `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
* `S4.Def_RP_CoreA_ValZ`: S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`
* `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
* `S4.Def_RP_JacRRFam_C`: Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains
* `S4.Def_RP_IsogDegA_Fib1`: S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
* `S4.Def_RP_IsogDegA_Fib2`: S4-IsogDegA, file Fib2: generic fibre count, part 2 (lower bound via going-up, exact count)
* `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
* `S4.Def_RP_JacSymA_B`: S4-JacSymA, file B: the `k`-points of the chart `Sym^g X` (lemma L8 of S4_COREB_ROUTE.md)
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacLaw_Pres`: S4-JacLaw, file O4b: the Δ-ratio presentation of `B ⧸ (s)`
* `S4.Def_RP_JacLaw_MonPts`: S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division
* `S4.Def_RP_JacLaw_Bridge`: S4-JacLaw, file O10a: open immersions from maps that are inverse at points
* `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
* `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
* `S4.Def_RP_JacChunkA_Val`: Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid
* `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
* `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
* `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
* `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
* `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
* `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
* `S4.Def_RP_JacSymB_ExistAlg`: S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)
* `S4.Def_RP_DegPoly`: Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)
* `S4.Def_RP_IsogDegA_FF`: S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)
* `S4.Def_RP_JacDivisors_M`: S4-JacDivisors M (O14, step E1: rational maps into proper targets are defined in codimension one)
* `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `S4.Def_RP_IsogDegA_Trans`: S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`
* `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
* `S4.Def_RP_IntersectA_Fam`: S4-IntersectA, file Fam: the family of translated intersections over `A^g`
* `S4.Def_RP_IntersectB_Aff`: S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)
* `S4.Def_RP_IntersectB_Gen`: S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)
* `S4.Def_RP_JacDivisors_N`: S4-JacDivisors N (O14, steps E6-E7: a prime divisor through `Δ x` meets any morphism in codimension one)
* `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
* `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
* `S4.Def_RP_JacDivisors_F`: S4-JacDivisors F (O8: finite free resolutions)
* `S4.Def_RP_IntersectB_Prime`: S4-IntersectB, file Prime: prime divisors as locally principal ideal sheaves (O6)
* `S4.Def_RP_IntersectB_Form2`: S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)
* `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
* `S4.Def_RP_IntersectC_Len`: S4-IntersectC, file Len: length under a finite flat endomorphism (L35, O2)
* `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
* `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
* `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
* `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_DerT`: S4-IsogDegB, tangent vectors over a `k`-tower (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IntersectC_Dense`: S4-IntersectC, file Dense: translates of a separating divisor are dense (L36, O7)
* `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
* `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
* `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
* `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
* `S4.Def_RP_JacAlg_Res`: Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)
* `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
* `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
* `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
* `S4.Def_RP_PerfectCx_Z1Ex`: S4-PD (5), E2.1: locally constant 1-cocycles are exact under `H² = 0`
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
* `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
* `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
* `S4.Def_RP_Swan_LocQb`: S4-Swan (K2), part 9: the quotient formula `v(σ ϖH - ϖH) = ∑_{h ∈ H} v(σ h ϖ - ϖ)`
* `S4.Def_RP_TameInertia_Pole`: Tame inertia, part Pole: a pole element of order `≡ 1 mod N` (S4-PD item (2), T4)
* `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
* `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
* `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
* `S4.Def_RP_Lefschetz_PtBlk`: S4-Lefschetz, L5c2: the block point count (generic)
* `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
* `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
* `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
* `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
* `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
* `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
* `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
* `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
* `S4.Def_RP_Lefschetz_ZFin2`: S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)
* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_GOS_B_Hank`: S4-GOS-B, part Hank: an integer sequence with monic recurrences of bounded order modulo every `l ^ n`
* `S4.Def_RP_GOS_C_EUL`: S4-GOS-C, part EUL: the Euler characteristic of the perfect complex is `h²_c - h¹_c`
* `S4.Def_RP_EtOrth_GosAvg`: S4-EtOrth, part 13a (COUNT, generic): invariants versus coinvariants, `dim H²_c`
* `S4.Def_RP_EtLpsi_Sum`: S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`
* `S4.Def_RP_EtOrth_LFib`: S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`
* `S4.Def_RP_EtOrth_FovRel`: S4-EtOrth, part 8: FOV-REL in degrees `≤ 1`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_Tensor =====
section

/-!
# S4-EtSheaves, part 5: tensor products of etale sheaves

`EtSh Λ X` carries Mathlib's monoidal structure on sheaves (localisation of the pointwise tensor
product of presheaves; the small etale site has enough points, so sheafification is monoidal).
* stalks: `(F ⊗ G)_s ≅ F_s ⊗ G_s` (`stalkTensIso`);
* constant sheaves: `M_X ⊗ N_X ≅ (M ⊗ N)_X` (`constTensIso`);
* for an etale `g : U ⟶ X`, `g^*` is restriction along `etComp g : U.Etale ⥤ X.Etale`
  (`sheafifyPullIso`: `g^* ∘ sheafify ≅ sheafify ∘ restriction`, from uniqueness of left adjoints),
  hence `g^*(F ⊗ G) ≅ g^*F ⊗ g^*G` (`pullTensIso`);
* `IsLisse.tens`: lisse ⊗ lisse is lisse; `IsLocConst.tens` likewise.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section Etale

end Etale

variable {X : Scheme.{u}} {Λ}

/-- **Lisse ⊗ lisse is lisse.** -/
theorem IsLisse.tens {F G : EtSh Λ X} (hF : IsLisse Λ F) (hG : IsLisse Λ G) :
    IsLisse Λ (F ⊗ G) := by
  intro x
  obtain ⟨U, u, hu, M, hM, ⟨e⟩⟩ := hF x
  obtain ⟨V, v, hv, N, hN, ⟨e'⟩⟩ := hG x
  obtain ⟨W, w, hw, a, b, ha, hb⟩ := exists_common_refinement U V u v (hv.trans hu.symm)
  have : Etale W.hom := W.prop
  refine ⟨W, w, hw.trans hu, M ⊗ N, ?_, ⟨pullTensIso Λ W.hom F G ≪≫ tensorIso
    ((pullCongr Λ ha).app F ≪≫ restrictLocalIso U M e a)
    ((pullCongr Λ hb).app G ≪≫ restrictLocalIso V N e' b) ≪≫ constTensIso Λ W.left M N⟩⟩
  change Module.Finite Λ (TensorProduct Λ M N)
  infer_instance

end RamanujanPetersson.EtSheaves

end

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

/-! ## The cone: compactly supported `H¹` -/

variable {S : Type} (I : S → Subgroup G)

/-! ## The maps of the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0` -/

/-! ## Frobenius operators -/

section Frob

variable [IsTopologicalGroup G] [hΓ : Γ.Normal]

/-- Frobenius on `H⁰`: `m ↦ ρ(ψ) m`. -/
def frobH0 (ψ : G) : H0 ρ Γ →ₗ[k] H0 ρ Γ :=
  (ρ ψ).restrict (fun m hm => fun g => by
    show ρ g (ρ ψ m) = ρ ψ m
    rw [← rho_conj ρ Γ ψ g, (mem_H0 ρ Γ m).1 hm])

/-! ### Frobenius commutes with the exact sequence -/

end Frob

/-! ## Sanity: constant coefficients -/

section Constant

end Constant

end

end CurveCoh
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

/-- Constant coefficients: `H²_c = M_Γ = M` (the Tate twist `(-1)` lives in the Frobenius, see `frobH2c`). -/
noncomputable def h2cConstEquiv (htriv : ∀ g : Γ, ρ g = 1) : H2c ρ Γ ≃ₗ[k] M :=
  Submodule.quotEquivOfEqBot _ (coinvariantsKer_eq_bot ρ Γ htriv)

end Constant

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

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

variable {K p}

theorem mem_constLevel {k : ℕ} (hk : 0 < k) {x : AlgebraicClosure K} (hx : x ^ (p ^ k) = x) :
    x ∈ constLevel K p k := by
  refine IntermediateField.subset_adjoin _ _ ((mem_rootSet).2 ⟨FiniteField.X_pow_card_sub_X_ne_zero K
    (one_lt_pow_p hk), ?_⟩)
  simp [hx]

end Level

section Zeta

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

@[simp] theorem twist_apply (y : B →ₐ[Fq] L) (g : G) (b : B) : twist y g b = y (g • b) := rfl

theorem twist_twist (y : B →ₐ[Fq] L) (g h : G) : twist (twist y g) h = twist y (g * h) := by
  ext b; simp [mul_smul]

theorem twist_one (y : B →ₐ[Fq] L) : twist y (1 : G) = y := by
  ext b; simp

theorem comp_twist (φ : L →ₐ[Fq] L) (y : B →ₐ[Fq] L) (g : G) :
    φ.comp (twist y g) = twist (φ.comp y) g := rfl

variable (A : Type*) [CommRing A] [Algebra Fq A] [Algebra A B] [IsScalarTower Fq A B]

@[simp] theorem res_apply (y : B →ₐ[Fq] L) (a : A) : res A y a = y (algebraMap A B a) := rfl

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

theorem rI_mul_rI {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {H K L : Submodule R V}
    (hHK : H ≤ K) (hKL : K ≤ L) : rI H K * rI K L = rI H L :=
  AddSubgroup.relIndex_mul_relIndex _ _ _ hHK hKL

theorem rI_eq_one_iff {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {H K : Submodule R V} :
    rI H K = 1 ↔ K ≤ H := by
  unfold rI
  rw [AddSubgroup.relIndex_eq_one]
  rfl

end Index

/-! ### Exponential helpers -/

/-! ### Abstract data -/

namespace Data

/-! #### Divisors -/

/-! #### Balls, adeles and Riemann-Roch spaces -/

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

end Data

end RamanujanPetersson.RR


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

theorem sum_isoPoly (s : Finset ℂ) (c : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ∈ s) (m : ℕ) :
    ∑ z ∈ s, c z * (isoPoly s z₀).eval z * z ^ m = c z₀ * (isoPoly s z₀).eval z₀ * z₀ ^ m := by
  refine Finset.sum_eq_single_of_mem z₀ hz₀ fun z hz hne => ?_
  rw [isoPoly_eval_of_ne s z₀ z hz hne, mul_zero, zero_mul]

/-! ### (a) Vanishing -/

/-! ### (b) Growth -/

/-! ### (d) Sign forms -/

/-! ### (c) Multisets and integer multiplicities -/

/-! ### Sanity checks -/

end RamanujanPetersson.ExpSum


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

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {ι : Type*} [Fintype ι]

theorem ratMap_div (p d : Fq[X]) :
    ratMap Fq L (algebraMap Fq[X] (RatFunc Fq) p / algebraMap Fq[X] (RatFunc Fq) d) =
      algebraMap L[X] (RatFunc L) (p.map (algebraMap Fq L)) /
        algebraMap L[X] (RatFunc L) (d.map (algebraMap Fq L)) :=
  RatFunc.map_apply_div _ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (Polynomial.map_injective _ (algebraMap Fq L).injective)) p d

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

theorem trace_dualB (i j : Fin pb.dim) :
    Algebra.trace Fq L (dualB pb i * pb.basis j) = if j = i then 1 else 0 := by
  have := pb.finite
  have h := (Algebra.traceForm Fq L).apply_dualBasis_left (traceForm_nondegenerate Fq L) pb.basis i j
  rwa [Algebra.traceForm_apply] at h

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

theorem frobPow_apply (n : ℕ) (x : Ω) : frobPow Fq Ω n x = x ^ Fintype.card Fq ^ n := by
  induction n generalizing x with
  | zero => simp [frobPow]
  | succ n ih =>
    rw [frobPow, pow_succ, AlgHom.mul_apply, ← frobPow, ih, FiniteField.frobeniusAlgHom_apply,
      ← pow_mul, pow_succ']

theorem natDegree_galPoly {n : ℕ} (hn : n ≠ 0) :
    (galPoly Fq n).natDegree = Fintype.card Fq ^ n :=
  FiniteField.X_pow_card_pow_sub_X_natDegree_eq Fq hn Fintype.one_lt_card

theorem galPoly_separable {n : ℕ} (hn : n ≠ 0) : (galPoly Fq n).Separable := by
  have h : ((Fintype.card Fq ^ n : ℕ) : Fq) = 0 := by
    rw [Nat.cast_pow, FiniteField.cast_card_eq_zero, zero_pow hn]
  exact galois_poly_separable (ringChar Fq) _ (ringChar.dvd h)

end Frob

section Ext

section FF

end FF

end Ext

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

/-- **`Σ_{w | v} f(w | v) = [B : A]`** (all `e = 1`). -/
theorem sum_inertiaDeg [Module.Finite A B] [Module.Flat A B] [Algebra.EssFiniteType A B]
    [Algebra.FormallyUnramified A B] (v : HeightOneSpectrum A) :
    ∑ w ∈ (finite_under (B := B) v).toFinset, w.asIdeal.inertiaDeg A = Module.finrank A B := by
  classical
  letI : Fintype (v.asIdeal.primesOver B) := (IsDedekindDomain.primesOver_finite v.asIdeal B).fintype
  rw [← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal B]
  refine Finset.sum_bij (fun w hw => ⟨w.asIdeal, w.isPrime, ⟨?_⟩⟩) (fun _ _ => Finset.mem_univ _)
    (fun w1 _ w2 _ h => HeightOneSpectrum.ext (congrArg Subtype.val h)) (fun q _ => ?_) (fun w _ => ?_)
  · have hw' := (Set.Finite.mem_toFinset _).1 hw
    simp only [Set.mem_ofPred_eq] at hw'
    rw [← hw']
    rfl
  · have hq0 : q.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.ne_bot q.2
    haveI := q.2.1
    haveI := q.2.2
    refine ⟨⟨q.1, q.2.1, hq0⟩, (Set.Finite.mem_toFinset _).2 ?_, rfl⟩
    exact HeightOneSpectrum.ext (Ideal.LiesOver.over (P := q.1) (p := v.asIdeal)).symm
  · show _ = w.asIdeal.ramificationIdx A * w.asIdeal.inertiaDeg A
    rw [Ideal.ramificationIdx_eq_one w.asIdeal A, one_mul]

end Unram

section Equiv

end Equiv

end RamanujanPetersson.PicDescent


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

/-- Absorption: `D ≤ C + e * ⌈log_l D⌉` forces `D ≤ C + e * (8 * (C + e) + 2)`. -/
theorem le_of_le_add_mul_clog {l : ℕ} (hl : 2 ≤ l) {C e D : ℕ} (h : D ≤ C + e * Nat.clog l D) :
    D ≤ C + e * (8 * (C + e) + 2) := by
  set k := Nat.clog l D with hk
  suffices hk' : k ≤ 8 * (C + e) + 2 by
    calc D ≤ C + e * k := h
      _ ≤ C + e * (8 * (C + e) + 2) := by gcongr
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · omega
  have hD : 1 < D := by
    by_contra hD
    have : k = 0 := Nat.clog_of_right_le_one (by omega) l
    omega
  have hlt : l ^ (k - 1) < D := by
    have := Nat.pow_pred_clog_lt_self (b := l) (by omega) hD
    rwa [← hk, Nat.pred_eq_sub_one] at this
  have h2l : 2 ^ (k - 1) ≤ l ^ (k - 1) := Nat.pow_le_pow_left hl _
  have hsq := sq_le_four_mul_two_pow (k - 1)
  clear_value k
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hlt h2l hsq
  by_contra hcon
  rw [not_le] at hcon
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

theorem norm_geom_sum_sub_le {x : K} (hx : ‖x‖ = 1) (n : ℕ) :
    ‖∑ i ∈ range n, (x ^ i - 1)‖ ≤ ‖x - 1‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    (fun i _ => norm_pow_sub_one_le hx i)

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

variable {A : Type*} [AddCommGroup A]

/-- Every `A[l^k]` is finite. -/
theorem finite_torsion_pow {l : ℕ} (hfin : {x : A | l • x = 0}.Finite) (k : ℕ) :
    {x : A | l ^ k • x = 0}.Finite := by
  induction k with
  | zero => exact Set.Finite.subset (Set.finite_singleton 0) (fun x hx => by simpa using hx)
  | succ k ih =>
    have hpre : {x : A | l ^ (k + 1) • x = 0} = (fun x : A => l • x) ⁻¹' {x : A | l ^ k • x = 0} := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_preimage, pow_succ, mul_smul]
    rw [hpre]
    refine Set.Finite.preimage' ih (fun b _ => ?_)
    rcases (((fun x : A => l • x) ⁻¹' {b}).eq_empty_or_nonempty) with h | ⟨x0, hx0⟩
    · rw [h]; exact Set.finite_empty
    · refine Set.Finite.subset (hfin.image (fun t => x0 + t)) (fun x hx => ⟨x - x0, ?_, by abel⟩)
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hx0
      simp only [Set.mem_setOf_eq, smul_sub, hx, hx0, sub_self]

/-- `pi` maps `l^k A` into itself. -/
theorem map_mem_range_smulHom (pi : A →+ A) {n : ℕ} {x : A} (hx : x ∈ (smulHom A n).range) :
    pi x ∈ (smulHom A n).range := by
  obtain ⟨a, rfl⟩ := mem_range_smulHom.mp hx
  exact mem_range_smulHom.mpr ⟨pi a, (map_nsmul pi n a).symm⟩

section Stable

end Stable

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

/-- `D[l] → A[l]`. -/
def kerToTors (n l : ℕ) (x : (smulHom (smulHom A n).range l).ker) : {y : A // l • y = 0} :=
  ⟨((x : (smulHom A n).range) : A), by
    have h := x.2
    rw [AddMonoidHom.mem_ker, smulHom_apply] at h
    rw [← AddSubgroup.coe_nsmul, h, AddSubgroup.coe_zero]⟩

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

theorem norm_eq_one_of_prod {B : Multiset K} (h1 : ∀ β ∈ B, ‖β‖ ≤ 1) (hp : ‖B.prod‖ = 1) :
    ∀ β ∈ B, ‖β‖ = 1 := by
  intro β hβ
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hβ
  rw [Multiset.prod_cons, norm_mul] at hp
  have ht : ‖t.prod‖ ≤ 1 := by
    have h2 := norm_multiset_prod_map t id
    rw [Multiset.map_id] at h2
    rw [h2]
    calc (t.map fun i => ‖id i‖).prod ≤ (t.map fun _ => (1 : ℝ)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun i _ => norm_nonneg _)
            (fun i hi => h1 i (Multiset.mem_cons.mpr (Or.inr hi)))
      _ = 1 := by simp
  exact le_antisymm (h1 β hβ) (by nlinarith [mul_nonneg (norm_nonneg β) (sub_nonneg.mpr ht)])

end Ultra

section Res

theorem reflect_prod_one_sub {R : Type*} [CommRing R] (c : Multiset R) :
    reflect (Multiset.card c) (c.map fun r => 1 - C r * X).prod = (c.map fun r => X - C r).prod ∧
      (c.map fun r => 1 - C r * X).prod.natDegree ≤ Multiset.card c := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons a c ih =>
    have h1 : (1 - C a * X : R[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ⟨?_, ?_⟩
    · rw [show Multiset.card c + 1 = 1 + Multiset.card c by omega, reflect_mul _ _ h1 ih.2, ih.1,
        reflect_one_sub_C_mul_X]
    · have h2 := ih.2
      exact natDegree_mul_le.trans (by omega)

end Res

section Main

end Main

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

theorem pnorm_inv (τ : E ≃ₐ[K] E) (u : E) (i : ℕ) : pnorm τ u⁻¹ i = (pnorm τ u i)⁻¹ := by
  unfold pnorm
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ => map_inv₀ _ _

end Hilbert90

section FiniteNorm

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

theorem pnorm_frob_eq_norm (x : L) :
    pnorm (FiniteField.frobeniusAlgEquivOfAlgebraic K L) x (Module.finrank K L) =
      algebraMap K L (Algebra.norm K x) := by
  have := Fintype.ofFinite L
  rw [Algebra.norm_eq_prod_automorphisms,
    ← (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).prod_comp, pnorm,
    Fin.prod_univ_eq_prod_range (fun j => (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ j) x)]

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

end Toolkit

section Frob

variable (Fq L : Type*) [Field Fq] [Fintype Fq] [Field L] [Fintype L] [Algebra Fq L]

theorem frobL_pow_finrank : frobL Fq L ^ Module.finrank Fq L = 1 := by
  rw [← orderOf_frob Fq L]
  exact pow_orderOf_eq_one _

variable {Fq L} in
/-- `Gal(L/Fq)` is generated by the Frobenius. -/
theorem exists_frobL_pow (τ : L ≃ₐ[Fq] L) : ∃ n : ℕ, frobL Fq L ^ n = τ := by
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow Fq L).2 τ
  exact ⟨n.1, hn⟩

end Frob

section Descent

/-! ### Places and divisors -/

/-! ### The Frobenius on `F'` -/

/-! ### `Pic` -/

end Descent

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacRRFam_A =====
section

/-!
# Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)

The abstract repartition calculus of `RamanujanPetersson.RR` (lib/S3/RR_A, RR_B) counts with
`AddSubgroup.relIndex` over a FINITE field.  Here the counting layer is redone over an ARBITRARY
field `K` (for instance a non-perfect function field `K = k(V)`) with the `ℕ∞`-valued codimension
`cd H H' = dim_K H' / (H ∩ H')`.  The definitions of part A of S3 (`Data`, `ball`, `AD`, `adeles`,
`Fs`, `LD`, `ell`, `div`, `degD`) are reused unchanged.

Main results: the codimension calculus (`cd_add`, `cd_split`, `cd_comap`, `cd_map_of_injective`,
`cd_eq_zero_iff`, `cd_of_le_fd`, `fd_of_cd`), the axioms `Data.AxiomsK0` / `Data.AxiomsK`
(local index `cd (ball i n) (ball i (n+1)) = deg i`), and the global index computation
`cd_AD_le`, `finite_LDK`, `ell_sub_leK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero Module

namespace RamanujanPetersson.RR

/-! ### The codimension of two subspaces -/

section Codim

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem cd_ker {W : Type*} [AddCommGroup W] [Module K W] (g : V →ₗ[K] W) (H' : Submodule K V) :
    cd (LinearMap.ker g) H' = Cardinal.toENat (Module.rank K (H'.map g)) := by
  have e1 : (LinearMap.ker g).comap H'.subtype = LinearMap.ker (g.domRestrict H') :=
    (LinearMap.ker_domRestrict H' g).symm
  have h := (g.domRestrict H').quotKerEquivRange.lift_rank_eq
  rw [LinearMap.range_domRestrict, ← e1] at h
  have h2 := congrArg Cardinal.toENat h
  simp only [Cardinal.toENat_lift] at h2
  exact h2

theorem cd_inf_right (H H' : Submodule K V) : cd (H ⊓ H') H' = cd H H' := by
  unfold cd
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]

/-- For `H ≤ H'` with `H'` finite-dimensional, `cd H H' = dim H' - dim H`. -/
theorem cd_of_le_fd {H H' : Submodule K V} (h : H ≤ H') [FiniteDimensional K H'] :
    finrank K H ≤ finrank K H' ∧ cd H H' = ((finrank K H' - finrank K H : ℕ) : ℕ∞) := by
  have h1 := Submodule.finrank_quotient_add_finrank (H.comap H'.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h1
  refine ⟨by omega, ?_⟩
  unfold cd
  rw [← Module.finrank_eq_rank, map_natCast]
  congr 1
  omega

/-- If `H ≤ H'`, `H` is finite-dimensional and `cd H H' < ⊤`, then `H'` is finite-dimensional. -/
theorem fd_of_cd {H H' : Submodule K V} (h : H ≤ H') [FiniteDimensional K H] (hc : cd H H' ≠ ⊤) :
    FiniteDimensional K H' := by
  have h1 := rank_quotient_add_rank_of_divisionRing (H.comap H'.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe h).rank_eq] at h1
  have hq : Module.rank K (H' ⧸ H.comap H'.subtype) < Cardinal.aleph0 := by
    unfold cd at hc
    rw [Ne, Cardinal.toENat_eq_top, not_le] at hc
    exact hc
  have hH : Module.rank K H < Cardinal.aleph0 := Module.rank_lt_aleph0 K H
  have hH' : Module.rank K H' < Cardinal.aleph0 := h1 ▸ Cardinal.add_lt_aleph0 hq hH
  exact Module.rank_lt_aleph0_iff.1 hH'

end Codim

/-! ### The axioms over an arbitrary field and the global index -/

namespace Data

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_C =====
section

/-!
# Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains

For a Dedekind domain `S` that is an algebra over a field `K`, `dq K I = dim_K (S ⧸ I)` (in `ℕ∞`)
is additive on products of nonzero ideals (`dq_mul`), so `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). This replaces the cardinality counting of S3-Places (which needs a finite
field). Also: `dim_K Oinf/(y) = -intDegree y` for the valuation ring at infinity of `K(x)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.RR (cd)
open RamanujanPetersson.Places (Oinf)

section DimQuot

variable (K : Type*) [Field K] {S : Type*} [CommRing S] [Algebra K S]

/-- `dim_K (S ⧸ I)` in `ℕ∞`. -/
noncomputable def dq (I : Ideal S) : ℕ∞ := cd (I.restrictScalars K) ⊤

end DimQuot

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_IsogDegA_Fib1 =====
section

/-!
# S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.IsogDegA

section FinDim

end FinDim

section Fibre

variable (k : Type*) [Field k]
variable {R : Type*} (B : Type*) [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

variable {k B}

theorem fiber_apply_algebraMap {χ : R →ₐ[k] k} (ψ : fiber k B χ) (r : R) :
    ψ.1 (algebraMap R B r) = χ r := by
  have h := congrArg (fun φ : R →ₐ[k] k => φ r) ψ.2
  simpa using h

end Fibre

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_Fib2 =====
section

/-!
# S4-IsogDegA, file Fib2: generic fibre count, part 2 (lower bound via going-up, exact count)
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.IsogDegA

section Lower

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {R B : Type*} [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B] [Algebra.IsIntegral R B]

/-- Lower bound, pointwise: every root `α` of `f0 mod χ` is the value at `β` of a point of the
fibre over `χ`, provided `f0` divides every polynomial relation of `β`. -/
theorem exists_fiber_of_root (χ : R →ₐ[k] k) (β : B) (f0 : R[X])
    (hdvd : ∀ g : R[X], aeval β g = 0 → f0 ∣ g) (α : k)
    (hα : eval₂ (χ : R →+* k) α f0 = 0) : ∃ ψ : fiber k B χ, ψ.1 β = α := by
  classical
  set ev : R[X] →+* k := eval₂RingHom (χ : R →+* k) α with hev
  have hevC : ∀ c : k, ev (C (algebraMap k R c)) = c := fun c => by
    simp [hev]
  have hsurj : Function.Surjective ev := fun c => ⟨_, hevC c⟩
  have hPmax : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hsurj
  let _ : Algebra R[X] B := (aeval β).toRingHom.toAlgebra
  have halg : ∀ g : R[X], algebraMap R[X] B g = aeval β g := fun _ => rfl
  have hcomp : (algebraMap R[X] B).comp (C : R →+* R[X]) = algebraMap R B := by
    ext r; simp [halg]
  have hint : Algebra.IsIntegral R[X] B := by
    refine ⟨fun x => ?_⟩
    have h0 : ((algebraMap R[X] B).comp (C : R →+* R[X])).IsIntegral := by
      rw [hcomp]; exact fun y => Algebra.IsIntegral.isIntegral (R := R) y
    exact RingHom.IsIntegral.tower_top (f := (C : R →+* R[X])) (g := algebraMap R[X] B) h0 x
  have hker : RingHom.ker (algebraMap R[X] B) ≤ RingHom.ker ev := by
    intro g hg
    rw [RingHom.mem_ker, halg] at hg
    obtain ⟨h, rfl⟩ := hdvd g hg
    rw [RingHom.mem_ker, map_mul]
    simp [hev, hα]
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker ev) hker
  -- key: modulo `Q`, `aeval β g` is the constant `ev g`
  have hkey : ∀ g : R[X], Ideal.Quotient.mk Q (aeval β g) =
      algebraMap k (B ⧸ Q) (ev g) := by
    intro g
    have hmem : g - C (algebraMap k R (ev g)) ∈ RingHom.ker ev := by
      rw [RingHom.mem_ker, map_sub, hevC, sub_self]
    rw [← hQ, Ideal.mem_comap, halg, map_sub] at hmem
    rw [Ideal.Quotient.eq.mpr hmem, aeval_C, ← IsScalarTower.algebraMap_apply]
    rfl
  have hR : ∀ r : R, Ideal.Quotient.mk Q (algebraMap R B r) = algebraMap k (B ⧸ Q) (χ r) := by
    intro r
    have := hkey (C r)
    rwa [aeval_C, show ev (C r) = χ r by simp [hev]] at this
  -- `B ⧸ Q` is integral, hence equal to `k`
  have hintk : Algebra.IsIntegral k (B ⧸ Q) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := R) b
    refine ⟨p.map (χ : R →+* k), hpm.map _, ?_⟩
    rw [eval₂_map]
    have hc : (algebraMap k (B ⧸ Q)).comp (χ : R →+* k) =
        (Ideal.Quotient.mk Q).comp (algebraMap R B) := by
      ext r; exact (hR r).symm
    rw [hc, ← hom_eval₂, hp, map_zero]
  have hbij : Function.Bijective (algebraMap k (B ⧸ Q)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] B ⧸ Q := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ Q)) hbij
  let ψ : B →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k Q)
  have hψ : ∀ b : B, e (ψ b) = Ideal.Quotient.mk Q b := fun b => by
    simp [ψ]
  have hψg : ∀ g : R[X], ψ (aeval β g) = ev g := by
    intro g
    apply e.injective
    rw [hψ, hkey]
    rfl
  refine ⟨⟨ψ, ?_⟩, ?_⟩
  · ext r
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    have := hψg (C r)
    rwa [aeval_C, show ev (C r) = χ r by simp [hev]] at this
  · have := hψg X
    rwa [aeval_X, show ev X = α by simp [hev]] at this

end Lower

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_JacSymA_A =====
section

/-!
# S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`

For a commutative `k`-algebra `B` (the coordinate ring of an affine chart `X = Spec B` of a curve), the coordinate
ring of `X^g` is the tensor power `XPow k B g = ⨂[k] _ : Fin g, B`. The symmetric group `S_g = Perm (Fin g)` acts by
permuting the tensor factors, and the affine chart of `Sym^g X` is `Spec (SymRing k B g)` with
`SymRing k B g = (⨂ B)^(S_g)`. A `g`-tuple of `k`-points of `B` is the same as a `k`-point of `XPow k B g`.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

variable (k : Type*) [CommRing k] (B : Type*) [CommRing B] [Algebra k B] (g : ℕ)

variable {k B g}

/-- The algebra map of `X^g` that permutes the factors: `b_1 ⊗ ... ⊗ b_g ↦ b_(σ⁻¹ 1) ⊗ ... ⊗ b_(σ⁻¹ g)`. -/
noncomputable def permHom (σ : Equiv.Perm (Fin g)) : XPow k B g →ₐ[k] XPow k B g :=
  PiTensorProduct.liftAlgHom ((PiTensorProduct.tprod k).domDomCongr σ.symm)
    (by simp [MultilinearMap.domDomCongr_apply, PiTensorProduct.one_def]; rfl)
    (fun x y => by
      simp only [MultilinearMap.domDomCongr_apply, PiTensorProduct.tprod_mul_tprod]; rfl)

theorem algHom_ext_tprod {f h : XPow k B g →ₐ[k] XPow k B g}
    (H : ∀ b : Fin g → B, f (PiTensorProduct.tprod k b) = h (PiTensorProduct.tprod k b)) : f = h :=
  AlgHom.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext H))

/-! ### `k`-points of `X^g` are `g`-tuples of `k`-points of `X` -/

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymA_B =====
section

/-!
# S4-JacSymA, file B: the `k`-points of the chart `Sym^g X` (lemma L8 of S4_COREB_ROUTE.md)

For `k` algebraically closed, every `k`-point of `Sym^g = Spec (⨂ B)^(S_g)` lifts to a `k`-point of `X^g` (lying over,
`X^g` is integral over `Sym^g`), and two lifts differ by a permutation (`Algebra.IsInvariant.exists_smul_of_under_eq`).
Hence `k`-points of `Sym^g` are unordered `g`-tuples of `k`-points of `X`: `symPtsEquiv`.
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson.JacSym

theorem mset_coe {α : Type*} {n : ℕ} (a : Fin n → α) : (mset a : Multiset α) = Finset.univ.val.map a := rfl

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Map =====
section

/-!
# S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants

`xMap f : X^g → Y^g` and `symMap f : Sym^g → Sym^g` for an algebra map `f : B → B'`. Over a field, a surjective `f` has a
linear section `s`, and `s^⊗g` is `S_g`-equivariant, so `symMap f` is surjective in every characteristic.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section Map

end Map

section Section

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

/-- `s^⊗g` for a linear map `s`. -/
noncomputable def secMap (s : B' →ₗ[k] B) : XPow k B' g →ₗ[k] XPow k B g := PiTensorProduct.map (fun _ => s)

end Section

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_Pres =====
section

/-!
# S4-JacLaw, file O4b: the Δ-ratio presentation of `B ⧸ (s)`

`L' , L ⊆ B` finite-dimensional `k`-subspaces with `s • L' ⊆ L`, bases `α` of `L'` and `β` of `L`
(indexed by `Fin a ⊕ Fin N`), and `e : Fin N → L`. `presDet = Δ_1 = det_β [s α | e]`.
* `linIndep_mk_of_presDet`: if `L ∩ (s) = s L'` and `Δ_1 ≠ 0`, the images of `e` in `B ⧸ (s)` are independent.
* `presDet_ne_zero_of_linIndep`: conversely (`B` a domain, `s ≠ 0`), independence of the images gives `Δ_1 ≠ 0`.
* `det_pres_charpoly`: if `Δ_1 ≠ 0`, the images of `e` form a basis and `w e_i ∈ L`, then
  `det [s α | X e - w e] = Δ_1 · charpoly (mult. by w on B ⧸ (s))` (all columns in `β`-coordinates).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Polynomial Module Matrix

section Pres

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]
variable (s : B) {L L' : Submodule k B} (hsL : ∀ y ∈ L', s * y ∈ L)
variable {a N : ℕ} (α : Basis (Fin a) k L') (β : Basis (Fin a ⊕ Fin N) k L)
variable {e : Fin N → B} (he : ∀ i, e i ∈ L)

theorem presDet_ne_zero_iff :
    presDet s hsL α β he ≠ 0 ↔ LinearIndependent k (presFam s hsL α he) := by
  have : FiniteDimensional k L := Module.Finite.of_basis β
  constructor
  · intro h
    exact (β.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)).1
  · intro h
    have hsp := h.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis β).symm
    exact (β.is_basis_iff_det.mp ⟨h, hsp⟩).ne_zero

end Pres

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_MonPts =====
section

/-!
# S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division

* `monPoly w ∈ Sym^d(B)[X]`: the monic polynomial `∏_l (X - w_l)` with symmetric coefficients
  (`map_symPt_monPoly`: its value at the point `a_1 + ... + a_d` is `∏_l (X - a_l(w))`).
* `exists_zeroSet`: for `s ∈ B` with `B/(s)` finite-dimensional over the algebraically closed `k` and
  one `w0` whose multiplication has separable characteristic polynomial, the `k`-points of `B` vanishing
  at `s` form a finset `Z` with `#Z = dim B/(s)` and `charpoly (w mod s) = ∏_{φ ∈ Z} (X - φ(w))`.
* `prod_divByMonic_sdiff`, `enumF` / `prod_enumF`, `prod_eq_sign_coeff_zero`: the exact division
  `∏_Z /ₘ ∏_A = ∏_{Z \ A}`, an enumeration of a finset, and `∏ u = (-1)^# · coeff 0 (∏ (X - u))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym Polynomial Module

section MonPoly

end MonPoly

section Zero

end Zero

section Div

theorem enumF_mem {α : Type*} (T : Finset α) {n : ℕ} (h : T.card = n) (l : Fin n) : enumF T h l ∈ T :=
  ((Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans h)).symm l).2

theorem enumF_injective {α : Type*} (T : Finset α) {n : ℕ} (h : T.card = n) : Function.Injective (enumF T h) :=
  fun _ _ hl => (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans h)).symm.injective (Subtype.ext hl)

theorem prod_enumF {α M : Type*} [CommMonoid M] (T : Finset α) {n : ℕ} (h : T.card = n) (f : α → M) :
    ∏ l, f (enumF T h l) = ∏ φ ∈ T, f φ := by
  rw [← Finset.prod_coe_sort T f]
  exact Fintype.prod_equiv (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans h)).symm _ _ fun _ => rfl

end Div

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Bridge =====
section

/-!
# S4-JacLaw, file O10a: open immersions from maps that are inverse at points

`T` reduced of finite type over an algebraically closed field `K`. If `f : T → T[1/ω]` and `g : T → T[1/ω']`
are mutually inverse at `K`-points (`h3`, `h4`) and `f` sends `D(ω)` into `D(ω')` (`h1`), then
`Spec f : Spec T[1/ω] ⟶ Spec T` is an open immersion (`isOpenImmersion_of_ptInv`): `f` factors as
`T → T[1/ω'] → T[1/ω'][1/g(ω)] ≅ T[1/ω]`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open CategoryTheory AlgebraicGeometry

universe u

section Away

variable {K : Type*} [Field K] {T : Type*} [CommRing T] [Algebra K T]

theorem awayι_apply (ω t : T) : awayι (K := K) ω t = algebraMap T _ t := rfl

/-- Maps out of `T[1/ω]` are determined on `T`. -/
theorem away_algHom_ext {ω : T} {C : Type*} [CommRing C] [Algebra K C]
    {f g : Localization.Away ω →ₐ[K] C} (h : f.comp (awayι ω) = g.comp (awayι ω)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers ω) (RingHom.ext fun t => ?_)
  exact DFunLike.congr_fun h t

end Away

section OI

end OI

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkA_Trans =====
section

/-!
# Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk

* `TransData`: a generic "translation" situation: an open `Ω ⊆ P`, an open immersion `Φ : Ω ⟶ P`, a law
  `m : Ω ⟶ X`, a section `i : X ⟶ P` of a projection `π : P ⟶ X`, with `Φ` moving points of `i(X)` inside
  `i(X)` by `m`. It yields the isomorphism `trIso : i⁻¹Ω ≅ i⁻¹(range Φ)` (all identities exact, no points).
* `StrictChunk sX`: a strict group chunk on a `k`-scheme `X` (structure map `sX`).
* `StrictChunk.lam`, `StrictChunk.rho`: the left and right translations `λ_a`, `ρ_b` by closed points, as
  `Scheme.PartialIso X X` over `Spec k`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

section Generic

variable {X P : Scheme.{u}} {Ω : P.Opens} {Φ : Ω.toScheme ⟶ P} [IsOpenImmersion Φ] {i : X ⟶ P}

@[reassoc (attr := simp)]
lemma trS_Φ {X P : Scheme.{u}} {Ω : P.Opens} (i : X ⟶ P) (Φ : Ω.toScheme ⟶ P)
    [IsOpenImmersion Φ] : trS i Φ ≫ Φ = (i ⁻¹ᵁ Φ.opensRange).ι ≫ i :=
  IsOpenImmersion.lift_fac _ _ _

end Generic

section Chunk

variable {k : Type u} [Field k] [IsAlgClosed k]

variable {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]

@[reassoc (attr := simp)] lemma secR_fst (b : X) (hb : IsClosed {b}) :
    secR (sX := sX) b hb ≫ pullback.fst sX sX = 𝟙 X := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma secR_snd (b : X) (hb : IsClosed {b}) :
    secR b hb ≫ pullback.snd sX sX = sX ≫ pointOfClosedPoint sX b hb := pullback.lift_snd _ _ _

namespace StrictChunk

end StrictChunk

lemma secL_apply_fst (a : X) (ha : IsClosed {a}) (x : X) : pullback.fst sX sX (secL a ha x) = a := by
  change (secL a ha ≫ pullback.fst sX sX) x = a
  rw [secL_fst]
  exact pointOfClosedPoint_apply sX a ha _

lemma secL_apply_snd (a : X) (ha : IsClosed {a}) (x : X) : pullback.snd sX sX (secL a ha x) = x := by
  change (secL a ha ≫ pullback.snd sX sX) x = x
  simp

namespace StrictChunk

end StrictChunk

end Chunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacLaw_Sch =====
section

/-!
# S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`

* `kpt x`: the point of `Spec A` of a `K`-point `x : A →ₐ[K] K`; `comap_kpt`, `kpt_injective`, `isClosed_kpt`,
  `exists_kpt` (closed points are `kpt`s for `K` algebraically closed and `A` of finite type), `SpecMap_kpt`.
* `AffChunk K R`: a law `μ : R → (R ⊗ R)[1/ω]` with point-level inverse data for `Φ = (pr₁, m)` and `Ψ = (m, pr₂)`
  (the hypotheses of `isOpenImmersion_of_ptInv`), fibres and associativity at `K`-points.
* `AffChunk.toStrict`: the `StrictChunk` on `Spec R` (structure map `sR K R`), `Ω = D(ω) ⊆ Spec (R ⊗ R) ≅ X ×_K X`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open CategoryTheory Limits AlgebraicGeometry RamanujanPetersson.JacSym RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Kpt

variable {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]

theorem kpt_asIdeal (x : A →ₐ[K] K) : PrimeSpectrum.asIdeal (R := A) (kpt x) = RingHom.ker x := rfl

theorem isClosed_kpt (x : A →ₐ[K] K) : IsClosed ({kpt x} : Set (Spec (.of A))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := A) (kpt x)).2 (ker_isMaximal x)

theorem SpecMap_kpt {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (x : B →ₐ[K] K) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) (kpt x) = kpt (x.comp f) :=
  PrimeSpectrum.ext (R := A) (Ideal.ext fun _ => Iff.rfl)

end Kpt

section Sch

namespace AffChunk

end AffChunk

end Sch

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkA_Val =====
section

/-!
# Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid

* `restrict_hom_apply`, `mem_comp_domain`, `comp_hom_apply`, `id_hom_apply`: values of partial maps at points.
* `toRationalMap_eq_of_apply`: identity principle (two partial `k`-maps of a reduced lft separated `k`-scheme
  agreeing at the closed points of their common domain define the same rational map);
  `apply_eq_of_toRationalMap_eq`: values do not depend on the representative.
* `DomRat k X`: the monoid of dominant rational `k`-self-maps of `X` (`a * b = a ∘ b`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

section Values

end Values

section Identity

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- Values of representatives of the same rational map agree on the common domain. -/
lemma apply_eq_of_toRationalMap_eq {f g : X.PartialMap X} [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] (e : f.toRationalMap = g.toRationalMap) (x : X) (hf : x ∈ f.domain)
    (hg : x ∈ g.domain) : f.hom ⟨x, hf⟩ = g.hom ⟨x, hg⟩ := by
  rw [Scheme.PartialMap.toRationalMap_eq_iff,
    Scheme.PartialMap.equiv_iff_of_isSeparated (S := Spec (.of k))] at e
  have := congrArg (fun φ => φ (⟨x, hf, hg⟩ : (f.domain ⊓ g.domain : X.Opens))) e
  exact (restrict_hom_apply _ _ _ _ _).symm.trans (this.trans (restrict_hom_apply _ _ _ _ _))

end Identity

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_Pt =====
section

/-!
# Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`

For a strict chunk `C` with `H := C.H` and `G := G C.H`:
* `ι_eq_iff_mul`: for closed `x y`, `ι σ x = ι τ y ↔ σ λ_x = τ λ_y`;
* `Pt C : {g : G // IsClosed {g}} → C.H`, `ι σ x ↦ σ λ_x` (`Pt_ι`), equivariant for the left action (`Pt_L`);
* `PtEquiv C : {g : G // IsClosed {g}} ≃ C.H`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

section Charts

variable (k) in
include k in
lemma exists_closedPoint : ∃ x : X, IsClosed ({x} : Set X) := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  obtain ⟨x, -, -, hx⟩ := exists_closed_inter (⊤ : X.Opens) ⊤ ⟨Classical.arbitrary X, trivial⟩
    ⟨Classical.arbitrary X, trivial⟩
  exact ⟨x, hx⟩

end Charts

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_PicH =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)

For a strict group chunk `C` with commutative group `H` and a function `ψ : X → A` to an additive group that is
additive for the chunk law at closed points (`ChunkAdd C ψ`):
* `lam_add`: `ψ (λ_a z) = ψ a + ψ z`; `add_eq_of_lamB`: `λ_a λ_b = λ_c λ_d → ψ a + ψ b = ψ c + ψ d`;
* `Phi ψ σ = ψ y - ψ x` for any closed `x`, `y` with `σ x = y` (`Phi_spec`); `Phi_mul`, `Phi_lamB`;
* `PhiHom : C.H →* Multiplicative A`; `PhiHom_injective` when `ψ` is rigid at the outputs of the law.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section PicH

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

lemma exists_closed_in (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (U : X.Opens) (hU : (U : Set X).Nonempty) : ∃ x, x ∈ U ∧ IsClosed ({x} : Set X) := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  obtain ⟨x, hx, -, hc⟩ := exists_closed_inter U U hU hU
  exact ⟨x, hx, hc⟩

end PicH

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Chart =====
section

/-!
# S4-JacSymB, file F1: the affine charts of a curve (L12)

Curve data: a field `F` over `k` with a transcendental `x`. For a finite set `A ⊆ k` the chart ring `B_A` is the integral
closure in `F` of `P_A = k[1/(x - c) : c ∈ A]` (functions regular away from the poles of `x - c`, `c ∈ A`, i.e. on the
preimage of `ℙ¹ ∖ A`). For `c0 ∈ A ⊆ A'` the element `w = ∏_{d ∈ A' \ A} (x - d)/(x - c0)` lies in `P_A`, is a unit of
`P_A'`, and every element of `B_A'` becomes an element of `B_A` after multiplying by a power of `w`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Chart

open Polynomial

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F}

theorem polyA_le_chartRing (x : F) (A : Finset k) : polyA x A ≤ chartRing x A := fun y hy =>
  mem_chartRing.mpr (isIntegral_algebraMap (R := polyA x A) (x := ⟨y, hy⟩))

theorem chartRing_mono (x : F) {A A' : Finset k} (h : A ⊆ A') : chartRing x A ≤ chartRing x A' := fun _ hy =>
  mem_chartRing.mpr (isIntegral_of_subalgebra_le (polyA_mono x h) (mem_chartRing.mp hy))

theorem wt_mem (hx : Transcendental k x) {A : Finset k} {c0 : k} (hc0 : c0 ∈ A) (D : Finset k) :
    wt x c0 D ∈ polyA x A := by
  refine Subalgebra.prod_mem _ fun d _ => ?_
  rw [sub_mul_uc hx]
  exact Subalgebra.add_mem _ (Subalgebra.one_mem _)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (uc_mem_polyA x hc0))

theorem wt_inv_mem (hx : Transcendental k x) {A' D : Finset k} (hD : D ⊆ A') (c0 : k) :
    (wt x c0 D)⁻¹ ∈ polyA x A' := by
  rw [wt, ← Finset.prod_inv_distrib]
  refine Subalgebra.prod_mem _ fun d hd => ?_
  have h1 : ((x - algebraMap k F d) * uc x c0)⁻¹ = (x - algebraMap k F c0) * uc x d := by
    rw [uc, uc, mul_inv, inv_inv, mul_comm]
  rw [h1, sub_mul_uc hx]
  exact Subalgebra.add_mem _ (Subalgebra.one_mem _)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (uc_mem_polyA x (hD hd)))

end Chart

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_ChartDed =====
section

/-!
# S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)

Curve data as in file F1, plus: `F / k⟮x⟯` finite separable. Then `B_{c} = ` integral closure of `k[1/(x - c)] ≅ k[X]`
in `F` is a Dedekind domain, finite over `k[1/(x-c)]`, and not a field; every chart ring `B_A` is a finitely generated
`k`-algebra (`B_A = B_{c0}[1/w]`).
-/

set_option autoImplicit false

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace RamanujanPetersson.JacSym

section ChartDed

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F}

theorem isPrincipalIdealRing_adjoin_uc (hx : Transcendental k x) (c : k) :
    IsPrincipalIdealRing (Algebra.adjoin k {uc x c}) :=
  IsPrincipalIdealRing.of_surjective
    (Polynomial.algEquivOfTranscendental k (uc x c) (transcendental_uc hx c)).toRingEquiv.toRingHom
    (Polynomial.algEquivOfTranscendental k (uc x c) (transcendental_uc hx c)).surjective

theorem not_isField_adjoin_uc (hx : Transcendental k x) (c : k) : ¬IsField (Algebra.adjoin k {uc x c}) := fun h =>
  Polynomial.not_isField k
    (MulEquiv.isField h (Polynomial.algEquivOfTranscendental k (uc x c) (transcendental_uc hx c)).toMulEquiv)

end ChartDed

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacComplete_Syn =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)

* `mobU K c = 1/(X - c)` and the Möbius automorphism `tau K c : K(X) →ₐ[K] K(X)`, `X ↦ 1/(X - c)`
  (`tau_algebraMap`, `tau_X`, `tau_surjective`, `tauEquiv`);
* `SynF K F c`: a type synonym of `F` carrying the function-field package whose coordinate is
  `x' = 1/(x - c)` (`synAlg_apply`, `synAlg_X`), with `FunctionField` and separability transported;
* `synEquiv K F c : F ≃ₐ[K] SynF K F c` and the induced bijection of places `synPlace` preserving `ord`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

section Mob

variable (K : Type*) [Field K]

theorem le_comap_mobU (c : K) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors (RatFunc K)).comap (aeval (mobU K c) : K[X] →ₐ[K] RatFunc K) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (transcendental_iff_injective.1 (transcendental_mobU K c))

end Mob

section Syn

end Syn

section SynPlace

end SynPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_RfinSyn =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms

For `x = algebraMap K[X] F X` and `c : K`, the chart ring `chartRing x {c}` (the integral closure of `K[1/(x - c)]`)
is the ring of `x'`-integers of the synonym `SynF K F c` (coordinate `x' = 1/(x - c)`), as subsets of `F`:
* `ucPoly c : K[X] →ₐ[K] K[1/(x - c)]` (surjective), `synAlg_eq` (the structure map of `SynF` factors through it);
* **`mem_rfinSyn_iff`**, `chartRing_map_synEquiv`, `rfinSynEquiv : chartRing x {c} ≃ₐ[K] (x'-integers)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

section RfinSyn

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F]
  [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] (c : K)

theorem ucPoly_coe (p : K[X]) :
    ((ucPoly (F := F) c p : JacSym.polyA (algebraMap K[X] F X) {c}) : F) =
      aeval (JacSym.uc (algebraMap K[X] F X) c) p :=
  (Polynomial.aeval_algHom_apply (JacSym.polyA (algebraMap K[X] F X) {c}).val _ p).symm

end RfinSyn

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_ExistAlg =====
section

/-!
# S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)

Given a ring map `φ : Sym^g B_{c} → K` (`K = Frac O`, `O` a valuation ring) compatible with `μ : k → O`, there is
`d = c + t` such that `φ` extends to `φ' : Sym^g B_{c,d} → K` and `φ' ∘ (Sym^g B_{d} → Sym^g B_{c,d})` lands in `O`.
Proof: `t` from `exists_taylor_integral` applied to `P = φ(E(u_c))`; the Taylor identity `N(1 - t u_c) E(u_d) =
E(u_c)(X + t)` puts the coefficients of `E(u_d)` into `O`; `Sym^g B_d` is integral over them (`exists_monic_genE`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section ExistAlg

open Polynomial

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F}

/-- The coordinate `u_c = 1/(x - c)` as an element of the chart ring `B_A` (`c ∈ A`). -/
noncomputable def ucB (x : F) {A : Finset k} {c : k} (hc : c ∈ A) : chartRing x A :=
  ⟨uc x c, polyA_le_chartRing x A (uc_mem_polyA x hc)⟩

end ExistAlg

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_DegPoly =====
section

/-!
# Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)

Milne, *Abelian Varieties*, Lemma 10.12 and Prop. 10.13, in hypothesis form and over pure algebra.

`I` is a `g`-linear integer form on an abelian group `M` (the intersection form on divisors of an abelian variety of
dimension `g`), `c : R → M` sends an endomorphism `a` to the class `a^* D` of a divisor `D = c 1`, and
`deg : R → ℕ` is the degree. Two classes are *numerically equivalent* when their difference lies in `numKer I`.
Assume
* `(D^g) ≠ 0`;
* the projection formula `((a^* D)^g) = deg a · (D^g)`;
* the quadratic relation `(n a + b)^* D ≡ n² a^* D + n e(a, b) + b^* D` for all `a, b` (this is where `D` symmetric
  enters), and `0^* D ≡ 0`.
Then `n ↦ deg (n a + b)` is a polynomial of degree `≤ 2g` with rational coefficients, and `deg n = n ^ (2g)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.DegPoly

open Polynomial

variable {M : Type*} [AddCommGroup M] {g : ℕ}

theorem formOfAdd_apply (f : (Fin g → M) → ℤ)
    (hf : ∀ (w : Fin g → M) (i : Fin g) (x y : M),
      f (Function.update w i (x + y)) = f (Function.update w i x) + f (Function.update w i y))
    (w : Fin g → M) : formOfAdd f hf w = f w :=
  rfl

end RamanujanPetersson.DegPoly


end

-- ===== S4.Def_RP_IsogDegA_FF =====
section

/-!
# S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)

For a dominant morphism `f : X ⟶ Y` of irreducible schemes, `f` sends the generic point to the
generic point, so the stalk map at the generic point gives `ffMap f : K(Y) ⟶ K(X)` (the pull-back
`f^*`). `degree f = [K(X) : f^* K(Y)]` for dominant `f` and `0` otherwise. It is multiplicative
on dominant pairs, `degree (𝟙 X) = 1`, and `degree = sepdeg * insepdeg` with `insepdeg = q ^ e`.
The algebra structure `ffAlgebra f` is never a global instance (endomorphisms have `X = Y`).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace RamanujanPetersson.IsogDegA

/-- The pull-back of rational functions `K(Y) ⟶ K(X)` along a dominant morphism. -/
noncomputable def ffMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] [IsDominant f] : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq (map_genericPoint f)) ≫
    f.stalkMap (genericPoint X)

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_JacDivisors_M =====
section

/-!
# S4-JacDivisors M (O14, step E1: rational maps into proper targets are defined in codimension one)
* `fromSpecStalkOfMem_specializes`: the stalk maps of a partial map are compatible with specialization.
* `mem_domain_of_valuationRing`: if `Y ⟶ S` satisfies the existence part of the valuative criterion (e.g. it is
  proper) and is locally of finite type, an `S`-partial map from an integral `X` is defined at every point whose
  stalk is a valuation ring.
* `valuationRing_stalk`: a codimension-one point with factorial stalk has a discrete valuation ring as stalk.
* `mem_domain_of_coheight_eq_one`: hence rational maps from a locally factorial `X` to a proper `S`-scheme are
  defined at all codimension-one points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

section
variable {X Y : Scheme.{u}}

variable {S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)

/-- E1: a partial map into a target satisfying the valuative existence criterion is defined (as a rational map)
at every point with a valuation-ring stalk. -/
theorem mem_domain_of_valuationRing [IsIntegral X] [LocallyOfFiniteType sY]
    (hY : ValuativeCriterion.Existence sY) (f : X.PartialMap Y) (hf : f.hom ≫ sY = f.domain.ι ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] : x ∈ f.toRationalMap.domain := by
  have hgx : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have hη : genericPoint X ∈ f.domain :=
    (genericPoint_spec X).specializes trivial |>.mem_open f.domain.2
      f.dense_domain.nonempty.choose_spec
  have hsq : f.fromSpecStalkOfMem hη ≫ sY =
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
        (X.fromSpecStalk x ≫ sX) := by
    rw [Scheme.PartialMap.fromSpecStalkOfMem, Category.assoc, hf, ← Category.assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι, ← Category.assoc]
    change _ = (Spec.map (X.presheaf.stalkSpecializes hgx) ≫ X.fromSpecStalk x) ≫ sX
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hdom : IsDomain (X.presheaf.stalk x) := inferInstance
  let sq : ValuativeCommSq sY :=
    { R := X.presheaf.stalk x, commRing := inferInstance, domain := hdom,
      valuationRing := ‹_›, K := X.functionField, field := inferInstance,
      algebra := inferInstance, isFractionRing := inferInstance,
      i₁ := f.fromSpecStalkOfMem hη, i₂ := X.fromSpecStalk x ≫ sX, commSq := ⟨hsq⟩ }
  let L := (hY sq).exists_lift.some
  let l : Spec (X.presheaf.stalk x) ⟶ Y := L.l
  have hl : l ≫ sY = X.fromSpecStalk x ≫ sX := L.fac_right
  have hl' : Spec.map (X.presheaf.stalkSpecializes hgx) ≫ l = f.fromSpecStalkOfMem hη := L.fac_left
  let g := Scheme.PartialMap.ofFromSpecStalk sX sY l hl
  have hxg : x ∈ g.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY l hl
  have hηg : genericPoint X ∈ g.domain := hgx.mem_open g.domain.2 hxg
  have hgf : g.equiv f := by
    refine Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq g f hηg hη ?_
    rw [← fromSpecStalkOfMem_specializes g hgx hηg hxg,
      Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
    exact hl'
  have hgf' : g.toRationalMap = f.toRationalMap := Scheme.PartialMap.toRationalMap_eq_iff.mpr hgf
  rw [← hgf']
  exact g.le_domain_toRationalMap hxg

end

section

end

section

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_O =====
section

/-!
# S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `exists_specMap_of_range`: a morphism `Spec R ⟶ Y` with image in an affine open `W` factors through `Spec Γ(Y, W)`.
* `specMap_cancel`: `Spec K ⟶ Spec R` is an epimorphism onto affine targets when `R ⟶ K` is injective.
* `mem_domain_of_lift`: a lift `Spec 𝒪_x ⟶ Y` of the generic germ of a partial map puts `x` in the domain.
* `mem_domain_of_range` (E4): over an affine base, if the generic ring map `Γ(Y, W) ⟶ K(X)` of a partial map lands in
  `𝒪_x`, the rational map is defined at `x`.
* `exists_not_mem_of_not_mem_domain` (E5, Hartogs): at a factorial point `p` outside the domain there is a
  codimension-one generalization `ζ` of `p` that the map does not send into `W`.
* `mem_domain_of_coheight_le_one` (E1'): into a proper target, points of codimension at most one are in the domain.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

section
variable {X Y : Scheme.{u}}

variable {S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)

/-- A lift `Spec 𝒪_x ⟶ Y` of the generic germ of `f` puts `x` in the domain of `f`. -/
lemma mem_domain_of_lift [IsIntegral X] [LocallyOfFiniteType sY] (f : X.PartialMap Y)
    (hη : genericPoint X ∈ f.domain) (x : X) (l : Spec (X.presheaf.stalk x) ⟶ Y)
    (hl : l ≫ sY = X.fromSpecStalk x ≫ sX)
    (hl' : Spec.map (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)) ≫ l =
      f.fromSpecStalkOfMem hη) : x ∈ f.toRationalMap.domain := by
  have hgx : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  let g := Scheme.PartialMap.ofFromSpecStalk sX sY l hl
  have hxg : x ∈ g.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY l hl
  have hηg : genericPoint X ∈ g.domain := hgx.mem_open g.domain.2 hxg
  have hgf : g.equiv f := by
    refine Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq g f hηg hη ?_
    rw [← fromSpecStalkOfMem_specializes g hgx hηg hxg,
      Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
    exact hl'
  have hgf' : g.toRationalMap = f.toRationalMap := Scheme.PartialMap.toRationalMap_eq_iff.mpr hgf
  rw [← hgf']
  exact g.le_domain_toRationalMap hxg

end

section

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IsogDegA_Trans =====
section

/-!
# S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`

`A : Over (Spec k)` with `[GrpObj A]`. For a `k`-point `a : 𝟙_ ⟶ A`, `transl A a = 𝟙 A * (toUnit A ≫ a)`
is right translation by `a`, an automorphism of `A` over `k`. A homomorphism `φ` intertwines
`transl a` and `transl (a ≫ φ)`. With `k` algebraically closed and `A` locally of finite type,
`pt c = c.left (closed point)` identifies `k`-points with closed points, and translations act
transitively on closed points.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory

namespace RamanujanPetersson.IsogDegA

section Group

end Group

section Points

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem pt_comp {B : Over (Spec (.of k))} (c : 𝟙_ (Over (Spec (.of k))) ⟶ A) (f : A ⟶ B) :
    pt B (c ≫ f) = f.left (pt A c) := by
  simp only [pt, Over.comp_left, Scheme.Hom.comp_apply]

variable [IsAlgClosed k] [LocallyOfFiniteType A.hom]

theorem ptEquiv_apply (c : 𝟙_ (Over (Spec (.of k))) ⟶ A) : (ptEquiv A c).1 = pt A c := rfl

theorem pt_injective : Function.Injective (pt A) := fun _ _ h ↦
  (ptEquiv A).injective (Subtype.ext h)

theorem isClosed_pt (c : 𝟙_ (Over (Spec (.of k))) ⟶ A) : IsClosed {pt A c} :=
  (ptEquiv A c).2

end Points

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IntersectA_Gen =====
section

/-!
# S4-IntersectA, file Gen: translates in general position (L31 existence)

`A : Over (Spec k)` a group scheme, `k` algebraically closed, `A` locally of finite type.
Left translations `ltransl A w` move `k`-points by `w * _`. For a point `y` and a proper closed `D`,
the right translation parameters `a` with `(transl A a).left y ∈ D` have their points in a proper
closed set (`exists_open_good`); with `A` irreducible, finitely many points can be moved off `D` by one
`a` (`exists_good`). Combined with the dimension count of file Top: for `g` closed subschemes `D i`
with proper supports on `A` of dimension `≤ g`, some translates meet in a finite set of closed points
(`exists_finite_support`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory TopologicalSpace

namespace RamanujanPetersson.IntersectA

open RamanujanPetersson.IsogDegA

section Left

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

theorem ltransl_comp_ltransl (w v : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    ltransl A w ≫ ltransl A v = ltransl A (v * w) := by
  rw [comp_ltransl, ltransl, ltransl, comp_mul, _root_.mul_assoc]

theorem point_comp_ltransl (c w : 𝟙_ (Over (Spec (.of k))) ⟶ A) : c ≫ ltransl A w = w * c := by
  rw [comp_ltransl, toUnit_unit, Category.id_comp]

end Left

section Generic

end Generic

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA_Fam =====
section

/-!
# S4-IntersectA, file Fam: the family of translated intersections over `A^g`

`Pw A n = A ⊗ ⋯ ⊗ A` (`n` factors) in `Over (Spec k)`, with projections `proj A n i` and the point
`ptOf A n a` with coordinates `a`. Over `P = Pw A g` the family `famI A D` on `A ⊗ P` is cut out by
the pullbacks of the `D i` along `μᵢ(x, c) = x * cᵢ`. Its fibre over a `k`-point `c` of `P` is the
intersection `Zid A D (c ≫ proj A g ·)` of the translates (`comap_famI`, `isPullback_fibre`).
`len A J` is the length of a closed subscheme `J` of `A`: the rank of `J → Spec k`.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectA

open RamanujanPetersson.IsogDegA

section Pow

end Pow

section Family

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

omit [GrpObj A] in
/-- The section over `c` is the base change of the point `c` along `A ⊗ A^g → A^g`. -/
theorem isPullback_sec {g : ℕ} (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g) :
    IsPullback (sec A c).left A.hom (snd A (Pw A g)).left c.left := by
  have h1 : (sec A c).left ≫ (fst A (Pw A g)).left = 𝟙 _ := by
    rw [← Over.comp_left, sec, lift_fst, Over.id_left]
  have h2 : c.left ≫ (Pw A g).hom = 𝟙 (Spec (.of k)) := Over.w c
  have t : IsPullback (fst A (Pw A g)).left (snd A (Pw A g)).left A.hom (Pw A g).hom :=
    IsPullback.of_hasPullback A.hom (Pw A g).hom
  refine IsPullback.of_right (h₁₁ := (sec A c).left) ?_ ?_ t
  · rw [h1, h2]
    exact IsPullback.id_horiz A.hom
  · rw [← Over.comp_left, sec, lift_snd, Over.comp_left]; rfl

end Family

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectB_Aff =====
section

/-!
# S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)

* `exists_affine_mem`: on a group scheme, any finite set of points lies in one affine open.
* `algV`, `algV_spec`: the `k`-algebra structure on sections over an affine open.
* `len_eq_finrank`: a closed subscheme with finite support inside an affine open `V` has
  `len = finrank_k (Γ(V) ⧸ J(V))`, and this quotient is finite over `k`.
* `comap_mul_of_isIso`: pulling back ideal sheaves along an isomorphism preserves products.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Aff

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

/-- (b) The length of a closed subscheme with finite support inside an affine open `V`. -/
theorem len_eq_finrank [LocallyOfFiniteType A.hom] (J : A.left.IdealSheafData)
    (V : A.left.affineOpens) (hV : (J.support : Set A.left) ⊆ V)
    (hfin : (J.support : Set A.left).Finite) :
    letI := (algV A V).hom.toAlgebra
    Module.Finite k (Γ(A.left, V) ⧸ J.ideal V) ∧
      len A J = Module.finrank k (Γ(A.left, V) ⧸ J.ideal V) := by
  letI := (algV A V).hom.toAlgebra
  let f : Spec (.of (Γ(A.left, V) ⧸ J.ideal V)) ⟶ J.subscheme := J.subschemeCover.f V
  have hfo : IsOpenImmersion f := J.subschemeCover.map_prop V
  have hf : IsIso f := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨hfo, ⟨fun z => ?_⟩⟩
    have h2 := J.opensRange_subschemeCover_map V
    have hz : z ∈ J.subschemeι ⁻¹ᵁ (V : A.left.Opens) :=
      hV (by rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩)
    rw [← h2] at hz
    exact hz
  have hcomp : f ≫ J.subschemeι ≫ A.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (Γ(A.left, V) ⧸ J.ideal V))) := by
    have h1 : f ≫ J.subschemeι = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.ideal V))) ≫
        V.2.fromSpec :=
      (J.subschemeCover_map_subschemeι V).trans (J.glueDataObjι_ι V)
    rw [← Category.assoc, h1, Category.assoc, ← algV_spec, ← Spec.map_comp]
    rfl
  -- finiteness over `k`
  have hft : Algebra.FiniteType k Γ(A.left, V) := by
    have : LocallyOfFiniteType (Spec.map (algV A V)) := by
      rw [algV_spec]
      have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  have hJac : IsJacobsonRing (Γ(A.left, V) ⧸ J.ideal V) := isJacobsonRing_of_finiteType (A := k)
  have hfinsub : Finite J.subscheme := by
    have hi : Function.Injective J.subschemeι := J.subschemeι.isEmbedding.injective
    refine Set.finite_univ_iff.mp (Set.Finite.of_finite_image (hfin.subset ?_) hi.injOn)
    rintro _ ⟨z, -, rfl⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  have hfinR : Finite (PrimeSpectrum (Γ(A.left, V) ⧸ J.ideal V)) :=
    Finite.of_injective (β := J.subscheme) (fun x => f x) f.isOpenEmbedding.injective
  have hdisc : DiscreteTopology (PrimeSpectrum (Γ(A.left, V) ⧸ J.ideal V)) :=
    JacobsonSpace.discreteTopology (Set.toFinite _)
  have hdim := (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp hdisc).2
  have hmf : Module.Finite k (Γ(A.left, V) ⧸ J.ideal V) :=
    (Module.finite_iff_krullDimLE_zero k _).mpr hdim
  refine ⟨hmf, ?_⟩
  have hg : J.subschemeι ≫ A.hom = inv f ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Γ(A.left, V) ⧸ J.ideal V))) := by
    rw [← hcomp, IsIso.inv_hom_id_assoc]
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(A.left, V) ⧸ J.ideal V)))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]; infer_instance
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(A.left, V) ⧸ J.ideal V)))) := by
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]; exact hmf
  show Scheme.Hom.finrank _ (pt0 k) = _
  rw [hg, Scheme.Hom.finrank_comp_left_of_isIso]
  refine (Scheme.Hom.finrank_SpecMap_algebraMap k (Γ(A.left, V) ⧸ J.ideal V) (pt0 k)).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  rfl

end Aff

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Gen =====
section

/-!
# S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)

* `LocPrinAt I' m`: `I'` is principal near the maximal ideal `m`, phrased without localisation.
* `exists_gen_quot`: if `R/X` is finite over an infinite field `k` and `I'` is principal near every maximal ideal
  containing `X`, there are `u ∈ I'` and `s` with `s • I' ⊆ (u)` and `s` a unit modulo `X`.
* `weak_nzd`: if every associated prime of `R/J` containing `u` contains `s`, then `u x ∈ J → s^n x ∈ J`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.IntersectB

open Ideal

section Gen

variable {R : Type*} [CommRing R]

theorem colon_of_notMem [IsDomain R] {I' m : Ideal R} (hm : m.IsMaximal) (h : LocPrinAt I' m)
    {u : R} (hu : u ∈ I') (hum : u ∉ m * I') :
    ∃ a ∉ m, ∀ y ∈ I', a * y ∈ span ({u} : Set R) := by
  obtain ⟨v, hv, t, ht, htv⟩ := h
  obtain ⟨a, ha⟩ := mem_span_singleton'.1 (htv u hu)
  refine ⟨a, fun ham => hum (mem_mul_of_mul_mem hm ht hu ?_), fun y hy => ?_⟩
  · rw [← ha]; exact mul_mem_mul ham hv
  · obtain ⟨b, hb⟩ := mem_span_singleton'.1 (htv y hy)
    have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ m.zero_mem)
    have key : t * (a * y) = t * (b * u) := by
      calc t * (a * y) = a * (t * y) := by ring
        _ = a * (b * v) := by rw [hb]
        _ = b * (a * v) := by ring
        _ = b * (t * u) := by rw [ha]
        _ = t * (b * u) := by ring
    rw [mul_left_cancel₀ ht0 key]
    exact mul_mem_left _ _ (mem_span_singleton_self u)

end Gen

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_JacDivisors_N =====
section

/-!
# S4-JacDivisors N (O14, steps E6-E7: a prime divisor through `Δ x` meets any morphism in codimension one)
* `exists_uniformizer_specializes`: near a point `x` with factorial stalk, a uniformizer `r` of a codimension-one
  generalization `ζ` of `x` cuts out exactly the specializations of `ζ` among the generalizations of `x`.
* `exists_coheight_le_one_not_mem_basicOpen`: Krull's principal ideal theorem on a chart: if `x ∉ D(r)` there is a
  generalization `v` of `x` of codimension at most one with `v ∉ D(r)`.
* `exists_specializes_of_coheight_eq_one`: for any morphism `Δ : V ⟶ P` and a codimension-one generalization `ζ` of
  `Δ x` (factorial stalk at `Δ x`), some generalization `v` of `x` of codimension at most one has `ζ ⤳ Δ v`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

section

end

/-- Krull's principal ideal theorem on an affine chart. -/
lemma exists_coheight_le_one_not_mem_basicOpen {X : Scheme.{u}} [IsLocallyNoetherian X] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (r : Γ(X, U)) (hxr : x ∉ X.basicOpen r) :
    ∃ v : X, v ⤳ x ∧ coheight v ≤ 1 ∧ v ∈ U ∧ v ∉ X.basicOpen r := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨y, rfl⟩ := exists_fromSpec_eq hU hx
  have hry : r ∈ y.asIdeal := by
    by_contra h
    exact hxr ((fromSpec_mem_basicOpen_iff hU r y).mpr h)
  have : y.asIdeal.IsPrime := y.isPrime
  obtain ⟨p, hp, hpy⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {r}) (J := y.asIdeal)
    ((Ideal.span_singleton_le_iff_mem _).mpr hry)
  have hpp : p.IsPrime := hp.1.1
  let pp : Spec Γ(X, U) := ⟨p, hpp⟩
  refine ⟨hU.fromSpec pp, (fromSpec_specializes_iff hU pp y).mpr hpy, ?_, fromSpec_mem hU pp, ?_⟩
  · rw [coheight_fromSpec]
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp
  · rw [fromSpec_mem_basicOpen_iff]
    exact not_not.mpr (hp.1.2 (Ideal.mem_span_singleton_self r))

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_P =====
section

/-!
# S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
For `V G : Over (Spec k)` with `G` a group object and a partial map `f : V ⇀ G` over `k` with domain `D`:
* `sqOpen D = pr₁⁻¹ D ∩ pr₂⁻¹ D ⊆ V ×_k V` and `quotHom f = (f ∘ pr₁) · (f ∘ pr₂)⁻¹ : sqOpen D ⟶ G` over `k`;
  `quotPM f` is the corresponding partial map `V ×_k V ⇀ G`.
* `quotHom_diag`: `Φ(Δ v) = e` (the unit point of `G`) for `v ∈ D`.
* `diag_mem_domain` (E8): if `D` contains every point of codimension at most one, `V ×_k V` is integral and locally
  Noetherian, and the stalk of `V ×_k V` at `Δ x` is factorial, then `Φ` is defined at `Δ x`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology MonoidalCategory MonObj CartesianMonoidalCategory

universe u

section
variable {k : Type u} [Field k] {V G : Over (Spec (.of k))}

lemma diag_le (D : V.left.Opens) : D ≤ (diag V).left ⁻¹ᵁ sqOpen D := fun _ hw => diag_mem hw

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_Q =====
section

/-!
# S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
For `V G : Over (Spec k)` (`k` algebraically closed), `G` a group object and `f : V ⇀ G` a partial map over `k`:
* `mem_domain_of_slice`: if `a ∈ dom f` is a `k`-point and the difference map `Φ(v, w) = f(v) f(w)⁻¹` is defined at
  `(x, a)`, then `f` extends to `x` (`v ↦ Φ(v, a) · f(a)` near `x`).
* `mem_domain_of_isClosed`: if `Φ` is defined at `Δ x` and `x` is closed, then `f` extends to `x`.
* `domain_eq_top` (E10): if `V` and `V ×_k V` are integral, locally Noetherian with factorial stalks, `V` is of finite type
  and `G` is separated, locally of finite type and satisfies the existence part of the valuative criterion (e.g. proper),
  then every rational map `V ⤏ G` over `k` is defined everywhere.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Limits Order Topology MonoidalCategory MonObj CartesianMonoidalCategory

universe u

section
variable {k : Type u} [Field k] {V G : Over (Spec (.of k))}

lemma slice_snd_apply (a : 𝟙_ (Over (Spec (.of k))) ⟶ V) (v : V.left) :
    (snd V V).left ((slice a).left v) = IsogDegA.pt V a := by
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, Over.comp_left, Scheme.Hom.comp_apply]
  change a.left _ = a.left (IsogDegA.pt0 k)
  congr 1
  exact @Subsingleton.elim (Spec (.of k)) _ _ _

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_F =====
section

/-!
# S4-JacDivisors F (O8: finite free resolutions)
* `HasFFR A n M`: `M` has a resolution of length `n` by finite free `A`-modules.
* `hasFFR_of_hasPDLT`: over a Noetherian local ring, a finite module of finite projective
  dimension has a finite free resolution.
* `hasFFR_of_isLocalizedModule`: finite free resolutions localize.
* `isStablyFree_of_hasFFR`: a projective module with a finite free resolution is stably free.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal
open scoped TensorProduct

universe u

section Basic

variable {A : Type u} [CommRing A]

theorem hasFFR_zero_iff {M : Type u} [AddCommGroup M] [Module A M] :
    HasFFR A 0 M ↔ Module.Finite A M ∧ Module.Free A M := Iff.rfl

theorem hasFFR_succ_iff {n : ℕ} {M : Type u} [AddCommGroup M] [Module A M] :
    HasFFR A (n + 1) M ↔ ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module A F),
      Module.Finite A F ∧ Module.Free A F ∧ ∃ f : F →ₗ[A] M, Function.Surjective f ∧
        HasFFR A n (LinearMap.ker f) := Iff.rfl

end Basic

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IntersectB_Prime =====
section

/-!
# S4-IntersectB, file Prime: prime divisors as locally principal ideal sheaves (O6)

* `primeI z`: the vanishing ideal sheaf of `closure {z}`; `coe_support_primeI`.
* `ideal_primeI_fromSpec`, `ideal_primeI_of_notMem`: on an affine chart `V` the ideal is the prime
  `y` with `z = fromSpec y`, and `⊤` when `z ∉ V`.
* `support_primeI_ne_top`: the support is a proper closed set when `z` has codimension one.
* `isLocPrin_primeI`: on an integral locally Noetherian scheme with factorial stalks, a
  codimension-one point gives a locally principal ideal sheaf; `isLocPrin_primeI_of_smooth`.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology Order

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors

variable {X : Scheme.{u}}

lemma ideal_primeI_fromSpec {V : X.Opens} (hV : IsAffineOpen V) (y : Spec Γ(X, V)) :
    (primeI (hV.fromSpec y)).ideal ⟨V, hV⟩ = y.asIdeal := by
  ext r
  rw [ideal_primeI, PrimeSpectrum.mem_vanishingIdeal]
  constructor
  · intro h
    exact h y (subset_closure (Set.mem_singleton _))
  · intro hr x hx
    have hx' : hV.fromSpec y ⤳ hV.fromSpec x := specializes_iff_mem_closure.mpr hx
    exact (fromSpec_specializes_iff hV y x).mp hx' hr

lemma ideal_primeI_of_notMem {z : X} (V : X.affineOpens) (hz : z ∉ (V : X.Opens)) :
    (primeI z).ideal V = ⊤ := by
  rw [Ideal.eq_top_iff_one, ideal_primeI, PrimeSpectrum.mem_vanishingIdeal]
  intro w hw
  have hw' : z ⤳ V.2.fromSpec w := specializes_iff_mem_closure.mpr hw
  exact absurd (hw'.mem_open (V : X.Opens).isOpen (fromSpec_mem V.2 w)) hz

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Form2 =====
section

/-!
# S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)

* `multi_expand`: a slot-wise expansion rule expands all `n` slots at once.
* `effI D = ∏ᶠ z, P_z ^ (D z)⁺`; `inumZ_update_effI`: expansion of an effective Weil divisor in
  any slot.
* `iform D = Σ_z (∏ D_i(z_i)) · (P_{z_1} ⋯ P_{z_n})`: additive in each slot (`iform_update_add`),
  symmetric (`iform_perm`), and equal to `inumZ (effI ∘ D)` on effective Weil divisors
  (`iform_eq_inumZ`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.JacDivisors

section Comb

variable {α β : Type*}

/-- Slot-wise expansion rules expand all slots. -/
theorem multi_expand (p : α → β) : ∀ (n : ℕ) (F : (Fin n → β) → ℤ) (e : Fin n → β)
    (w : Fin n → α → ℤ), (∀ i, (Function.support (w i)).Finite) →
    (∀ (Q : Fin n → β) (i : Fin n),
      F (Function.update Q i (e i)) = ∑ᶠ a, w i a * F (Function.update Q i (p a))) →
    F e = ∑ᶠ z : Fin n → α, (∏ i, w i (z i)) * F (fun i => p (z i))
  | 0, F, e, w, _, _ => by
    rw [finsum_unique]
    obtain rfl : e = fun i => p ((default : Fin 0 → α) i) := funext fun i => i.elim0
    simp
  | n + 1, F, e, w, hw, h => by
    have h0 := h e 0
    rw [Function.update_eq_self] at h0
    rw [h0]
    have hIH : ∀ a, F (Function.update e 0 (p a)) = ∑ᶠ z' : Fin n → α,
        (∏ j, w j.succ (z' j)) * F (Fin.cons (p a) fun j => p (z' j)) := by
      intro a
      have he : Function.update e 0 (p a) = Fin.cons (p a) (Fin.tail e) := by
        rw [← Fin.update_cons_zero (e 0) (Fin.tail e) (p a), Fin.cons_self_tail]
      rw [he]
      refine multi_expand p n (fun Q => F (Fin.cons (p a) Q)) (Fin.tail e) (fun j => w j.succ)
        (fun j => hw j.succ) fun Q j => ?_
      simp only [Fin.cons_update]
      exact h _ j.succ
    simp_rw [hIH]
    have hfin := finite_support_prod w hw (fun z => F fun i => p (z i))
    rw [← finsum_comp_equiv (Fin.consEquiv fun _ => α)] at *
    rw [finsum_curry _ (by
      refine (hfin.preimage (Fin.consEquiv fun _ => α).injective.injOn).subset fun x hx => ?_
      exact hx)]
    refine finsum_congr fun a => ?_
    rw [mul_finsum]
    refine finsum_congr fun z' => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [_root_.mul_assoc]
    congr 3
    funext i
    refine Fin.cases rfl (fun j => rfl) i

end Comb

section Eff

end Eff

section Iform

end Iform

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen1 =====
section

/-!
# S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line

`π : X ⟶ S`, a closed subscheme `C` of `X`, an open `O ⊆ X` and `g ∈ Γ(X, O)`. The graph of `g` on
`C ∩ O` is `gam : C ∩ O ⟶ 𝔸¹_X`; its scheme-theoretic image maps to `𝔸¹_S` by `famL`. For a
section `l` of `S`, `isPullback_fibre` identifies the fibre of `famL` over the `l`-point of `𝔸¹_S`
with a closed subscheme `J ⊇ C` of `X`, given that `g = l` on `J` and that, on an affine cover,
`J` is cut out by `C` and one element `h` with `a (g - l) = h` on `C ∩ O`.
-/

set_option autoImplicit false

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace RamanujanPetersson.IntersectB

section Line
variable {X S : Scheme.{u}} (π : X ⟶ S)

@[reassoc (attr := simp)]
lemma secL_prL (l : Γ(S, ⊤)) : secL π l ≫ prL X = 𝟙 X := AffineSpace.homOfVector_over _ _

end Line

section Graph

end Graph

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectC_Len =====
section

/-!
# S4-IntersectC, file Len: length under a finite flat endomorphism (L35, O2)

* `len_comap_flat`: if `φ : A ⟶ A` over `Spec k` is finite flat of constant rank `d`, then
  pulling back a closed subscheme with finite support multiplies its length by `d`.
* `finrank_eq_of_preconnected`: the rank of a finite flat finitely presented morphism to a
  preconnected scheme is constant.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.IntersectB

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

/-- (O2b) The rank of a finite flat endomorphism of `A` over `Spec k` (with `A` irreducible and
locally of finite type) is constant. -/
theorem finrank_const [LocallyOfFiniteType A.hom] [IrreducibleSpace A.left]
    (φ : A.left ⟶ A.left) [Flat φ] [IsFinite φ] (x y : A.left) : φ.finrank x = φ.finrank y := by
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  exact finrank_eq_of_preconnected φ x y

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_IsogDegA_QF =====
section

/-!
# S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)

`Q = {x | φ quasi-finite at x}` is open, translation invariant (`transl_comp_hom`), and contains the
generic point when `K(A)` is finite over `φ^* K(A)`. By the Jacobson property `Q = A`, so `φ` is
locally quasi-finite; it is proper, hence finite (`IsFinite.of_isProper_of_locallyQuasiFinite`),
and surjective (closed dense range).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology MonObj

namespace RamanujanPetersson.IsogDegA

section Abelian

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

variable (φ : A ⟶ A) [IsMonHom φ]

variable [IsAlgClosed k] [IsProper A.hom]

omit [GrpObj A] [IsMonHom φ] [IsAlgClosed k] in
theorem isProper_left : IsProper φ.left := by
  have : IsProper (φ.left ≫ A.hom) := by rw [Over.w φ]; infer_instance
  exact IsProper.of_comp φ.left A.hom

end Abelian

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_Trdeg =====
section

/-!
# S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)

Abstractly: if `K ≃ₐ[k] L` and `L` is essentially of finite type over `k`, then in a tower
`k → K → L` the extension `L/K` has transcendence degree `0` (degrees add, `trdeg k L < ℵ₀`),
so it is algebraic and essentially of finite type, hence finite.
For a dominant endomorphism `φ` of `A` over `Spec k`, `φ^*` is a `k`-algebra map
(`Over.w φ`), and `K(A)` is essentially of finite type over `k` (`A` locally of finite type).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology

namespace RamanujanPetersson.IsogDegA

section Variety

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem essFiniteType_kMap [IrreducibleSpace A.left] [LocallyOfFiniteType A.hom] :
    (kMap A).EssFiniteType := by
  rw [kMap, appTop_germ, CommRingCat.hom_comp, CommRingCat.hom_comp]
  refine RingHom.EssFiniteType.comp ?_
    (RingHom.EssFiniteType.comp ?_ (LocallyOfFiniteType.stalkMap A.hom _))
  · exact (RingHom.FiniteType.of_surjective _
      fun x ↦ ⟨(Scheme.ΓSpecIso (.of k)).hom x, by simp⟩).essFiniteType
  · let x : (⊤ : (Spec (.of k)).Opens) := ⟨A.hom (genericPoint A.left), trivial⟩
    letI := TopCat.Presheaf.algebra_section_stalk (Spec (.of k)).presheaf x
    have := (isAffineOpen_top (Spec (.of k))).isLocalization_stalk x
    exact RingHom.essFiniteType_algebraMap.2 (Algebra.EssFiniteType.of_isLocalization _
      ((isAffineOpen_top (Spec (.of k))).primeIdealOf x).asIdeal.primeCompl)

end Variety

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IntersectC_Proj =====
section

/-!
# S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)

* `Zid_comap`: translating the pullbacks `φ^* D_i` by `a_i` is pulling back the translates of
  `D_i` by `a_i φ`.
* `Pmap`: the endomorphism `φ × ⋯ × φ` of `A^n`; `Pmap_proj`, `ptOf_Pmap`.
* `exists_lift`: a dominant endomorphism is surjective on `k`-points.
* `inum_comap_dom`: `((φ^* D_1) ⋯ (φ^* D_g)) = deg φ · (D_1 ⋯ D_g)` for dominant `φ`.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.IntersectB

section Pmap

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) (φ : A ⟶ A)

theorem Pmap_succ_fst (n : ℕ) :
    Pmap A φ (n + 1) ≫ fst (Pw A n) A = fst (Pw A n) A ≫ Pmap A φ n :=
  lift_fst _ _

theorem Pmap_succ_snd (n : ℕ) : Pmap A φ (n + 1) ≫ snd (Pw A n) A = snd (Pw A n) A ≫ φ :=
  lift_snd _ _

end Pmap

section Variety

end Variety

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_IsogDegB_TanA =====
section

/-!
# S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)

`T A := {t : Spec k[ε] ⟶ A // ι0 ≫ t = 1}` (a subgroup of the Hom-group), `dφ t := t ≫ φ`.
A tangent vector is determined by its stalk map `tvec t : 𝒪_{A,e} → k[ε]` (whose `ε`-free part is the
fixed `k`-point `ev0`), hence by the `ε`-parts `(tvec t r).snd`.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Stalk

end Stalk

section Tangent

variable (k : Type u) [Field k]

/-- `ε ↦ 0`. -/
noncomputable abbrev fstC : CommRingCat.of (DualNumber k) ⟶ CommRingCat.of k :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom

instance : IsLocalHom (fstC k).hom := ⟨fun _ hx ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.2 hx⟩

end Tangent

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_TanB =====
section

/-!
# S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)

`tvec (dφ t) = φ♯ ≫ tvec t` with `φ♯ : 𝒪_{A,e} → 𝒪_{A,e}` the stalk map of `φ` at the identity;
the structure map `kS A : k → 𝒪_{A,e}` (so `kS ≫ ev0 = 𝟙`); every local `h : 𝒪_{A,e} → k[ε]` with
`h ≫ fst = ev0` and `kS ≫ h = algebraMap` is `tvec` of a tangent vector.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Stalk

end Stalk

section Tangent

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

variable (A) in
/-- The structure map `k → 𝒪_{A,e}`. -/
noncomputable def kS : CommRingCat.of k ⟶ A.left.presheaf.stalk (pt A 1) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ (A.hom (pt A 1)) trivial) ≫
    A.hom.stalkMap (pt A 1)

end Tangent

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_DerT =====
section

/-!
# S4-IsogDegB, tangent vectors over a `k`-tower (L27 of S4_COREB_ROUTE.md §3)

With `k → S → R` and `k`-points on `S` and `R`: the tangent vector of `exists_tangent_of_not_le` kills all of `S`,
and the residue hypotheses of `Unram.formallyUnramified_of_le` hold.
-/

set_option autoImplicit false

namespace RamanujanPetersson.IsogDegB

open IsLocalRing

section Points

variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]

theorem sub_algebraMap_mem (ev : R →ₐ[k] k) (r : R) : r - algebraMap k R (ev r) ∈ maximalIdeal R :=
  mem_of_ev_eq_zero ev _ (by simp)

end Points

section Tower

end Tower

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IntersectC_Dense =====
section

/-!
# S4-IntersectC, file Dense: translates of a separating divisor are dense (L36, O7)

* `mem_support_effI_of_pos`: a point with positive coefficient lies in `supp (effI D)`.
* `coheight_iso`: isomorphisms of schemes keep the codimension of points.
* `finite_coheight_one`: a proper closed subset of an irreducible Noetherian scheme has finitely many
  points of codimension one.
* `transl_dense`: if the right translates of `supp D` separate `k`-points, the left translates of
  `supp D` by any infinite set of `k`-points are dense.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

section Top

variable {X : Scheme.{u}}

/-- A point with positive coefficient lies in the support of `effI D`. -/
lemma mem_support_effI_of_pos (D : AlgebraicCycle X ℤ) (hfin : (Function.support D).Finite)
    {z : X} (hz : 0 < D z) : z ∈ ((effI D).support : Set X) := by
  classical
  have hmem : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr hz.ne'
  rw [effI_eq_prod D hfin.toFinset fun w hw => hfin.mem_toFinset.mpr hw,
    ← Finset.prod_erase_mul _ _ hmem]
  simp only [Scheme.IdealSheafData.support_mul, Closeds.coe_sup, Set.mem_union]
  right
  rw [(primeI z).support_pow _ (by omega), coe_support_primeI]
  exact subset_closure (Set.mem_singleton z)

/-- A proper closed subset of an irreducible Noetherian scheme has finitely many codimension-one
points. -/
lemma finite_coheight_one [IrreducibleSpace X] [NoetherianSpace X] {S : Set X} (hS : IsClosed S)
    (hne : S ≠ Set.univ) : {p | p ∈ S ∧ Order.coheight p = 1}.Finite := by
  obtain ⟨T, hT, hST⟩ := NoetherianSpace.exists_finset_irreducible (⟨S, hS⟩ : Closeds X)
  refine (T.finite_toSet.biUnion fun C _ =>
    Set.Subsingleton.finite (s := {p | IsGenericPoint p (C : Set X)})
      fun x hx y hy => IsGenericPoint.eq hx hy).subset ?_
  rintro p ⟨hpS, hp⟩
  have hpT : p ∈ ((T.sup id : Closeds X) : Set X) := by rw [← hST]; exact hpS
  rw [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion, Set.mem_iUnion₂] at hpT
  obtain ⟨C, hCT, hpC⟩ := hpT
  have hgen := (hT ⟨C, hCT⟩).isGenericPoint_genericPoint C.isClosed
  have hCS : (C : Set X) ⊆ S := fun x hx => by
    have h : C ≤ T.sup id := Finset.le_sup (f := id) hCT
    rw [← hST] at h
    exact SetLike.coe_subset_coe.mpr h hx
  refine Set.mem_biUnion hCT ?_
  rw [← eq_of_coheight_one hS hne hp (hCS hgen.mem) (hgen.specializes hpC)]
  exact hgen

end Top

section Dense

end Dense

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_ThetaSquare_CPullOpen =====
section

/-!
# S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)

* `ringOrd_ringEquiv`: `Ring.ord` is invariant under ring isomorphisms.
* `ord_algebraMap_stalkMap`, `ord_ffMap_openImm`: an open immersion `ι` keeps orders of vanishing
  (`ord_x (ι^* h) = ord_{ι x} h`).
* `fpull_comp_left`, `avoid_comp_left`, **`cpull_comp_openImm`**: `cpull (ι ≫ f) D x = cpull f D (ι x)`.
* `isDominant_openImm`; `cpull_mono` (`D ≤ E` near `f x`) and `cpull_le_ord` (`D ≤ div g` near `f x`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RamanujanPetersson.ThetaSquare

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.JacDivisors
  RamanujanPetersson.IsogDegA

universe u

section
variable {U C : Scheme.{u}} [IsIntegral U] [IsLocallyNoetherian U] [IsIntegral C] [IsLocallyNoetherian C]
  (ι : U ⟶ C) [IsOpenImmersion ι]

variable [IsDominant ι]

variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] (f : C ⟶ Y)

variable [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

lemma avoid_comp_left {D : AlgebraicCycle Y ℤ} (hA : Avoid f D) : Avoid (ι ≫ f) D := by
  obtain ⟨V, hV, hξ, h0⟩ := hA
  refine ⟨V, hV, ?_, h0⟩
  show f (ι (genericPoint U)) ∈ V
  rw [map_genericPoint ι]
  exact hξ

end

section

end

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Plus =====
section

/-!
# Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings

For a `g`-tuple `a` of `k`-points of `B` and a slot `i0`, `plusMap a i0 : Sym^g B → R` sends a symmetric tensor to its
value at `(a_1, .., P, .., a_g)` with the generic point `P` of `B` in slot `i0`, where `ι : B →ₐ R` is any map
(the inclusion of the curve's coordinate ring in a larger chart ring). On `R`-points it is
`y ∘ plusMap = symPt (update a i0 (y ∘ ι))` (`comp_plusMap`), and on norms
`plusMap (Nm w) = ι w * ∏_{i ≠ i0} a_i(w)` (`plusMap_normS`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.JacSym

section PlusRing

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {R : Type*} [CommRing R] [Algebra k R]
  {R' : Type*} [CommRing R'] [Algebra k R'] {g : ℕ}

/-- `b_1 ⊗ ... ⊗ b_g ↦ ∏ a_i (b_i)` as an algebra map `X^g → R`. -/
noncomputable def ptOfR (a : Fin g → (B →ₐ[k] R)) : XPow k B g →ₐ[k] R :=
  PiTensorProduct.liftAlgHom (ptMLR a) (by rw [ptMLR_apply]; simp)
    (fun x y => by rw [ptMLR_apply, ptMLR_apply, ptMLR_apply, ← Finset.prod_mul_distrib]; simp)

end PlusRing

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_PlusC =====
section

/-!
# Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`

The plus-curve is placed on `R1 c0 := B_{c0} ⊔ Rfin ⊆ F`, which is both the localization of the chart ring
`B_{c0}` at `x' = 1/(x - c0)` (`isLocalization_bc_R1`) and the localization of `Rfin` at `x - c0`
(`isLocalization_rfin_R1`); both inclusions are open immersions on spectra. Also `Sym¹ B ≃ B` (`sym1Equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete

universe u

section Sym1

end Sym1

section PlusC

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

variable (F) in
/-- The chart ring `B_{c0}` of the curve. -/
noncomputable abbrev Bc : Subalgebra K F := chartRing (algebraMap K[X] F X) {c0}

end PlusC

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_IsogDegB_Frob =====
section

/-!
# S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)

* If `π♯ : 𝒪_{A,e} → 𝒪_{A,e}` lands in the subring generated by `k` and the `p`-th powers
  (`CharP k p`), then `dπ = 1` (`dφ_eq_one_of_frob`): tangent vectors are pointed derivations, and
  these kill constants and `p`-th powers.
* For a commutative `A`, `polyEnd π F = F(π) = ∏ (π^∘n)^{F_n}` in the Hom-group; it is a
  homomorphism, `F ↦ F(π)` is additive, and `t ≫ π = 1` gives `t ≫ F(π) = t ^ F(0)`.
* Hence `dπ = 1` gives `d F(π) = F(0)`, and for `p ∤ F(0)` the map `F(π)` is a dominant separable
  isogeny with `deg F(π) = #Ker F(π)(k)` (`polyEnd_separable`).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA Polynomial

universe u

section Kill

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

theorem isMonHom_piter (π : A ⟶ A) [IsMonHom π] (n : ℕ) : IsMonHom (piter π n) := by
  induction n with
  | zero => show IsMonHom (𝟙 A); infer_instance
  | succ n ih => show IsMonHom (π ≫ piter π n); infer_instance

end Kill

section Poly

end Poly

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_ThetaCube_Cube =====
section

/-!
# S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples

* general `cpull` facts: `avoid_zero`, `cpull_zero`, `avoid_neg`, `cpull_neg`, `avoid_sub`, `cpull_sub`,
  `avoid_nsmul`, `cpull_nsmul`;
* `div_mem_numKer`: principal divisors of `J` lie in `numKer` of the intersection form;
* **`mem_numKer_of_cpull_div`**: if `n • Z = div h` on any `P` and `L : J ⟶ P` avoids `Z`, then `L^* Z ∈ numKer`
  (the interface for the J^3 cube: `P = J^3`, `L = (α, β, γ)`);
* `cubeC c p q r`: the seven-term cube combination (hom-group law `*`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section General

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

lemma avoid_nsmul {D : AlgebraicCycle Y ℤ} (hA : Avoid f D) (n : ℕ) : Avoid f (n • D) := by
  induction n with
  | zero => rw [zero_smul]; exact avoid_zero f
  | succ n ih => rw [succ_nsmul]; exact avoid_add f ih hA

end General

section Theta

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Lines =====
section

/-!
# S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection

For objects `W`, `C` over `Spec K` (`K` a field):
* `isOpenMap_fst`: the projection `W ⊗ C ⟶ W` is open (Mathlib: every morphism to `Spec K` is universally open);
* `cline W C w : C ⟶ W ⊗ C`, `c ↦ (w, c)` for a `K`-point `w` of `W`; `isPullback_cline`: it is the fibre of the
  projection over `w`; **`mem_range_cline`**: every point of `W ⊗ C` over `w` lies on it.
For `PP n = X1^n` (unit JacComplete):
* `line n i p : X1 ⟶ X1^n`, the `i`-th coordinate line through the `K`-point `p`; `line_val`: it passes through `p`;
  `line_castSucc_fst`: projecting a line of `X1^(n+1)` in a direction `< n` gives a line of `X1^n`;
  `mem_range_line_last`: the fibre of `X1^(n+1) ⟶ X1^n` through `p` is the last line through `p`;
* `exists_kpt_of_closed`: every closed point of `X1^n` is the value of a `K`-point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

universe u

section CLine

variable {K : Type u} [Field K]

/-- The line through `w` is the fibre of `W ⊗ C ⟶ W` over `w`. -/
lemma isPullback_cline (W C : Over (Spec (.of K))) (w : 𝟙_ (Over (Spec (.of K))) ⟶ W) :
    IsPullback (cline W C w).left C.hom (pullback.fst W.hom C.hom) w.left := by
  have h1 : (cline W C w).left ≫ pullback.snd W.hom C.hom = 𝟙 C.left :=
    congrArg CommaMorphism.left (cline_snd W C w)
  have h2 : w.left ≫ W.hom = 𝟙 (Spec (.of K)) := Over.w w
  have h3 : (cline W C w).left ≫ pullback.fst W.hom C.hom = C.hom ≫ w.left :=
    congrArg CommaMorphism.left (cline_fst W C w)
  refine IsPullback.of_right (h₁₂ := pullback.snd W.hom C.hom) (h₂₂ := W.hom) (v₁₃ := C.hom) ?_ h3
    (IsPullback.of_hasPullback W.hom C.hom).flip
  rw [h1, h2]
  exact IsPullback.id_horiz C.hom

end CLine

section Lines

open Classical

end Lines

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Good =====
section

/-!
# S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `IsSat n i B`: `B` contains the `i`-th line through each of its `K`-points; `isSat_iUnion`, `isSat_empty`;
* `ConstAlong n i φ`: `φ` is constant along the `i`-th lines; `isSat_preimage`, closure under `≫`, `*`, `⁻¹`,
  constants, `psiE`, `epsS := psiE · x0`;
* `ne_univ_of_compl`: finitely many closed sets with nonempty complements do not cover an irreducible space;
* `exists_ne_place`: every place has a different one;
* **`bad P0 n β i x0 cK c2 A`** `= ⋃ badC`: `e_S(p) ∉ Ogood` (all `S`), `p_k = A l` (`k ≠ i`), `p_k = p_k'`
  (`k ≠ k'`, both `≠ i`), in Abel-Jacobi coordinates; **`isClosed_bad`**, **`isSat_bad`**, **`bad_ne_univ`** (when
  `x0 ∈ Ogood`), **`of_not_mem_bad`** (the three conditions at a good `K`-point).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Good

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- Finitely many closed sets with nonempty complements do not cover an irreducible space. -/
theorem ne_univ_of_compl {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] {I : Type*} [Fintype I]
    (B : I → Set X) (hB : ∀ c, IsClosed (B c)) (hne : ∀ c, ∃ y, y ∉ B c) : (⋃ c, B c) ≠ Set.univ := by
  obtain ⟨y, hy⟩ := nonempty_iInter_of_open (fun c => (B c)ᶜ) (fun c => (hB c).isOpen_compl) hne
  intro h
  have hy' : y ∈ ⋃ c, B c := h ▸ Set.mem_univ y
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hy'
  exact Set.mem_iInter.mp hy c hc

end Good

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacAlg_Multiset =====
section

/-!
# Core B algebra, part 3: the multiset lemma with RH (A6, L7)

If `∏_{a ∈ A} (1 - a^m) = ∏_{b ∈ B} (1 - b^m)` for every `m ≥ 1`, the `a` are nonzero and every `b`
has `‖b‖ = r > 1`, then `A = B` (`multiset_eq_of_prod_one_sub_pow`; RH enters as `‖b‖ = r`).

Method (group rings, no analysis): put `onePoly Y = ∏_{y ∈ Y} (1 - [y])` in `ℤ[H]`.
1. `onePoly_eq_of_prod_eq`: the identity for all `m ≥ 1` gives `onePoly A = onePoly B` in `ℤ[ℂˣ]`
   (S3-ExpSum's exponential-polynomial uniqueness).
2. Push to `ℤ[Multiplicative ℝ]` along `z ↦ log ‖z‖` (a domain): `eq_replicate_of_onePoly_eq` shows
   `∏ (1 - [y]) = (1 - [c])^n` with `c > 0` forces `Y = {c, ..., c}` (lowest-term arguments
   `onePoly_coeff_inf`, `onePoly_coeff_of_lt`, then cancel one factor and induct).
3. So `‖a‖ = r` for all `a`, and the coefficients at `‖t‖ = r` are `-count t A = -count t B`.
Without RH this fails: `{2, 3, 5, 1/30}` and `{1/2, 1/3, 1/5, 30}`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open MonoidAlgebra

section Graded

variable {H : Type*} [CommGroup H] [DecidableEq H]

omit [DecidableEq H] in
theorem onePoly_zero : onePoly (0 : Multiset H) = 1 := by simp [onePoly]

omit [DecidableEq H] in
theorem onePoly_cons (y : H) (Y : Multiset H) :
    onePoly (y ::ₘ Y) = (1 - MonoidAlgebra.single y (1 : ℤ)) * onePoly Y := by
  simp [onePoly]

end Graded

/-! ### Step 2: in `ℤ[Multiplicative ℝ]`, `∏ (1 - [y]) = (1 - [c])^n` forces `Y = {c, ..., c}` -/

section Real

end Real

/-! ### Steps 1 and 3: from `ℂ` to the group rings and back -/

section Complex

theorem evPow_onePoly (m : ℕ) (Y : Multiset ℂˣ) :
    evPow m (onePoly Y) = (Y.map fun y : ℂˣ => 1 - (y : ℂ) ^ m).prod := by
  rw [onePoly, map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  simp [evPow, MonoidAlgebra.lift_single]

theorem evPow_apply (m : ℕ) (f : MonoidAlgebra ℤ ℂˣ) :
    evPow m f = ∑ w ∈ f.coeff.support, (f.coeff w : ℂ) * (w : ℂ) ^ m := by
  rw [evPow, MonoidAlgebra.lift_apply', Finsupp.sum]
  simp

end Complex

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_JacAlg_Res =====
section

/-!
# Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)

* R1 `det_aeval_eq_resultant`: for a square matrix `A` over a domain, `det F(A) = Res(χ_A, F)` (degree
  parameters `card n`, `natDegree F`); `linearMap_det_aeval_eq_resultant`: the same for an endomorphism of a
  free finite module (parameters `finrank`, `natDegree F`).
* R2 `eq_of_norm_resultant_eq`: over an ultrametric nontrivially normed field, monic `P, Q` with
  `‖Res(P, G)‖ = ‖Res(Q, G)‖` for all `G` are equal. For a monic irreducible `φ` with `P = φ^d P₁`, `φ ∤ P₁`,
  `‖Res(P, φ + c)‖ = ‖c‖^(d deg φ) · ‖Res(P₁, φ)‖` for small `c` (`exists_norm_resultant_add_C`) reads off `d`;
  equal multiplicities give equal normalized factors. Milne's Lemma 10.21 without a Galois closure.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial UniqueFactorizationMonoid

section Det

end Det

section Field

end Field

section Ultra

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Near `c = 0`: `‖Res(P, φ + c)‖ = ‖c‖ ^ (deg φ · d) · A` with `A > 0`, when `P = φ^d P₁` and `φ ∤ P₁`. -/
lemma exists_norm_resultant_add_C {P φ P₁ : K[X]} {d : ℕ} (hP : P.Monic) (hφ : φ.Monic)
    (hirr : Irreducible φ) (hdec : P = φ ^ d * P₁) (hnd : ¬ φ ∣ P₁) :
    ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ c : K, ‖c‖ < δ →
      ‖resultant P (φ + C c)‖ = ‖c‖ ^ (φ.natDegree * d) * A := by
  have hP₁ : P₁.Monic := (hφ.pow d).of_mul_monic_left (hdec ▸ hP)
  -- the resultant `Res(P₁, φ + c)` as a polynomial in `c`
  obtain ⟨R, hR⟩ : ∃ R : K[X], R = resultant (P₁.map C) (φ.map C + C X) P₁.natDegree φ.natDegree :=
    ⟨_, rfl⟩
  have hev : ∀ c : K, R.eval c = resultant P₁ (φ + C c) P₁.natDegree φ.natDegree := by
    intro c
    rw [hR, ← coe_evalRingHom, ← resultant_map_map]
    congr 1
    · ext i; simp [coeff_map]
    · ext i; simp [coeff_map, Polynomial.map_map]
  have hR0 : R.eval 0 ≠ 0 := by
    rw [hev, map_zero, add_zero]
    exact resultant_ne_zero P₁ φ ((hirr.coprime_iff_not_dvd).mpr hnd).symm
  have hA : 0 < ‖R.eval 0‖ := norm_pos_iff.mpr hR0
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (R.continuous.continuousAt : ContinuousAt (fun x => R.eval x) 0) _ hA
  refine ⟨‖R.eval 0‖, hA, δ, hδ, fun c hc => ?_⟩
  have hnear : ‖R.eval c‖ = ‖R.eval 0‖ := by
    have h1 : ‖R.eval c - R.eval 0‖ < ‖R.eval 0‖ := by
      rw [← dist_eq_norm]; exact hcont (by rwa [dist_zero_right])
    have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
    rw [sub_add_cancel] at h2
    rw [h2, max_eq_right h1.le]
  have hdeg : P.natDegree = (φ ^ d).natDegree + P₁.natDegree := by
    rw [hdec, (hφ.pow d).natDegree_mul hP₁]
  have hG : (φ + C c).natDegree ≤ φ.natDegree := by rw [natDegree_add_C]
  have hsplit : resultant P (φ + C c) = (c ^ φ.natDegree) ^ d * R.eval c := by
    rw [← resultant_monic_eq hP hG, hdeg]
    conv_lhs => rw [hdec]
    rw [resultant_mul_left _ _ _ _ hG,
      resultant_pow_left φ (φ + C c) d φ.natDegree (by simp [hφ.leadingCoeff]) hG,
      resultant_self_add_C hφ, ← hev]
  rw [hsplit, norm_mul, hnear, norm_pow, norm_pow, ← pow_mul]

end Ultra

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_EtLpsi_Def =====
section

/-!
# S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)

The universal sheaf lives over `F_q`: `Lu = F_V` (S4-EtSheaves' FV construction) for the Artin-Schreier cover
`K0.asCover Fq` (`y ↦ y^q - y`, deck group `F_q` acting by translations) and the character `c ↦ ψ(-c)`
(**`asRep`**; the sign makes the generic monodromy equal to `ArtinSchreier.lpsi`). For a scheme `X`, a ring map
`ι : F_q → Γ(X)` and `f ∈ Γ(X)`, **`cls ι f : X ⟶ Spec(F_q[y]^{F_q})`** classifies `y^q - y ↦ f`, and
**`Lpsi X ι f := (cls ι f)^* Lu`** (so `f` may have coefficients in any `F_q`-algebra, e.g. `K` algebraically
closed). `isLisse_Lpsi`; **`pullLpsiIso`**: `φ^* L_ψ(f) ≅ L_ψ(f ∘ φ)`; **`stalkIso`**: every stalk is `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

theorem cls_comp {X Y : Scheme.{0}} (φ : Y ⟶ X) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    φ ≫ cls Fq X ι f = cls Fq Y (φ.appTop.hom.comp ι) (φ.appTop.hom f) := by
  rw [cls, cls, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
  congr 2
  ext x
  exact congrArg (fun g : asBase Fq →+* Γ(Y, ⊤) => g x) (comp_clsHom Fq ι f φ.appTop.hom)

theorem isLisse_Lpsi (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    IsLisse Λ (Lpsi Fq Λ ψ X ι f) :=
  (isLisse_Lu Fq Λ ψ).pull (cls Fq X ι f)

theorem liftOf_spec (s : GeomPt (SX (asBase Fq))) : liftOf Fq s ≫ pr (asCover Fq) = s.pt :=
  (exists_lift (C := asCover Fq) s).choose_spec

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_Lift =====
section

/-!
# S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover

For a field `Ω`, a point `t : Spec Ω ⟶ A^1_{F_q} = Spec (F_q[y]^{F_q})` (ring map **`ptHom t`**, with value `a` at
`y^q - y`) and a root `y ∈ Ω` of `y^q - y = a`, **`liftAt t y : Spec Ω ⟶ Spec F_q[y]`** (`y ↦ y`) lies over `t`
(**`liftAt_pr`**). The coordinate of any lift `l` is **`yOf l`** (a root, `yOf_root`). For an automorphism `τ` of
`Spec Ω` over `t` (ring map `σ`), the deck transformation of `liftAt t y` is `c` iff `σ y = y + c`
(**`actOfL_liftAt_iff`**); hence the deck transformations of lifts at `y₀`, `y₁`, `y₀ + y₁` add
(**`actOfL_liftAt_add`**).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] {Ω : Type} [Field Ω]

theorem ptHom_cls_asPA {Z : Scheme.{0}} (g : Spec (CommRingCat.of Ω) ⟶ Z) (ι : Fq →+* Γ(Z, ⊤)) (f : Γ(Z, ⊤)) :
    ptHom Fq (g ≫ cls Fq Z ι f) (asPA Fq) = topHom g f := by
  rw [ptHom_cls, RingHom.comp_apply, clsHom_asPA]

theorem ptι_cls {Z : Scheme.{0}} (g : Spec (CommRingCat.of Ω) ⟶ Z) (ι : Fq →+* Γ(Z, ⊤)) (f : Γ(Z, ⊤)) :
    ptι Fq (g ≫ cls Fq Z ι f) = (topHom g).comp ι := by
  refine RingHom.ext fun a => ?_
  rw [ptι, ptHom_cls, RingHom.comp_apply, RingHom.comp_apply, clsHom_algebraMap, RingHom.comp_apply]

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_PerfectCx_CxAlg =====
section

/-!
# S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module

* `repPi`: the pointwise representation on a dependent product; `isProj_prod`, `isProj_pi`;
* `coinvProd`, `coinvPi`: `((P × Q) ⊗ M)_G ≃ (P ⊗ M)_G × (Q ⊗ M)_G` and the same for finite products;
* `rRep`: `Gf` acting on `k[Gf]` by right multiplication by `h⁻¹`; `isProj_rRep`; balancedness `mk_mul_tmul`;
  `coinvA : (k[Gf] ⊗ M)_{Gf} ≃ M`, `⟦a ⊗ m⟧ ↦ a · m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open MonoidAlgebra TensorProduct HattoriStallings Representation

noncomputable section

section Gen

variable {k : Type} [CommRing k] {Gf : Type} [Group Gf]

variable {M : Type} [AddCommGroup M] [Module k M] (τ : Representation k Gf M)

section Prod

variable {P Q : Type} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  (ρ : Representation k Gf P) (σ : Representation k Gf Q)

/-- `((P × Q) ⊗ M)_G ≃ (P ⊗ M)_G × (Q ⊗ M)_G`. -/
def coinvProd : Coinvariants ((ρ.prod σ).tprod τ) ≃ₗ[k] Coinvariants (ρ.tprod τ) × Coinvariants (σ.tprod τ) :=
  LinearEquiv.ofLinearMap
    ((Coinvariants.map _ _ ((IntertwiningMap.fst k ρ σ).rTensor τ)).prod
      (Coinvariants.map _ _ ((IntertwiningMap.snd k ρ σ).rTensor τ)))
    ((Coinvariants.map _ _ ((IntertwiningMap.inl k ρ σ).rTensor τ)).coprod
      (Coinvariants.map _ _ ((IntertwiningMap.inr k ρ σ).rTensor τ)))
    (LinearMap.prod_ext
      (Coinvariants.hom_ext (TensorProduct.ext' fun x m => by
        simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.coprod_apply, map_zero, add_zero,
          LinearMap.prod_apply, Function.prod_apply, Coinvariants.map_mk, IntertwiningMap.rTensor_apply, inl_apply',
          IntertwiningMap.fst_apply, IntertwiningMap.snd_apply, zero_tmul, LinearMap.id_apply]))
      (Coinvariants.hom_ext (TensorProduct.ext' fun x m => by
        simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coprod_apply, map_zero, zero_add,
          LinearMap.prod_apply, Function.prod_apply, Coinvariants.map_mk, IntertwiningMap.rTensor_apply, inr_apply',
          IntertwiningMap.fst_apply, IntertwiningMap.snd_apply, zero_tmul, LinearMap.id_apply])))
    (Coinvariants.hom_ext (TensorProduct.ext' fun x m => by
      simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply, Coinvariants.map_mk,
        IntertwiningMap.rTensor_apply, IntertwiningMap.fst_apply, IntertwiningMap.snd_apply, inl_apply',
        inr_apply', LinearMap.id_apply]
      rw [← map_add, ← add_tmul, Prod.mk_add_mk, add_zero, zero_add]))

end Prod

section Pi

end Pi

end Gen

section Right

end Right

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Z1Ex =====
section

/-!
# S4-PD (5), E2.1: locally constant 1-cocycles are exact under `H² = 0`

For a subgroup `Γ` of a topological group `G` and representations `ρ`, `σ` of `G`, an equivariant linear map
`q : M → N` induces `z1Map : Z¹(Γ, M) → Z¹(Γ, N)` (locally constant cocycles, the `S4-CurveCoh` convention).

* `H2Van ρ Γ K`: locally constant 2-cocycles with values in the submodule `K` are coboundaries of locally constant
  `K`-valued cochains (cochains on `Γ`, the `h2_eq_zero` shape);
* `z1Map_surjective`: if `q` is surjective and `H2Van` holds for `ker q`, then `z1Map` is surjective
  (lift a cocycle along a set-theoretic section, its coboundary lies in `ker q`, correct by a `ker q`-valued cochain);
* `H2All k G Γ l n`: `H² = 0` for every finite `lⁿ`-torsion representation with open kernel (the output shape of
  `h2_pi1geo_eq_zero` / `h2_closed_eq_zero`); `h2Van_of_all` passes it to subrepresentations, and
  `z1Map_surjective_of_all` is the exactness statement used for `E_Γ = Z¹(Γ; A)` and `E_s = Z¹(I_s; A)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N]
  (ρ : Representation k G M) (σ : Representation k G N) (Γ : Subgroup G)

/-- **Exactness of `Z¹(Γ; -)` on finite `lⁿ`-torsion modules** given `H2All` (e.g. `Γ = π₁^geo` or a closed
subgroup of it). -/
theorem z1Map_surjective_of_all {l n : ℕ} (hall : H2All k G Γ l n) [Finite M] (hM : ∀ m : M, (l ^ n) • m = 0)
    (hρ : IsOpen (ρ.ker : Set G)) (q : M →ₗ[k] N) (hq : ∀ (g : G) (m : M), q (ρ g m) = σ g (q m))
    (hsurj : Function.Surjective q) : Function.Surjective (z1Map ρ σ Γ q hq) :=
  z1Map_surjective ρ σ Γ (lcRep_of_isOpen ρ Γ hρ) q hq hsurj
    (h2Van_of_all ρ Γ hall hM hρ (kerRep ρ σ q hq))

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] (S : Subgroup Gf) [Fintype S]

theorem trunc_coeff [DecidableEq Gf] (a : MonoidAlgebra Λ Gf) (x : Gf) :
    (trunc S a).coeff x = if (QuotientGroup.mk x : Gf ⧸ S).out = x then a.coeff x else 0 := rfl

theorem psi_apply (ϖ : Λ) (p : MonoidAlgebra Λ Gf × MonoidAlgebra Λ Gf) : psi S ϖ p = p.1 * nS S + ϖ • p.2 := rfl

end Norm

section Cocycles

end Cocycles

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Coef =====
section

/-!
# Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)

Abstract step: let `θ : Γ → ℤ/N` with `θ σ₀ = 1` be such that every locally constant homomorphism `Γ → ℤ/N` is a
multiple of `θ`. Then for every abelian group `M` killed by `N`, every locally constant homomorphism `χ : Γ → M` is
`σ ↦ (θ σ).val • χ σ₀` (`eq_val_nsmul_of_gen`), and conversely `σ ↦ (θ σ).val • m` is a locally constant homomorphism
for every `m` with value `m` at `σ₀`. So `Hom(Γ, M) ≅ M` by evaluation at `σ₀`. The proof separates points of `M` by
characters `M → ℚ/ℤ` (`CharacterModule`) and identifies the `N`-torsion of `ℚ/ℤ` with `ℤ/N` (`toQCircle`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

noncomputable section

section Circ

variable (N : ℕ) [NeZero N]

theorem toQCircle_intCast (j : ℤ) : toQCircle N (j : ZMod N) = ((j / N : ℚ) : AddCircle (1 : ℚ)) := by
  simp [toQCircle]

end Circ

section Gen

end Gen

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SLoc =====
section

/-!
# S4-PD E4S, part 5a: local residue hypotheses from normalised generators

* `LocGen J I' N τ`: the body of `Residue.TauProp` with the inertia group as a parameter `I'`.
* `LocGen.eq_zero`, `LocGen.conj`: locally constant homomorphisms `J → M` (`N M = 0`) are determined by the
  value at `τ`, which is invariant under conjugation by `I'`.
* `hom_conj`, `sum_eq_zero_of_zmod` (transfer of a `ℤ/N`-valued vanishing statement to `N`-torsion groups).
* `zlift : ℤ/N →+ Λ` (`N = 0` in `Λ`), `resK` (restriction of a cocycle to `Δ ∩ ker π`).
* `ldet_of_locGen`, `linv_of_locGen`, `lex_of_locGen`: the hypotheses `Ldet`, `Linv`, `Lex` of `ResHyp`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra TameInertia

section Gen

end Gen

section Loc

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem zlift_one {N : ℕ} (hN : (N : Λ) = 0) : zlift Λ N hN 1 = 1 := by
  have h : ((1 : ℤ) : ZMod N) = 1 := Int.cast_one
  rw [← h, zlift, ZMod.lift_coe]
  simp

end Loc

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_CoinvG =====
section

/-!
# S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`

* `AΓ π Γ := Λ[Gf]_Γ`, the coinvariants of `Γ` acting on `Λ[Gf]` by left multiplication through `π`.
* `rRepΓ π Γ`: `Gf` acting on `AΓ` by right multiplication by `h⁻¹` (it descends: left and right multiplication commute).
* `coinvG π Γ τ : (AΓ ⊗ M)_{Gf} ≃ M_Γ`, `⟦⟦a⟧ ⊗ m⟧ ↦ ⟦a · m⟧`, inverse `⟦m⟧ ↦ ⟦⟦1⟧ ⊗ m⟧`
  (`M_Γ = Coinvariants ((τ.comp π).comp Γ.subtype)`, which is `CurveCoh.H2c (τ.comp π) Γ` by definition).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra Representation TensorProduct

noncomputable section

section CoinvG

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

variable {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

theorem gB0_apply (a : MonoidAlgebra Λ Gf) (m : M) :
    gB0 π Γ τ a m = Coinvariants.mk _ (τ.asAlgebraHom a m) := rfl

end CoinvG

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_LocQb =====
section

/-!
# S4-Swan (K2), part 9: the quotient formula `v(σ ϖH - ϖH) = ∑_{h ∈ H} v(σ h ϖ - ϖ)`

Serre, Local Fields IV §1 Prop 3, for `σ ∉ H` (`LocData.v_quot`), from the tools of part 7.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Polynomial

namespace LocData

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)
  (H : Subgroup G) [Fintype H]

theorem v_eval_map_fpol (σ : G) :
    D.v (((D.fpol H).map (MulSemiringAction.toRingHom G L σ)).eval D.ϖ) =
      ∑ h : H, D.v ((σ * h) • D.ϖ - D.ϖ) := by
  rw [D.map_fpol H σ, eval_prod, D.v_prod]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [eval_sub, eval_X, eval_C, AddValuation.map_sub_swap]

theorem eval_map_fpol_ne_zero {σ : G} (hσ : σ ∉ H) :
    ((D.fpol H).map (MulSemiringAction.toRingHom G L σ)).eval D.ϖ ≠ 0 := by
  rw [D.map_fpol H σ, eval_prod, Finset.prod_ne_zero_iff]
  intro h _
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  intro h'
  have h1 := D.eq_one_of_fix_ϖ h'.symm
  rw [mul_eq_one_iff_eq_inv] at h1
  exact hσ (h1 ▸ H.inv_mem h.2)

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Pole =====
section

/-!
# Tame inertia, part Pole: a pole element of order `≡ 1 mod N` (S4-PD item (2), T4)

Let `A` be a domain with fraction field `K` and `v` a height-one prime of a Dedekind domain `R0` with the same
fraction field. If some `a ∈ A` has a pole at `v` (`1 < v(a)`), then for every `N = M + 1 ≥ 1` some `f ∈ A` has
a pole of order exactly `N n + 1` with `n > 0` (`exists_pole_mod`). Proof: write a uniformizer as `b / c`
with `b, c ∈ A`; for `k` large, `f₁ = a^k b` and `f₂ = a^k c` have consecutive pole orders `n₀, n₀ + 1`, and
`f₁^M f₂` has pole order `N n₀ + 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace TameInertia

open IsDedekindDomain

noncomputable section

section Pole

variable {A K R0 : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

/-- **T4.** From one pole at `v` in `A`, a pole of order exactly `(M + 1) n + 1` with `n > 0`. -/
theorem exists_pole_mod (v : HeightOneSpectrum R0) (M : ℕ) {a : A}
    (ha : 1 < v.valuation K (algebraMap A K a)) :
    ∃ (f : A) (n : ℕ), 0 < n ∧
      v.valuation K (algebraMap A K f) = WithZero.exp ((((M + 1) * n + 1 : ℕ)) : ℤ) := by
  have ha0 : algebraMap A K a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact not_lt_of_ge zero_le' ha
  obtain ⟨α, hα⟩ := val_exp_of_ne_zero v ha0
  have hα0 : 0 < α := by
    rw [hα, ← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
    exact ha
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective A π
  have hc0 : algebraMap A K c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  obtain ⟨γ, hγ⟩ := val_exp_of_ne_zero v hc0
  have hb : v.valuation K (algebraMap A K b) = WithZero.exp (γ - 1) := by
    have h : algebraMap A K b = π * algebraMap A K c := by
      rw [← hbc]
      field_simp
    rw [h, map_mul, hπ, hγ, ← WithZero.exp_add]
    congr 1
    ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (2 - γ).toNat := ⟨_, rfl⟩
  have hk1 : 2 - γ ≤ (k : ℤ) := by rw [hk]; exact Int.self_le_toNat _
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℤ, n0 = (k : ℤ) * α + (γ - 1) := ⟨_, rfl⟩
  have hn0pos : 0 < n0 := by
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    have : (k : ℤ) ≤ (k : ℤ) * α := by nlinarith
    omega
  refine ⟨(a ^ k * b) ^ M * (a ^ k * c), n0.toNat, by omega, ?_⟩
  simp only [map_mul, map_pow, hα, hb, hγ, ← WithZero.exp_nsmul, ← WithZero.exp_add]
  congr 1
  push_cast
  rw [Int.toNat_of_nonneg hn0pos.le, hn0]
  simp only [nsmul_eq_mul]
  ring

end Pole

end

end TameInertia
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

variable {G Gf : Type} [Group G] [Group Gf] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

/-- Cover points: `Σ s, π(Γ) ⧸ π(Γ ∩ I s)`. -/
abbrev CosT : Type := Σ s : S, (Γ.map π) ⧸ cosD π Γ I s

variable {π Γ I}

theorem mem_cosD_iff {s : S} (a b : Γ.map π) :
    ((a : (Γ.map π) ⧸ cosD π Γ I s) = (b : (Γ.map π) ⧸ cosD π Γ I s)) ↔
      ((a : Gf))⁻¹ * b ∈ (Γ ⊓ I s).map π := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]

end Cos

section Act

end Act

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_Shapiro =====
section

/-!
# S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1

A finite etale cover `f : U → V` corresponds to an open subgroup `H = π₁(U)` of finite index in `G = π₁(V)`.
For a representation `σ` of `H` on `M` (a lisse sheaf on `U`), `f_* M` is the coinduced representation
`pushRep Γ H σ` of `G` on `coindV H.subtype σ`: `H`-equivariant functions `F : G → M`, `(g • F) x = F (x * g)`.
The geometric fundamental group of `U` is `Γ ∩ H` (`geoU Γ H`), and `U` is geometrically connected over the
constant field of `V` exactly when `G = H Γ` (hypothesis `hcov`).

Results (over any commutative ring `k`):
* `shapiroH0Equiv : H⁰(Γ, f_* M) ≃ₗ H⁰(Γ ∩ H, M)` (`F ↦ F 1`);
* `shapiroH1 : H¹(Γ, f_* M) →ₗ H¹(Γ ∩ H, M)` (restrict to `Γ ∩ H`, evaluate at `1`): injective (`hcov`), surjective
  (`hcov`, `H` open, representatives of `(Γ ∩ H) \ Γ`, which exist for finite index: `exists_cosetReps`), hence
  `shapiroH1Equiv`;
* `shapiroH1_frobH1`: Shapiro commutes with the operators `T_ψ`, `ψ ∈ H`; in particular with the GEOMETRIC Frobenius
  `F = T_{φ⁻¹}` for a Frobenius lift `φ ∈ π₁(U)` (which is also one for `V`), so purity is preserved.
Part 5 (`Def_RP_CurveCoh_ShapiroCone`) treats the cone `H¹_c`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

open Representation

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) (σ : Representation k H M)

/-! ## Extension from `Γ` to `G = H Γ` -/

section Ext

variable (hcov : ∀ x : G, ∃ h : H, ∃ γ : Γ, x = (h : G) * γ)

theorem coindExt_mem (φ : Γ → M) (hφ : EquivOnΓ Γ H σ φ) :
    coindExt Γ H σ hcov φ ∈ coindV H.subtype σ := by
  intro h x
  change σ (hdec Γ H hcov ((h : G) * x)) (φ (gdec Γ H hcov ((h : G) * x))) =
    σ h (σ (hdec Γ H hcov x) (φ (gdec Γ H hcov x)))
  rw [hφ _ _ _ (dec_aux Γ H (dec_spec Γ H hcov x) (dec_spec Γ H hcov ((h : G) * x))), rep_mul_apply,
    rep_mul_apply]
  congr 2
  group

end Ext

/-! ## Degree 0 -/

/-! ## Degree 1: the map -/

/-! ## Degree 1: surjectivity (the Shapiro lift) -/

end

end CurveCoh
end RamanujanPetersson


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

variable (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Algebra Fq k]

theorem conjPoly_zero (Q : k[X]) : conjPoly Fq k Q 0 = Q := by
  ext n
  rw [conjPoly_coeff, pow_zero]
  rfl

theorem conjPoly_finrank (Q : k[X]) : conjPoly Fq k Q (Module.finrank Fq k) = Q := by
  ext n
  rw [conjPoly_coeff, frobK_pow_finrank]
  rfl

theorem conjPoly_succ (Q : k[X]) (j : ℕ) :
    (conjPoly Fq k Q j).map ((frobK Fq k : k ≃ₐ[Fq] k) : k →+* k) = conjPoly Fq k Q (j + 1) := by
  ext n
  rw [Polynomial.coeff_map, conjPoly_coeff, conjPoly_coeff, pow_succ', AlgEquiv.mul_apply]
  rfl

end Frob

section OinfInt

end OinfInt

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtBlk =====
section

/-!
# S4-Lefschetz, L5c2: the block point count (generic)

`card_fixed_blk`: let `Γ ≤ G` be a subgroup whose translates of `w0` satisfy the normalization `Rp`, and such that
every normalized translate comes from `Γ H`. If `π : G →* Gf` has `Γ ∩ H = Γ ∩ ker π` and, on `Γ`, the condition
`y⁻¹ F y ∈ H` reads `(π y a)⁻¹ π(F) (π y a) = γ`, then the normalized `Fr`-fixed points of `C` over `u` are counted
by `#{p ∈ π(Γ) | (p a)⁻¹ π(F) (p a) = γ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtBlk

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]
variable [Finite G] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  (H : Subgroup G) {C : Type} [CommRing C] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  [SMulCommClass H C B] [Algebra.IsInvariant C B H]

/-- Counting `y ∈ Γ` with `(π y a)⁻¹ π(F) (π y a) = γ` through `p = π y`. -/
theorem card_blk_grp {G Gf : Type} [Group G] [Group Gf] [Finite G] (H Γ : Subgroup G) (π : G →* Gf)
    (hΓH : ∀ y ∈ Γ, y ∈ H ↔ π y = 1) (F : G) (a γ : Gf) :
    Nat.card {y : Γ // (π y * a)⁻¹ * π F * (π y * a) = γ} =
      Nat.card {p : Gf // p ∈ Γ.map π ∧ (p * a)⁻¹ * π F * (p * a) = γ} * Nat.card (H.subgroupOf Γ) := by
  refine pt_card_eq_mul (H.subgroupOf Γ) (fun y : Γ => (π (y : G) * a)⁻¹ * π F * (π (y : G) * a) = γ)
    (fun p : Gf => p ∈ Γ.map π ∧ (p * a)⁻¹ * π F * (p * a) = γ) (fun y : Γ => π (y : G)) ?_ ?_ ?_ ?_
  · intro y0 y _
    show π (y : G) = π (y0 : G) ↔ _
    rw [Subgroup.mem_subgroupOf, hΓH _ (y0⁻¹ * y).2, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
      inv_mul_eq_one, eq_comm]
  · intro y h hy hh
    rw [Subgroup.mem_subgroupOf, hΓH _ h.2] at hh
    show (π ((y * h : Γ) : G) * a)⁻¹ * π F * (π ((y * h : Γ) : G) * a) = γ
    rw [Subgroup.coe_mul, map_mul, hh, mul_one]
    exact hy
  · rintro p ⟨⟨y, hy, rfl⟩, hp⟩
    exact ⟨⟨y, hy⟩, hp, rfl⟩
  · intro y hy
    exact ⟨⟨y, y.2, rfl⟩, hy⟩

end PtBlk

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

variable {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (g : Pi1 A K) (ζ : maxUnram A K)

/-- The block subgroup `H_ω`: `x` with `π x = π g ^ k` and `x ζ = g ^ k ζ` for one `k : ℤ`. -/
def blkH {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N) : Subgroup (Pi1 A K) where
  carrier := {x | ∃ k : ℤ, π x = π g ^ k ∧ x ζ = (g ^ k) ζ}
  one_mem' := by
    show ∃ k : ℤ, π 1 = π g ^ k ∧ (1 : Pi1 A K) ζ = (g ^ k) ζ
    exact ⟨0, by rw [map_one, zpow_zero], by rw [zpow_zero]⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨k, hk1, hk2⟩ := hx
    obtain ⟨k', hk1', hk2'⟩ := hy
    show ∃ k : ℤ, π (x * y) = π g ^ k ∧ (x * y) ζ = (g ^ k) ζ
    refine ⟨k + k', by rw [map_mul, hk1, hk1', zpow_add], ?_⟩
    rw [AlgEquiv.mul_apply, hk2', zpow_add, AlgEquiv.mul_apply]
    exact agree_apply_of_prim hζ hk2 _
  inv_mem' := by
    intro x hx
    obtain ⟨k, hk1, hk2⟩ := hx
    show ∃ k : ℤ, π x⁻¹ = π g ^ k ∧ x⁻¹ ζ = (g ^ k) ζ
    refine ⟨-k, by rw [map_inv, hk1, zpow_neg], ?_⟩
    have h := agree_apply_of_prim hζ hk2 (g ^ (-k))
    rw [← AlgEquiv.mul_apply (g ^ k), ← zpow_add, add_neg_cancel, zpow_zero, AlgEquiv.one_apply] at h
    apply (x : maxUnram A K ≃ₐ[K] maxUnram A K).injective
    rw [← AlgEquiv.mul_apply x x⁻¹, mul_inv_cancel, AlgEquiv.one_apply, h]

variable [Fintype Gf]

/-- The primitive root is a constant. -/
theorem isConst_zeta {q m : ℕ} (hq2 : 2 ≤ q) (hm : 0 < m)
    {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ ((q ^ m) ^ Fintype.card Gf - 1)) : IsConst q ζ := by
  have hr : 0 < Fintype.card Gf := Fintype.card_pos
  refine ⟨m * Fintype.card Gf, Nat.mul_pos hm hr, ?_⟩
  rw [pow_mul]
  exact prim_pow_fix (Nat.one_le_pow _ _ (pow_pos (by omega) m)) hζ

end BlockGrp

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockIso =====
section

/-!
# S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module

Generic groups. `π : G →* Gf`, subgroups `Γ ≤ G'` and `H` of `G` with `H ∩ Γ = Γ ∩ ker π` (`hHΓ`) and
`G' = H Γ` (`hcov`: every `y ∈ G'` has some `c ∈ Γ` with `y c⁻¹ ∈ H`). `P := π(Γ)`, block `ω = P a`.
`N = coindV (H.subgroupOf G').subtype σH` for a trivial `σH`: functions `f : G' → Λ` with `f (h y) = f y`.
* `kap π hcov y = π c` for any `c ∈ Γ` with `y c⁻¹ ∈ H` (`kap_eq`), `kap_mul_left`, `kap_mul_right`;
* `qB : Λ[Gf] → N`, `qB F y = F.coeff ((kap y)⁻¹ a)`; `jB : N → Λ[Gf]`;
* `qB_jB : qB (jB f) = f`, `jB_qB : jB (qB F) = eB P (blk P a) F`;
* `qB_left`: `qB (single (π x) 1 * F) = coind x (qB F)` for `x ∈ Γ`;
* `qB_frob`: if `ψ = c0 g` (`c0 ∈ Γ`, `g ∈ H`, `π g = a γ⁻¹ a⁻¹`) then
  `qB (single (π ψ) 1 * F * single γ 1) = coind ψ (qB F)`;
* `map_mem_normalizer`: `π x` normalizes `π(Γ)` for `Γ` normal.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Lefschetz

open MonoidAlgebra Representation

section BlockIso

variable {k : Type*} [CommRing k] {Gf : Type} [Group Gf] {G : Type} [Group G]
  (π : G →* Gf) {Γ H G' : Subgroup G}

theorem kap_spec (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H) (y : G') :
    ∃ c ∈ Γ, (y : G) * c⁻¹ ∈ H ∧ kap π hcov y = π c :=
  ⟨_, (Classical.choose_spec (hcov y y.2)).1, (Classical.choose_spec (hcov y y.2)).2, rfl⟩

variable (σH : Representation k (H.subgroupOf G') k)

theorem yOf_mem (hΓ : Γ ≤ G') {z : Gf} (hz : z ∈ Γ.map π) : ((yOf π hΓ hz : G') : G) ∈ Γ :=
  (Classical.choose_spec (Subgroup.mem_map.1 hz)).1

theorem yOf_map (hΓ : Γ ≤ G') {z : Gf} (hz : z ∈ Γ.map π) : π ((yOf π hΓ hz : G') : G) = z :=
  (Classical.choose_spec (Subgroup.mem_map.1 hz)).2

open Classical in
/-- The inverse of `qB` on the block `π(Γ) a`: `x ∈ π(Γ) a` gets the value at a point of `Γ` over `a x⁻¹`. -/
noncomputable def jB [Finite Gf] (hΓ : Γ ≤ G') (a : Gf) :
    coindV (H.subgroupOf G').subtype σH →ₗ[k] MonoidAlgebra k Gf where
  toFun f := ofCoeff (Finsupp.equivFunOnFinite.symm fun x =>
    if hx : a * x⁻¹ ∈ Γ.map π then (f : G' → k) (yOf π hΓ hx) else 0)
  map_add' f f' := by
    refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
    show (if hx : a * x⁻¹ ∈ Γ.map π then ((f + f' : coindV _ σH) : G' → k) (yOf π hΓ hx) else 0) =
      (if hx : a * x⁻¹ ∈ Γ.map π then (f : G' → k) (yOf π hΓ hx) else 0) +
      (if hx : a * x⁻¹ ∈ Γ.map π then (f' : G' → k) (yOf π hΓ hx) else 0)
    split_ifs <;> simp
  map_smul' c f := by
    refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
    show (if hx : a * x⁻¹ ∈ Γ.map π then ((c • f : coindV _ σH) : G' → k) (yOf π hΓ hx) else 0) =
      c • (if hx : a * x⁻¹ ∈ Γ.map π then (f : G' → k) (yOf π hΓ hx) else 0)
    split_ifs <;> simp

end BlockIso

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockCone2 =====
section

/-!
# S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup

For a block `ω = π(Γ) a` fixed by `ω ↦ π(ψ') ω γ`, the block `PB ω (PC)` is a retract of the cone `KN` of
the coinduced module `NB = coind_{H ∩ G'}^{G'} σH` over `G' ⊇ Γ`, through `QB` (built from `qB`) and `JB` (built
from `jB`), compatibly with Frobenius:
* `QB_JB : QB ∘ JB = id`, `PB_eq_JB_QB : PB ω = JB ∘ QB`, `QB_op : QB ∘ op = frobKN ∘ QB`;
* headline `trace_block_eq`: `Tr(PB ω ∘ op | PC^i) = Tr(frobKN | KN^i)`;
* `KN_projective`, `KN_finite`, `KN_free` (over a local ring): `KN^i` is a retract of `PC^i`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section Homs

end Homs

section Tri2

end Tri2

section Cone

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {H G' : Subgroup G} (σH : Representation Λ (H.subgroupOf G') Λ)

/-- The `G'`-action on `NB`. -/
abbrev σB : Representation Λ G' (NB σH) := coind (H.subgroupOf G').subtype σH

end Cone

section Free

end Free

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_FrobCong =====
section

/-!
# S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`

Generic (any topological group `G`, normal `Γ`, boundary subgroups `I`):
* `twistc_comp`, `bdryCompat_comp`, `frobH1c_comp`: the composite of two cone Frobenii is the cone Frobenius of the
  product, with correcting elements `s ↦ ψ'⁻¹ h_s ψ' · h'_{τ s}`;
* `frobH1c_inner`: an element `γ0 ∈ Γ` (with `τ = id`, `h = γ0⁻¹`) acts trivially on `H¹_c`;
  `frobH1c_mul_geo`: `F(ψ γ0) = F(ψ)` (correcting elements `γ0⁻¹ h_s`);
* `hpow`, `bdryCompat_pow`, `frobH1c_pow`: `F(ψ, τ, h)^m = F(ψ^m, τ^[m], hpow m)`;
* `frobH1c_congr_h`: `F(ψ, τ, h)` only depends on `h_s` modulo `I (τ s)` on the right;
* `frobH2c_comp`, `frobH2c_geo`, `frobH2c_pow`, `frobH2c_mul_geo`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] (Γ : Subgroup G) [hΓ : Γ.Normal] {S : Type} (I : S → Subgroup G)

/-! ## Composition -/

theorem bdryCompat_comp {ψ ψ' : G} {τ τ' : S → S} {h h' : S → Γ} (hI : BdryCompat Γ I ψ τ h)
    (hI' : BdryCompat Γ I ψ' τ' h') :
    BdryCompat Γ I (ψ * ψ') (τ' ∘ τ) (fun s => conjΓ Γ ψ' (h s) * h' (τ s)) := by
  intro s g hg
  have h1 := hI' (τ s) _ (bdryCompat_mem Γ I hI s g hg)
  have e : (((conjΓ Γ ψ' (h s) * h' (τ s) : Γ) : G))⁻¹ * ((ψ * ψ')⁻¹ * g * (ψ * ψ')) *
      ((conjΓ Γ ψ' (h s) * h' (τ s) : Γ) : G) =
      ((h' (τ s) : Γ) : G)⁻¹ * (ψ'⁻¹ * ((((h s)⁻¹ * conjΓ Γ ψ g * h s : Γ)) : G) * ψ') * (h' (τ s) : G) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, conjΓ_val]
    group
  beta_reduce
  rw [show (τ' ∘ τ) s = τ' (τ s) from rfl, e]
  exact h1

/-! ## Inner twists act trivially -/

/-! ## Powers -/

/-! ## Changing the correcting elements inside the inertia -/

/-! ## `H²_c` -/

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_AGTrace =====
section

/-!
# S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`

* `qΓ ω : A_Γ → Λ`, `[F] ↦ Σ_{x ∈ ω} F_x` and `jΓ a : Λ → A_Γ`, `r ↦ r [a]`: `qΓ ω ∘ jΓ a = id` and
  `eBΓ ω = jΓ a ∘ qΓ ω` for `a ∈ ω` (`[x] = [a]` in `A_Γ` for `x, a` in one block: `mk_single_eq`).
* `aΓEquiv : A_Γ ≃ (Blk (π Γ) → Λ)`, so `A_Γ` is free and finite; `H²K` of the total cone is free and finite
  (`cokE`), and so is the retract `H²K` of the `G'`-cone (`h2Q ∘ h2J = id`, free over a local ring).
* `trace_aΓ_blk`: for `π(ψ^m) a γ a⁻¹ ∈ π(Γ)`, `Tr(eBΓ [a] ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ) = c^m`;
  with `trace_h2_tot`: `trace_h2_tot_blk`, `Tr(h2PB [a] ∘ h2Op γ ψ^m | H²K) = c^m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section TotC

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf]

/-- A representative of each block. -/
def bRep (P : Subgroup Gf) (ω : Blk P) : Gf := (blk_surjective P ω).choose

end TotC

section Blocks

end Blocks

section Trace

end Trace

section TotH2

end TotH2

section KN

end KN

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Euler =====
section

/-!
# S4-Lefschetz L1: Euler characteristic of traces for a three-term complex

Over a local ring, for a complex `K⁰ → K¹ → K²` of free finite modules with injective `d⁰` and free finite
cohomology `H¹ = ker d¹ / im d⁰`, `H² = coker d¹`, an endomorphism `(f⁰, f¹, f²)` of the complex satisfies
`Tr f⁰ - Tr f¹ + Tr f² = Tr(f | H²) - Tr(f | H¹)` (`euler3`). The tools: traces along a split short exact sequence
(`trace_split`), the splitting of `0 → Q → P → P ⧸ Q → 0` when `P ⧸ Q` is free (`trace_eq_restrict_add_quot`), and
freeness of such `Q` over a local ring (`sub_free_finite`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Lefschetz

open LinearMap (trace)

noncomputable section

section Intw

end Intw

section Split

end Split

section Quot

variable {R : Type*} [CommRing R] {P : Type*} [AddCommGroup P] [Module R P] (Q : Submodule R P)

/-- The retraction `P → Q`, `x ↦ x - s (x mod Q)`, attached to a section `s` of `P → P ⧸ Q`. -/
def retr {s : (P ⧸ Q) →ₗ[R] P} (hs : Q.mkQ ∘ₗ s = LinearMap.id) : P →ₗ[R] Q :=
  LinearMap.codRestrict Q (LinearMap.id - s ∘ₗ Q.mkQ) fun x => mem_of_sec Q hs x

end Quot

section Euler

variable {R : Type*} [CommRing R] {K0 K1 K2 : Type*} [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1]
  [AddCommGroup K2] [Module R K2] (d0 : K0 →ₗ[R] K1) (d1 : K1 →ₗ[R] K2) (hd : ∀ x, d1 (d0 x) = 0)

/-- `H¹ = ker d¹ / im d⁰`. -/
abbrev Hc1 : Type _ := LinearMap.ker d1 ⧸ LinearMap.range (d0Z d0 d1 hd)

variable {d0 d1} {f1 : K1 →ₗ[R] K1} {f2 : K2 →ₗ[R] K2}

/-- `f¹` on the cocycles. -/
def fZ (h1 : ∀ x, f2 (d1 x) = d1 (f1 x)) : LinearMap.ker d1 →ₗ[R] LinearMap.ker d1 :=
  f1.restrict (mem_ker_f1 h1)

/-- The endomorphism of `H² = coker d¹`. -/
def mapH2 (h1 : ∀ x, f2 (d1 x) = d1 (f1 x)) : K2 ⧸ LinearMap.range d1 →ₗ[R] K2 ⧸ LinearMap.range d1 :=
  Submodule.mapQ _ _ f2 fun y hy => mem_range_d1 h1 y hy

end Euler

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_LisseDuality_Amb =====
section

/-!
# S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group

For subgroups `Δ₁ ≤ G₁`, `Δ₂ ≤ G₂`, a continuous isomorphism `e : Δ₁ ≃ₜ* Δ₂` intertwining `ρ₁` and `ρ₂`
(`Intw`) and matching the boundary subgroups (`IntwI`), the cocycle and cohomology groups are transported:
`z1Tr : Z¹(Δ₁, ρ₁) ≃ Z¹(Δ₂, ρ₂)`, `h1Tr`, `z1cTr`, `h1cTr` and (with `infTr` on `Δ ⊓ I s`) `h2kTr` on the cone `H²`.
Used for the ambient change `G ⇝ K·Γ` in the disconnected case of lisse duality.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace CupDuality

open CurveCoh PerfectCx

noncomputable section

section Tr

variable {k : Type} [CommRing k] {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁]
  [TopologicalSpace G₂] {M : Type} [AddCommGroup M] [Module k M]
  {ρ₁ : Representation k G₁ M} {ρ₂ : Representation k G₂ M} {Δ₁ : Subgroup G₁} {Δ₂ : Subgroup G₂}

theorem Intw.symm {e : Δ₁ ≃ₜ* Δ₂} (h : Intw ρ₁ ρ₂ e) : Intw ρ₂ ρ₁ e.symm := fun g => by
  rw [h (e.symm g), ContinuousMulEquiv.apply_symm_apply]

variable {e : Δ₁ ≃ₜ* Δ₂}

theorem z1_comp (h : Intw ρ₁ ρ₂ e) {c : Δ₂ → M} (hc : c ∈ Z1 ρ₂ Δ₂) : c ∘ e ∈ Z1 ρ₁ Δ₁ := by
  obtain ⟨hl, hco⟩ := (mem_Z1 ρ₂ Δ₂ c).1 hc
  refine (mem_Z1 ρ₁ Δ₁ _).2 ⟨hl.comp_continuous (map_continuous e), fun a b => ?_⟩
  simp only [Function.comp_apply, map_mul, hco, h a]

/-! ## The compactly supported part -/

variable {S : Type} {I₁ : S → Subgroup G₁} {I₂ : S → Subgroup G₂}

theorem IntwI.symm (hI : IntwI I₁ I₂ e) : IntwI I₂ I₁ e.symm := fun s g => by
  rw [hI s (e.symm g), ContinuousMulEquiv.apply_symm_apply]

/-! ## The boundary groups and the cone `H²` -/

end Tr

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_AmbSub =====
section

/-!
# S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`

The cone Shapiro isomorphism `shapiroH1cEquiv` needs `G = H·Γ`. For a cover `E` whose constant field is `𝔽_{q^d}`
this holds only inside the ambient subgroup `G' = H·Γ` (the degree-divisible-by-`d` part of `G`). Here every piece
of Shapiro data for `(G, Γ, H, I, J, π, x)` is moved to `(G', Γ ∩ G', H ∩ G', I ∩ G', J, π, x)` (all by definitional
unfolding: the coercions are literal), and `Γ ∩ H` computed inside `G'` is identified with `Γ ∩ H` by `eGeoT`.

* `inertiaLift_sub`, `dCover_sub`, `dDisj_sub`, `cosetReps_sub`, `hcov_sub` (`hcov'_of_le_sup`), `isOpen_sub`,
  `bdryCompat_sub`, `bdryCompat_geo_sub`, `frobMatch_sub`;
* `eGeoT : (Γ ∩ G') ∩ (H ∩ G') ≃ₜ* Γ ∩ H`, `EH : H ∩ G' ≃* H`, `intw_sub`, `intwI_sub`, `trace_geo_sub`;
* **`trace_shapiro_sub`**: `Tr(F^m | H¹_c(G'; Ind_H^{G'} σ)) = Tr(F^m | H¹_c(Γ ∩ H; σ))` for `G' = H·Γ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation CupDuality

section AmbSub

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [Module k M] {Γ H G' : Subgroup G} {S T : Type} {I : S → Subgroup G}

/-- `Γ ∩ H → (Γ ∩ G') ∩ (H ∩ G')`. -/
def upGeo (hH : H ≤ G') (h : geoU Γ H) : geoU (geoU Γ G') (H.subgroupOf G') := ⟨upH hH h, h.2⟩

/-- `(Γ ∩ G') ∩ (H ∩ G') → Γ ∩ H`. -/
def downGeo (h : geoU (geoU Γ G') (H.subgroupOf G')) : geoU Γ H := ⟨downH H G' h, h.2⟩

/-! ## Shapiro data inside `G'` -/

theorem hcov_sub (hΓ : Γ ≤ G') (hH : H ≤ G') (hcov' : ∀ x ∈ G', ∃ a ∈ H, ∃ b ∈ Γ, x = a * b) :
    ∀ x : G', ∃ h : H.subgroupOf G', ∃ γ : geoU Γ G', x = (h : G') * γ := by
  intro x
  obtain ⟨a, ha, b, hb, hx⟩ := hcov' x x.2
  exact ⟨upH hH ⟨a, ha⟩, liftΓ hΓ ⟨b, hb⟩, Subtype.ext hx⟩

theorem bdryCompat_sub (hΓ : Γ ≤ G') (ψ : G') (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I (ψ : G) τ h) :
    BdryCompat (geoU Γ G') (fun s => (I s).subgroupOf G') ψ τ (fun s => liftΓ hΓ (h s)) := by
  intro s g hg
  exact hI s (downΓ g) hg

section Top

variable [IsTopologicalGroup G]

/-- The ambient isomorphism `H ∩ G' ≃* H`. -/
def EH (hH : H ≤ G') : H.subgroupOf G' ≃* H where
  toFun := downH H G'
  invFun := upH hH
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Top

end AmbSub

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CurveTr2 =====
section

/-!
# S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`

* `trace_cover_eq`: `Tr(F^m | H¹_c(E))` (true Frobenius data of `E`) equals the trace on `H¹_c(Γ ∩ H; Λ)`
  (`H = range thetaE`) with the Frobenius data `rangeElt`/`geoLift` of the Shapiro setting;
* **`trace_cover_sub`**: inside any ambient `G' = H·Γ`, `Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ))` with the true
  Frobenius data of `U` at `thetaE ψ` equals `Tr(F^m | H¹_c(E))` with the true data of `E` at `ψ`
  (stated with the trace definitions `trH1Sub` / `trH1E`).

Big intermediate statements are `private` and the headline is stated through `def`s: the olean export step
(`LibrarySuggestions` symbol frequencies) folds over the type of every public theorem, and on the unwrapped
statements of this file it ran for hours (session 16).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section BdryTr

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalGroup G₁]
  {Δ₁ : Subgroup G₁} {Δ₂ : Subgroup G₂} [Δ₁.Normal] {e : Δ₁ ≃ₜ* Δ₂} {S : Type}
  {I₁ : S → Subgroup G₁} {I₂ : S → Subgroup G₂}

/-- `BdryCompat` is transported along `e : Δ₁ ≃ₜ* Δ₂` restricting an ambient `E : G₁ ≃* G₂`. -/
theorem bdryCompat_tr (hI : IntwI I₁ I₂ e) (E : G₁ ≃* G₂) (hE : ∀ g : Δ₁, ((e g : Δ₂) : G₂) = E g)
    {ψ : G₁} {τ : S → S} {h₁ : S → Δ₁} (hI₁ : BdryCompat Δ₁ I₁ ψ τ h₁) :
    BdryCompat Δ₂ I₂ (E ψ) τ (fun s => e (h₁ s)) := by
  intro s g hg
  have hg₁ : ((e.symm g : Δ₁) : G₁) ∈ I₁ s :=
    (hI s (e.symm g)).2 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact hg)
  have h2 := (hI (τ s) _).1 (bdryCompat_mem Δ₁ I₁ hI₁ s (e.symm g) hg₁)
  have key : E ((e.symm g : Δ₁) : G₁) = (g : G₂) := by rw [← hE, ContinuousMulEquiv.apply_symm_apply]
  have e1 : ((e ((h₁ s)⁻¹ * conjΓ Δ₁ ψ (e.symm g) * h₁ s) : Δ₂) : G₂) =
      ((e (h₁ s) : Δ₂) : G₂)⁻¹ * ((E ψ)⁻¹ * (g : G₂) * E ψ) * ((e (h₁ s) : Δ₂) : G₂) := by
    rw [hE, hE (h₁ s)]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, conjΓ_val, map_mul, map_inv, key]
  rw [e1] at h2
  exact h2

end BdryTr

section CurveTr2

end CurveTr2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Red =====
section

/-!
# S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)

`Λ' = Λ/(t)` is encoded as a `Λ`-algebra with `algebraMap` onto, `t ↦ 0` and kernel `t Λ`. A `Λ`-linear `f : V → V'`
onto a `Λ'`-module with kernel in `t V` induces `Λ' ⊗ V ≃ V'` (`redEquiv`), which intertwines base changes of maps
compatible with the reductions (`redEquiv_comm`); Hattori–Stallings traces then reduce (`hs_red_of`). For
`A = Λ[Gf]`: coefficientwise reduction `redA` (onto, kernel `t A`) and the induced map on cocycles
`redZ1 : Z¹(Δ; Λ[Gf]) → Z¹(Δ; Λ'[Gf])`, onto with kernel `t Z¹` under `H2All` (`redZ1_surjective`, `redZ1_ker`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings TensorProduct

noncomputable section

section BC

end BC

section RedA

variable (Λ Λ' : Type) [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] (Gf : Type) [Group Gf]

variable {Λ Λ' Gf}

theorem redA_coeff (a : MonoidAlgebra Λ Gf) (x : Gf) :
    (redA Λ Λ' Gf a).coeff x = algebraMap Λ Λ' (a.coeff x) :=
  coeff_mapAlgHom _ _ _

theorem redA_mul (a b : MonoidAlgebra Λ Gf) : redA Λ Λ' Gf (a * b) = redA Λ Λ' Gf a * redA Λ Λ' Gf b :=
  map_mul (mapAlgHom Gf (Algebra.ofId Λ Λ')) a b

theorem redA_single (x : Gf) : redA Λ Λ' Gf (single x 1) = single x 1 := by
  show mapAlgHom Gf (Algebra.ofId Λ Λ') (single x 1) = single x 1
  rw [mapAlgHom_single, map_one]

theorem redA_mul_single (x : Gf) (a : MonoidAlgebra Λ Gf) :
    redA Λ Λ' Gf (single x 1 * a) = single x 1 * redA Λ Λ' Gf a := by
  rw [redA_mul, redA_single]

theorem redA_mul_single' (a : MonoidAlgebra Λ Gf) (x : Gf) :
    redA Λ Λ' Gf (a * single x 1) = redA Λ Λ' Gf a * single x 1 := by
  rw [redA_mul, redA_single]

theorem redA_surjective [Finite Gf] (hsurj : Function.Surjective (algebraMap Λ Λ')) :
    Function.Surjective (redA Λ Λ' Gf) := fun b => by
  choose y hy using fun x => hsurj (b.coeff x)
  refine ⟨ofCoeff (Finsupp.equivFunOnFinite.symm y), ?_⟩
  ext x
  rw [redA_coeff]
  exact hy x

theorem redA_ker [Finite Gf] {t : Λ} (hk : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = t * s)
    (a : MonoidAlgebra Λ Gf) (ha : redA Λ Λ' Gf a = 0) : ∃ b : MonoidAlgebra Λ Gf, a = t • b := by
  have hx : ∀ x : Gf, ∃ y, a.coeff x = t * y := fun x => hk _ (by rw [← redA_coeff, ha]; rfl)
  choose y hy using hx
  refine ⟨ofCoeff (Finsupp.equivFunOnFinite.symm y), ?_⟩
  ext x
  rw [coeff_smul_apply, hy x, smul_eq_mul]
  rfl

end RedA

section RedZ1

end RedZ1

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ZFin2 =====
section

/-!
# S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)

* `finite_homLC_of_gen`: locally constant homomorphisms `J → ℤ/N` determined by their value at `τ` form a finite set.
* `finite_Z1_triv_of_eq`, `finite_homLC_of_Z1`: `Z¹(Δ, Λ)` (trivial action) and `Hom_lc(Δ, Λ)` are the same set.
* `finite_Z1_geo`: for a curve `U/𝔽_q` with full constant field, `Z¹(π₁^geo, ℤ/l^n)` is finite: `H¹_c` is finite
  (`free_curveH1c`) and each inertia group has a tame generator (`exists_norm_tau_fin` with `π = 1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places CurveCoh Kummer GalCover CP4a Residue PerfectCx

section Gen

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Locally constant homomorphisms `J → ℤ/N` that are all multiples of one `θ` (by their value at `τ`) are finitely
many. -/
theorem finite_homLC_of_gen (J : Subgroup G) (N : ℕ) [NeZero N] (τ : J) (θ : J → ZMod N)
    (h : ∀ χ : J → ZMod N, IsLocallyConstant χ → (∀ σ σ', χ (σ * σ') = χ σ + χ σ') → ∀ σ, χ σ = χ τ * θ σ) :
    Finite (HomLC J (ZMod N)) := by
  refine Finite.of_injective (fun χ : HomLC J (ZMod N) => χ.1 τ) fun χ1 χ2 hχ => ?_
  refine Subtype.ext (funext fun σ => ?_)
  have hχ' : χ1.1 τ = χ2.1 τ := hχ
  rw [h χ1.1 χ1.2.1 χ1.2.2 σ, h χ2.1 χ2.2.1 χ2.2.2 σ, hχ']

variable {Λ : Type} [CommRing Λ]

/-- `Z¹(Δ, Λ)` (trivial action) is finite when `Hom_lc(J, Λ)` is, for `Δ = J`. -/
theorem finite_Z1_triv_of_eq (Δ J : Subgroup G) (hΔ : Δ = J) (hJ : Finite (HomLC J Λ)) :
    Finite (Z1 (Representation.trivial Λ G Λ) Δ) := by
  subst hΔ
  refine Finite.of_injective (fun c : Z1 (Representation.trivial Λ G Λ) Δ =>
    (⟨(c : Δ → Λ), ((mem_Z1 _ _ _).1 c.2).1, fun a b => by
      have h := ((mem_Z1 _ _ _).1 c.2).2 a b
      rw [Representation.trivial_apply] at h
      exact h⟩ : HomLC Δ Λ)) fun c1 c2 h => ?_
  exact Subtype.ext (congrArg Subtype.val h)

/-- `Hom_lc(Δ, Λ)` is finite when `Z¹(Δ, Λ)` (trivial action) is. -/
theorem finite_homLC_of_Z1 (Δ : Subgroup G) (hZ : Finite (Z1 (Representation.trivial Λ G Λ) Δ)) :
    Finite (HomLC Δ Λ) := by
  refine Finite.of_injective (fun f : HomLC Δ Λ =>
    (⟨f.1, (mem_Z1 _ _ _).2 ⟨f.2.1, fun a b => by
      rw [Representation.trivial_apply]
      exact f.2.2 a b⟩⟩ : Z1 (Representation.trivial Λ G Λ) Δ)) fun f1 f2 h => ?_
  exact Subtype.ext (congrArg Subtype.val h)

end Gen

section Base

end Base

end

end Lefschetz
end RamanujanPetersson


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
theorem isConst_A1 [Algebra.IsAlgebraic Fq k] (c : k) : IsConst p c :=
  haveI := charP_k Fq k p
  isConst_of_isIntegral p (Fq := Fq) (Algebra.IsAlgebraic.isAlgebraic c).isIntegral

include p in
theorem isIntegral_A1 [Algebra.IsAlgebraic Fq k] : letI := algPK Fq k; Algebra.IsIntegral Fq[X] k[X] :=
  isIntegral_polyMap p (isConst_A1 Fq k p)

end A1

section CmpA1

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Hank =====
section

/-!
# S4-GOS-B, part Hank: an integer sequence with monic recurrences of bounded order modulo every `l ^ n`
satisfies a nonzero integer linear recurrence

* `den_clear`: clearing one denominator;
* **`exists_rec_of_mod_pow`**: if for every `n` the sequence `s : ℕ → ℤ` satisfies, modulo `l ^ n`, a monic linear
  recurrence of order `D` (`s (k + D) = Σ_{j<D} c_j s (k + j)`), then some nonzero `μ : Fin (D+1) → ℤ` satisfies
  `Σ_j μ_j s (k + j) = 0` for all `k` (Hankel rank over `ℚ` + a left inverse with cleared denominators).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.GOS

theorem exists_rec_of_mod_pow {s : ℕ → ℤ} {l D : ℕ} (hl : 2 ≤ l)
    (h : ∀ n : ℕ, ∃ c : Fin D → ZMod (l ^ n), ∀ k,
      (s (k + D) : ZMod (l ^ n)) = ∑ j : Fin D, c j * (s (k + j) : ZMod (l ^ n))) :
    ∃ μ : Fin (D + 1) → ℤ, μ ≠ 0 ∧ ∀ k, ∑ j : Fin (D + 1), μ j * s (k + j) = 0 := by
  classical
  set K : ℕ → Submodule ℚ (Fin (D + 1) → ℚ) := fun M => LinearMap.ker (hankA s D M).mulVecLin with hK
  have hQ : ∃ v, ∃ M, Module.finrank ℚ (K M) ≤ v := ⟨_, 0, le_rfl⟩
  obtain ⟨M0, hM0⟩ := Nat.find_spec hQ
  have hmin : ∀ M, Nat.find hQ ≤ Module.finrank ℚ (K M) := fun M => Nat.find_min' hQ ⟨M, le_rfl⟩
  have hstab : ∀ M, M0 ≤ M → K M = K M0 := fun M hM =>
    Submodule.eq_of_le_of_finrank_le (ker_hankA_anti hM) (le_trans hM0 (hmin M))
  have hall : ∀ μ ∈ K M0, ∀ k : ℕ, ∑ j : Fin (D + 1), (s (k + j) : ℚ) * μ j = 0 := by
    intro μ hμ k
    have h1 : μ ∈ K (max M0 (k + 1)) := by rw [hstab _ (le_max_left _ _)]; exact hμ
    exact (mem_ker_hankA μ).1 h1 ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)⟩
  by_cases hbot : K M0 = ⊥
  · exfalso
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (hankA s D M0).mulVecLin hbot
    set B : Fin (D + 1) → Fin M0 → ℚ := fun i k => g (Pi.single k 1) i with hB
    have hBA : ∀ i j : Fin (D + 1), ∑ k : Fin M0, (s (k + j) : ℚ) * B i k = if i = j then 1 else 0 := by
      intro i j
      have e1 := LinearMap.congr_fun hg (Pi.single j 1)
      rw [LinearMap.comp_apply, LinearMap.id_apply] at e1
      have e2 : (hankA s D M0).mulVecLin (Pi.single j 1) = ∑ k : Fin M0, (s (k + j) : ℚ) • Pi.single k 1 := by
        ext k'
        simp [hankA, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
      rw [e2, map_sum] at e1
      have e3 := congr_fun e1 i
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e3
      rw [e3, Pi.single_apply]
    set δ : ℕ := ∏ i, ∏ k, (B i k).den with hδ
    have hden : ∀ i k, (B i k).den ∣ δ := fun i k =>
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)).trans (Finset.dvd_prod_of_mem (fun i => ∏ k, (B i k).den)
        (Finset.mem_univ i))
    have hδpos : 0 < δ := Finset.prod_pos fun i _ => Finset.prod_pos fun k _ => (B i k).den_pos
    set B' : Fin (D + 1) → Fin M0 → ℤ := fun i k => ((δ / (B i k).den : ℕ) : ℤ) * (B i k).num with hB'
    have hBA' : ∀ i j : Fin (D + 1), ∑ k : Fin M0, s (k + j) * B' i k = if i = j then (δ : ℤ) else 0 := by
      intro i j
      have : ((∑ k : Fin M0, s (k + j) * B' i k : ℤ) : ℚ) = ((if i = j then (δ : ℤ) else 0 : ℤ) : ℚ) := by
        push_cast
        simp only [hB', den_clear _ (hden i _)]
        rw [show (∑ k : Fin M0, (s (k + j) : ℚ) * ((δ : ℚ) * B i k)) = (δ : ℚ) * ∑ k : Fin M0, (s (k + j) : ℚ) * B i k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, hBA]
        split_ifs <;> simp
      exact_mod_cast this
    obtain ⟨c, hc⟩ := h δ
    set v : Fin (D + 1) → ZMod (l ^ δ) := Fin.lastCases (-1) (fun j => c j) with hv
    have hAv : ∀ k : ℕ, ∑ j : Fin (D + 1), (s (k + j) : ZMod (l ^ δ)) * v j = 0 := by
      intro k
      rw [Fin.sum_univ_castSucc]
      simp only [hv, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last]
      rw [hc k, mul_neg_one, ← sub_eq_add_neg, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have key : ((δ : ℤ) : ZMod (l ^ δ)) * v (Fin.last D) = 0 := by
      have : ∑ j : Fin (D + 1), ((∑ k : Fin M0, s (k + j) * B' (Fin.last D) k : ℤ) : ZMod (l ^ δ)) * v j = 0 := by
        push_cast
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [show (∑ x : Fin (D + 1), (s ((k : ℕ) + (x : ℕ)) : ZMod (l ^ δ)) * (B' (Fin.last D) k : ZMod (l ^ δ)) * v x)
            = (B' (Fin.last D) k : ZMod (l ^ δ)) * ∑ j : Fin (D + 1), (s ((k : ℕ) + (j : ℕ)) : ZMod (l ^ δ)) * v j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hAv k, mul_zero]
      rw [Finset.sum_eq_single (Fin.last D)] at this
      · rw [hBA', if_pos rfl] at this; exact this
      · intro j _ hj; rw [hBA', if_neg (Ne.symm hj)]; simp
      · simp
    simp only [hv, Fin.lastCases_last, mul_neg_one, neg_eq_zero, Int.cast_natCast] at key
    rw [ZMod.natCast_eq_zero_iff] at key
    exact absurd (Nat.le_of_dvd hδpos key) (not_le.2 (Nat.lt_pow_self (by omega)))
  · obtain ⟨μ, hμ, hμ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    set δ : ℕ := ∏ j, (μ j).den with hδ
    have hden : ∀ j, (μ j).den ∣ δ := fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hδpos : 0 < δ := Finset.prod_pos fun j _ => (μ j).den_pos
    refine ⟨fun j => ((δ / (μ j).den : ℕ) : ℤ) * (μ j).num, ?_, ?_⟩
    · intro h0
      apply hμ0
      funext j
      have h2 : (((δ / (μ j).den : ℕ) : ℤ) * (μ j).num : ℤ) = 0 := congr_fun h0 j
      have h3 : ((((δ / (μ j).den : ℕ) : ℤ) * (μ j).num : ℤ) : ℚ) = 0 := by rw [h2]; simp
      rw [den_clear _ (hden j)] at h3
      simpa [hδpos.ne'] using h3
    · intro k
      have : ((∑ j : Fin (D + 1), ((δ / (μ j).den : ℕ) : ℤ) * (μ j).num * s (k + j) : ℤ) : ℚ) = 0 := by
        have e : ∀ j : Fin (D + 1), ((((δ / (μ j).den : ℕ) : ℤ) * (μ j).num * s (k + j) : ℤ) : ℚ) =
            (δ : ℚ) * μ j * (s (k + j) : ℚ) := fun j => by rw [Int.cast_mul, den_clear _ (hden j)]
        rw [Int.cast_sum]
        simp only [e]
        rw [show (∑ j : Fin (D + 1), (δ : ℚ) * μ j * (s (k + j) : ℚ)) =
            (δ : ℚ) * ∑ j : Fin (D + 1), (s (k + j) : ℚ) * μ j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hall μ hμ k, mul_zero]
      exact_mod_cast this

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_EUL =====
section

/-!
# S4-GOS-C, part EUL: the Euler characteristic of the perfect complex is `h²_c - h¹_c`

`finrank_euler3`: for a complex `K⁰ → K¹ → K²` of finite-dimensional spaces with `d⁰` injective,
`dim K⁰ - dim K¹ + dim K² = dim H² - dim H¹`. With the term isomorphisms `pcIso0/1/2`, `H¹ = H¹_c` (`hc1Equiv`) and
`H² ≅ H²_c` (`h2Equiv_lisse`): **`chi_eq_h2c_sub_h1c`**: `Σ_i (-1)^i dim (PC i ⊗ M)_{Gf} = h²_c(M) - h¹_c(M)` over `ℤ/l`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Dim

variable {k : Type*} [Field k] {K0 K1 K2 : Type*} [AddCommGroup K0] [Module k K0] [AddCommGroup K1]
  [Module k K1] [AddCommGroup K2] [Module k K2] [FiniteDimensional k K0] [FiniteDimensional k K1]
  [FiniteDimensional k K2]

/-- Euler characteristic of a three-term complex with injective first map. -/
theorem finrank_euler3 (d0 : K0 →ₗ[k] K1) (d1 : K1 →ₗ[k] K2) (hd : ∀ x, d1 (d0 x) = 0)
    (hinj : Function.Injective d0) :
    (Module.finrank k K0 : ℤ) - Module.finrank k K1 + Module.finrank k K2 =
      (Module.finrank k (K2 ⧸ LinearMap.range d1) : ℤ) - Module.finrank k (Lefschetz.Hc1 d0 d1 hd) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range d1)
  have h2 : Module.finrank k (Lefschetz.Hc1 d0 d1 hd) +
      Module.finrank k (LinearMap.range (Lefschetz.d0Z d0 d1 hd)) = Module.finrank k (LinearMap.ker d1) :=
    Submodule.finrank_quotient_add_finrank _
  have h3 := LinearMap.finrank_range_add_finrank_ker d1
  have hinjZ : Function.Injective (Lefschetz.d0Z d0 d1 hd) := fun x y h => hinj (congrArg Subtype.val h)
  have h4 := LinearMap.finrank_range_of_inj hinjZ
  omega

end Dim

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtOrth_GosAvg =====
section

/-!
# S4-EtOrth, part 13a (COUNT, generic): invariants versus coinvariants, `dim H²_c`

For a finite group `G` with `|G|` invertible in the field `k`: the average **`avgM`**, **`invCoinvEquiv`**
`V^G ≃ₗ V_G`; if `π(Γ) = Gf`, **`coinvKer_eq_of_geo`** and **`finrank_h2c_of_geo`**: `dim H²_c(τ ∘ π, Γ) = dim M^{Gf}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open CurveCoh

section Avg

variable {k : Type} [Field k] {G : Type} [Group G] [Fintype G] [Invertible (Fintype.card G : k)]
  {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k G V)

theorem avgM_ker (x : V) (hx : x ∈ Coinvariants.ker ρ) : avgM ρ x = 0 := by
  have hle : Coinvariants.ker ρ ≤ LinearMap.ker (avgM ρ) := by
    rw [Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨g, y⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, avgM_comp, sub_self]
  exact hle hx

end Avg

section H2

end H2

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtLpsi_Sum =====
section

/-!
# S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`

For a scheme `X` with `ι : F_q → Γ(X)` and `f, g ∈ Γ(X)`, **`pairMap ι f g : X ⟶ A^2`** classifies `(f, g)`;
**`sumIso : L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)`** is the pullback of the universal `addIsoU` along it (`pullLpsiIso`,
`pullTensIsoGen`). **`lpsiCongr`** transports along equalities of `ι` and `f`. **`zeroIso : L_ψ(0) ≅ Λ_X`**:
`cls ι 0` factors through the Artin-Schreier cover (`y ↦ 0`, **`cls_zero`**), on which `L_ψ` is constant (`pullIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- **Transport** along `ι = ι'`, `f = f'`. -/
def lpsiCongr {X : Scheme.{0}} {ι ι' : Fq →+* Γ(X, ⊤)} {f f' : Γ(X, ⊤)} (hι : ι = ι') (hf : f = f') :
    Lpsi Fq Λ ψ X ι f ≅ Lpsi Fq Λ ψ X ι' f' :=
  (pullCongr Λ (by rw [hι, hf])).app (Lu Fq Λ ψ)

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtOrth_LFib =====
section

/-!
# S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`

`S` over `Spec K`, `F_q ⊆ K`. On `A^1_S = A^1_K ×_K S`:
* `ιOf Fq K gY : F_q →+* Γ(Y, ⊤)` (the `F_q`-structure through `gY : Y ⟶ Spec K`), `ιOf_comp`, `ιOf_A1`;
* `tP` (the coordinate `t`), `liftP g` (`pr^* g`), `linP g h = pr^* g + t · pr^* h`;
* `exists_const_of_field`: a ring map from a field to `Γ(A^1_K, ⊤) = K[T]` takes constant values;
* `fibSec_tP`, `exists_fibSec_liftP`: on the fibre section `fibSec` at a `K`-rational `s`, `t ↦ T` and
  `pr^* g ↦ a` for some `a ∈ K`;
* **`fibLpsiIso`**: `fibSec^* L_psi(g + t·h) ≅ L_psi(a + T·b)` on `A^1_K`;
* **`LpsiLin`** (the `N = 1` case of COUNT, as a proposition): `H^q_c(A^1_K, L_psi(a + T·b)) = 0` for `b ≠ 0`
  and `q ≤ 1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.C2 Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K]

variable {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

variable (s : GeomPt S) [IsIso (s.pt ≫ gS)]

variable (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

variable {Fq} in
/-- **LPSI-LIN** (COUNT, `N = 1`): `H^q_c(A^1_K, L_psi(a + T·b)) = 0` for `b ≠ 0` and `q ≤ 1`. -/
def LpsiLin : Prop :=
  ∀ (a b : K), b ≠ 0 → ∀ q : ℕ, q ≤ 1 →
    Subsingleton ((A1.cpt K).Hc Λ Set.univ (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a + X * C b))) q)

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_FovRel =====
section

/-!
# S4-EtOrth, part 8: FOV-REL in degrees `≤ 1`

`S` noetherian, locally of finite type over `K` (algebraically closed, `F_q ⊆ K`), `g h ∈ Γ(S, ⊤)`, `M` on `S` with
free closed stalks of positive finite rank, `K_S := L_psi(g + t·h) ⊗ pr^* M` on `A^1_S` (`fovSh`). Given
`LpsiLin` (COUNT, `N = 1`):
* **`fovRel_isZero`**: `R^q pr_! K_S = 0` for every `q ≠ 2` (`q ≤ 1`: fibrewise, `L_psi(a + T·b)` with `b ≠ 0` by
  `LpsiLin`, `b = 0` by `lpsiConst_hc`, then the projection formula; `q ≥ 3`: relative dimension one);
* **`fovRel_hc`**: hence `H^n_c(A^1 × S, K_S) = 0` for `n < 2` (one-row Leray, S4-EtLeray `hc_eq_zero_of_lt`), for any
  compactification `d` of `S` with noetherian `Z_d` of finite type over `K` (`good_prZ_A1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtLeray Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

/-- The FOV-REL sheaf `L_psi(g + t·h) ⊗ pr^* M` on `A^1_S`. -/
abbrev fovSh (g h : Γ(S, ⊤)) (M : EtSh Λ S) : EtSh Λ (pullback (A1.toSpecK K) gS) :=
  Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS g h) ⊗ (pull (pullback.snd (A1.toSpecK K) gS) Λ).obj M

end RamanujanPetersson.EtOrth

end

end


