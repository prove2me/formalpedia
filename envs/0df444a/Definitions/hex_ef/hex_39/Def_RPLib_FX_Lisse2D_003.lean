-- Prove2me | Definitions.hex_ef.hex_39.Def_RPLib_FX_Lisse2D_003
-- name    : RPLib_FX_Lisse2D_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:37:45.910257+00:00
-- url     : https://prove2.me/theorems/ef397978-5a0d-5911-9b47-94de7fa1ba48
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 003
-- statement:
--   File 003 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CdOne_Wrap`: S4-PD (3), group layer part 4: wrappers for `cd_l ≤ 1`
--   * `S4.Def_RP_Tsen`: S4-PD (1): Tsen's theorem
--   * `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
--   * `S4.Def_RP_IntersectB_Fam1`: S4-IntersectB, file Fam1: flat neighbourhoods of finite fibres (O8, part 1)
--   * `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
--   * `S4.Def_RP_IntersectB_Pen8`: S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)
--   * `S4.Def_RP_IntersectC_Rank`: S4-IntersectC, file Rank: ranks multiply in a finite flat tower over a field (L35 core)
--   * `S4.Def_RP_IntersectC_Len`: S4-IntersectC, file Len: length under a finite flat endomorphism (L35, O2)
--   * `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
--   * `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
--   * `S4.Def_RP_IsogDegA_Mult`: S4-IsogDegA, file Mult: the degree is multiplicative (O4)
--   * `S4.Def_RP_IsogDegA_AlgMax`: S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)
--   * `S4.Def_RP_IsogDegA_SpecFib`: S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)
--   * `S4.Def_RP_IsogDegA`: S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IntersectC_Flat`: S4-IntersectC, file Flat: dominant endomorphisms are flat (L35, O3)
--   * `S4.Def_RP_IntersectC_Deg`: S4-IntersectC, file Deg: the rank of a dominant endomorphism is its degree (L35, O4)
--   * `S4.Def_RP_IsogDegB_Unram`: S4-IsogDegB, algebra part (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_Der`: S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_DerT`: S4-IsogDegB, tangent vectors over a `k`-tower (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_SepFF`: S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)
--   * `S4.Def_RP_IsogDegB_DomA`: S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)
--   * `S4.Def_RP_IsogDegB_DomB`: S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)
--   * `S4.Def_RP_IntersectC_Pit`: S4-IntersectC, file Pit: Krull's height theorem on a scheme (L36, O8)
--   * `S4.Def_RP_IntersectC_Dense`: S4-IntersectC, file Dense: translates of a separating divisor are dense (L36, O7)
--   * `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
--   * `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
--   * `S4.Def_RP_ThetaSquare_Mult1`: Unit S4-ThetaSquare, file Mult1: local algebra for the multiplicity-one count (F6a)
--   * `S4.Def_RP_ThetaSquare_Curve9`: Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
--   * `S4.Def_RP_ThetaCube_Line`: S4-ThetaCube, file Line (D-A, part LT1): the curve test for Weil divisors
--   * `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
--   * `S4.Def_RP_JacSymB_Coord`: S4-JacSymB, file D: a coordinate that is étale at finitely many points
--   * `S4.Def_RP_JacSymB_Reg`: S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)
--   * `S4.Def_RP_ThetaCube_Cof`: S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
--   * `S4.Def_RP_ThetaCube_Rank`: S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
--   * `S4.Def_RP_ThetaCube_TrPP`: S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
--   * `S4.Def_RP_ThetaCube_Bas`: S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
--   * `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
--   * `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
--   * `S4.Def_RP_JacFrob_Hom`: S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects
--   * `S4.Def_RP_JacFrob_TanP`: S4-JacFrob, part TanP: `q`-th roots in `Sym^g` (generic)
--   * `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
--   * `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
--   * `S4.Def_RP_JacAlg_Div`: Core B algebra, part 5: divisibility (unit S4-JacAlg, lemma L2 = route A1)
--   * `S4.Def_RP_JacAlg_Res`: Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)
--   * `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
--   * `S4.Def_RP_CoreB_Div`: Core B, O5 (CB1): `Pic(X̄)[l^∞]` is `l`-divisible
--   * `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
--   * `S4.Def_RP_CoreB_Pert`: Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only
--   * `S4.Def_RP_CoreB`: Unit S4-CoreB (Core B final assembly, lemmas L43-L44 of `S4_COREB_ROUTE.md` section 3): umbrella
--   * `S4.Def_RP_CdOne_KumOrb`: S4-PD (3)(iii)(K), part O: Galois orbits of primes and valuations mod `n`
--   * `S4.Def_RP_CdOne_KumVal`: S4-PD (3)(iii)(K), part V: primes and valuations along finite levels `M ≤ L` of `K̄ / K`
--   * `S4.Def_RP_CdOne_KumGrp`: S4-PD (3)(iii)(K), part G: the decomposition group of a finite level
--   * `S4.Def_RP_CdOne_KumLev`: S4-PD (3)(iii)(K), part L: level lemmas for the Kummer-closure descent
--   * `S4.Def_RP_CdOne_Trans`: S4-PD (3)(iii), part T: transport of `HypL` to `π₁^geo`
--   * `S4.Def_RP_CdOne_C1`: S4-PD (3)(iii), part C: the field `E₀` generated by the constants is C1 (Tsen)
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
--   * `S4.Def_RP_PerfectCx_Z1Ex`: S4-PD (5), E2.1: locally constant 1-cocycles are exact under `H² = 0`
--   * `S4.Def_RP_PerfectCx_Free`: S4-PD (5), E2(a) algebra: a freeness criterion over `O/λⁿ`
--   * `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
--   * `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
--   * `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
--   * `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
--   * `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
--   * `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
--   * `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
--   * `S4.Def_RP_PerfectCx_CxIso`: S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`
--   * `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
--   * `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
--   * `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
--   * `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
--   * `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
--   * `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
--   * `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
--   * `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
--   * `S4.Def_RP_TameInertia_Newton`: Tame inertia, part Newton: the Abhyankar trinomial has exactly one small root (S4-PD item (2), T6)
--   * `S4.Def_RP_TameInertia_Up`: Tame inertia, part Up: the upper bound `#Hom(I, ℤ/N) ≤ N` (S4-PD item (2), T2 + T3)
--   * `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
--   * `S4.Def_RP_Swan_Herb`: S4-Swan (K2), part 1: ramification functions, lower and upper numbering, the Herbrand function
--   * `S4.Def_RP_Swan_Loc`: S4-Swan (K2), part 6: local totally ramified data give a ramification function
--   * `S4.Def_RP_Swan_GlobV`: S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group
--   * `S4.Def_RP_Swan_GlobE`: S4-Swan (K2), part 14: ramification index = order of the inertia group, for adic valuations
--   * `S4.Def_RP_Swan_GlobF`: S4-Swan (K2), part 15: fixed rings of Dedekind domains, and fixed fractions
--   * `S4.Def_RP_Swan_LocQa`: S4-Swan (K2), part 7: tools for the quotient formula (Serre, Local Fields IV §1 Prop 3)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_20.hex_78.Def_RPLib_FX_EtFinite_003

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 003

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CdOne_Wrap`: S4-PD (3), group layer part 4: wrappers for `cd_l ≤ 1`
* `S4.Def_RP_Tsen`: S4-PD (1): Tsen's theorem
* `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
* `S4.Def_RP_IntersectB_Fam1`: S4-IntersectB, file Fam1: flat neighbourhoods of finite fibres (O8, part 1)
* `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
* `S4.Def_RP_IntersectB_Pen8`: S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)
* `S4.Def_RP_IntersectC_Rank`: S4-IntersectC, file Rank: ranks multiply in a finite flat tower over a field (L35 core)
* `S4.Def_RP_IntersectC_Len`: S4-IntersectC, file Len: length under a finite flat endomorphism (L35, O2)
* `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
* `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
* `S4.Def_RP_IsogDegA_Mult`: S4-IsogDegA, file Mult: the degree is multiplicative (O4)
* `S4.Def_RP_IsogDegA_AlgMax`: S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)
* `S4.Def_RP_IsogDegA_SpecFib`: S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)
* `S4.Def_RP_IsogDegA`: S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IntersectC_Flat`: S4-IntersectC, file Flat: dominant endomorphisms are flat (L35, O3)
* `S4.Def_RP_IntersectC_Deg`: S4-IntersectC, file Deg: the rank of a dominant endomorphism is its degree (L35, O4)
* `S4.Def_RP_IsogDegB_Unram`: S4-IsogDegB, algebra part (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_Der`: S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_DerT`: S4-IsogDegB, tangent vectors over a `k`-tower (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_SepFF`: S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)
* `S4.Def_RP_IsogDegB_DomA`: S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)
* `S4.Def_RP_IsogDegB_DomB`: S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)
* `S4.Def_RP_IntersectC_Pit`: S4-IntersectC, file Pit: Krull's height theorem on a scheme (L36, O8)
* `S4.Def_RP_IntersectC_Dense`: S4-IntersectC, file Dense: translates of a separating divisor are dense (L36, O7)
* `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
* `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
* `S4.Def_RP_ThetaSquare_Mult1`: Unit S4-ThetaSquare, file Mult1: local algebra for the multiplicity-one count (F6a)
* `S4.Def_RP_ThetaSquare_Curve9`: Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
* `S4.Def_RP_ThetaCube_Line`: S4-ThetaCube, file Line (D-A, part LT1): the curve test for Weil divisors
* `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
* `S4.Def_RP_JacSymB_Coord`: S4-JacSymB, file D: a coordinate that is étale at finitely many points
* `S4.Def_RP_JacSymB_Reg`: S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)
* `S4.Def_RP_ThetaCube_Cof`: S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
* `S4.Def_RP_ThetaCube_Rank`: S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
* `S4.Def_RP_ThetaCube_TrPP`: S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
* `S4.Def_RP_ThetaCube_Bas`: S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
* `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
* `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
* `S4.Def_RP_JacFrob_Hom`: S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects
* `S4.Def_RP_JacFrob_TanP`: S4-JacFrob, part TanP: `q`-th roots in `Sym^g` (generic)
* `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
* `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
* `S4.Def_RP_JacAlg_Div`: Core B algebra, part 5: divisibility (unit S4-JacAlg, lemma L2 = route A1)
* `S4.Def_RP_JacAlg_Res`: Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)
* `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
* `S4.Def_RP_CoreB_Div`: Core B, O5 (CB1): `Pic(X̄)[l^∞]` is `l`-divisible
* `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
* `S4.Def_RP_CoreB_Pert`: Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only
* `S4.Def_RP_CoreB`: Unit S4-CoreB (Core B final assembly, lemmas L43-L44 of `S4_COREB_ROUTE.md` section 3): umbrella
* `S4.Def_RP_CdOne_KumOrb`: S4-PD (3)(iii)(K), part O: Galois orbits of primes and valuations mod `n`
* `S4.Def_RP_CdOne_KumVal`: S4-PD (3)(iii)(K), part V: primes and valuations along finite levels `M ≤ L` of `K̄ / K`
* `S4.Def_RP_CdOne_KumGrp`: S4-PD (3)(iii)(K), part G: the decomposition group of a finite level
* `S4.Def_RP_CdOne_KumLev`: S4-PD (3)(iii)(K), part L: level lemmas for the Kummer-closure descent
* `S4.Def_RP_CdOne_Trans`: S4-PD (3)(iii), part T: transport of `HypL` to `π₁^geo`
* `S4.Def_RP_CdOne_C1`: S4-PD (3)(iii), part C: the field `E₀` generated by the constants is C1 (Tsen)
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
* `S4.Def_RP_PerfectCx_Z1Ex`: S4-PD (5), E2.1: locally constant 1-cocycles are exact under `H² = 0`
* `S4.Def_RP_PerfectCx_Free`: S4-PD (5), E2(a) algebra: a freeness criterion over `O/λⁿ`
* `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
* `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
* `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
* `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
* `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
* `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
* `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
* `S4.Def_RP_PerfectCx_CxIso`: S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`
* `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
* `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
* `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
* `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
* `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
* `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
* `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
* `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
* `S4.Def_RP_TameInertia_Newton`: Tame inertia, part Newton: the Abhyankar trinomial has exactly one small root (S4-PD item (2), T6)
* `S4.Def_RP_TameInertia_Up`: Tame inertia, part Up: the upper bound `#Hom(I, ℤ/N) ≤ N` (S4-PD item (2), T2 + T3)
* `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
* `S4.Def_RP_Swan_Herb`: S4-Swan (K2), part 1: ramification functions, lower and upper numbering, the Herbrand function
* `S4.Def_RP_Swan_Loc`: S4-Swan (K2), part 6: local totally ramified data give a ramification function
* `S4.Def_RP_Swan_GlobV`: S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group
* `S4.Def_RP_Swan_GlobE`: S4-Swan (K2), part 14: ramification index = order of the inertia group, for adic valuations
* `S4.Def_RP_Swan_GlobF`: S4-Swan (K2), part 15: fixed rings of Dedekind domains, and fixed fractions
* `S4.Def_RP_Swan_LocQa`: S4-Swan (K2), part 7: tools for the quotient formula (Serre, Local Fields IV §1 Prop 3)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CdOne_Wrap =====
section

/-!
# S4-PD (3), group layer part 4: wrappers for `cd_l ≤ 1`

* `card_eq_pow_of_nsmul`: a finite abelian group killed by `lⁿ` has order a power of `l` (Cauchy);
* `cd_le_one_of_nsmul`: `cd_le_one` for modules killed by `lⁿ`;
* `repAct`, `h2_eq_zero`: the statement for a closed (compact) subgroup `Γ` of a topological group `G` acting on
  `M` through a representation `ρ` with open kernel (the `S4-CurveCoh` convention: cochains on `Γ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace RamanujanPetersson.CdOne

open groupCohomology Topology

section Rep

variable {k : Type*} [CommRing k] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type u} [AddCommGroup M] [Module k M]

/-- The action of a subgroup `Γ` on `M` through `ρ`. -/
def repAct (ρ : Representation k G M) (Γ : Subgroup G) : DistribMulAction Γ M where
  smul g m := ρ g m
  one_smul m := by
    show ρ ((1 : Γ) : G) m = m
    simp
  mul_smul g h m := by
    show ρ ((g * h : Γ) : G) m = ρ g (ρ h m)
    simp
  smul_zero g := map_zero (ρ g)
  smul_add g a b := map_add (ρ g) a b

theorem repAct_lc (ρ : Representation k G M) (Γ : Subgroup G) (hρ : IsOpen (ρ.ker : Set G)) (m : M) :
    IsLocallyConstant fun g : Γ => ρ g m := by
  have hH : IsOpen (((ρ.ker).comap Γ.subtype : Subgroup Γ) : Set Γ) := hρ.preimage continuous_subtype_val
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h1 : (((ρ.ker).comap Γ.subtype : Subgroup Γ) : Set Γ) ∈ 𝓝 (1 : Γ) :=
    hH.mem_nhds (Subgroup.one_mem _)
  have h2 : Filter.Tendsto (fun x : Γ => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    have := (continuous_mul_left g⁻¹).tendsto g
    rwa [inv_mul_cancel] at this
  filter_upwards [h2 h1] with x hx
  have hx' : ρ ((g⁻¹ * x : Γ) : G) = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_comap.mp hx)
  have hxg : x = g * (g⁻¹ * x) := (mul_inv_cancel_left g x).symm
  calc ρ (x : G) m = ρ ((g * (g⁻¹ * x) : Γ) : G) m := by rw [← hxg]
    _ = ρ g (ρ ((g⁻¹ * x : Γ) : G) m) := by simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
    _ = ρ g m := by rw [hx']; rfl

end Rep

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_Tsen =====
section

set_option autoImplicit false

/-!
# S4-PD (1): Tsen's theorem

* `IsC1.of_algebraic`: an algebraic extension of a `C₁` field is `C₁` (adjoin the coefficients, `IsC1.of_finite`).
* `tsen`: **Tsen's theorem.** Every algebraic extension of `k(t)`, `k` algebraically closed, is `C₁`
  (strong form `IsC1`: polynomials in `n` variables of total degree `< n` without constant term have a nonzero zero).
* `IsC1.norm_surjective`: over a `C₁` field the norm of every finite extension is surjective.
* `tsen_norm_surjective`: the norm of a finite extension of an algebraic extension of `k(t)` is surjective.
-/

namespace RamanujanPetersson.Tsen

open MvPolynomial

/-- **Tsen's theorem.** An algebraic extension of the rational function field `k(t)` over an algebraically closed
field `k` is `C₁`. -/
theorem tsen (k : Type*) [Field k] [IsAlgClosed k] (L : Type*) [Field L] [Algebra (RatFunc k) L]
    [Algebra.IsAlgebraic (RatFunc k) L] : IsC1 L :=
  (isC1_ratFunc k).of_algebraic

end RamanujanPetersson.Tsen


end

-- ===== S4.Def_RP_IntersectB_Pen4 =====
section

/-!
# S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`

* `exists_regOpen`: the regular locus of a rational function on an integral scheme, with the
  section it defines there (sheaf gluing).
* `hid_of_res`: an identity of sections on `O ⊓ W` gives the identity on `C ∩ O` used by
  `isPullback_fibre`.
* `appLE_eq_of_local`: a section pulled back along a morphism is computed stalkwise.
* `pencil_chart`: near every point, local equations `u`, `v` of the zeros and poles of `f` with
  `(u - v) (f / (f - 1) - n) = h` for the generator `h` of the fibre over `n ∈ {0, 1}`.
* `isPullback_pencil`: the fibres over `0` and `1` of the graph family of `f / (f - 1)` on `C`
  are the subschemes `effI (div f) ⊔ C` and `effI (-div f) ⊔ C`, provided `C` misses the common
  points of the zero and pole divisors.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology IsLocalRing

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors

lemma isUnit_sub_of_nonunit {R : Type*} [CommRing R] [IsLocalRing R] {a b : R} (ha : ¬IsUnit a)
    (hb : IsUnit b) : IsUnit (a - b) := by
  by_contra h
  have := (maximalIdeal R).sub_mem ((mem_maximalIdeal a).mpr ha) ((mem_maximalIdeal _).mpr h)
  rw [sub_sub_cancel] at this
  exact (mem_maximalIdeal b).mp this hb

lemma pencil_K {K : Type*} [Field K] {f U V H : K} (hf1 : f ≠ 1) (n : K) (huv : U = f * V)
    (hh : H = U - n * (U - V)) : (U - V) * (f / (f - 1) - n) = H := by
  have : f - 1 ≠ 0 := sub_ne_zero.mpr hf1
  rw [hh, huv]
  field_simp

lemma appLE_res {X Y : Scheme.{u}} (f : X ⟶ Y) {U U' : Y.Opens} (hU : U' ≤ U) {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U') (s : Γ(Y, U)) :
    f.appLE U' V e (Y.presheaf.map (homOfLE hU).op s) =
      f.appLE U V (e.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE hU)).le) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

lemma res_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {V V' : X.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (hV : V' ≤ V) (s : Γ(Y, U)) :
    X.presheaf.map (homOfLE hV).op (f.appLE U V e s) = f.appLE U V' (hV.trans e) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

lemma res_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) {V : X.Opens} (s : Γ(Y, ⊤)) :
    X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (f.appTop s) = f.appLE ⊤ V le_top s := rfl

section Reg

variable {X : Scheme.{u}} [IsIntegral X]

/-- The regular locus `O` of a rational function `r` on an integral scheme, with the section of
`𝒪(O)` that `r` defines. -/
theorem exists_regOpen (r : X.functionField) :
    ∃ O : X.Opens, ∃ g : Γ(X, O), (∀ x (hx : x ∈ O),
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ O x hx g) = r) ∧
      ∀ x : X, r ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) → x ∈ O := by
  let ι := {p : Σ U : X.Opens, Γ(X, U) // ∀ x (hx : x ∈ p.1),
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ p.1 x hx p.2) = r}
  let U : ι → X.Opens := fun i => i.1.1
  let sf : ∀ i : ι, Γ(X, U i) := fun i => i.1.2
  have hc : TopCat.Presheaf.IsCompatible X.sheaf.1 U sf := by
    intro i j
    refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x hx => ?_
    show X.presheaf.germ (U i ⊓ U j) x hx
        (X.presheaf.map (TopologicalSpace.Opens.infLELeft (U i) (U j)).op (sf i)) =
      X.presheaf.germ (U i ⊓ U j) x hx
        (X.presheaf.map (TopologicalSpace.Opens.infLERight (U i) (U j)).op (sf j))
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact IsFractionRing.injective (X.presheaf.stalk x) X.functionField
      ((i.2 x hx.1).trans (j.2 x hx.2).symm)
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing U sf hc
  refine ⟨iSup U, s, fun x hx => ?_, fun x ⟨y, hy⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    have e := X.presheaf.germ_res_apply (TopologicalSpace.Opens.leSupr U i) x hi s
    rw [show X.presheaf.map (TopologicalSpace.Opens.leSupr U i).op s = sf i from hs i] at e
    rw [← e]
    exact i.2 x hi
  · obtain ⟨W, hxW, t, rfl⟩ := X.presheaf.exists_germ_eq (x := x) y
    haveI : Nonempty W := ⟨⟨x, hxW⟩⟩
    rw [Scheme.algebraMap_germ_eq_germToFunctionField] at hy
    let i : ι := ⟨⟨W, t⟩, fun x' hx' => by
      haveI : Nonempty W := ⟨⟨x', hx'⟩⟩
      rw [Scheme.algebraMap_germ_eq_germToFunctionField]; exact hy⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hxW⟩

lemma mem_range_generic (r : X.functionField) (x : X) (hx : x = genericPoint X) :
    r ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  subst hx
  obtain ⟨W, hW, t, rfl⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) r
  haveI : Nonempty W := ⟨⟨_, hW⟩⟩
  exact ⟨X.presheaf.germ W _ hW t, Scheme.algebraMap_germ_eq_germToFunctionField X hW t⟩

lemma res_eq_of_germ {U : X.Opens} (x : X) (hx : x ∈ U) {s t : Γ(X, U)}
    (h : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx t)) : s = t :=
  germ_injective_of_isIntegral X x hx (IsFractionRing.injective _ _ h)

end Reg

section Hid

variable {X S : Scheme.{u}}

/-- A section pulled back along `ι` is computed stalkwise: it suffices that near every point of
the image, `a (s - c) = h` with `a` a unit at the point and `h` killed by `ι`. -/
lemma appLE_eq_of_local {Y : Scheme.{u}} (ι : Y ⟶ X) (U : X.Opens) (e : ⊤ ≤ ι ⁻¹ᵁ U)
    (s : Γ(X, U)) (c : Γ(X, ⊤))
    (H : ∀ y : Y, ∃ W : X.Opens, ∃ hW : ι y ∈ W, ∃ a h : Γ(X, W),
      IsUnit (X.presheaf.germ W (ι y) hW a) ∧ ι.app W h = 0 ∧
      X.presheaf.germ W (ι y) hW a * (X.presheaf.germ U (ι y)
        (e (show y ∈ (⊤ : Y.Opens) from trivial)) s - X.presheaf.germ ⊤ (ι y) trivial c) =
        X.presheaf.germ W (ι y) hW h) :
    ι.appLE U ⊤ e s = ι.appTop c := by
  refine TopCat.Presheaf.section_ext Y.sheaf _ _ _ fun y _ => ?_
  obtain ⟨W, hW, a, h, ha, h0, hid⟩ := H y
  have hu : IsUnit (ι.stalkMap y (X.presheaf.germ W (ι y) hW a)) := ha.map _
  have := congrArg (ι.stalkMap y) hid
  simp only [map_mul, map_sub, Scheme.Hom.germ_stalkMap_apply, h0, map_zero] at this hu
  have h2 := sub_eq_zero.mp ((hu.mul_right_eq_zero).mp this)
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
  erw [TopCat.Presheaf.germ_res_apply]
  erw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply] at h2
  exact h2

end Hid

section Pencil

variable {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (O : X.Opens)

lemma mem_support_iff_germ (I : X.IdealSheafData) {W : X.affineOpens} {x : X}
    (hx : x ∈ (W : X.Opens)) {u : Γ(X, W)} (hu : I.ideal W = Ideal.span {u}) :
    x ∈ I.support ↔ ¬IsUnit (X.presheaf.germ W x hx u) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, hu, Scheme.zeroLocus_span,
    Scheme.mem_zeroLocus_iff]
  simp [Scheme.mem_basicOpen X u x hx]

lemma top_le_preimage (J : X.IdealSheafData) {O : X.Opens} (hJO : (J.support : Set X) ⊆ O) :
    (⊤ : J.subscheme.Opens) ≤ J.subschemeι ⁻¹ᵁ O := fun y _ =>
  show J.subschemeι y ∈ O from hJO (show J.subschemeι y ∈ (J.support : Set X) by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y, rfl⟩)

end Pencil

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Fam1 =====
section

/-!
# S4-IntersectB, file Fam1: flat neighbourhoods of finite fibres (O8, part 1)

* `flat_atPrime_of_flat_away`: if `M_b` is flat over `B` then so is `M_𝔮` for every prime `𝔮 ∌ b`.
* `flat_away_of_projective`: `M_b` is flat over `B` when `(M_b)` is projective over `B_b`.
* `flat_semilocal`: for `M` finite over `B` with `M_𝔮` flat over `B` for all `𝔮` over `𝔭`, the
  semilocal ring `M_𝔭` is flat over `B`.
* `exists_flat_basicOpen`: (ring form of the open flat locus) there is `b ∉ 𝔭` such that `M_𝔮` is
  flat over `B` for every prime `𝔮` of `M` not containing `b`.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace RamanujanPetersson.IntersectB

section Ring

variable {B M : Type u} [CommRing B] [CommRing M] [Algebra B M]

theorem flat_atPrime_of_flat_away (b : B) (𝔮 : Ideal M) [𝔮.IsPrime]
    (hb : algebraMap B M b ∉ 𝔮)
    (hN : Module.Flat B (Localization (Algebra.algebraMapSubmonoid M (Submonoid.powers b)))) :
    Module.Flat B (Localization.AtPrime 𝔮) := by
  set S := Algebra.algebraMapSubmonoid M (Submonoid.powers b) with hSdef
  have hS : S ≤ 𝔮.primeCompl := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    show _ ∉ 𝔮
    rw [map_pow]
    exact fun h => hb (‹𝔮.IsPrime›.mem_of_pow_mem n h)
  letI : Algebra (Localization S) (Localization.AtPrime 𝔮) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ S 𝔮.primeCompl hS
  have : IsScalarTower M (Localization S) (Localization.AtPrime 𝔮) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ S 𝔮.primeCompl hS
  have : IsLocalization (𝔮.primeCompl.map (algebraMap M (Localization S)))
      (Localization.AtPrime 𝔮) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ S 𝔮.primeCompl hS
  have : Module.Flat (Localization S) (Localization.AtPrime 𝔮) :=
    IsLocalization.flat _ (𝔮.primeCompl.map (algebraMap M (Localization S)))
  have : IsScalarTower B (Localization S) (Localization.AtPrime 𝔮) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply B M (Localization S),
        IsScalarTower.algebraMap_apply B M (Localization.AtPrime 𝔮),
        ← IsScalarTower.algebraMap_apply M (Localization S) (Localization.AtPrime 𝔮)]
  exact Module.Flat.trans B (Localization S) (Localization.AtPrime 𝔮)

theorem flat_away_of_projective (b : B)
    [Module.Projective (Localization.Away b) (LocalizedModule.Away b M)] :
    Module.Flat B (Localization (Algebra.algebraMapSubmonoid M (Submonoid.powers b))) := by
  have : Module.Flat B (LocalizedModule.Away b M) :=
    (Module.flat_iff_of_isLocalization (Localization.Away b) (Submonoid.powers b) _).mp
      inferInstance
  have : IsLocalizedModule (Submonoid.powers b) (IsScalarTower.toAlgHom B M
      (Localization (Algebra.algebraMapSubmonoid M (Submonoid.powers b)))).toLinearMap :=
    isLocalizedModule_iff_isLocalization.mpr inferInstance
  exact Module.Flat.of_linearEquiv (IsLocalizedModule.iso (Submonoid.powers b) (IsScalarTower.toAlgHom
    B M (Localization (Algebra.algebraMapSubmonoid M (Submonoid.powers b)))).toLinearMap).symm

theorem flat_semilocal [Module.Finite B M] (𝔭 : Ideal B) [𝔭.IsPrime]
    (h : ∀ (𝔮 : Ideal M) [𝔮.IsPrime], 𝔮.comap (algebraMap B M) = 𝔭 →
      Module.Flat B (Localization.AtPrime 𝔮)) :
    Module.Flat B (Localization (Algebra.algebraMapSubmonoid M 𝔭.primeCompl)) := by
  set Sp := Algebra.algebraMapSubmonoid M 𝔭.primeCompl
  refine Module.flat_of_isLocalized_maximal (Localization Sp) (Localization Sp)
    (fun P _ => Localization.AtPrime P) (fun P _ => Algebra.linearMap _ _) (fun P hP => ?_)
  have hmax : (P.comap (algebraMap (Localization.AtPrime 𝔭) (Localization Sp))).IsMaximal :=
    Ideal.IsMaximal.under (Localization.AtPrime 𝔭) P
  have h𝔮 : (P.comap (algebraMap M (Localization Sp))).comap (algebraMap B M) = 𝔭 := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq B (Localization.AtPrime 𝔭) (Localization Sp),
      ← Ideal.comap_comap, IsLocalRing.eq_maximalIdeal hmax]
    exact Localization.AtPrime.under_maximalIdeal (I := 𝔭)
  have := h _ h𝔮
  exact Module.Flat.of_linearEquiv
    ((IsLocalization.localizationLocalizationAtPrimeIsoLocalization Sp P).restrictScalars
      B).toLinearEquiv.symm

end Ring

section Scheme

theorem isFinite_restrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (hUV : U ≤ V)
    [IsFinite (f ∣_ V)] : IsFinite (f ∣_ U) := by
  have hE : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U := by simpa [Scheme.Hom.image_preimage_eq_opensRange_inf]
  have : MorphismProperty.RespectsIso @IsFinite :=
    MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) => inferInstance
  exact (MorphismProperty.arrow_mk_iso_iff @IsFinite
    (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U) ≪≫ morphismRestrictEq f hE)).mp inferInstance

theorem finite_app_of_isFinite_restrict {X Y : Scheme.{u}} (p : X ⟶ Y) (U : Y.Opens)
    (hU : IsAffineOpen U) [IsFinite (p ∣_ U)] : (p.app U).hom.Finite := by
  have : IsAffine U := hU
  have h := Scheme.Hom.finite_appTop (p ∣_ U)
  change ((p ∣_ U).app ⊤).hom.Finite at h
  rw [morphismRestrict_app'] at h
  rw [Scheme.Hom.app_eq_appLE]
  exact (Scheme.Hom.appLE_congr _ _ (Scheme.Opens.ι_image_top U) (by simp)
    (fun φ => φ.hom.Finite)).mp h

theorem mem_basicOpen_iff_primeIdealOf {Y : Scheme.{u}} {U : Y.Opens} (hU : IsAffineOpen U)
    (y : Y) (hy : y ∈ U) (b : Γ(Y, U)) :
    y ∈ Y.basicOpen b ↔ b ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hy⟩
  have := hU.isLocalization_stalk ⟨y, hy⟩
  rw [Scheme.mem_basicOpen Y b y hy]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk y) _ b

theorem stalkMap_flat_iff {X Y : Scheme.{u}} (p : X ⟶ Y) (U : Y.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (p ⁻¹ᵁ U)) (x : X) (hx : p x ∈ U) :
    (p.stalkMap x).hom.Flat ↔
      letI := (p.app U).hom.toAlgebra
      Module.Flat Γ(Y, U) (Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal) := by
  letI := (p.app U).hom.toAlgebra
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨p x, hx⟩
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : p ⁻¹ᵁ U)
  have hlt := hU.isLocalization_stalk ⟨p x, hx⟩
  have hlx := hV.isLocalization_stalk ⟨x, hx⟩
  letI : Algebra (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) := (p.stalkMap x).hom.toAlgebra
  letI : Algebra Γ(Y, U) (X.presheaf.stalk x) :=
    ((p.stalkMap x).hom.comp (Y.presheaf.germ U (p x) hx).hom).toAlgebra
  have : IsScalarTower Γ(Y, U) (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(Y, U) Γ(X, p ⁻¹ᵁ U) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun r => Scheme.Hom.germ_stalkMap_apply p U x hx r
  change Module.Flat (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) ↔ _
  rw [Module.flat_iff_of_isLocalization (Y.presheaf.stalk (p x))
    (hU.primeIdealOf ⟨p x, hx⟩).asIdeal.primeCompl]
  let e : Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal ≃ₐ[Γ(X, p ⁻¹ᵁ U)]
      X.presheaf.stalk x :=
    IsLocalization.algEquiv (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ _
  exact ⟨fun _ => Module.Flat.of_linearEquiv (e.restrictScalars Γ(Y, U)).toLinearEquiv,
    fun _ => Module.Flat.of_linearEquiv (e.restrictScalars Γ(Y, U)).toLinearEquiv.symm⟩

end Scheme

section Const

theorem flat_restrict_of_stalk {Z T : Scheme.{u}} (p : Z ⟶ T) (V : T.Opens)
    (H : ∀ z, p z ∈ V → (p.stalkMap z).hom.Flat) : Flat (p ∣_ V) :=
  Flat.of_stalkMap _ fun x =>
    (RingHom.Flat.respectsIso.arrow_mk_iso_iff (morphismRestrictStalkMap p V x)).mpr (H x.1 x.2)

theorem finrank_pullback_eq_restrict {Z T P S : Scheme.{u}} (p : Z ⟶ T) (V : T.Opens)
    [Flat (p ∣_ V)] [IsFinite (p ∣_ V)] (fst : P ⟶ Z) (snd : P ⟶ S) (c : S ⟶ T)
    (h : IsPullback fst snd p c) (hc : Set.range c ⊆ V) (s : S) :
    ∃ a : V.toScheme, snd.finrank s = (p ∣_ V).finrank a := by
  let c' : S ⟶ V.toScheme := IsOpenImmersion.lift V.ι c (by rw [Scheme.Opens.range_ι]; exact hc)
  have hc' : c' ≫ V.ι = c := IsOpenImmersion.lift_fac _ _ _
  have hr := (isPullback_morphismRestrict p V).flip
  let fst' : P ⟶ (p ⁻¹ᵁ V).toScheme :=
    hr.lift fst (snd ≫ c') (by rw [h.w, Category.assoc, hc'])
  have e1 : fst' ≫ (p ⁻¹ᵁ V).ι = fst := hr.lift_fst _ _ _
  have h' : IsPullback fst' snd (p ∣_ V) c' := by
    refine IsPullback.of_right ?_ (hr.lift_snd _ _ _) hr
    rw [e1, hc']
    exact h
  exact ⟨c' s, Scheme.Hom.finrank_of_isPullback fst' snd (p ∣_ V) c' h' s⟩

theorem finrank_restrict_eq {Z T : Scheme.{u}} [IrreducibleSpace T] [IsLocallyNoetherian T]
    (p : Z ⟶ T) (V : T.Opens) [Flat (p ∣_ V)] [IsFinite (p ∣_ V)] (a b : V.toScheme) :
    (p ∣_ V).finrank a = (p ∣_ V).finrank b := by
  have hV : _root_.IsPreconnected (V : Set T) :=
    ((IrreducibleSpace.isIrreducible_univ (X := T)).isPreirreducible.open_subset V.2
      (Set.subset_univ _)).isPreconnected
  have : _root_.PreconnectedSpace V.toScheme := isPreconnected_iff_preconnectedSpace.mp hV
  exact (Scheme.Hom.isLocallyConstant_finrank (p ∣_ V)).apply_eq_of_preconnectedSpace a b

end Const

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen5 =====
section

/-!
# S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)

* `mem_of_mul_mem_of_ass`, `nzd_algebraMap`: non-zero-divisors from associated primes and
  under localisation.
* `nzd_germ_subscheme`, `nzd_germ_CO`: a local equation avoiding the associated points of `C`
  is a non-zero-divisor in the stalks of `C` and of `C ∩ O`.
* `pencil_chart2`: charts of the pencil at a point of the fibre with the unit `u - v` and the
  associated-prime condition on the fibre equation.
* `hy_pencil`, `hm_pencil`: the two hypotheses of `flat_famL`.
* `len_pencil`: `len (effI (div f) ⊔ C) = len (effI (-div f) ⊔ C)` for `C` avoiding the common
  points of zeros and poles and with no associated point on them.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology IsLocalRing

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors

section NZD

/-- An element outside every associated prime of `R ⧸ I` is a non-zero-divisor modulo `I`. -/
lemma mem_of_mul_mem_of_ass {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) {h : R}
    (hh : ∀ p ∈ associatedPrimes R (R ⧸ I), h ∉ p) {r : R} (hr : h * r ∈ I) : r ∈ I := by
  have hreg : IsSMulRegular (R ⧸ I) h := by
    by_contra hc
    have hmem : h ∈ ⋃ p ∈ associatedPrimes R (R ⧸ I), (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R (R ⧸ I)]; exact hc
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem
    obtain ⟨p, hp, hhp⟩ := hmem
    exact hh p hp hhp
  have e : h • Ideal.Quotient.mk I r = h • (0 : R ⧸ I) := by
    rw [smul_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 hr
  exact Ideal.Quotient.eq_zero_iff_mem.1 (hreg e)

/-- The image of a non-zero-divisor in a localisation is a non-zero-divisor. -/
lemma nzd_algebraMap {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (M : Submonoid R)
    [IsLocalization M T] {t : R} (ht : ∀ r, t * r = 0 → r = 0) :
    ∀ b : T, algebraMap R T t * b = 0 → b = 0 := by
  intro b hb
  obtain ⟨r, s, rfl⟩ := IsLocalization.mk'_surjective M b
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hb
  rw [IsLocalization.mk'_eq_zero_iff]
  obtain ⟨m, hm⟩ := hb
  exact ⟨m, ht _ (by rw [mul_left_comm]; exact hm)⟩

end NZD

section Chart

end Chart

section Len

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [IsProper A.hom] [IsIntegral A.left]
  [IsLocallyNoetherian A.left]

lemma finite_subscheme {X : Scheme.{u}} (J : X.IdealSheafData) (h : (J.support : Set X).Finite) :
    Finite J.subscheme := by
  have hi : Function.Injective J.subschemeι := J.subschemeι.isEmbedding.injective
  refine Set.finite_univ_iff.mp (Set.Finite.of_finite_image (h.subset ?_) hi.injOn)
  rintro _ ⟨z, -, rfl⟩
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨z, rfl⟩

end Len

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen8 =====
section

/-!
# S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)

* `mem_support_prod`, `mem_support_effI`: points of the support of a product and of `effI D`.
* `height_add_one_le_of_lt`, `height_effI_inf`: the common points of the zeros and the poles of
  `f` have height `< n` when every point has height `≤ n + 1`.
* `len_pencil_comap`: `len_pencil` transported along an automorphism over `k`.
* `inum_pencil`: `inum (effI (div f), E) = inum (effI (-div f), E)`.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors

section Height

variable {X : Scheme.{u}}

lemma mem_support_prod {β : Type*} (s : Finset β) (I : β → X.IdealSheafData) {x : X}
    (hx : x ∈ ((∏ z ∈ s, I z).support : Set X)) : ∃ z ∈ s, x ∈ ((I z).support : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.support_top] at hx
    simp at hx
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul, Closeds.coe_sup] at hx
    rcases hx with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨z, hz, h⟩ := ih h
      exact ⟨z, Finset.mem_insert_of_mem hz, h⟩

lemma height_add_one_le_of_lt [IrreducibleSpace X] (n : ℕ)
    (hdim : ∀ x : X, Order.height x ≤ (n + 1 : ℕ)) {x y : X} (hxy : x < y)
    (hy : Order.coheight y = 1) : Order.height x + 1 ≤ n := by
  have hyη : y < genericPoint X := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (genericPoint_specializes y)) fun h => ?_
    have hmax : IsMax y := fun b _ => (Scheme.le_iff_specializes.mpr (genericPoint_specializes b)).trans h
    rw [Order.coheight_eq_zero.mpr hmax] at hy
    exact zero_ne_one hy
  have h4 : Order.height x + 1 + 1 ≤ (n : ℕ∞) + 1 :=
    calc Order.height x + 1 + 1 ≤ Order.height y + 1 := by
          gcongr; exact Order.height_add_one_le hxy
      _ ≤ Order.height (genericPoint X) := Order.height_add_one_le hyη
      _ ≤ ((n + 1 : ℕ) : ℕ∞) := hdim _
      _ = (n : ℕ∞) + 1 := Nat.cast_succ n
  exact (WithTop.add_le_add_iff_right ENat.one_ne_top).mp h4

end Height

section Pencil

end Pencil

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectC_Rank =====
section

/-!
# S4-IntersectC, file Rank: ranks multiply in a finite flat tower over a field (L35 core)

* `finrank_eq_mul_of_flat`: `R` finite over a field `K`, `M` finite flat over `R` of rank `d` at every prime
  ⇒ `finrank K M = d * finrank K R` (semilocal freeness, `Module.free_of_flat_of_finrank_eq`).
* `finrank_comp_SpecMap`: the scheme form, for `g : W ⟶ Spec R` finite flat of rank `d` everywhere.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits TensorProduct

namespace RamanujanPetersson.IntersectC

/-- Ranks multiply: `finrank K M = d * finrank K R` for `M` finite flat of constant rank `d` over `R`. -/
theorem finrank_eq_mul_of_flat (K R M : Type u) [Field K] [CommRing R] [Algebra K R]
    [Module.Finite K R] [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    [Module.Finite R M] [Module.Flat R M] (d : ℕ)
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = d) :
    Module.finrank K M = d * Module.finrank K R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · haveI : Subsingleton M := Module.subsingleton R M
    simp [Module.finrank_zero_of_subsingleton]
  haveI : IsArtinianRing R := IsArtinianRing.of_finite K R
  have : Finite (MaximalSpectrum R) := inferInstance
  have hrk : ∀ P : MaximalSpectrum R, Module.finrank (R ⧸ P.1) ((R ⧸ P.1) ⊗[R] M) = d := by
    intro P
    haveI : P.1.IsMaximal := P.2
    letI : Field (R ⧸ P.1) := Ideal.Quotient.field P.1
    calc Module.finrank (R ⧸ P.1) ((R ⧸ P.1) ⊗[R] M)
        = Module.finrank P.1.ResidueField
            (P.1.ResidueField ⊗[R ⧸ P.1] ((R ⧸ P.1) ⊗[R] M)) :=
          (Module.finrank_baseChange).symm
      _ = Module.finrank P.1.ResidueField (P.1.ResidueField ⊗[R] M) :=
          (AlgebraTensorModule.cancelBaseChange R (R ⧸ P.1) P.1.ResidueField
            P.1.ResidueField M).finrank_eq
      _ = Module.rankAtStalk M ⟨P.1, P.2.isPrime⟩ := Ideal.finrank_fiber_eq_rankAtStalk P.1
      _ = d := hd _
  haveI : Module.Free R M := Module.free_of_flat_of_finrank_eq R M d hrk
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have h1 : Module.finrank R M = d := by
    rw [← hd ⟨m, hm.isPrime⟩, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  rw [← Module.finrank_mul_finrank K R M, h1, mul_comm]

end RamanujanPetersson.IntersectC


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

open RamanujanPetersson.IntersectB

/-- The rank of a finite flat finitely presented morphism to a preconnected scheme is constant. -/
theorem finrank_eq_of_preconnected {X Y : Scheme.{u}} (φ : X ⟶ Y) [Flat φ] [IsFinite φ]
    [LocallyOfFinitePresentation φ] [PreconnectedSpace Y] (x y : Y) :
    φ.finrank x = φ.finrank y :=
  (Scheme.Hom.isLocallyConstant_finrank φ).apply_eq_of_preconnectedSpace x y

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

theorem quasiFiniteAt_iff_of_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y) :
    f.QuasiFiniteAt x ↔
      (Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap x).hom.QuasiFinite := by
  subst h
  simp [Scheme.Hom.QuasiFiniteAt]

section Abelian

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

variable (φ : A ⟶ A) [IsMonHom φ]

variable [IsAlgClosed k] [IsProper A.hom]

instance locallyOfFiniteType_left : LocallyOfFiniteType φ.left := by
  have : LocallyOfFiniteType (φ.left ≫ A.hom) := by rw [Over.w φ]; infer_instance
  exact locallyOfFiniteType_of_comp φ.left A.hom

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

/-- In a tower `k → K → L` with `K ≃ₐ[k] L` and `L` essentially of finite type over `k`,
`L` is finite over `K`. -/
theorem finiteDimensional_of_algEquiv {k K L : Type u} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [hKL : Algebra K L] [IsScalarTower k K L] (e : K ≃ₐ[k] L)
    [Algebra.EssFiniteType k L] : FiniteDimensional K L := by
  have hadd := trdeg_add_eq k K (A := L)
  rw [e.trdeg_eq] at hadd
  have h0 : Algebra.trdeg K L = 0 :=
    Cardinal.eq_of_add_eq_add_left (hadd.trans (add_zero _).symm) (trdeg_lt_aleph0 k L)
  have : Algebra.IsAlgebraic K L := trdeg_eq_zero_iff.1 h0
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp k K L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem appTop_germ {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    f.appTop ≫ X.presheaf.germ ⊤ x trivial = Y.presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x :=
  (Scheme.Hom.germ_stalkMap f ⊤ x trivial).symm

section Variety

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

/-- The structure map `k → Γ(Spec k) → Γ(A) → K(A)`. -/
noncomputable def kMap [IrreducibleSpace A.left] : k →+* A.left.functionField :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appTop ≫
    A.left.presheaf.germ ⊤ (genericPoint A.left) trivial).hom

end Variety

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_Mult =====
section

/-!
# S4-IsogDegA, file Mult: the degree is multiplicative (O4)

If `f ≫ g` is dominant and `g` has discrete fibres, then `f` is dominant: `g` sends both the
generic point `η` and `f η` (a specialization of `η`) to the generic point, and a discrete
fibre has no nontrivial specializations. Together with `degree_comp` (dominant pairs) this gives
`degree (f ≫ g) = degree f * degree g` whenever `g` is locally quasi-finite once dominant, in
particular for every composite of endomorphisms of a proper group variety (O3: dominant ⇒ finite).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology

namespace RamanujanPetersson.IsogDegA

/-- A morphism sending the generic point to the generic point is dominant. -/
theorem isDominant_of_map_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] (h : f (genericPoint X) = genericPoint Y) : IsDominant f := by
  rw [isDominant_iff, DenseRange, dense_iff_closure_eq, ← Set.univ_subset_iff,
    ← (genericPoint_spec Y).def]
  exact closure_mono (Set.singleton_subset_iff.2 ⟨_, h⟩)

section Variety

end Variety

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_AlgMax =====
section

/-!
# S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)

For `k` algebraically closed and `B` integral over `R`, the `k`-points of `Spec B` over
`χ : R →ₐ[k] k` correspond to the primes of `B` over `ker χ` (`ψ ↦ ker ψ`). With the
Nullstellensatz (every maximal ideal of a finite type `k`-algebra is some `ker χ`), the generic
fibre count of Fib4 becomes a count of primes over maximal ideals.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.IsogDegA

section AlgMax

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {R : Type*} (B : Type*) [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

/-- The primes of `B` lying over the ideal `p` of `R`. -/
abbrev primesOver' (p : Ideal R) : Type _ :=
  {P : Ideal B // P.IsPrime ∧ P.comap (algebraMap R B) = p}

variable {B}

/-- Nullstellensatz: every maximal ideal of a finite type `k`-algebra is a kernel `ker χ`. -/
theorem exists_algHom_ker_eq [Algebra.FiniteType k R] (m : Ideal R) (hm : m.IsMaximal) :
    ∃ χ : R →ₐ[k] k, RingHom.ker χ = m := by
  letI := Ideal.Quotient.field m
  have : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  have hbij : Function.Bijective (algebraMap k (R ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] R ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m)) hbij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), Ideal.ext fun r ↦ ?_⟩
  change e.symm (Ideal.Quotient.mk m r) = 0 ↔ r ∈ m
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

end AlgMax

section Headline

end Headline

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_SpecFib =====
section

/-!
# S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)

For `f : X ⟶ Y`, an affine open `V ⊆ Y` with `f ⁻¹ᵁ V` affine and `y ∈ V`, the scheme fibre
`f ⁻¹' {y}` is in bijection with the primes of `Γ(X, f ⁻¹ᵁ V)` lying over the prime of `y`.
Also the O1 count restated for `K = L` (an endomorphism's function field), where the two algebra
structures `R → K` must be passed by hand.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace RamanujanPetersson.IsogDegA

section SpecFib

variable {X Y : Scheme.{u}}

theorem primeIdealOf_injective {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Injective hU.primeIdealOf := fun x y h ↦ by
  have := congrArg hU.fromSpec h
  rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at this
  exact Subtype.ext this

theorem primeIdealOf_surjective {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective hU.primeIdealOf := fun p ↦ by
  let q : Spec Γ(X, U) := p
  refine ⟨hU.isoSpec.inv q, ?_⟩
  change hU.isoSpec.hom (hU.isoSpec.inv q) = q
  rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
  rfl

variable (f : X ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen (f ⁻¹ᵁ V))
  [Algebra Γ(Y, V) Γ(X, f ⁻¹ᵁ V)] (halg : algebraMap Γ(Y, V) Γ(X, f ⁻¹ᵁ V) = (f.app V).hom)
  (y : Y) (hy : y ∈ V)

include halg in
theorem comap_primeIdealOf_eq (x : X) (hx : f x = y) (hxV : x ∈ f ⁻¹ᵁ V) :
    ((hU.primeIdealOf ⟨x, hxV⟩).asIdeal).comap (algebraMap Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) =
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
  subst hx
  rw [halg, ← Scheme.Hom.appLE_eq_app]
  exact congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE V hV (f ⁻¹ᵁ V) hU le_rfl hxV)

omit [Algebra Γ(Y, V) Γ(X, f ⁻¹ᵁ V)] in
include hy in
theorem mem_preimage_of_eq (x : X) (hx : f x = y) : x ∈ f ⁻¹ᵁ V :=
  show f x ∈ V from hx ▸ hy

end SpecFib

section SelfField

end SelfField

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA =====
section

/-!
# S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)

`A : Over (Spec k)` a proper integral group scheme over an algebraically closed field `k`
(an abelian variety), `φ : A ⟶ A` a homomorphism.
* L24: `degree φ = [K(A) : φ^* K(A)]` if `φ` is dominant, `0` otherwise; it is multiplicative;
  a dominant `φ` is finite and surjective.
* L25: `degree φ = sepdeg * insepdeg`, `insepdeg` a power of the exponential characteristic.
* L26: `sepdeg = #Ker φ (k)`, where `Ker φ (k) = {c : 𝟙_ ⟶ A // c ≫ φ = 1}`; every fibre over a
  closed point has `#Ker φ (k)` points (translations).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology MonObj CartesianMonoidalCategory

namespace RamanujanPetersson.IsogDegA

/-- Over a closed point, the points of a locally quasi-finite morphism's fibre are closed. -/
theorem isClosed_of_mem_fiber {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] (y : Y)
    (hy : IsClosed ({y} : Set Y)) (x : X) (hx : f x = y) : IsClosed ({x} : Set X) := by
  have hsub : closure ({x} : Set X) ⊆ f ⁻¹' {y} :=
    (hy.preimage f.continuous).closure_subset_iff.2 (by simpa using hx)
  refine closure_subset_iff_isClosed.1 fun z hz ↦ ?_
  exact ((f.isDiscrete_preimage_singleton y).eq_of_specializes
    (specializes_iff_mem_closure.2 hz) hx (hsub hz)).symm

section Variety

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

variable (φ : A ⟶ A) [IsMonHom φ]

/-- The `k`-points of the kernel. -/
abbrev kerPts : Type u := {c : 𝟙_ (Over (Spec (.of k))) ⟶ A // c ≫ φ = 1}

end Variety

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IntersectC_Flat =====
section

/-!
# S4-IntersectC, file Flat: dominant endomorphisms are flat (L35, O3)

* `flat_of_isField`: a ring map out of a field is flat.
* `stalkMap_flat_of_conj`: flatness at a point is invariant under conjugation by automorphisms.
* `flat_left`: a dominant endomorphism `φ` of a group variety is flat (homogeneity: flat over the
  generic point, hence over an open set, and the translates of that open set cover `A`).
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB

/-- A ring map out of a field is flat. -/
theorem flat_of_isField {R S : CommRingCat.{u}} (f : R ⟶ S) (hR : IsField R) : f.hom.Flat := by
  letI := hR.toField
  letI := f.hom.toAlgebra
  show Module.Flat R S
  infer_instance

/-- Flatness of a stalk map is invariant under conjugation by automorphisms. -/
theorem stalkMap_flat_of_conj {X Y : Scheme.{u}} (t : X ⟶ X) (s : Y ⟶ Y) [IsIso t] [IsIso s]
    (φ : X ⟶ Y) (h : t ≫ φ = φ ≫ s) (z : X) (H : (φ.stalkMap (t z)).hom.Flat) :
    (φ.stalkMap z).hom.Flat := by
  have H2 : ((t ≫ φ).stalkMap z).hom.Flat := by
    rw [Scheme.Hom.stalkMap_comp]
    exact (RingHom.Flat.respectsIso.cancel_right_isIso _ _).mpr H
  rw [h, Scheme.Hom.stalkMap_comp] at H2
  exact (RingHom.Flat.respectsIso.cancel_left_isIso _ _).mp H2

section Variety

end Variety

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_IntersectC_Deg =====
section

/-!
# S4-IntersectC, file Deg: the rank of a dominant endomorphism is its degree (L35, O4)

* `finrank_eq_of_square`: along a commutative square of fraction fields, the degree of the
  fraction field extension equals the rank of the ring extension.
* `finrank_eq_degree`: for a dominant endomorphism `φ` of a group variety, `φ` (finite and flat)
  has rank `degree φ` at every point.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB

/-- Along a commutative square `A → B`, `K → L` of fraction fields, `[L : K] = rank_A B`. -/
theorem finrank_eq_of_square {A B K L : Type u} [CommRing A] [CommRing B] [CommRing K]
    [CommRing L] (r : A →+* B) (gA : A →+* K) (gB : B →+* L) (m : K →+* L)
    (hc : m.comp gA = gB.comp r) (hA : @IsFractionRing A _ K _ gA.toAlgebra)
    (hB : @IsFractionRing B _ L _ gB.toAlgebra) :
    @Module.finrank K L _ _ m.toAlgebra.toModule = @Module.finrank A B _ _ r.toAlgebra.toModule := by
  letI := r.toAlgebra
  letI := gA.toAlgebra
  letI := gB.toAlgebra
  letI := m.toAlgebra
  letI : Algebra A L := (gB.comp r).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hc x).symm
  haveI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact IsFractionRing.finrank_eq A K B L

/-- The rank of a finite flat ring map out of a domain is its `finrank`. -/
theorem ringHom_finrank_eq {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] (r : R →+* S)
    (hf : r.Finite) (hfl : r.Flat) (p : PrimeSpectrum R) :
    r.finrank p = @Module.finrank R S _ _ r.toAlgebra.toModule := by
  letI := r.toAlgebra
  haveI : Module.Finite R S := hf
  haveI : Module.Flat R S := hfl
  rw [RingHom.finrank, ← Ideal.finrank_fiber_eq_rankAtStalk, Ideal.finrank_fiber_eq_finrank]

section Variety

end Variety

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_IsogDegB_Unram =====
section

/-!
# S4-IsogDegB, algebra part (lemma L27 of S4_COREB_ROUTE.md §3)

`S → R` a local homomorphism of local rings. If `𝔪_R = 𝔪_S R + 𝔪_R²` (the cotangent map is surjective)
and `R = im S + 𝔪_R`, then `Ω[R⁄S] = 0` (Nakayama), so `R` is formally unramified over `S`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.IsogDegB

open IsLocalRing

section Unram

variable {S R : Type*} [CommRing S] [CommRing R] [IsLocalRing S] [IsLocalRing R] [Algebra S R]
  [IsLocalHom (algebraMap S R)]

theorem algebraMap_mem_maximalIdeal {s : S} (hs : s ∈ maximalIdeal S) :
    algebraMap S R s ∈ maximalIdeal R :=
  (mem_maximalIdeal _).2 fun hu ↦ (mem_maximalIdeal _).1 hs (isUnit_of_map_unit _ _ hu)

end Unram

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_Der =====
section

/-!
# S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)

`R` a local `k`-algebra with a `k`-point `ev : R →ₐ[k] k` (kernel `𝔪_R`), `S → R` local. If
`𝔪_R ⊄ 𝔪_S R + 𝔪_R²` (the cotangent map is not surjective) there is a `k`-algebra map
`h : R → k[ε]` lifting `ev`, killing `𝔪_S` in the `ε`-part and nonzero in the `ε`-part
(a nonzero tangent vector killed by the differential).
-/

set_option autoImplicit false

namespace RamanujanPetersson.IsogDegB

open IsLocalRing

section Der

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- The pointed derivation `r ↦ l (r - ev r)`. -/
def dmap (ev : R →ₐ[k] k) (l : R →ₗ[k] k) : R →ₗ[k] k :=
  l ∘ₗ (LinearMap.id - Algebra.linearMap k R ∘ₗ ev.toLinearMap)

end Der

section Lambda

variable {k S R : Type*} [Field k] [CommRing S] [CommRing R] [IsLocalRing S] [IsLocalRing R]
  [Algebra S R] [IsLocalHom (algebraMap S R)] [Algebra k R]

theorem ev_eq_zero_iff (ev : R →ₐ[k] k) (hm : ∀ r, ev r = 0 → r ∈ maximalIdeal R) (r : R) :
    ev r = 0 ↔ r ∈ maximalIdeal R := by
  refine ⟨hm r, fun hr ↦ by_contra fun h0 ↦ ?_⟩
  have h1 : r - algebraMap k R (ev r) ∈ maximalIdeal R := hm _ (by simp)
  have h2 : algebraMap k R (ev r) ∈ maximalIdeal R := by
    simpa using Ideal.sub_mem _ hr h1
  exact (mem_maximalIdeal _).1 h2 ((Ne.isUnit h0).map (algebraMap k R))

end Lambda

end RamanujanPetersson.IsogDegB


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

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]

theorem exists_stalkLift (f : Spec R ⟶ X) {x : X} (hx : f (closedPoint R) = x) :
    ∃ g : X.presheaf.stalk x ⟶ R, IsLocalHom g.hom ∧ Spec.map g ≫ X.fromSpecStalk x = f := by
  subst hx
  exact ⟨_, inferInstance, Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩

theorem stalkLift_injective {x : X} (g₁ g₂ : X.presheaf.stalk x ⟶ R) [IsLocalHom g₁.hom]
    [IsLocalHom g₂.hom] (h : Spec.map g₁ ≫ X.fromSpecStalk x = Spec.map g₂ ≫ X.fromSpecStalk x) :
    g₁ = g₂ := by
  have := (SpecToEquivOfLocalRing X R).symm.injective
    (a₁ := ⟨x, g₁, inferInstance⟩) (a₂ := ⟨x, g₂, inferInstance⟩) h
  obtain ⟨_, e⟩ := SpecToEquivOfLocalRing_eq_iff.1 this
  simpa using e

end Stalk

section Tangent

variable (k : Type u) [Field k]

/-- `Spec k[ε]` over `k`. -/
noncomputable abbrev DS : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))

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

variable {X Y : Scheme.{u}} {R : CommRingCat.{u}}

theorem stalkLift_comp (f : X ⟶ Y) {x : X} {y : Y} (hxy : f x = y) (g : X.presheaf.stalk x ⟶ R) :
    Spec.map ((Y.presheaf.stalkSpecializes (specializes_of_eq hxy) ≫ f.stalkMap x) ≫ g) ≫
      Y.fromSpecStalk y = Spec.map g ≫ X.fromSpecStalk x ≫ f := by
  subst hxy
  rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem stalkSpec_fromSpecStalk (f : X ⟶ Y) {x : X} {y : Y} (hxy : f x = y) :
    Spec.map (Y.presheaf.stalkSpecializes (specializes_of_eq hxy) ≫ f.stalkMap x) ≫
      Y.fromSpecStalk y = X.fromSpecStalk x ≫ f := by
  subst hxy
  rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp, Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem isLocalHom_stalkLift (f : X ⟶ Y) {x : X} {y : Y} (hxy : f x = y)
    (g : X.presheaf.stalk x ⟶ R) [IsLocalHom g.hom] :
    IsLocalHom ((Y.presheaf.stalkSpecializes (specializes_of_eq hxy) ≫ f.stalkMap x) ≫ g).hom := by
  subst hxy
  rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp, CommRingCat.hom_comp]
  infer_instance

end Stalk

section Tangent

end Tangent

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_TanC =====
section

/-!
# S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)

With `D2 = Spec k[ε₁, ε₂]` (`k[ε₁, ε₂] = TrivSqZeroExt k (k × k)`), `u := (p₁ ≫ t) * (p₂ ≫ s)` restricts to
`t * s`, `t`, `s` along `δ, ι₁, ι₂ : Spec k[ε] → D2`; on stalks this reads `coeff (t * s) = coeff t + coeff s`.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Maps

variable (k : Type u) [Field k]

/-- `k[ε₁, ε₂]`. -/
abbrev K2 := TrivSqZeroExt k (k × k)

end Maps

section GroupLaw

end GroupLaw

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

theorem mem_of_ev_eq_zero (ev : R →ₐ[k] k) (r : R) (hr : ev r = 0) : r ∈ maximalIdeal R :=
  (mem_maximalIdeal _).2 fun hu ↦ (hu.map ev).ne_zero hr

end Points

section Tower

end Tower

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_SepFF =====
section

/-!
# S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)

`φ♯ : 𝒪_{A,φ e} → 𝒪_{A,e}` is formally unramified (file Sep). Composing with the localization
`𝒪_{A,e} → K(A)` and restricting scalars to `φ^* K(A)` makes `K(A) / φ^* K(A)` formally unramified,
hence separable. So `deg φ = [K(A) : φ^* K(A)]_s = #Ker φ(k)` (IsogDegA, L24 + L26).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Abstract

variable {S R K L : Type*} [CommRing S] [CommRing R] [Field K] [Field L]
  [Algebra S R] [Algebra R L] [IsFractionRing R L] [hKL : Algebra K L]

/-- A formally unramified local map, localized at the generic point, gives a separable extension. -/
theorem isSeparable_of_square [Algebra.FormallyUnramified S R] [hfin : Module.Finite K L]
    (a : S →+* K) (hsq : (algebraMap R L).comp (algebraMap S R) = (algebraMap K L).comp a) :
    Algebra.IsSeparable K L := by
  let _ : Algebra S L := ((algebraMap K L).comp a).toAlgebra
  let _ : Algebra S K := a.toAlgebra
  have : IsScalarTower S K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower S R L :=
    IsScalarTower.of_algebraMap_eq fun s ↦ (RingHom.congr_fun hsq s).symm
  have : Algebra.FormallyUnramified R L :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyUnramified S L := Algebra.FormallyUnramified.comp S R L
  have : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_restrictScalars S K L
  exact (Algebra.FormallyUnramified.iff_isSeparable K L).1 this

end Abstract

section Variety

end Variety

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_DomA =====
section

/-!
# S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)

For an endomorphism `f` of an irreducible scheme with Noetherian underlying space, the closures of
`f^n η` form a descending chain, so `f^n η = f^(n+1) η` for some `n`. Then `η ⤳ f η` lie in one
fibre of `f^n`; if `f` is locally quasi-finite that fibre is discrete, so `f η = η`.
Consequences: an injective differential gives a dominant, separable isogeny with `deg = #Ker`.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Iterate

variable {X : Scheme.{u}} (f : X ⟶ X)

/-- `f^n` as a morphism (`f^(n+1) = f ≫ f^n`). -/
noncomputable def iter : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => f ≫ iter n

end Iterate

section Variety

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

omit [GrpObj A] in
theorem noetherianSpace_left [IsProper A.hom] : NoetherianSpace A.left := by
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : IsNoetherian A.left := { }
  infer_instance

end Variety

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_DomB =====
section

/-!
# S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)

`Ker φ(k)` finite ⇒ the fibre `φ⁻¹{e}` is finite (it is closed, and in the Jacobson space `A` its
closed points, which are the kernel points, are dense) ⇒ `φ` is quasi-finite at `e`
(the fibre scheme is finite, hence discrete) ⇒ `φ` is dominant (DomA).
Conversely a dominant `φ` has a finite kernel (IsogDegA, L26), and `deg φ = 0` iff `φ` is not dominant.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- A finite fibre makes a morphism locally of finite type quasi-finite there (cf. Stacks 02UP). -/
theorem quasiFiniteAt_of_finite_fiber {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (x : X) (hx : (f ⁻¹' {f x}).Finite) : f.QuasiFiniteAt x := by
  have : Finite (f ⁻¹' {f x}) := hx.to_subtype
  have : Finite (f.fiber (f x)) := (f.fiberHomeo (f x)).finite_iff.mpr ‹_›
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

/-- A closed set of a Jacobson space with finitely many closed points is finite. -/
theorem finite_of_closedPoints {X : Type*} [TopologicalSpace X] [JacobsonSpace X] {Z : Set X}
    (hZ : IsClosed Z) (h : (Z ∩ closedPoints X).Finite) : Z.Finite := by
  have hcl : IsClosed (Z ∩ closedPoints X) := by
    rw [← Set.biUnion_of_singleton (Z ∩ closedPoints X)]
    exact h.isClosed_biUnion fun x hx ↦ hx.2
  rw [← closure_inter_closedPoints hZ, hcl.closure_eq]
  exact h

theorem finrank_ne_zero_of_finite {K L : Type*} [Field K] [Field L] [hKL : Algebra K L]
    [hfin : Module.Finite K L] : Module.finrank K L ≠ 0 :=
  Module.finrank_pos.ne'

section Variety

end Variety

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IntersectC_Pit =====
section

/-!
# S4-IntersectC, file Pit: Krull's height theorem on a scheme (L36, O8)

* `exists_gen_of_span`: if `J` is generated on an affine chart by `i` sections and `y` lies in
  its support with `i < coheight y`, some other point of the support generalizes `y`.
* `exists_span_of_iSup`: a finite sup of locally principal ideal sheaves is generated, near any
  point, by one section per term.
* `locPrin_comap_iso`: pulling back along an isomorphism keeps an ideal sheaf locally principal.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IntersectB

/-- **Krull** on a chart: a support point `y` of codimension `> i` of an ideal sheaf generated by `i`
sections has a proper generalization in the support. -/
theorem exists_gen_of_span {X : Scheme.{u}} [IsLocallyNoetherian X] (J : X.IdealSheafData)
    (W : X.affineOpens) {y : X} (hyW : y ∈ (W : X.Opens)) {i : ℕ} (v : Fin i → Γ(X, W))
    (hv : J.ideal W = Ideal.span (Set.range v)) (hy : y ∈ (J.support : Set X))
    (hi : (i : ℕ∞) < Order.coheight y) :
    ∃ z ∈ (J.support : Set X), z ≠ y ∧ z ⤳ y := by
  classical
  have hW := W.2
  have := hW.isOpenImmersion_fromSpec
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian W
  set m := hW.primeIdealOf ⟨y, hyW⟩ with hm
  have hmy : hW.fromSpec m = y := hW.fromSpec_primeIdealOf ⟨y, hyW⟩
  have hmem : ∀ q, hW.fromSpec q ∈ (W : X.Opens) := fun q => by
    have h := Set.mem_range_self (f := hW.fromSpec) q
    rw [hW.range_fromSpec] at h
    exact h
  have hsupp : ∀ q : PrimeSpectrum Γ(X, W),
      hW.fromSpec q ∈ (J.support : Set X) ↔ J.ideal W ≤ q.asIdeal := by
    intro q
    change hW.fromSpec q ∈ J.support ↔ _
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (hmem q)]
    exact (Set.ext_iff.mp (hW.fromSpec_preimage_zeroLocus (J.ideal W : Set Γ(X, W))) q).trans
      ((PrimeSpectrum.mem_zeroLocus _ _).trans SetLike.coe_subset_coe)
  have hIm : J.ideal W ≤ m.asIdeal := (hsupp m).1 (hmy ▸ hy)
  obtain ⟨p, hpmin, hpm⟩ := Ideal.exists_minimalPrimes_le hIm
  have hpprime : p.IsPrime := hpmin.1.1
  have hpi : p.height ≤ i := by
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := Finset.univ.image v)
      (p := p) (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← hv]; exact hpmin)
    have hc : (Finset.univ.image v).card ≤ i :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    exact h1.trans (by exact_mod_cast hc)
  letI := X.presheaf.algebra_section_stalk (⟨y, hyW⟩ : (W : X.Opens))
  have hloc := hW.isLocalization_stalk ⟨y, hyW⟩
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height m.asIdeal
    (X.presheaf.stalk ((⟨y, hyW⟩ : (W : X.Opens)) : X))
  have h2 := ringKrullDim_stalk_eq_coheight ((⟨y, hyW⟩ : (W : X.Opens)) : X)
  have hmh : m.asIdeal.height = Order.coheight y := WithBot.coe_inj.mp (h1.symm.trans h2)
  have hpm' : p ≠ m.asIdeal := by
    rintro rfl
    rw [hmh] at hpi
    exact absurd hi (not_lt.2 hpi)
  refine ⟨hW.fromSpec ⟨p, hpprime⟩, (hsupp _).2 hpmin.1.2, fun h => ?_, ?_⟩
  · rw [← hmy] at h
    exact hpm' (congrArg PrimeSpectrum.asIdeal (hW.fromSpec.isOpenEmbedding.injective h))
  · rw [← hmy]
    exact ((PrimeSpectrum.le_iff_specializes ⟨p, hpprime⟩ m).1 hpm).map hW.fromSpec.continuous

end RamanujanPetersson.IntersectC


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

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB

section Top

variable {X : Scheme.{u}}

/-- Isomorphisms of schemes keep the codimension of points. -/
lemma coheight_iso {Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (x : X) :
    Order.coheight (f x) = Order.coheight x :=
  Topology.IsOpenEmbedding.coheight_eq (x := x) f f.isOpenEmbedding

/-- A codimension-one point of a proper closed subset is maximal in it. -/
lemma eq_of_coheight_one [IrreducibleSpace X] {S : Set X} (hS : IsClosed S) (hne : S ≠ Set.univ)
    {p q : X} (hp : Order.coheight p = 1) (hq : q ∈ S) (hqp : q ⤳ p) : q = p := by
  by_contra hne'
  have hη : genericPoint X ∉ S := fun h => hne (Set.eq_univ_of_forall fun x =>
    (genericPoint_specializes x).mem_closed hS h)
  have h1 : p < q := lt_of_le_not_ge hqp fun h => hne' (Specializes.antisymm (show p ⤳ q from h) hqp).eq.symm
  have h2 : q < genericPoint X := lt_of_le_not_ge (genericPoint_specializes q) fun h =>
    hη ((show q ⤳ genericPoint X from h).mem_closed hS hq)
  have hq1 : 1 ≤ Order.coheight q := le_trans le_add_self (Order.coheight_add_one_le h2)
  have h4 : (1 : ℕ∞) + 1 ≤ Order.coheight q + 1 := by gcongr
  have h3 : (1 : ℕ∞) + 1 ≤ 1 := h4.trans ((Order.coheight_add_one_le h1).trans hp.le)
  exact absurd h3 (by norm_num)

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

/-- **`Ring.ord` is invariant under ring isomorphisms.** -/
lemma ringOrd_ringEquiv {R R' : Type u} [CommRing R] [CommRing R'] (e : R ≃+* R') (b : R) :
    Ring.ord R' (e b) = Ring.ord R b := by
  letI : Algebra R R' := e.toRingHom.toAlgebra
  have h1 : Module.length R (R' ⧸ Ideal.span {e b}) = Module.length R' (R' ⧸ Ideal.span {e b}) :=
    Module.length_eq_of_surjective e.surjective
  let f : R ≃ₐ[R] R' := AlgEquiv.ofRingEquiv (f := e) fun _ => rfl
  have hJ : Ideal.span {e b} = (Ideal.span {b}).map (f : R →+* R') := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have h2 := (Ideal.quotientEquivAlg (Ideal.span {b}) (Ideal.span {e b}) f hJ).toLinearEquiv.length_eq
  exact h1.symm.trans h2.symm

/-- An open dense immersion: a nonempty open immersion into an irreducible scheme is dominant. -/
theorem isDominant_openImm {U C : Scheme.{u}} (ι : U ⟶ C) [IsOpenImmersion ι] [Nonempty U]
    [IrreducibleSpace C] : IsDominant ι :=
  ⟨ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

section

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

section PlusRing

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {R : Type*} [CommRing R] [Algebra k R]
  {R' : Type*} [CommRing R'] [Algebra k R'] {g : ℕ}

/-- The multilinear map `(b_i) ↦ ∏ a_i (b_i)` with values in a `k`-algebra `R`. -/
noncomputable def ptMLR (a : Fin g → (B →ₐ[k] R)) : MultilinearMap k (fun _ : Fin g => B) R :=
  (MultilinearMap.mkPiAlgebra k (Fin g) R).compLinearMap (fun i => (a i).toLinearMap)

/-- The tuple `a` with slot `i0` replaced by `ι : B →ₐ R` (the other slots are the constants `a i`). -/
noncomputable def plusTuple (ι : B →ₐ[k] R) (a : Fin g → (B →ₐ[k] k)) (i0 : Fin g) : Fin g → (B →ₐ[k] R) :=
  Function.update (fun i => (Algebra.ofId k R).comp (a i)) i0 ι

end PlusRing

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Mult1 =====
section

/-!
# Unit S4-ThetaSquare, file Mult1: local algebra for the multiplicity-one count (F6a)

* `ufd_X0T`: the stalks of the chart `X0` are factorial (they are stalks of `J`);
* `span_eq_maximalIdeal_of_dedekind`: in `A_P` (`A` Dedekind), any `t ∈ P \ P²` generates the maximal ideal;
* `eq_of_zero_imp`, `exists_unif`: a uniformizer `t` at a point `φ` of `Rfin` with no zero on a finite set `S ∌ φ`;
* on the plus-curve `Spec R2`: `plusH_ne_zero`, `isDomain_R2`, `isNoetherianRing_R2`, `isLocalization_rfin_R2`
  (`R2` is a localization of `Rfin`), `dvr_stalk_R2` (the stalk at a `K`-point is `Rfin` localized at `ptP`),
  **`coheight_kpt_R2`** (`K`-points have codimension one) and **`ord_kpt_R2`** (a uniformizer has order one).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.JacLaw RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors

universe u

section Alg

open IsLocalRing

/-- In the localization of a Dedekind domain at a prime `P`, any `t ∈ P \ P²` generates the maximal ideal. -/
theorem span_eq_maximalIdeal_of_dedekind {A O : Type*} [CommRing A] [IsDedekindDomain A] [CommRing O] [IsDomain O] [IsLocalRing O]
    [Algebra A O] {P : Ideal A} [hPp : P.IsPrime] [IsLocalization.AtPrime O P] {t : A} (ht : t ∈ P)
    (ht2 : t ∉ P ^ 2) : Ideal.span {algebraMap A O t} = maximalIdeal O := by
  have hP : P ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at ht
    exact ht2 (ht ▸ Ideal.zero_mem _)
  haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP O
  have hτm : algebraMap A O t ∈ maximalIdeal O := (IsLocalization.AtPrime.to_map_mem_maximal_iff O P t).2 ht
  have hτ2 : algebraMap A O t ∉ maximalIdeal O ^ 2 := by
    intro h
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P O, ← Ideal.map_pow] at h
    have hprim : (P ^ 2).IsPrimary := by
      refine Ideal.isPrimary_of_isMaximal_radical ?_
      rw [Ideal.radical_pow P two_ne_zero, hPp.radical]
      exact hPp.isMaximal hP
    have hdis : Disjoint (P.primeCompl : Set A) (↑(P ^ 2)) := by
      rw [Set.disjoint_left]
      intro b hb hb2
      exact hb (Ideal.pow_le_self two_ne_zero hb2)
    apply ht2
    rw [← IsLocalization.under_map_of_isPrimary_disjoint P.primeCompl O hprim hdis]
    exact h
  have hτ0 : algebraMap A O t ≠ 0 := by
    intro h0
    apply hτ2
    rw [h0]
    exact Ideal.zero_mem _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖm : ϖ ∈ maximalIdeal O := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 hϖ.not_isUnit)
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hτ0 hϖ
  rcases n with _ | _ | n
  · exfalso
    apply (mem_maximalIdeal _).1 hτm
    rw [hv, pow_zero, mul_one]
    exact v.isUnit
  · rw [hv, zero_add, pow_one, Ideal.span_singleton_mul_left_unit v.isUnit,
      ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
  · exfalso
    apply hτ2
    have e : (v : O) * ϖ ^ (n + 1 + 1) = ((v : O) * ϖ ^ n * ϖ) * ϖ := by ring
    rw [hv, e, pow_two]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hϖm) hϖm

/-- Two `K`-points with `φ b = 0 → ψ b = 0` agree. -/
theorem eq_of_zero_imp {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R] {φ ψ : R →ₐ[K] K}
    (h : ∀ b, φ b = 0 → ψ b = 0) : φ = ψ := by
  ext b
  have h2 : ψ (b - algebraMap K R (φ b)) = 0 := by
    refine h _ ?_
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h2
  exact h2.symm

end Alg

section Chart

open CategoryTheory AlgebraicGeometry

end Chart

section R2

open CategoryTheory AlgebraicGeometry IsLocalRing Order

end R2

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve9 =====
section

/-!
# Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)

On `X1^g` (irreducible) the three open conditions on `p`, with `e := e_M(p) = c_3 Φ_g(p)⁻¹`:
* `Ua`: `c_K e⁻¹ ∈ jX0 (X0)`; `Ub`: `e ∉ W`; `Uj j`: `AJ(p_j)² e c_2 ∈ jX0 (X0)` (each nonempty);
* `mem_Ogood_of_U`: a `K`-point `p` in all of them gives `e ∈ Ogood` (`f_e (q) ∈ W` forces `q = p_j` for some `j`);
* **`exists_kpt_Ogood`**, **`nonempty_Ogood`**, **`dense_Ogood`**: `Ogood P0 cK c2` has a `K`-point and is dense in `J`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.JacLaw RamanujanPetersson.JacComplete

universe u

/-- In an irreducible space, finitely many nonempty opens meet. -/
theorem nonempty_iInter_of_open {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] {ι : Type*} [Fintype ι]
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty) : (⋂ i, U i).Nonempty := by
  have h := (isIrreducible_iff_sInter.1 (IrreducibleSpace.isIrreducible_univ X)) (Finset.univ.image U)
    (by simpa using ho) (by simpa using hn)
  simpa [Set.sInter_image] using h

section Curve9

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end Curve9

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

/-- `π^∘n`. -/
noncomputable def piter (π : A ⟶ A) : ℕ → (A ⟶ A)
  | 0 => 𝟙 A
  | n + 1 => π ≫ piter π n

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
open RamanujanPetersson.JacLaw RamanujanPetersson.JacComplete

universe u

section General

end General

/-- The seven-term cube combination of `c` along `p q r` (group law written `*`). -/
def cubeC {X : Type*} [Mul X] {M : Type*} [AddCommGroup M] (c : X → M) (p q r : X) : M :=
  c (p * q * r) - c (p * q) - c (p * r) - c (q * r) + c p + c q + c r

section Theta

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Line =====
section

/-!
# S4-ThetaCube, file Line (D-A, part LT1): the curve test for Weil divisors

Let `X` be integral, locally Noetherian, locally factorial and Jacobson, `E` a Weil divisor on `X`, `y` a point of
coheight one and `O` an open set containing `y`. Suppose that through every closed point `p ∈ O` there is a
curve `ℓ : C ⟶ X` (`ℓ x = p`, `x` of coheight one in `C`) avoiding `E` with `ℓ^* E = 0` at `x`. Then `E y = 0`.
Proof: pick a closed point `p` of `closure {y} ∩ O` off the other components of `supp E` near `y`
(Jacobson); `cpull_pos` at `x` gives `ℓ^* E x > 0` (or `< 0`).
* `not_specializes_of_coheight`: distinct points of coheight one are incomparable;
* **`eq_zero_of_test`** (one point), **`eq_zero_of_tests`** (every point of coheight one has such an `O`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry Order Topology RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare

universe u

section LineTest

variable {C X : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral X] [IsLocallyNoetherian X]
  [∀ y : X, UniqueFactorizationMonoid (X.presheaf.stalk y)]

/-- Two distinct points of coheight one are incomparable. -/
lemma not_specializes_of_coheight {y z : X} (hy : coheight y = 1) (hz : coheight z = 1) (hne : z ≠ y) :
    ¬ z ⤳ y := by
  intro h
  have hlt : y < z := lt_of_le_not_ge h fun h' => hne (Specializes.antisymm h h').eq
  have := coheight_strictAnti hlt (by rw [hz]; exact ENat.one_lt_top)
  rw [hy, hz] at this
  exact lt_irrefl _ this

end LineTest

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

/-- **The projection `W ⊗ C ⟶ W` over a field is open.** -/
lemma isOpenMap_fst (W C : Over (Spec (.of K))) : IsOpenMap (fst W C).left := by
  haveI : Subsingleton (Spec (.of K)) := inferInstance
  haveI : UniversallyOpen C.hom := inferInstance
  exact Scheme.Hom.isOpenMap (pullback.fst W.hom C.hom)

/-- The line `c ↦ (w, c)` of `W ⊗ C` through the `K`-point `w` of `W`. -/
noncomputable def cline (W C : Over (Spec (.of K))) (w : 𝟙_ (Over (Spec (.of K))) ⟶ W) : C ⟶ W ⊗ C :=
  lift (toUnit C ≫ w) (𝟙 C)

end CLine

section Lines

open Classical

end Lines

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacSymB_Coord =====
section

/-!
# S4-JacSymB, file D: a coordinate that is étale at finitely many points

For a Dedekind domain `B` over an infinite field `k` and finitely many `k`-points `T`, there is `x ∈ B` with
`k[x] + ⋂_{φ ∈ T} (ker φ)^n = B` for every `n` (`x - φ(x)` is a uniformiser at each point, the `φ(x)` distinct).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacSym

section Coord

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra k B]

omit [IsDedekindDomain B] in
theorem sub_algebraMap_mem_ker (φ : B →ₐ[k] k) (r : B) : r - algebraMap k B (φ r) ∈ RingHom.ker φ := by
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

omit [Algebra k B] in
/-- At a uniformiser `y ∈ P \ P^2` of a maximal ideal of a Dedekind domain: `P = (y) + P^2`. -/
theorem eq_span_sup_sq {P : Ideal B} [hPm : P.IsMaximal] {y : B} (hy : y ∈ P) (hx : y ∉ P ^ 2) :
    P = Ideal.span {y} ⊔ P ^ 2 := by
  have hP : P ≠ ⊥ := by
    rintro rfl
    exact hx (by rw [Ideal.mem_bot.1 hy]; exact zero_mem _)
  have hpr : Prime P := Ideal.prime_of_isPrime hP hPm.isPrime
  have hIP : Ideal.span {y} ⊔ P ^ 2 ≤ P :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).2 hy) (Ideal.pow_le_self (by norm_num))
  have hdvd : Ideal.span {y} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hpr 2).1 hdvd
  rw [associated_iff_eq] at hassoc
  interval_cases i
  · rw [hassoc, pow_zero, Ideal.one_eq_top, top_le_iff] at hIP
    exact absurd hIP hPm.ne_top
  · rw [pow_one] at hassoc; exact hassoc.symm
  · exact absurd (hassoc ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self y)) hx

omit [IsDedekindDomain B] [Algebra k B] in
theorem pow_le_span_sup {P : Ideal B} {y : B} (hy : y ∈ P) (hPy : P = Ideal.span {y} ⊔ P ^ 2) (m : ℕ) :
    P ^ m ≤ Ideal.span {y ^ m} ⊔ P ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hym : Ideal.span {y ^ m} ≤ P ^ m := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_pow hy m)
    have hy1 : Ideal.span {y} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hy
    calc P ^ (m + 1) = P ^ m * P := pow_succ P m
      _ ≤ (Ideal.span {y ^ m} ⊔ P ^ (m + 1)) * (Ideal.span {y} ⊔ P ^ 2) := Ideal.mul_mono ih hPy.le
      _ ≤ Ideal.span {y ^ (m + 1)} ⊔ P ^ (m + 1 + 1) := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
        · rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ]; exact le_sup_left
        · refine le_sup_of_le_right ?_
          calc Ideal.span {y ^ m} * P ^ 2 ≤ P ^ m * P ^ 2 := Ideal.mul_mono_left hym
            _ = P ^ (m + 1 + 1) := by rw [← pow_add]
        · refine le_sup_of_le_right ?_
          calc P ^ (m + 1) * Ideal.span {y} ≤ P ^ (m + 1) * P := Ideal.mul_mono_right hy1
            _ = P ^ (m + 1 + 1) := (pow_succ P (m + 1)).symm
        · refine le_sup_of_le_right ?_
          rw [← pow_add]
          exact Ideal.pow_le_pow_right (by omega)

end Coord

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Reg =====
section

/-!
# S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)

For a Dedekind domain `B` of finite type over an algebraically closed field `k` (not a field), the local ring of
`Sym^g B` at every maximal ideal is a regular local ring of dimension `g`. The maximal ideal is generated modulo `M^2`
by the `g` elementary symmetric functions of the étale coordinate (files Coord, Ker2, Poly), Nakayama gives `g`
generators, and the height chain (file Height) gives dimension `≥ g`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Reg

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {g : ℕ}

omit [IsAlgClosed k] [Algebra k B] [Algebra.FiniteType k B] [IsDedekindDomain B] in
/-- A Noetherian local ring whose maximal ideal is generated by `g` elements modulo its square, and whose dimension is
at least `g`, is regular of dimension `g` (Nakayama). -/
theorem isRegular_of_le_span_sup_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (y : Fin g → R) (hy : ∀ j, y j ∈ IsLocalRing.maximalIdeal R)
    (h : IsLocalRing.maximalIdeal R ≤ Ideal.span (Set.range y) ⊔ IsLocalRing.maximalIdeal R ^ 2)
    (hdim : (g : WithBot ℕ∞) ≤ ringKrullDim R) : IsRegularLocalRing R ∧ ringKrullDim R = g := by
  have hle : IsLocalRing.maximalIdeal R ≤ Ideal.span (Set.range y) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
    rwa [Ideal.smul_eq_mul, ← pow_two]
  have hN : IsLocalRing.maximalIdeal R = Ideal.span (Set.range y) :=
    le_antisymm hle (Ideal.span_le.2 (Set.range_subset_iff.2 hy))
  have hrank : (IsLocalRing.maximalIdeal R).spanFinrank ≤ g := by
    rw [hN]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have hrank' : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ g := by
    exact_mod_cast hrank
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hrank'.trans hdim), le_antisymm ?_ hdim⟩
  exact (ringKrullDim_le_spanFinrank_maximalIdeal _).trans hrank'

end Reg

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_ThetaCube_Cof =====
section

/-!
# S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
* `det_mem_range`: a matrix with entries in `K` has its determinant in `K`;
* **`slice_mem_LFK`** (Laplace along the variable row): the slice lies in `L(D)` when every `h l` does;
* `ptRow` (the point of each row, `q` in the variable rows), `comp_line_zPP`;
* **`ord_slice_pos`**: the slice vanishes at `q` when two rows sit at `q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym RamanujanPetersson.IsogDegA
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Cof

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- A matrix over `F` with entries in `K` has its determinant in `K`. -/
theorem det_mem_range {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F)
    (hA : ∀ i j, A i j ∈ Set.range (algebraMap K F)) : A.det ∈ Set.range (algebraMap K F) := by
  have hA' : ∀ i j, ∃ y : K, algebraMap K F y = A i j := hA
  choose B hB using hA'
  refine ⟨(Matrix.of B).det, ?_⟩
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  exact hB i j

end Cof

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Rank =====
section

/-!
# S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
* `ord_sub_cval_pos`: `f - f(q)` vanishes at `q` (the 2 x 2 case of `ord_slice_pos`);
* `ord_pos_sum`: sums of functions vanishing at a place vanish there;
* `comb_mem_LFK`: a `K`-combination of the `h l` whose values vanish at the points lies in `L(H - Σ pts)`;
* **`det_ne_zero_of_ker`**, `det_ne_zero_of_ker0`: the linear algebra (rank-nullity).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym RamanujanPetersson.IsogDegA
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Rank

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Rank lemma**: a variable row `A a0` (independent over `K`) above constant rows `V` whose kernel is at most a line. -/
theorem det_ne_zero_of_ker {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) (a0 : ι)
    (V : Matrix {a // a ≠ a0} ι K) (hV : ∀ (a : {a // a ≠ a0}) l, A a l = algebraMap K F (V a l))
    (hh : LinearIndependent K (A a0)) (hker : Module.finrank K (LinearMap.ker V.mulVecLin) ≤ 1) :
    A.det ≠ 0 := by
  intro hd
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have key : ∀ c : ι → K, x a0 * ∑ l, A a0 l * algebraMap K F (c l) +
      ∑ a : {a // a ≠ a0}, x a * algebraMap K F ((V.mulVec c) a) = 0 := by
    intro c
    have h0 : ∑ l, Matrix.vecMul x A l * algebraMap K F (c l) = 0 := by simp [hx]
    have h1 : ∑ l, Matrix.vecMul x A l * algebraMap K F (c l) =
        ∑ a, x a * ∑ l, A a l * algebraMap K F (c l) := by
      simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [h1, Fintype.sum_eq_add_sum_subtype_ne _ a0] at h0
    refine Eq.trans ?_ h0
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hV]
  have hrn := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hlt : Fintype.card {a // a ≠ a0} < Fintype.card ι :=
    Fintype.card_subtype_lt (p := fun a => a ≠ a0) (x := a0) (fun h' => h' rfl)
  have hrle : Module.finrank K (LinearMap.range V.mulVecLin) ≤ Fintype.card {a // a ≠ a0} :=
    (Submodule.finrank_le _).trans (by simp)
  obtain ⟨⟨c0, hc0⟩, hc0ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank K
    (LinearMap.ker V.mulVecLin) by omega)
  have hc0' : V.mulVec c0 = 0 := hc0
  have hc0ne' : c0 ≠ 0 := fun e => hc0ne (Subtype.ext e)
  have htop : LinearMap.range V.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_fintype_fun_eq_card]; omega)
  by_cases hxa : x a0 = 0
  · apply hx0
    funext a
    by_cases ha : a = a0
    · rw [ha, hxa]; rfl
    obtain ⟨c, hc⟩ := LinearMap.range_eq_top.mp htop (Pi.single ⟨a, ha⟩ 1)
    have hk := key c
    rw [hxa, zero_mul, zero_add] at hk
    have hc' : V.mulVec c = Pi.single ⟨a, ha⟩ 1 := hc
    rw [hc', Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, mul_zero])
      (fun h' => absurd (Finset.mem_univ _) h'), Pi.single_eq_same, map_one, mul_one] at hk
    exact hk
  · apply hc0ne'
    have hk := key c0
    rw [hc0'] at hk
    simp only [Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, add_zero] at hk
    have hs : ∑ l, c0 l • A a0 l = 0 := by
      rcases mul_eq_zero.mp hk with h' | h'
      · exact absurd h' hxa
      · rw [← h']; exact Finset.sum_congr rfl fun l _ => by rw [Algebra.smul_def, mul_comm]
    funext l
    exact Fintype.linearIndependent_iff.mp hh c0 hs l

/-- An all-constant matrix with trivial kernel. -/
theorem det_ne_zero_of_ker0 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) (V : Matrix ι ι K)
    (hV : ∀ a l, A a l = algebraMap K F (V a l)) (hker : ∀ c : ι → K, V.mulVec c = 0 → c = 0) : A.det ≠ 0 := by
  have e : A = (algebraMap K F).mapMatrix V := by ext a l; exact hV a l
  rw [e, ← RingHom.map_det, _root_.map_ne_zero]
  intro hd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  exact hv0 (hker v hv)

end Rank

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Asm1 =====
section

/-!
# S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `tauS`, `j0S`: the enumeration of the block `{k | β k ∈ S}`;
* `HS`, `YS`, `Vp`, `VS`: the correction divisors; **`cancel_VS`**: their signed cube sum is `0`;
* **`test_S`**: off `bad i0`, both sides avoid and `cpull det_S = cpull Θ_S + VS_S (p_{i0})`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete

universe u

section Asm1

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The enumeration of the block `{k | β k ∈ S}`. -/
noncomputable def tauS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) :
    Fin (Finset.univ.filter (fun k => β k ∈ S)).card → Fin n :=
  fun j => ((Finset.univ.filter (fun k => β k ∈ S)).equivFin.symm j : Fin n)

/-- The index of `i0` in the block. -/
noncomputable def j0S (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n) (hi : β i0 ∈ S) :
    Fin (Finset.univ.filter (fun k => β k ∈ S)).card :=
  (Finset.univ.filter (fun k => β k ∈ S)).equivFin ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

end Asm1

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Val =====
section

/-!
# S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
* `RegAt x G`: `G` is regular at `x` (a subring condition); `fpull_add_of`, `fpull_sub_of`, `fpull_sum_of`;
* `regAt_fpull`: regular at `(ℓ ≫ z) (η_C)` ⇒ `fpull z G` regular at `ℓ (η_C)`, `fpull ℓ (fpull z G) = fpull (ℓ ≫ z) G`;
* **`eq_zero_of_kpt`**, **`eq_of_kpt`**: on an integral scheme locally of finite type over an algebraically closed
  `K`, rational functions regular with equal values at the `K`-points of a nonempty open are equal.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory Topology RamanujanPetersson.ThetaSquare

universe u

section Reg

variable {Y : Scheme.{u}} [IsIntegral Y]

/-- `G` is regular at `x`. -/
def RegAt (x : Y) (G : Y.functionField) : Prop :=
  G ∈ (algebraMap (Y.presheaf.stalk x) Y.functionField).range

end Reg

section Comp

end Comp

section Agree

variable {K : Type u} [Field K] [IsAlgClosed K]

instance isIntegral_unitO : IsIntegral (𝟙_ (Over (Spec (.of K)))).left :=
  inferInstanceAs (IsIntegral (Spec (.of K)))

end Agree

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_TrPP =====
section

/-!
# S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
* `blk n β S := {k | β k ∈ S}` (the coordinates multiplied in `psiS P0 n β S`);
* `trace_val`: at a `K`-point `yR` of the chart, `yR (tr f) = Σ_{ψ ∈ ptSet yR} ψ f`;
* `trPP_val`: at a `K`-point `p` of `X1^n` such that `p ≫ ψ_S` lies on the translated chart at `yR` and the block points
  `p ≫ pr_k` (`k ∈ blk`) are the distinct points of `yR`, both sides of the identity are regular with equal values;
* **`trPP`**: if this holds on a nonempty open, `ψ_S^* (trJ d f) = Σ_{k ∈ blk} pr_k^* (phiX f)` in `K(X1^n)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym RamanujanPetersson.IsogDegA RamanujanPetersson.JacLaw
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

/-- The block `{k | β k ∈ S}` of coordinates. -/
def blk (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) : Finset (Fin n) :=
  Finset.univ.filter (fun k => β k ∈ S)

section TrPP

end TrPP

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Bas =====
section

/-!
# S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
* `b3 g : Fin (3g) → Fin 3`, three blocks of size `g` (`card_blk3`);
* `HS_apply_ne`, `deg_HS`: `H_S` lives at `P0`;
* `exists_fR`: a `K`-basis of `L(H)` inside `Rfin` when `H` has no finite part;
* **`exists_fR_HS`**: for an infinite `P0` and `r ≥ g`, a basis `h^S` of `L(H_S)` indexed by `Fin |S-block| ⊕ Fin r`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete

universe u

/-- Three blocks of size `g`: `k ↦ (finProdFinEquiv.symm k).1`. -/
def b3 (g : ℕ) : Fin (3 * g) → Fin 3 := fun k => (finProdFinEquiv.symm k).1

section Bas

end Bas

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_GrA =====
section

/-!
# S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
* `fpull_eq_ffMap`, `fpull_comp_dom`: along dominant maps `fpull` is the field map `ffMap`;
* `surjective_hom_of_nonempty`, `surjective_fst_left`, `surjective_snd_left`; `surjective_prj`, `isDominant_prj`;
* `qb b` (the three projections `J^3 ⟶ J`), `isDominant_qb`, `Phi3_qb`;
* **`ffMap_Phi3_fpull`**: `Φ3^# (q_b^# G) = ψ_{b}^# G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete

universe u

section Dom

end Dom

section GrA

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem surjective_hom_of_nonempty (X : Over (Spec (.of K))) [Nonempty X.left] : Surjective X.hom :=
  ⟨fun _ => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩

end GrA

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_DegPoly_Cube =====
section

/-!
# Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)

The input `hquad` of `deg_poly_of_quad` in the form the theorem of the cube gives it (Milne, Abelian Varieties,
Cor. 5.4 and the proof of Lemma 10.12): if `Q : R → N` on an abelian group satisfies `Q 0 = 0`, the cube relation
`Q (a+b+e) - Q (a+b) - Q (a+e) - Q (b+e) + Q a + Q b + Q e = 0` and `Q (-a) = Q a` (`D` symmetric), then
`Q (n • a + b) = n² • Q a + n • B a b + Q b` with `B a b = Q (a + b) - Q a - Q b`. `quad_of_cube` states it for
`c : R → M` up to numerical equivalence (`numKer I`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.DegPoly

section Quad

variable {R N : Type*} [AddCommGroup R] [AddCommGroup N]

/-- The polarisation `B a b = Q (a + b) - Q a - Q b` of `Q`. -/
def polar (Q : R → N) (a b : R) : N := Q (a + b) - Q a - Q b

end Quad

end RamanujanPetersson.DegPoly


end

-- ===== S4.Def_RP_JacFrob_Hom =====
section

/-!
# S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects

Generic (JacComplete context): `ptW` (a `K`-point of `J` inside `jX0(D(φ u0))` comes from a `K`-point of
`S_g[1/u0][1/φ u0]`), `UJ W` (the dense open `fst⁻¹W ∩ snd⁻¹W ∩ μ⁻¹W` of `J × J`), and `isMonHom_of_cls`:
a map `ψ : J ⟶ J` acting on the classes of the `K`-points over a dense open `W` through an additive map `s`
is a homomorphism of group objects. For `J = J_{F-bar}`: **`isMonHom_piJ`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym

universe u

section Gen

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem comp_left_apply {A B C : Over (Spec (.of K))} (a : A ⟶ B) (g : B ⟶ C) (x : A.left) :
    (a ≫ g).left x = g.left (a.left x) := by
  rw [Over.comp_left]
  rfl

theorem comp_left_cp {B C : Over (Spec (.of K))} (a : 𝟙_ (Over (Spec (.of K))) ⟶ B) (g : B ⟶ C) :
    (a ≫ g).left (IsLocalRing.closedPoint K) = g.left (a.left (IsLocalRing.closedPoint K)) := by
  rw [Over.comp_left]
  rfl

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_TanP =====
section

/-!
# S4-JacFrob, part TanP: `q`-th roots in `Sym^g` (generic)

`k` algebraically closed of characteristic `p`, `q = p^n`.
* `xMap_pow_root`: if every `f b` is a `q`-th power, so is every `xMap f x` (`k` perfect, Frobenius additive);
* `symMap_pow_root`: if moreover `X'^g` is a domain, every `symMap f x` is the `q`-th power of an invariant
  (`(σ • u)^q = u^q` forces `σ • u = u`);
* `snd_pow_char`: in `K[ε]`, `(x^q).snd = 0`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacFrob

open RamanujanPetersson.JacSym

section PowRoot

end PowRoot

theorem snd_pow_char {K : Type*} [Field K] (p : ℕ) [CharP K p] (n : ℕ) (hn : n ≠ 0) (x : DualNumber K) :
    (x ^ p ^ n).snd = 0 := by
  rw [TrivSqZeroExt.snd_pow, nsmul_eq_mul, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hn, zero_mul]

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacAlg_Norm =====
section

/-!
# Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)

For `D : DegreeData π g p`, `P_π = D.charPoly` (`P_π(n) = deg(n - π)`).
* `charPoly_monic`, `charPoly_natDegree`: `P_π` is monic of degree `2g`. Proof: for `a = 2^(2g)` the pencil
  `b ↦ deg(a - bX)` is a polynomial of degree `≤ 2g` which equals `Σ_k p_k a^k b^(2g-k)` at the `2g+1`
  divisors `b = 2^j` of `a`; at `b = 0` it gives `a^(2g) = p_(2g) a^(2g)`.
* `deg_eq_prod_roots`: over any algebraically closed field `K` of characteristic `0`,
  `deg F = ∏_{a ∈ roots P_π} F(a)` for every `F ∈ ℤ[X]` (Milne Lemma 10.22, without multivariable
  polynomial functions: induction on `deg F` with the pencil `s ↦ deg(F - F(s))`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial Finset

namespace DegreeData

variable {A : Type*} [AddCommGroup A] {g p : ℕ}

theorem natAbs_pow_cast {K : Type*} [CommRing K] (b : ℤ) :
    (((b.natAbs ^ (2 * g) : ℕ)) : K) = (b : K) ^ (2 * g) := by
  rw [Nat.cast_pow, pow_mul, pow_mul]
  congr 1
  rw [← Int.cast_natCast (R := K), ← Int.cast_pow, Int.natAbs_sq b, Int.cast_pow]

section Roots

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem eval_map_algebraMap_intCast (Q : ℚ[X]) (s : ℤ) :
    (Q.map (algebraMap ℚ K)).eval (s : K) = algebraMap ℚ K (Q.eval (s : ℚ)) := by
  rw [← map_intCast (algebraMap ℚ K) s, eval_map, eval₂_at_apply]

omit [CharZero K] [IsAlgClosed K] in
theorem eval_map_intCast (F : ℤ[X]) (s : ℤ) :
    (F.map (Int.castRingHom K)).eval (s : K) = ((F.eval s : ℤ) : K) := by
  rw [show (s : K) = Int.castRingHom K s by simp, eval_map, eval₂_at_apply]; simp

end Roots

end DegreeData

end RamanujanPetersson.JacAlg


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

/-- `∏_{y ∈ Y} (1 - [y])` in the group ring `ℤ[H]`. -/
noncomputable def onePoly (Y : Multiset H) : MonoidAlgebra ℤ H :=
  (Y.map fun y => (1 - MonoidAlgebra.single y (1 : ℤ))).prod

theorem coeff_one_apply (t : H) : (1 : MonoidAlgebra ℤ H).coeff t = if t = 1 then 1 else 0 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

omit [DecidableEq H] in
theorem coeff_one_sub_mul (y t : H) (P : MonoidAlgebra ℤ H) :
    ((1 - MonoidAlgebra.single y (1 : ℤ)) * P).coeff t = P.coeff t - P.coeff (y⁻¹ * t) := by
  rw [sub_mul, one_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MonoidAlgebra.coeff_single_mul_apply, one_mul]

variable (φ : H → ℝ) (hφ : ∀ x y, φ (x * y) = φ x + φ y)
include hφ

omit [DecidableEq H] in
theorem grade_one : φ 1 = 0 := by
  have := hφ 1 1
  rw [one_mul] at this
  linarith

omit [DecidableEq H] in
theorem grade_inv_mul (y t : H) : φ (y⁻¹ * t) = φ t - φ y := by
  have := hφ y (y⁻¹ * t)
  rw [mul_inv_cancel_left] at this
  linarith

end Graded

/-! ### Step 2: in `ℤ[Multiplicative ℝ]`, `∏ (1 - [y]) = (1 - [c])^n` forces `Y = {c, ..., c}` -/

section Real

theorem toAdd_hom : ∀ x y : (Multiplicative ℝ), Multiplicative.toAdd (x * y) =
    Multiplicative.toAdd x + Multiplicative.toAdd y := fun _ _ => rfl

theorem one_sub_single_ne_zero (c : (Multiplicative ℝ)) (hc : c ≠ 1) :
    (1 - MonoidAlgebra.single c (1 : ℤ) : MonoidAlgebra ℤ (Multiplicative ℝ)) ≠ 0 := by
  intro h
  have := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative ℝ) => f.coeff 1) h
  simp [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
    hc] at this

theorem ne_one_of_toAdd_ne {t : (Multiplicative ℝ)} (ht : Multiplicative.toAdd t ≠ 0) : t ≠ 1 := by
  rintro rfl
  exact ht rfl

end Real

/-! ### Steps 1 and 3: from `ℂ` to the group rings and back -/

section Complex

/-- Evaluation `[z] ↦ z^m` on `ℤ[ℂˣ]`. -/
noncomputable def evPow (m : ℕ) : MonoidAlgebra ℤ ℂˣ →ₐ[ℤ] ℂ :=
  MonoidAlgebra.lift ℤ ℂ ℂˣ ((powMonoidHom m).comp (Units.coeHom ℂ))

/-- `z ↦ log ‖z‖` as a hom `ℂˣ →* Multiplicative ℝ`. -/
noncomputable def logNorm : ℂˣ →* Multiplicative ℝ where
  toFun z := Multiplicative.ofAdd (Real.log ‖(z : ℂ)‖)
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 x.ne_zero) (norm_ne_zero_iff.2 y.ne_zero), ofAdd_add]

theorem logNorm_hom (x y : ℂˣ) :
    Real.log ‖((x * y : ℂˣ) : ℂ)‖ = Real.log ‖(x : ℂ)‖ + Real.log ‖(y : ℂ)‖ := by
  rw [Units.val_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 x.ne_zero) (norm_ne_zero_iff.2 y.ne_zero)]

end Complex

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_JacAlg_Div =====
section

/-!
# Core B algebra, part 5: divisibility (unit S4-JacAlg, lemma L2 = route A1)

S4-CoreA writes `A[l^∞] ≃ (ℚ_l/ℤ_l)^s × Φ` with `Φ` finite and `l`-primary. Here `D` stands for the divisible
part and `Φ` for the finite part, both abstract:
* `card_tors_eq_mul`: `#(D × Φ)[n] = #D[n] * #Φ[n]` (through any `G ≃+ D × Φ`);
* `subsingleton_of_card_tors_eq`: if `#G[l] = #D[l]` (finite) and `Φ` is `l`-primary then `Φ = 0` (CB1);
* `DegreeData.card_tors`: `#A[n] = n^(2g)` for `p ∤ n` (the other half of A1, from (D2) + (D3)).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial

/-- The `n`-torsion `G[n]` of an additive group, as a type. -/
abbrev Tors (G : Type*) [AddCommGroup G] (n : ℕ) : Type _ := {x : G // n • x = 0}

namespace DegreeData

end DegreeData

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

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma det_sub_algebraMap {K : Type*} [CommRing K] (A : Matrix n n K) (r : K) :
    (A - algebraMap K (Matrix n n K) r).det = (-1) ^ Fintype.card n * A.charpoly.eval r := by
  rw [Matrix.eval_charpoly, ← Matrix.det_neg, neg_sub]
  congr 2

end Det

/-- For monic `P` the resultant `Res(P, G, deg P, n)` does not depend on `n ≥ deg G`. -/
lemma resultant_monic_eq {R : Type*} [CommRing R] {P G : R[X]} (hP : P.Monic) {n : ℕ} (hn : G.natDegree ≤ n) :
    resultant P G P.natDegree n = resultant P G := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [resultant_add_right_deg P G P.natDegree G.natDegree k le_rfl, hP.coeff_natDegree, one_pow,
    one_mul]

section Field

variable {K : Type*} [Field K]

/-- `Res(φ, φ + c) = c ^ deg φ` for monic `φ`. -/
lemma resultant_self_add_C {φ : K[X]} (hφ : φ.Monic) (c : K) :
    resultant φ (φ + C c) φ.natDegree φ.natDegree = c ^ φ.natDegree := by
  have h := resultant_add_mul_right φ (C c) 1 φ.natDegree φ.natDegree (by simp) le_rfl
  rw [mul_one, add_comm] at h
  rw [h, resultant_C_right, hφ.coeff_natDegree, one_pow, one_mul]

lemma count_normalizedFactors_of_decomp [DecidableEq K] {φ P c : K[X]} {d : ℕ} (hirr : Irreducible φ)
    (hnorm : normalize φ = φ) (hP : P = φ ^ d * c) (hc : ¬ φ ∣ c) :
    (normalizedFactors P).count φ = d := by
  refine count_normalizedFactors_eq hirr hnorm (hP ▸ dvd_mul_right _ _) ?_
  intro h
  rw [hP, pow_succ] at h
  exact hc ((mul_dvd_mul_iff_left (pow_ne_zero _ hirr.ne_zero)).mp h)

end Field

section Ultra

end Ultra

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_JacAlg_Charpoly =====
section

/-!
# Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)

* C1 `norm_resultant_eq_of_int`, `norm_resultant_eq_of_int_rat`: for monic `P, Q` over `ℤ_l`, equal norms
  `‖Res(P, F)‖ = ‖Res(Q, F)‖` for all integer `F` with `p ∤ F(0)` (`p ≠ l` prime) extend to all `G` over `ℤ_l`
  (approximation mod `l^K`) and then over `ℚ_l` (clearing denominators; the degrees agree via `F = l`).
* C2 `charpoly_eq_of_norm_det`: if `‖Res(P₀, F)‖_l = ‖det F(M)‖_l` for those `F`, then `charpoly M = P₀`.
  `DegreeData.deg_eq_resultant`: `deg F = Res(P₀, F)` when `P_π = P₀` (Milne 10.22).
  `DegreeData.charpoly_eq`: `‖deg F‖_l = ‖det F(M)‖_l` for `p ∤ F(0)` gives `charpoly(M) = P_π` (Milne 10.20),
  and `DegreeData.finrank_eq`: the rank is `2g`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial

variable {l : ℕ} [hl : Fact l.Prime]

lemma norm_sub_le_of_toZModPow_eq {x y : ℤ_[l]} {K : ℕ}
    (h : PadicInt.toZModPow K x = PadicInt.toZModPow K y) : ‖x - y‖ ≤ (l : ℝ) ^ (-(K : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, h,
    sub_self]

lemma not_dvd_of_prime_ne {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) (K : ℕ) : ¬ (p : ℤ) ∣ (l : ℤ) ^ K := by
  intro h
  have h2 : p ∣ l ^ K := by exact_mod_cast h
  exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl.out).mp (hp.dvd_of_dvd_pow h2))

namespace DegreeData

end DegreeData

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_CoreB_Div =====
section

/-!
# Core B, O5 (CB1): `Pic(X̄)[l^∞]` is `l`-divisible

* `not_ringChar_dvd`: `p ∤ l` for a prime `l ∤ q`.
* `torsEquiv`: `Aℓ[l] ≃ Pic⁰(X̄)[l]`.
* `divisible_Aℓ` (CB1): `#Pic⁰(X̄)[l] = l^(2g)` (degree data) and CoreA's `tate_rank_Pic` give divisibility.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob
open RamanujanPetersson.PicDescent

theorem not_ringChar_dvd (Fq : Type*) [Field Fq] [Fintype Fq] (l : ℕ) [Fact l.Prime]
    (hlq : ¬ l ∣ Fintype.card Fq) : ¬ ((ringChar Fq : ℕ) : ℤ) ∣ (l : ℤ) := by
  intro h
  have h1 : ringChar Fq ∣ l := Int.natCast_dvd_natCast.1 h
  rcases (Nat.dvd_prime (Fact.out : l.Prime)).1 h1 with h2 | h2
  · exact CharP.ringChar_ne_one h2
  · apply hlq
    rw [← h2]
    exact (CharP.cast_eq_zero_iff Fq (ringChar Fq) _).1 (FiniteField.cast_card_eq_zero Fq)

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_CoreB_Key =====
section

/-!
# Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)

* Tate matrices are closed under `0`, `-`, `+`, integer constants and polynomial evaluation (`isTateMat_aeval`).
* `h1inj_of_injective`, `h1span_of_card`: the basis hypotheses of CoreA from injectivity of `tateMap 1` and the count
  `#D[l] ≤ l^s`.
* `iotaG`: `D = l^k0 A ↪ Pic⁰(X̄)`, `π`-equivariant; `card_kerD`: `#ker F(π|D) = l ^ v_l(#ker F(π))`.
* `norm_deg_eq_norm_det` (hkey for `deg F ≠ 0`).
-/

set_option autoImplicit false

open Polynomial
open scoped Matrix

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob
open RamanujanPetersson.PicDescent

section Gen

variable {G : Type*} [AddCommGroup G] {l : ℕ} [Fact l.Prime]

omit [Fact l.Prime] in
theorem exists_pow_smul_eq (h : ∀ y : G, ∃ z, l • z = y) (k : ℕ) (y : G) : ∃ z, l ^ k • z = y := by
  induction k generalizing y with
  | zero => exact ⟨y, by rw [pow_zero, one_smul]⟩
  | succ k ih =>
    obtain ⟨z, rfl⟩ := ih y
    obtain ⟨w, rfl⟩ := h z
    exact ⟨w, by rw [pow_succ, mul_smul]⟩

end Gen

section Spec

end Spec

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_CoreB_Pert =====
section

/-!
# Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only

`DegreeData.charpoly_eq` asks for `‖deg F‖_l = ‖det F(M)‖_l` for every `F` with `p ∤ F(0)`. When `deg F = 0`
(so `Res(P₀, F) = 0`) we perturb: `F + C (l^K p k)` keeps `p ∤ F(0)`, has `deg ≠ 0` for some `k` (a monic polynomial
in `c` has finitely many roots), and moves both resultants by at most `l^-K`; hence `det F(M) = 0`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg

variable {l : ℕ} [hl : Fact l.Prime]

omit hl in
theorem eq_zero_of_norm_le_pow [Fact l.Prime] {x : ℤ_[l]} (h : ∀ K : ℕ, ‖x‖ ≤ (l : ℝ) ^ (-(K : ℤ))) :
    x = 0 := by
  by_contra hx
  have := (PadicInt.norm_le_pow_iff_le_valuation x hx (x.valuation + 1)).mp (h _)
  omega

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_CoreB =====
section

/-!
# Unit S4-CoreB (Core B final assembly, lemmas L43-L44 of `S4_COREB_ROUTE.md` section 3): umbrella

For every function field `F/F_q` with `constField F_q F = F_q` (smooth projective geometrically connected `X/F_q`),
every prime `l ∤ q`, and `π` the arithmetic Frobenius on `Pic⁰(X̄)`:
* `exists_degreeData` (L43, `_Data`): `deg F := deg (F(π))` is a `DegreeData` for `ℤ[π]` on `Pic⁰(X̄)`; `zeta_link`
  (`_Zeta`): `g_D = g` and `P_π = Π (X - ω_i) ∈ ℤ[X]` for the zeta roots `ω`;
* `divisible_Aℓ` (CB1, `_Div`): `Pic(X̄)[l^∞]` is `l`-divisible;
* `norm_deg_eq_norm_det` (`_Key`), `charpoly_eq_of_deg_ne` (`_Pert`): `χ_M = P_π` for every CoreA Tate matrix `M`;
* `coreBHyp_proved` (CB1 + CB2): the hypothesis `CP4a.CoreBHyp` that S4-CP4a assumes, proved;
* `exists_trace_pow_of_charpoly`, `coreB_count`, `exists_tate_count` (CB3): `#X(F_(q^m)) = 1 + q^m - tr(M^m)`.
-/

set_option autoImplicit false

open Polynomial
open scoped Matrix

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob
open RamanujanPetersson.PicDescent

section Trace

end Trace

section Main

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `aeval` commutes with `Matrix.toLin'`. -/
theorem aeval_toLin' {l : ℕ} [Fact l.Prime] {s : ℕ} (M : Matrix (Fin s) (Fin s) ℤ_[l]) (P : ℤ[X]) :
    aeval (Matrix.toLin' M) (P.map (Int.castRingHom ℤ_[l])) = Matrix.toLin' (aeval M P) := by
  have h1 : ∀ B : Matrix (Fin s) (Fin s) ℤ_[l], Matrix.toLin' B = Matrix.toLinAlgEquiv' B := fun B =>
    LinearMap.ext fun v => by rw [Matrix.toLin'_apply, Matrix.toLinAlgEquiv'_apply]
  rw [h1, h1, Polynomial.aeval_algHom_apply, ← algebraMap_int_eq, aeval_map_algebraMap]

end Main

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_CdOne_KumOrb =====
section

/-!
# S4-PD (3)(iii)(K), part O: Galois orbits of primes and valuations mod `n`

`R → B` with a finite group `G` acting on the Dedekind domain `B` with invariants `R` (`Algebra.IsInvariant`),
`F = Frac B` with a compatible `G`-action.
* `smul_eq_pullH`: `w' = g • w` as ideals ⇒ `w' = pullH g⁻¹ w`;
* `dvd_sub_of_under_eq`: if `g • b / b` has `n`-divisible valuations for every `g`, then two primes of `B` over the
  same prime of `R` give congruent valuations of `b` mod `n` (transitivity of `G` on the fibre).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IsDedekindDomain
open scoped Pointwise

variable {R B : Type*} [CommRing R] [CommRing B] [IsDedekindDomain B] [Algebra R B]
  {G : Type*} [Group G] [MulSemiringAction G B]

/-- `w' = g • w` as ideals means `w' = pullH g⁻¹ w`. -/
theorem smul_eq_pullH (g : G) (w w' : HeightOneSpectrum B) (h : w'.asIdeal = g • w.asIdeal) :
    w' = PicDescent.pullH (MulSemiringAction.toRingEquiv G B g⁻¹) w := by
  ext1
  rw [h, Ideal.pointwise_smul_def, PicDescent.pullH_asIdeal]
  have h1 : MulSemiringAction.toRingHom G B g =
      ((MulSemiringAction.toRingEquiv G B g : B ≃+* B) : B →+* B) := rfl
  rw [h1, Ideal.map_comap_of_equiv]
  rfl

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_CdOne_KumVal =====
section

/-!
# S4-PD (3)(iii)(K), part V: primes and valuations along finite levels `M ≤ L` of `K̄ / K`

`B_M = integralClosure A M` for an intermediate field `M` of `K̄ / K`.
* `underI h w`: the prime of `B_M` under a prime `w` of `B_L` (`h : M ≤ L`), `mem_underI`, `underI_trans`;
* `val_underI`: for `L ∈ unramSet A K` (unramified over `A`), `v_{under w}(x) = v_w(x)` for `x ∈ M`;
* `log_val_mul`, `finite_log_val_ne_zero`: additivity and finite support of `w ↦ log v_w(x)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IsDedekindDomain RamanujanPetersson.Kummer

noncomputable section

section Gen

variable {B F : Type*} [CommRing B] [IsDedekindDomain B] [Field F] [Algebra B F] [IsFractionRing B F]

theorem log_val_mul (w : HeightOneSpectrum B) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    WithZero.log (w.valuation F (x * y)) = WithZero.log (w.valuation F x) + WithZero.log (w.valuation F y) := by
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]

/-- `w ↦ log v_w(x)` has finite support. -/
theorem finite_log_val_ne_zero (x : F) :
    {w : HeightOneSpectrum B | WithZero.log (w.valuation F x) ≠ 0}.Finite := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  by_cases hn : n = 0
  · subst hn
    simp
  refine ((Ideal.finite_factors (I := Ideal.span {n}) (by simpa using hn)).union
    (Ideal.finite_factors (I := Ideal.span {d}) (by simpa using hd0))).subset ?_
  intro w hw
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Ideal.dvd_span_singleton] at hc
  apply hw
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.2 hc.1, HeightOneSpectrum.intValuation_eq_one_iff.2 hc.2,
    div_one, WithZero.log_one]

end Gen

end

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_CdOne_KumGrp =====
section

/-!
# S4-PD (3)(iii)(K), part G: the decomposition group of a finite level

For a normal finite level `ML ≤ K_U` and an intermediate field `E` of `K_U / E₀`:
* `resML`: restriction `π₁(U) → Gal(ML/K)`, `resML_apply`; `toPi1`: `Gal(K_U/E₀) → π₁(U)`;
* `Hgrp`: the image of `Gal(K_U/E)` in `Gal(ML/K)`; `exists_of_mem_Hgrp`, `Hgrp_fix` (it fixes `ML ∩ E`) and
  `mem_of_Hgrp_fix` (its fixed elements lie in `E`, by infinite Galois theory).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [Algebra A K]

/-- Restriction of `π₁(U)` to a normal finite level `ML ≤ K_U`. -/
def resML {ML : IntermediateField K (AlgebraicClosure K)} (hLU : ML ≤ maxUnram A K) [Normal K ML] :
    Pi1 A K →* (ML ≃ₐ[K] ML) :=
  letI : Algebra ML (maxUnram A K) := (IntermediateField.inclusion hLU).toAlgebra
  haveI : IsScalarTower K ML (maxUnram A K) := IsScalarTower.of_algHom (IntermediateField.inclusion hLU)
  AlgEquiv.restrictNormalHom ML

end

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_CdOne_KumLev =====
section

/-!
# S4-PD (3)(iii)(K), part L: level lemmas for the Kummer-closure descent

* `exists_underI_eq`: every prime of `B_M` lies under a prime of `B_L` (`M ≤ L`);
* `hgrp_dvd`: for a Kummer element `b` of a Galois extension `L/E` inside `K_U` (every `σ b / b` an `l`-th power in
  `L`, stated as `σ b = c ^ l * b`) and a finite unramified level `ML ∋ b`, every `τ ∈ Hgrp` changes the valuations of `b` by multiples of `l`;
* `constLevel_le_map`: the constant level `K(𝔽_{p^m})` lies in every `E ⊇ E₀ = constFieldU`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField IsDedekindDomain RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]

/-- `x ^ k = x` gives `x ^ (k ^ j) = x`. -/
theorem pow_pow_eq_self {F : Type*} [Monoid F] {y : F} {k : ℕ} (hy : y ^ k = y) (j : ℕ) : y ^ (k ^ j) = y := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, hy]

end

end RamanujanPetersson.CdOne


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

/-- `HypL` transports along an isomorphism of topological groups. -/
theorem hypL_of_equiv (l : ℕ) {P P' : Type*} [Group P] [TopologicalSpace P] [Group P'] [TopologicalSpace P']
    (e : P ≃* P') (he : Continuous e) (he' : Continuous e.symm) (hL : HypL l P') : HypL l P := by
  intro Q N hQ hN hNQ hnorm hlq f hf hc hinv
  let Q' : Subgroup P' := Q.comap e.symm.toMonoidHom
  let N' : Subgroup P' := N.comap e.symm.toMonoidHom
  obtain ⟨γ, hγ, hγf⟩ := hL Q' N' (he'.isOpen_preimage _ hQ) (he'.isOpen_preimage _ hN) (fun x hx => hNQ hx)
    (fun q hq n hn => by
      show e.symm (q * n * q⁻¹) ∈ N
      rw [map_mul, map_mul, map_inv]
      exact hnorm _ hq _ hn)
    (fun q hq => by
      obtain ⟨k, hk⟩ := hlq _ hq
      exact ⟨k, show e.symm (q ^ l ^ k) ∈ N by rw [map_pow]; exact hk⟩)
    (fun x => f (e.symm x.1, e.symm x.2)) (hf.comp_continuous (he'.prodMap he'))
    (fun g hg h hh j hj => by
      show f (e.symm (g * h), e.symm j) + f (e.symm g, e.symm h) =
        f (e.symm h, e.symm j) + f (e.symm g, e.symm (h * j))
      rw [map_mul, map_mul]
      exact hc _ hg _ hh _ hj)
    (fun g hg h hh n hn n' hn' => by
      show f (e.symm (g * n), e.symm (h * n')) = f (e.symm g, e.symm h)
      rw [map_mul, map_mul]
      exact hinv _ hg _ hh _ hn _ hn')
  refine ⟨fun x => γ (e x), hγ.comp_continuous he, fun g hg h hh => ?_⟩
  have hg' : e g ∈ Q' := show e.symm (e g) ∈ Q by rw [MulEquiv.symm_apply_apply]; exact hg
  have hh' : e h ∈ Q' := show e.symm (e h) ∈ Q by rw [MulEquiv.symm_apply_apply]; exact hh
  have h1 := hγf (e g) hg' (e h) hh'
  simp only [MulEquiv.symm_apply_apply] at h1
  rw [h1]
  simp only [map_mul]

/-- The C1 hypothesis of `hypL_of_field`: every finite subextension of `Ω/E₀` is C1. -/
def AllC1 (E₀ Ω : Type*) [Field E₀] [Field Ω] [Algebra E₀ Ω] : Prop :=
  ∀ E : IntermediateField E₀ Ω, FiniteDimensional E₀ E → IsC1 E

section Geo

end Geo

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_CdOne_C1 =====
section

/-!
# S4-PD (3)(iii), part C: the field `E₀` generated by the constants is C1 (Tsen)

`K` algebraic over `𝔽_q(t)` (`[Algebra.IsAlgebraic (RatFunc Fq) K]`), `q = #𝔽_q = p ^ e`. Then
`E₀ = constFieldU A K q ⊆ K_U` contains `𝔽̄_q` (`constEmb`) and is algebraic over `𝔽̄_q(t)` with `t` transcendental,
so it is C1 by Tsen (`isC1_constFieldU`), and so is every finite extension (`allC1_constFieldU`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Tsen RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer Polynomial

/-- Every element of `𝔽̄_q` is a constant: `c ^ (q ^ n) = c` for some `n > 0`. -/
theorem exists_pow_card_pow_eq (Fq : Type*) [Field Fq] [Fintype Fq] (c : AlgebraicClosure Fq) :
    ∃ n : ℕ, 0 < n ∧ c ^ Fintype.card Fq ^ n = c := by
  have hc : IsIntegral Fq c := (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  have : FiniteDimensional Fq (adjoin Fq {c}) := adjoin.finiteDimensional hc
  let _ : Fintype (adjoin Fq {c}) := Module.fintypeOfFintype (Module.finBasis Fq (adjoin Fq {c}))
  refine ⟨Module.finrank Fq (adjoin Fq {c}), Module.finrank_pos, ?_⟩
  have h1 := FiniteField.pow_card (⟨c, mem_adjoin_simple_self Fq c⟩ : adjoin Fq {c})
  rw [Module.card_eq_pow_finrank (K := Fq)] at h1
  have h2 := congrArg (fun x : adjoin Fq {c} => (x : AlgebraicClosure Fq)) h1
  simp only [SubmonoidClass.coe_pow] at h2
  exact h2

section Const

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] {p : ℕ} [Fact p.Prime] [CharP K p] (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K]

/-- The embedding `𝔽̄_q → K̄` over `𝔽_q`. -/
noncomputable def fqBar : AlgebraicClosure Fq →ₐ[Fq] AlgebraicClosure K := IsAlgClosed.lift

end Const

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_HattoriStallings_Core =====
section

/-!
# Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)

A `R[G]`-module is a representation `ρ : Representation R G P` on a free finite `R`-module `P`.
Projectivity over `R[G]` is expressed by Higman's criterion (`IsHigman ρ E`:
`∑ h, ρ h ∘ E ∘ ρ h⁻¹ = id`). The Hattori–Stallings trace of an equivariant `φ` is the class function
`hs ρ φ c = ∑_{g ∈ c} Tr_R (ρ g⁻¹ ∘ φ ∘ E)`; it is independent of `E` and is the vector of class-sum
coordinates of the classical HS trace in `R[G]/[R[G], R[G]]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap

section ClassSum

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]

open Classical in
/-- Class sums: `classSum a c = ∑_{g ∈ c} a g`. -/
noncomputable def classSum : (G → R) →ₗ[R] (ConjClasses G → R) where
  toFun a c := ∑ g : G, if ConjClasses.mk g = c then a g else 0
  map_add' a b := by
    funext c
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  map_smul' r a := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp

lemma mk_conj (h g : G) : ConjClasses.mk (h * g * h⁻¹) = ConjClasses.mk g :=
  (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨h, rfl⟩)).symm

end ClassSum

section Higman

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {T : Type*} [AddCommGroup T] [Module R T]

/-- Higman datum: `∑ h, ρ h ∘ E ∘ ρ h⁻¹ = id`. -/
def IsHigman (ρ : Representation R G P) (E : P →ₗ[R] P) : Prop :=
  ∑ h : G, ρ h ∘ₗ E ∘ₗ ρ h⁻¹ = LinearMap.id

variable {ρ : Representation R G P}

lemma rep_apply_apply (ρ : Representation R G P) (a b : G) (x : P) :
    ρ a (ρ b x) = ρ (a * b) x := by
  rw [map_mul]; rfl

end Higman

end RamanujanPetersson.HattoriStallings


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

/-- The pointwise representation on a dependent product. -/
def repPi {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (σ : ∀ i, Representation k Gf (V i)) : Representation k Gf (∀ i, V i) where
  toFun g := LinearMap.piMap fun i => σ i g
  map_one' := by
    refine LinearMap.ext fun f => funext fun i => ?_
    show σ i 1 (f i) = f i
    rw [map_one, Module.End.one_apply]
  map_mul' x y := by
    refine LinearMap.ext fun f => funext fun i => ?_
    show σ i (x * y) (f i) = σ i x (σ i y (f i))
    rw [map_mul, Module.End.mul_apply]

variable {M : Type} [AddCommGroup M] [Module k M]

section Prod

variable {P Q : Type} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  (ρ : Representation k Gf P) (σ : Representation k Gf Q)

theorem inl_apply' (x : P) : IntertwiningMap.inl k ρ σ x = (x, 0) := rfl

theorem inr_apply' (y : Q) : IntertwiningMap.inr k ρ σ y = (0, y) := rfl

end Prod

section Pi

end Pi

end Gen

section Right

variable (k : Type) [CommRing k] (Gf : Type) [Group Gf]

/-- `Gf` acting on `k[Gf]` by right multiplication by `h⁻¹`. -/
def rRep : Representation k Gf (MonoidAlgebra k Gf) where
  toFun h := LinearMap.mulRight k (single h⁻¹ 1)
  map_one' := by
    refine LinearMap.ext fun a => ?_
    show a * single 1⁻¹ 1 = a
    rw [inv_one, ← one_def, mul_one]
  map_mul' x y := by
    refine LinearMap.ext fun a => ?_
    show a * single (x * y)⁻¹ 1 = a * single y⁻¹ 1 * single x⁻¹ 1
    rw [mul_assoc, single_mul_single, mul_inv_rev, one_mul]

variable {k Gf}

/-- `a ↦ a(1) · 1`. -/
def e1 : MonoidAlgebra k Gf →ₗ[k] MonoidAlgebra k Gf where
  toFun a := single 1 (a.coeff 1)
  map_add' a b := by rw [coeff_add, Finsupp.add_apply, single_add]
  map_smul' r a := by simp only [coeff_smul_apply, smul_single, RingHom.id_apply]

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

/-- `H²(Γ, K) = 0` for a submodule `K ≤ M`, phrased on `M`-valued cochains with values in `K`. -/
def H2Van (K : Submodule k M) : Prop :=
  ∀ f : Γ × Γ → M, IsLocallyConstant f → (∀ x, f x ∈ K) →
    (∀ g h j : Γ, f (g * h, j) + f (g, h) = ρ g (f (h, j)) + f (g, h * j)) →
    ∃ b : Γ → M, IsLocallyConstant b ∧ (∀ g, b g ∈ K) ∧
      ∀ g h : Γ, f (g, h) = ρ g (b h) - b (g * h) + b g

/-- `Γ` acts locally constantly on `M` through `ρ`. -/
def LcRep : Prop := ∀ m : M, IsLocallyConstant fun g : Γ => ρ g m

theorem lc_act_comp (hact : LcRep ρ Γ) {c : Γ → M} (hc : IsLocallyConstant c) :
    IsLocallyConstant fun p : Γ × Γ => ρ p.1 (c p.2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨g, h⟩
  have h1 := (IsLocallyConstant.iff_eventually_eq _).1 (hact (c h)) g
  have h2 := (IsLocallyConstant.iff_eventually_eq _).1 hc h
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk h2] with p hp
  rw [hp.2, hp.1]

/-- The map on locally constant 1-cocycles induced by an equivariant linear map. -/
def z1Map (q : M →ₗ[k] N) (hq : ∀ (g : G) (m : M), q (ρ g m) = σ g (q m)) : Z1 ρ Γ →ₗ[k] Z1 σ Γ where
  toFun c := ⟨q ∘ c, (mem_Z1 σ Γ _).2 ⟨((mem_Z1 ρ Γ _).1 c.2).1.comp q, fun g h => by
    simp only [Function.comp_apply, ((mem_Z1 ρ Γ _).1 c.2).2 g h, map_add, hq]⟩⟩
  map_add' c d := by
    refine Subtype.ext (funext fun g => ?_)
    simp
  map_smul' a c := by
    refine Subtype.ext (funext fun g => ?_)
    simp

theorem z1Map_apply (q : M →ₗ[k] N) (hq : ∀ (g : G) (m : M), q (ρ g m) = σ g (q m)) (c : Z1 ρ Γ) (g : Γ) :
    (z1Map ρ σ Γ q hq c : Γ → N) g = q ((c : Γ → M) g) := rfl

/-- The kernel of an equivariant map, as a subrepresentation. -/
def kerRep (q : M →ₗ[k] N) (hq : ∀ (g : G) (m : M), q (ρ g m) = σ g (q m)) : Subrepresentation ρ where
  toSubmodule := LinearMap.ker q
  apply_mem_toSubmodule g v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hq, hv, map_zero]

theorem toRep_val (K : Subrepresentation ρ) (g : G) (v : K.toSubmodule) :
    ((K.toRepresentation g v : K.toSubmodule) : M) = ρ g v := rfl

/-- `H²(Γ, -) = 0` for all finite `lⁿ`-torsion representations of `G` over `k` with open kernel. -/
def H2All (k G : Type) [CommRing k] [Group G] [TopologicalSpace G] (Γ : Subgroup G) (l n : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module k M] (ρ : Representation k G M) [Finite M],
    (∀ m : M, (l ^ n) • m = 0) → IsOpen (ρ.ker : Set G) → ∀ f : Γ × Γ → M, IsLocallyConstant f →
    (∀ g h j : Γ, f (g * h, j) + f (g, h) = ρ g (f (h, j)) + f (g, h * j)) →
    ∃ b : Γ → M, IsLocallyConstant b ∧ ∀ g h : Γ, f (g, h) = ρ g (b h) - b (g * h) + b g

theorem h2Van_of_all {l n : ℕ} (hall : H2All k G Γ l n) [Finite M] (hM : ∀ m : M, (l ^ n) • m = 0)
    (hρ : IsOpen (ρ.ker : Set G)) (K : Subrepresentation ρ) : H2Van ρ Γ K.toSubmodule := by
  intro f hf hfK hc
  have hker : ρ.ker ≤ K.toRepresentation.ker := fun g hg => by
    rw [MonoidHom.mem_ker] at hg ⊢
    refine LinearMap.ext fun v => Subtype.ext ?_
    show ρ g v = v
    rw [hg]
    rfl
  obtain ⟨b, hb, hfb⟩ := hall K.toSubmodule K.toRepresentation
    (fun m => Subtype.ext (by simp [hM])) (Subgroup.isOpen_mono hker hρ)
    (fun x => ⟨f x, hfK x⟩) (IsLocallyConstant.desc _ Subtype.val hf Subtype.val_injective)
    (fun g h j => Subtype.ext (by simpa [toRep_val] using hc g h j))
  refine ⟨fun g => b g, hb.comp Subtype.val, fun g => (b g).2, fun g h => ?_⟩
  have := congrArg Subtype.val (hfb g h)
  simpa [toRep_val] using this

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Free =====
section

/-!
# S4-PD (5), E2(a) algebra: a freeness criterion over `O/λⁿ`

`Λ` is a local ring whose maximal ideal is generated by `ϖ`, with `ϖⁿ = 0` (e.g. `ZMod (lⁿ)` with `ϖ = l`, or
`O/λⁿ` with a uniformiser `ϖ`; review END-2, decision R19).

* `exists_eq_mul_of_not_isUnit`, `isUnit_sub_mul`: non-units are multiples of `ϖ`, a unit minus a multiple of `ϖ`
  is a unit;
* `free_of_torsion`: a finite `Λ`-module `E` in which `ϖᵐ • z = 0` (`m < n`) forces `z ∈ ϖ • E` is free (a minimal
  generating family is a basis: a relation with a unit coefficient would shorten it, and the hypothesis pushes
  every relation one power of `ϖ` deeper).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

open IsLocalRing

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {ϖ : Λ} (hϖ : maximalIdeal Λ = Ideal.span {ϖ})
include hϖ

theorem exists_eq_mul_of_not_isUnit {x : Λ} (hx : ¬ IsUnit x) : ∃ y, x = ϖ * y := by
  have h : x ∈ maximalIdeal Λ := (mem_maximalIdeal x).2 (mem_nonunits_iff.2 hx)
  rw [hϖ, Ideal.mem_span_singleton'] at h
  obtain ⟨y, hy⟩ := h
  exact ⟨y, by rw [← hy, mul_comm]⟩

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Alg =====
section

/-!
# S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free

`π : G →* Gf` (open kernel, `Gf` finite), `A = Λ[Gf]` (`MonoidAlgebra`) with `G` acting by left multiplication
through `π` (`regRep`), `E = Z¹(Γ; A)` (locally constant cocycles, `S4-CurveCoh`), and `Gf` acting on `E` by right
multiplication by `h⁻¹` on values (`eRep`; the convention of the `S4-HattoriStallings` coinvariants
`(E ⊗ M)_{Gf} = Coinvariants (tprod eRep τ)`).

* `lift_of_values`: under `H2All`, a cocycle with values in a subrepresentation `W` lifts along any equivariant `q`
  onto `W`;
* `free_E`: over a local `Λ` with `𝔪 = (ϖ)`, `ϖⁿ = 0`, `ϖᵐ ≠ 0` (`m < n`), `E` is free (if finite), via
  `free_of_torsion` and the lift along `ϖ • : A → ϖA`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra IsLocalRing

noncomputable section

section Regular

variable (Λ : Type) [CommRing Λ] (Gf : Type) [Group Gf]

/-- `Λ[Gf]` with `Gf` acting by left multiplication. -/
def leftRep : Representation Λ Gf (MonoidAlgebra Λ Gf) where
  toFun x := LinearMap.mulLeft Λ (single x 1)
  map_one' := by
    refine LinearMap.ext fun a => ?_
    show single 1 1 * a = a
    rw [← one_def, one_mul]
  map_mul' x y := by
    refine LinearMap.ext fun a => ?_
    show single (x * y) 1 * a = single x 1 * (single y 1 * a)
    rw [← mul_assoc, single_mul_single, one_mul]

theorem finite_A [Finite Λ] [Finite Gf] : Finite (MonoidAlgebra Λ Gf) := by
  haveI : Module.Finite Λ (MonoidAlgebra Λ Gf) := Module.Finite.of_basis (MonoidAlgebra.basis Gf Λ)
  exact Module.finite_of_finite Λ

end Regular

section Lift

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N]

theorem nsmul_eq_zero_of_cast {l n : ℕ} (hk : ((l ^ n : ℕ) : k) = 0) (m : M) : (l ^ n) • m = 0 := by
  rw [← Nat.cast_smul_eq_nsmul k, hk, zero_smul]

end Lift

section Cocycles

end Cocycles

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Tensor =====
section

/-!
# S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`

For `τ : Representation Λ Gf M` and `E = Z¹(Γ; Λ[Gf])`, `Phi : Coinvariants (tprod eRep τ) → Z¹(Γ; M)`,
`⟦c ⊗ m⟧ ↦ (g ↦ c(g) · m)` (`a · m = asAlgebraHom τ a m`), and the balancedness
`⟦(c · a) ⊗ m⟧ = ⟦c ⊗ (a · m)⟧` (`mk_eMul_tmul`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra TensorProduct

noncomputable section

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

theorem act_single_mul (x : Gf) (a : MonoidAlgebra Λ Gf) (m : M) :
    τ.asAlgebraHom (single x 1 * a) m = τ x (τ.asAlgebraHom a m) := by
  rw [map_mul, Module.End.mul_apply, Representation.asAlgebraHom_single_one]

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Cx =====
section

/-!
# S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model

For a representation `ρ` of `G` with open kernel, `Γ ≤ G` and boundary subgroups `I : S → Subgroup G`, the cone
complex `K(M) : M → Z¹(Γ; M) × (S → M) → Π_s Z¹(Γ ⊓ I s; M)` (`cx0`, `cx1`; `cx1_comp_cx0`), natural in the
coefficients (`cx0_natural`, `cx1_natural`). At `ρ = regRep Λ π` (`A = Λ[Gf]`) the right `Gf`-actions are the
naturality maps of right multiplication, so `d0 = cx0`, `d1 = cx1` are `Gf`-equivariant (`d0_equiv`, `d1_equiv`) and
the terms `A`, `E_Γ × A^S`, `Π_s E_s` are projective once the `E`'s are (`isProj_rho1`, `isProj_rho2`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings

noncomputable section

section Generic

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N] (ρ : Representation k G M) (σ : Representation k G N) (Γ : Subgroup G)

/-- Restriction of cocycles along `Γ' ≤ Γ`. -/
def res {Γ' : Subgroup G} (h : Γ' ≤ Γ) : Z1 ρ Γ →ₗ[k] Z1 ρ Γ' where
  toFun c := ⟨fun g => (c : Γ → M) ⟨g.1, h g.2⟩, (mem_Z1 ρ Γ' _).2
    ⟨((mem_Z1 ρ Γ _).1 c.2).1.comp_continuous (continuous_subtype_val.subtype_mk _),
      fun g g' => ((mem_Z1 ρ Γ _).1 c.2).2 ⟨g.1, h g.2⟩ ⟨g'.1, h g'.2⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Generic

section Model

end Model

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_HattoriStallings_SES =====
section

/-!
# Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules

* `avg ρ σ f = ∑_g σ g ∘ f ∘ ρ g⁻¹` is always equivariant; `IsHigman ρ E ↔ avg ρ ρ E = id`.
* `exists_equivariant_lift`: a projective (Higman) representation lifts equivariantly along
  equivariant surjections.
* `exists_equivariant_splitting`: a short exact sequence with projective quotient splits equivariantly.
* `hs_ses`: additivity of the HS trace on short exact sequences (and the sub is projective).
* `isHigman_of_basis`, `isProj_permRep`: permutation modules of free `G`-sets are projective.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap

section Avg

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {T : Type*} [AddCommGroup T] [Module R T]
variable {ρ : Representation R G P} {σ : Representation R G Q}

/-- Averaging `∑_g σ g ∘ f ∘ ρ g⁻¹` (the Reynolds operator without the division by `|G|`). -/
noncomputable def avg (ρ : Representation R G P) (σ : Representation R G Q) (f : P →ₗ[R] Q) :
    P →ₗ[R] Q :=
  ∑ g : G, σ g ∘ₗ f ∘ₗ ρ g⁻¹

end Avg

section SES

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P' : Type*} [AddCommGroup P'] [Module R P'] {P : Type*} [AddCommGroup P] [Module R P]
variable {P'' : Type*} [AddCommGroup P''] [Module R P'']

/-- Over a local ring a retract of a free finite module is free and finite (so the sub of an exact
sequence of free finite `R`-modules is automatically free). -/
theorem free_finite_of_retract [IsLocalRing R] [Module.Free R P] [Module.Finite R P]
    {i : P' →ₗ[R] P} {r : P →ₗ[R] P'}
    (hri : r ∘ₗ i = LinearMap.id) : Module.Free R P' ∧ Module.Finite R P' := by
  have : Module.Projective R P' := Module.Projective.of_split i r hri
  have : Module.Finite R P' :=
    Module.Finite.of_surjective r (fun v' => ⟨i v', LinearMap.congr_fun hri v'⟩)
  exact ⟨Module.free_of_flat_of_isLocalRing, inferInstance⟩

end SES

section Perm

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P]

variable (R G) in
/-- The permutation representation of a finite `G`-set `X` on `X → R`: `(g • f) x = f (g⁻¹ • x)`. -/
noncomputable def permRep (X : Type*) [MulAction G X] : Representation R G (X → R) where
  toFun g := LinearMap.funLeft R R (fun x => g⁻¹ • x)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_smul]

end Perm

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_HattoriStallings_Twisted =====
section

/-!
# Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change

* `trace_inv_comp_eq_sum`, `trace_inv_comp_eq_card_mul_hs`:
  `Tr_R (ρ γ⁻¹ ∘ φ) = ∑_h hsFun (h⁻¹ γ h) = |Z(γ)| · hs φ [γ]` (`trace_eq_card_mul_hs_one` for `γ = 1`).
* `trace_coinvMap_tprod` (SGA 4½ *Rapport*, twisted trace formula): on the coinvariants
  `(P ⊗ M)_G = P ⊗_{R[G]} M`, `Tr (φ ⊗ ψ) = ∑_g hsFun E φ g · Tr (τ g⁻¹ ∘ ψ) = ∑_c hs φ c · χ_ψ c`.
* `hs_baseChange`: `hs` commutes with base change `R → A` (e.g. reduction `ZMod (ℓ^n) → ZMod (ℓ^m)`).
* `hs_conj`: invariance under equivariant isomorphisms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section TraceRel

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}
variable [Module.Free R P] [Module.Finite R P]

lemma rep_conj_inv (h γ : G) :
    ρ (h⁻¹ * γ * h)⁻¹ = ρ h⁻¹ ∘ₗ ρ γ⁻¹ ∘ₗ ρ h := by
  rw [show (h⁻¹ * γ * h)⁻¹ = h⁻¹ * γ⁻¹ * h by group, map_mul, map_mul]
  rfl

open Classical in
lemma card_conj_fiber (γ g : G) (hg : IsConj γ g) :
    (Finset.univ.filter fun h : G => h⁻¹ * γ * h = g).card =
      (Finset.univ.filter fun z : G => z⁻¹ * γ * z = γ).card := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hg
  refine Finset.card_nbij' (fun h => h * c) (fun z => z * c⁻¹) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    calc (h * c)⁻¹ * γ * (h * c) = c⁻¹ * (h⁻¹ * γ * h) * c := by group
      _ = γ := by rw [hh, ← hc]; group
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    calc (z * c⁻¹)⁻¹ * γ * (z * c⁻¹) = c * (z⁻¹ * γ * z) * c⁻¹ := by group
      _ = g := by rw [hz, hc]
  · intro h _; simp
  · intro z _; simp

open Classical in
lemma card_conj_fiber_eq_zero (γ g : G) (hg : ¬ IsConj γ g) :
    (Finset.univ.filter fun h : G => h⁻¹ * γ * h = g).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro h _ hh
  exact hg (isConj_iff.2 ⟨h⁻¹, by rw [inv_inv, hh]⟩)

end TraceRel

section Coinv

end Coinv

section Twisted

end Twisted

section BaseChange

end BaseChange

section Conj

end Conj

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_PerfectCx_Tri =====
section

/-!
# S4-PD (5), E3: three-term complexes as `ℕ`-indexed families

The Hattori–Stallings Lefschetz formalism (`HattoriStallings.lefschetz`) consumes a family `P : ℕ → Type` of
representations. `Tri V0 V1 V2` is the family `V0, V1, V2, 0, 0, …`, with its module structure, representation
(`triRep`), projectivity (`isProj_tri`) and freeness/finiteness instances. Over a local ring the twisted trace formula
holds with no extra hypotheses on the coinvariants (`lefschetz_coinv_of_local`, via `coinv_free_finite`), and the
Lefschetz number of a three-term complex is `hs₀ - hs₁ + hs₂` (`lefschetz_tri`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open HattoriStallings Representation LinearMap

section Tri

variable (V0 V1 V2 : Type)

/-- The family `V0, V1, V2, 0, 0, …`. -/
def Tri : ℕ → Type
  | 0 => V0
  | 1 => V1
  | 2 => V2
  | _ + 3 => PUnit

end Tri

section Local

end Local

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Frob =====
section

/-!
# S4-PD (5), E3: the Frobenius chain map on the cone complex

For `x ∈ G` with `x⁻¹ Δ x ⊆ Δ'`, `conjMap ρ x : Z¹(Δ'; M) → Z¹(Δ; M)`, `c ↦ (g ↦ ρ x (c (x⁻¹ g x)))`. For a Frobenius
lift `ψ` normalising `Γ`, a permutation datum `t : S → S`, `h : S → Γ` compatible with the boundary
(`CurveCoh.BdryCompat`), the maps `ρ ψ` (degree 0), `frob1` (degree 1, the `twistc` of `CurveCoh_Pair`) and `frob2`
(degree 2, `e ↦ (s ↦ conjMap (ψ h_s) (e (t s)))`) form a chain endomorphism of the cone complex `K(M)` (`cx0_frob`,
`cx1_frob`), natural in the coefficients (`frob1_natural`, `frob2_natural`). At `ρ = regRep Λ π` the three maps are
`Gf`-equivariant (`frob0_equiv`, `frob1_equiv`, `frob2_equiv`). `triMap` assembles endomorphisms of a `Tri` family.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings

noncomputable section

section Conj

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N] (ρ : Representation k G M)

/-- `g ↦ x⁻¹ g x` from `Δ` to `Δ'` when `x⁻¹ Δ x ⊆ Δ'`. -/
def conjSub (x : G) {Δ Δ' : Subgroup G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ') (g : Δ) : Δ' :=
  ⟨x⁻¹ * g * x, hx g g.2⟩

/-- `ρ(a) c(a⁻¹ x a) = c(x) + ρ(x) c(a) - c(a)` for a cocycle `c`. -/
theorem z1_conj {Δ : Subgroup G} (c : Z1 ρ Δ) (a x : Δ) :
    ρ (a : G) ((c : Δ → M) (a⁻¹ * x * a)) = (c : Δ → M) x + ρ (x : G) ((c : Δ → M) a) - (c : Δ → M) a := by
  have hc := ((mem_Z1 ρ Δ _).1 c.2).2
  have e : a * (a⁻¹ * x * a) = x * a := by group
  have h1 := hc a (a⁻¹ * x * a)
  rw [e, hc x a] at h1
  rw [h1]
  abel

end Conj

section Frob

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N] (ρ : Representation k G M) (Γ : Subgroup G) [hΓ : Γ.Normal] (ψ : G)

theorem conj_mem_normal : ∀ g ∈ Γ, ψ⁻¹ * g * ψ ∈ Γ := fun g hg => by
  simpa using hΓ.conj_mem g hg ψ⁻¹

end Frob

section Model

end Model

section TriMap

end TriMap

end

end PerfectCx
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

theorem isOpen_comp_ker (hπ : IsOpen (π.ker : Set G)) : IsOpen ((τ.comp π).ker : Set G) := by
  refine Subgroup.isOpen_mono (fun g hg => ?_) hπ
  rw [MonoidHom.mem_ker] at hg ⊢
  show τ (π g) = 1
  rw [hg, map_one]

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_HattoriStallings_CT =====
section

/-!
# Hattori–Stallings traces, part C: cohomologically trivial modules are projective

The classical statement "a finitely generated cohomologically trivial `ℤ/ℓⁿ[G]`-module is
projective" is false as literally stated (for `G = 1`, `ℤ/ℓ` over `ℤ/ℓ²` is cohomologically trivial
but not projective); the correct form needs the module to be free over `ℤ/ℓⁿ`, and the cohomological
input is only `Ĥ⁰(S, P/𝔪P) = 0` for a Sylow subgroup `S`. We prove it over any local ring `R`
with finite residue field `k` of characteristic `p` (e.g. `R = ZMod (p^n)`):

* `eq_bot_of_no_invariants`: the fixed-point lemma for `p`-groups.
* `isProj_of_isPGroup` (field case): a finite-dimensional representation `M` of a `p`-group `S`
  over a finite field of characteristic `p` with `M^S = N_S M` (i.e. `Ĥ⁰(S, M) = 0`) is projective.
* `IsHigman.of_subgroup`: relative Higman criterion (`[G : S]` invertible).
* `isProj_of_residue`: a free finite `R[G]`-module whose reduction to `k` is projective is projective.
* `isProj_of_sylow`: **main theorem**: `P` free finite over `R`, `S ≤ G` a `p`-subgroup of index
  prime to `p`, and `Ĥ⁰(S, k ⊗ P) = 0`, then `P` is projective over `R[G]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section FixedPoint

variable {k : Type*} [Field k] {S : Type*} [Group S] [Fintype S]
variable {V : Type*} [AddCommGroup V] [Module k V] {θ : Representation k S V}

/-- **Fixed-point lemma.** A `θ`-stable subspace of a finite representation of a `p`-group over a
field of characteristic `p` without nonzero invariants is zero. -/
theorem eq_bot_of_no_invariants (p : ℕ) [Fact p.Prime] [CharP k p] [Finite V] (hS : IsPGroup p S)
    (K : Submodule k V) (hK : ∀ (s : S), ∀ x ∈ K, θ s x ∈ K)
    (h0 : ∀ x ∈ K, (∀ s : S, θ s x = x) → x = 0) : K = ⊥ := by
  by_contra hne
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let act : MulAction S K :=
    { smul := fun s y => ⟨θ s y, hK s y y.2⟩
      one_smul := fun y => Subtype.ext (by
        show θ 1 (y : V) = (y : V)
        rw [map_one, Module.End.one_apply])
      mul_smul := fun a b y => Subtype.ext (by
        show θ (a * b) (y : V) = θ a (θ b (y : V))
        rw [map_mul, Module.End.mul_apply]) }
  have hfix : Nat.card (MulAction.fixedPoints S K) = 1 := by
    refine Nat.card_eq_one_iff_exists.2
      ⟨⟨0, MulAction.mem_fixedPoints.2 fun s => Subtype.ext (by
        show θ s 0 = 0
        exact map_zero _)⟩, fun y => ?_⟩
    have hy : ∀ s : S, θ s ((y.1 : K) : V) = (y.1 : V) := fun s =>
      congrArg Subtype.val (MulAction.mem_fixedPoints.1 y.2 s)
    exact Subtype.ext (Subtype.ext (h0 _ y.1.2 hy))
  have hmod := hS.card_modEq_card_fixedPoints K
  rw [hfix] at hmod
  have hord : addOrderOf (⟨x, hxK⟩ : K) = p := by
    refine addOrderOf_eq_prime ?_ ?_
    · rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul]
    · intro h
      exact hx0 (congrArg Subtype.val h)
  have hdvd : p ∣ Nat.card K := by
    rw [← hord]
    exact addOrderOf_dvd_natCard _
  have h1 : 1 ≡ 0 [MOD p] := hmod.symm.trans (Nat.modEq_zero_iff_dvd.2 hdvd)
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 h1))

end FixedPoint

section FieldCase

/-- `S` acting on `J × S` by left multiplication on the second factor (a free action). -/
@[instance_reducible]
def prodRightAction (J : Type*) (S : Type*) [Group S] : MulAction S (J × S) where
  smul s x := (x.1, s * x.2)
  one_smul x := Prod.ext rfl (one_mul x.2)
  mul_smul a b x := Prod.ext rfl (mul_assoc a b x.2)

end FieldCase

section Relative

end Relative

section Lift

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P]

variable [IsLocalRing R] [Module.Free R P] [Module.Finite R P]

/-- Every endomorphism of `k ⊗ P` lifts to an endomorphism of `P` (`P` free finite). -/
lemma exists_baseChange_eq (F : IsLocalRing.ResidueField R ⊗[R] P →ₗ[IsLocalRing.ResidueField R]
    IsLocalRing.ResidueField R ⊗[R] P) :
    ∃ E : P →ₗ[R] P, E.baseChange (IsLocalRing.ResidueField R) = F := by
  classical
  let b := Module.Free.chooseBasis R P
  let bk := Algebra.TensorProduct.basis (IsLocalRing.ResidueField R) b
  obtain ⟨l, hl⟩ : ∃ l : IsLocalRing.ResidueField R → R,
      ∀ x, IsLocalRing.residue R (l x) = x :=
    ⟨Function.surjInv (IsLocalRing.residue_surjective), fun x => Function.surjInv_eq _ x⟩
  refine ⟨Matrix.toLin b b ((LinearMap.toMatrix bk bk F).map l), ?_⟩
  apply (LinearMap.toMatrix bk bk).injective
  rw [LinearMap.toMatrix_baseChange, LinearMap.toMatrix_toLin]
  ext i j
  simp [hl]

end Lift

section Main

end Main

end RamanujanPetersson.HattoriStallings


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

variable {R : Type} [CommRing R] [IsLocalRing R] {P : Type} [AddCommGroup P] [Module R P]

theorem one_tmul_eq_zero_iff (v : P) :
    (1 : ResidueField R) ⊗ₜ[R] v = 0 ↔ v ∈ maximalIdeal R • (⊤ : Submodule R P) := by
  change (1 : R ⧸ maximalIdeal R) ⊗ₜ[R] v = 0 ↔ _
  rw [← (quotTensorEquivQuotSMul P (maximalIdeal R)).map_eq_zero_iff, quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.mk_eq_zero]

theorem exists_one_tmul (x : ResidueField R ⊗[R] P) : ∃ v : P, (1 : ResidueField R) ⊗ₜ[R] v = x := by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective (p := maximalIdeal R • (⊤ : Submodule R P))
    (quotTensorEquivQuotSMul P (maximalIdeal R) x)
  refine ⟨v, (quotTensorEquivQuotSMul P (maximalIdeal R)).injective ?_⟩
  rw [← hv]
  exact quotTensorEquivQuotSMul_mk_one_tmul _ v

theorem mem_smul_top_iff_of_span {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ}) (v : P) :
    v ∈ maximalIdeal R • (⊤ : Submodule R P) ↔ ∃ z, v = ϖ • z := by
  rw [hϖ, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, -, hz⟩
    exact ⟨z, hz.symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, Submodule.mem_top, rfl⟩

end Mod

section Norm

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] (S : Subgroup Gf) [Fintype S]

/-- Keep the coefficients of `a` on the transversal `{(hS).out}` of `Gf ⧸ S`. -/
def trunc [DecidableEq Gf] (a : MonoidAlgebra Λ Gf) : MonoidAlgebra Λ Gf :=
  ofCoeff (Finsupp.equivFunOnFinite.symm fun x =>
    if (QuotientGroup.mk x : Gf ⧸ S).out = x then a.coeff x else 0)

theorem coeff_sum_mul_single (a : MonoidAlgebra Λ Gf) (h : Gf) :
    (∑ s : S, a * single ((s : Gf)⁻¹) (1 : Λ)).coeff h = ∑ s : S, a.coeff (h * s) := by
  rw [coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_mul_single_apply, inv_inv, mul_one]

/-- `N_S = ∑_{s ∈ S} s⁻¹`. -/
def nS : MonoidAlgebra Λ Gf := ∑ s : S, single ((s : Gf)⁻¹) 1

/-- `{a | a s⁻¹ - a ∈ ϖA for all s ∈ S}`. -/
def normSub (ϖ : Λ) : Submodule Λ (MonoidAlgebra Λ Gf) where
  carrier := {a | ∀ s : S, ∃ z, a * single ((s : Gf)⁻¹) 1 - a = ϖ • z}
  add_mem' {a b} ha hb s := by
    obtain ⟨z, hz⟩ := ha s
    obtain ⟨w, hw⟩ := hb s
    exact ⟨z + w, by rw [add_mul, smul_add, ← hz, ← hw]; abel⟩
  zero_mem' s := ⟨0, by simp⟩
  smul_mem' c {a} ha s := by
    obtain ⟨z, hz⟩ := ha s
    exact ⟨c • z, by rw [smul_mul_assoc, ← smul_sub, hz, smul_comm]⟩

end Norm

section Cocycles

end Cocycles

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

/-- Traces agree along a linear equivalence intertwining two endomorphisms. -/
theorem trace_eq_of_intertwine {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (e : V ≃ₗ[R] W) (f : V →ₗ[R] V) (g : W →ₗ[R] W) (hfg : ∀ v, e (f v) = g (e v)) :
    LinearMap.trace R V f = LinearMap.trace R W g := by
  have hg : g = e.conj f := LinearMap.ext fun w => by
    rw [LinearEquiv.conj_apply_apply, hfg, LinearEquiv.apply_symm_apply]
  rw [hg, LinearMap.trace_conj']

section H

end H

section Model

end Model

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_CdSub =====
section

/-!
# S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)

`Δ ≤ π₁^geo` closed. `E₀' := K_U^Δ ⊇ constFieldU`, `Gal(K_U/E₀') ≅ Δ` (closed: infinite Galois correspondence;
homeomorphism: compact to Hausdorff), and `hypL_of_field` applies to `K_U / E₀'`:
* C1: `isC1_subfield` (a subfield of an algebraic extension containing a C1 field is C1) with Tsen
  (`isC1_constFieldU`), giving `allC1_of_le`;
* Kummer closure: `kumClosure_of_picDiv_of_le` (from `PicDivU`).
Results: `hypL_of_closed`, **`h2_closed_eq_zero`** (`H²(Δ, M) = 0` for finite `lⁿ`-torsion `M` with open kernel),
`inertia_isClosed` (the inertia group `Q.inertia (Pi1 A K)` of a prime of the pro-chart is closed) and
`inertia_inf_isClosed` (so `I_s ∩ π₁^geo` is a closed subgroup of `π₁^geo`).
No local ramification theory is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Tsen RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh Topology

/-- A subfield `S` of an algebraic extension `Ω/F` containing the image of a C1 field `F` is C1. -/
theorem isC1_subfield {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω]
    (hF : IsC1 F) (S : Subfield Ω) (hS : ∀ x : F, algebraMap F Ω x ∈ S) : IsC1 S := by
  letI : Algebra F S := ((algebraMap F Ω).codRestrict S hS).toAlgebra
  let f : S →ₐ[F] Ω := { S.subtype with commutes' := fun _ => rfl }
  haveI : Algebra.IsAlgebraic F S := ⟨fun y => by
    obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) (y : Ω)
    refine ⟨q, hq0, f.toRingHom.injective ?_⟩
    rw [map_zero]
    show f (Polynomial.aeval y q) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact hq⟩
  exact hF.of_algebraic

section Closed

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K] {p : ℕ} [Fact p.Prime] [CharP K p] (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [Algebra.IsAlgebraic (RatFunc Fq) K]

/-- `Δ ≃* Gal(K_U / E₀)` when `Δ` is the fixing subgroup of `E₀`. -/
noncomputable def fixEquiv (E₀ : IntermediateField K (maxUnram A K)) (Δ : Subgroup (Pi1 A K))
    (h : E₀.fixingSubgroup = Δ) : Δ ≃* Gal(maxUnram A K / E₀) :=
  (MulEquiv.subgroupCongr h.symm).trans (fixingSubgroupEquiv E₀)

end Closed

section Inertia

end Inertia

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_Cone_E4SFree =====
section

/-!
# S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication

`rcRep D x` is a representative of the right coset `D x`; `nrmS Λ D = Σ_{d ∈ D} d`.
* `eq_nrmS_mul_of_inv` (F1): `D`-invariants are norms.
* `mem_ker_of_nrmS_mul` (F2): `N_P U = 0` puts `U` in the coinvariant kernel (`P = π(Γ)`).
* `cocycle_conj`: `e(g σ g⁻¹) = g · e(σ)` when `π σ = 1`.
* `exists_cob_of_ker` (F3): a cocycle vanishing on `Δ ∩ ker π` is a coboundary.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

section Free

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] (D : Subgroup Gf)

/-- A representative of the right coset `D x`. -/
def rcRep (x : Gf) : Gf := (Quotient.mk (QuotientGroup.rightRel D) x).out

variable [Fintype D]

variable (Λ) in
/-- The norm element `N_D = Σ_{d ∈ D} d` of `Λ[Gf]`. -/
def nrmS : MonoidAlgebra Λ Gf := ∑ d : D, single (d : Gf) (1 : Λ)

end Free

section Coinv

end Coinv

section Cob

end Cob

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SInd =====
section

/-!
# S4-PD E4S, part 4: sections and induction cocycles

* `secOf π Δ p`: a section of `π` over `π(Δ)` with values in `Δ`.
* `lc_of_cocycle`: a cocycle vanishing on an open neighbourhood of `1` is locally constant.
* `indCoc`: the induction cocycle `g ↦ Σ_p p · χ((sec p)⁻¹ g sec((π g)⁻¹ p))` of a locally constant homomorphism
  `χ : Δ ∩ ker π → Λ`, a locally constant cocycle of `Δ` with values in `Λ[Gf]`.
* `coeff_nrmS`, `sum_single_ind`: norm elements through indicator coefficients.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra

section Sec

variable {Gf : Type} [Group Gf] {G : Type} [Group G] (π : G →* Gf) (Δ : Subgroup G)

open Classical in
/-- A section of `π` over `π(Δ)` with values in `Δ`. -/
def secOf (p : Gf) : G := if h : p ∈ Δ.map π then (Subgroup.mem_map.1 h).choose else 1

/-- `π g` as an element of `π(Δ)`. -/
def gP (g : Δ) : Δ.map π := ⟨π g, Subgroup.mem_map_of_mem π g.2⟩

end Sec

section LC

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Δ : Subgroup G)

omit [IsTopologicalGroup G] in
/-- A cocycle vanishing on an open neighbourhood of `1` is locally constant. -/
theorem lc_of_cocycle [IsTopologicalGroup G] {c : Δ → M} (hc : ∀ g h : Δ, c (g * h) = c g + ρ g (c h))
    {W : Set Δ} (hW : IsOpen W) (h1 : (1 : Δ) ∈ W) (hW0 : ∀ w ∈ W, c w = 0) : IsLocallyConstant c := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(g * ·) '' W, isOpenMap_mul_left g W hW, ⟨1, h1, mul_one g⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  show c (g * w) = c g
  rw [hc, hW0 w hw, map_zero, add_zero]

end LC

section Ind

end Ind

section Norm

end Norm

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

/-- `ℤ/N → ℚ/ℤ`, `j ↦ j / N`. -/
def toQCircle : ZMod N →+ AddCircle (1 : ℚ) :=
  ZMod.lift N ⟨AddMonoidHom.mk' (fun j : ℤ ↦ ((j / N : ℚ) : AddCircle (1 : ℚ))) (by simp [add_div]),
    by simp [div_self (NeZero.ne _)]⟩

end Circ

section Gen

variable {Γ : Type*} [Mul Γ] [TopologicalSpace Γ] {N : ℕ} [NeZero N] {M : Type*} [AddCommGroup M] (hM : ∀ m : M, N • m = 0)

include hM in
theorem nsmul_mod_eq (k : ℕ) (m : M) : (k % N) • m = k • m := by
  conv_rhs => rw [← Nat.mod_add_div k N]
  rw [add_nsmul, mul_nsmul', hM, add_zero]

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

/-- A normalised generator `τ` of `J` with its character `θ` (the shape of `Residue.TauProp`, with the
inertia group `I'` as a parameter). -/
abbrev LocGen {G : Type} [Group G] [TopologicalSpace G] (J I' : Subgroup G) (N : ℕ) (τ : J) : Prop :=
  ∃ θ : J → ZMod N, IsLocallyConstant θ ∧ (∀ σ σ', θ (σ * σ') = θ σ + θ σ') ∧ θ τ = 1 ∧
    (∀ g ∈ I', ∀ σ (hσ : σ ∈ J) (hσ' : g⁻¹ * σ * g ∈ J), θ ⟨g⁻¹ * σ * g, hσ'⟩ = θ ⟨σ, hσ⟩) ∧
    (∀ χ : J → ZMod N, IsLocallyConstant χ → (∀ σ σ', χ (σ * σ') = χ σ + χ σ') → ∀ σ, χ σ = χ τ * θ σ)

variable {G : Type} [Group G] [TopologicalSpace G] {N : ℕ} [NeZero N] {M : Type*} [AddCommGroup M]

/-- A homomorphism to an abelian group is conjugation invariant. -/
theorem hom_conj {H : Type*} [Group H] (χ : H → M) (hχ : ∀ a b, χ (a * b) = χ a + χ b) (h z : H) :
    χ (h * z * h⁻¹) = χ z := by
  have h1 : χ 1 = 0 := by
    have e := hχ 1 1
    rw [mul_one] at e
    simpa using e
  have h2 : χ h + χ h⁻¹ = 0 := by rw [← hχ, mul_inv_cancel, h1]
  rw [hχ, hχ, add_right_comm, h2, zero_add]

end Gen

section Loc

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem nsmul_alg {N : ℕ} (hN : (N : Λ) = 0) (a : MonoidAlgebra Λ Gf) : N • a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul Λ, hN, zero_smul]

variable (Λ) in
/-- `ℤ/N → Λ` for `N = 0` in `Λ`. -/
def zlift (N : ℕ) (hN : (N : Λ) = 0) : ZMod N →+ Λ :=
  ZMod.lift N ⟨Int.castAddHom Λ, by simp [hN]⟩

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

/-- `a ↦ (m ↦ ⟦a · m⟧)` on `Λ[Gf]`. -/
def gB0 : MonoidAlgebra Λ Gf →ₗ[Λ] M →ₗ[Λ] Coinvariants ((τ.comp π).comp Γ.subtype) :=
  (τ.asAlgebraHom.toLinearMap : MonoidAlgebra Λ Gf →ₗ[Λ] M →ₗ[Λ] M).compr₂
    (Coinvariants.mk ((τ.comp π).comp Γ.subtype))

end CoinvG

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

variable {k G : Type} [CommRing k] [Group G] {V W M : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M] {σ : Representation k G V} {ρ : Representation k G W} (f : IntertwiningMap σ ρ)

theorem range_le_comap_of_intertwining (g : G) :
    LinearMap.range f.toLinearMap ≤ (LinearMap.range f.toLinearMap).comap (ρ g) := by
  intro x hx
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hx
  exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨σ g v, LinearMap.congr_fun (f.isIntertwining' g) v⟩)

end RExact

section Top

end Top

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SFrob =====
section

/-!
# S4-PD E4frob (generic): the Frobenius on the top term of the cone

For `ψ` with boundary data `(t, h)` (`BdryCompat`), bijective `t`, conjugate decomposition images `hD` and the twist
`hTW : e(φ_s⁻¹ σ_s φ_s) = c • e(σ_{t s})` (`φ_s = ψ h_s`), the residue carries the cone Frobenius `frob2` to
`c • (π ψ) ·` (`resL_frob2`), so `cokResEquiv` carries it to `c • lftΓ ψ` (`cokResEquiv_frob`).
* `single_mul_nrmS`: `x · N_{D'} = N_D · x` for `D = x D' x⁻¹`; `map_conj_mem`: `π ψ` normalises `π(Γ)`.
* `lftΓ ψ : A_Γ → A_Γ`, `[a] ↦ [π(ψ) a]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

section Nrm

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf]

/-- `π ψ` normalises `π(Γ)` for normal `Γ`. -/
theorem map_conj_mem {G : Type} [Group G] (π : G →* Gf) (Γ : Subgroup G) [hΓ : Γ.Normal] (ψ : G) (d : Gf) :
    d ∈ Γ.map π ↔ π ψ * d * (π ψ)⁻¹ ∈ Γ.map π := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨ψ * g * ψ⁻¹, hΓ.conj_mem g hg ψ, by simp only [map_mul, map_inv]⟩
  · rintro ⟨g, hg, hgd⟩
    refine ⟨ψ⁻¹ * g * ψ, by simpa using hΓ.conj_mem g hg ψ⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, hgd]
    group

end Nrm

section Lft

end Lft

section Frob

namespace ResHyp

end ResHyp

end Frob

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Unr =====
section

/-!
# Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)

If `G ∈ A[X]` is monic and every root `y ∈ K̄` of `G` satisfies `y · G'(y) = u` for one unit `u` of `A`, then
the field generated over `K` by the roots of `G` is unramified over `A` (`udField_mem_unramSet`), so every root
lies in `K_U` (`mem_maxUnram_of_ud`). Proof: two distinct roots `a ≠ b` of `G` in the integral closure `S`
give `G = (X - a)(X - b) G₂` over `S`, so `a · G'(a) = (a - b) · a · G₂(a)` and `a - b` is a unit of `S`;
an inertia element moving `a` would put `a - σ a` in a prime.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace TameInertia

noncomputable section

section Unr

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- The field generated over `K` by the roots of `G ∈ A[X]` in `K̄`. -/
abbrev udField (G : A[X]) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K ((G.map (algebraMap A K)).rootSet (AlgebraicClosure K))

end Unr

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Newton =====
section

/-!
# Tame inertia, part Newton: the Abhyankar trinomial has exactly one small root (S4-PD item (2), T6)

For a valuation `v : L → ℤᵐ⁰` and `F` with `1 < v F` (a pole), every root `w` of `X^(p+1) - F X + 1` has
`log v w = -log v F` (small root) or `p · log v w = log v F` (big root) (`trin_val_cases`, three-term
ultrametric). If the trinomial splits, the product of the roots is `±1`, so the logs sum to `0` and exactly one
root is small (`trin_existsUnique_small`).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace TameInertia

noncomputable section

section Trin

variable {L : Type*} [Field L]

/-- The Abhyankar trinomial `X^(p+1) - F X + 1`. -/
def trin (p : ℕ) (F : L) : L[X] := X ^ (p + 1) - C F * X + 1

theorem trin_isRoot_iff (p : ℕ) (F w : L) : (trin p F).IsRoot w ↔ w ^ (p + 1) - F * w + 1 = 0 := by
  simp [trin, IsRoot.def]

theorem trin_eq (p : ℕ) (F : L) : trin p F = X ^ (p + 1) + (C (-F) * X + C 1) := by
  rw [trin, C_neg, C_1]
  ring

theorem trin_degree_lt {p : ℕ} (hp : 0 < p) (F : L) :
    degree (C (-F) * X + C 1 : L[X]) < ((p + 1 : ℕ) : WithBot ℕ) :=
  degree_linear_le.trans_lt (by exact_mod_cast (by omega : 1 < p + 1))

theorem trin_coeff_zero (p : ℕ) (F : L) : (trin p F).coeff 0 = 1 := by
  simp [trin]

/-- The three-term ultrametric case split for a root `w` of the trinomial. -/
theorem trin_val_cases (v : Valuation L (WithZero (Multiplicative ℤ))) {p : ℕ} {F w : L}
    (hw : w ^ (p + 1) - F * w + 1 = 0) {a c : ℤ} (ha : v w = WithZero.exp a) (hc : v F = WithZero.exp c)
    (hc0 : 0 < c) : a = -c ∨ (p : ℤ) * a = c := by
  have he : v (w ^ (p + 1) + 1) = WithZero.exp (c + a) := by
    rw [show w ^ (p + 1) + 1 = F * w by linear_combination hw, map_mul, hc, ha, ← WithZero.exp_add]
  have hp1 : v (w ^ (p + 1)) = WithZero.exp ((p + 1 : ℕ) • a) := by
    rw [map_pow, ha, ← WithZero.exp_nsmul]
  have h1 : v (1 : L) = WithZero.exp 0 := by rw [map_one, WithZero.exp_zero]
  rcases lt_trichotomy a 0 with h | h | h
  · left
    have hlt : v (w ^ (p + 1)) < v 1 := by
      rw [hp1, h1, WithZero.exp_lt_exp, nsmul_eq_mul]
      push_cast
      nlinarith
    rw [Valuation.map_add_eq_of_lt_right v hlt, h1] at he
    have := WithZero.exp_injective he
    omega
  · exfalso
    subst h
    have hle := Valuation.map_add v (w ^ (p + 1)) 1
    rw [he, hp1, h1, smul_zero, max_self, WithZero.exp_le_exp] at hle
    omega
  · right
    have hlt : v (1 : L) < v (w ^ (p + 1)) := by
      rw [hp1, h1, WithZero.exp_lt_exp, nsmul_eq_mul]
      push_cast
      nlinarith
    rw [Valuation.map_add_eq_of_lt_left v hlt, hp1] at he
    have := WithZero.exp_injective he
    rw [nsmul_eq_mul] at this
    push_cast at this
    linarith

/-- Counting identity: `p · Σ ℓ = c · #s - (p + 1) c · #{ℓ < 0}` when every `ℓ x` is `-c` or `c / p`. -/
theorem count_small {X : Type*} (s : Multiset X) (ℓ : X → ℤ) {c : ℤ} (hc : 0 < c) (p : ℕ)
    (h : ∀ x ∈ s, ℓ x = -c ∨ (p : ℤ) * ℓ x = c) :
    (p : ℤ) * (s.map ℓ).sum = c * Multiset.card s - (p + 1) * c * Multiset.countP (fun x => ℓ x < 0) s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have ih' := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    rcases h x (Multiset.mem_cons_self x s) with hx | hx
    · have hlt : ℓ x < 0 := by omega
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.countP_cons, hlt,
        if_true]
      push_cast
      linear_combination ih' + (p : ℤ) * hx
    · have hpos : ¬ ℓ x < 0 := by
        intro hneg
        have : (p : ℤ) * ℓ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) hneg.le
        omega
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.countP_cons, hpos,
        if_false, add_zero]
      push_cast
      linear_combination ih' + hx

theorem val_prod_eq_exp (v : Valuation L (WithZero (Multiplicative ℤ))) (s : Multiset L)
    (hs : ∀ x ∈ s, x ≠ 0) : v s.prod = WithZero.exp ((s.map fun x => WithZero.log (v x)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, map_mul, ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy)),
      Multiset.map_cons, Multiset.sum_cons, WithZero.exp_add,
      WithZero.exp_log ((Valuation.ne_zero_iff v).2 (hs x (Multiset.mem_cons_self x s)))]

end Trin

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Up =====
section

/-!
# Tame inertia, part Up: the upper bound `#Hom(I, ℤ/N) ≤ N` (S4-PD item (2), T2 + T3)

* `exists_pow_mul_of_dvd` (T2): in a Dedekind domain, `N ∣ v(x)` gives `x · s = c^N · b` with `b, s ∉ v`.
* `fixed_of_mem_adjoin`: elements of `K_U` lying in the field generated by `Γ`-fixed elements are `Γ`-fixed.
* `exists_ne_eq_of_family` (T3, pigeonhole): among `N + 1` locally constant characters `I → ℤ/N` of the inertia
  group of a nonzero prime of the pro-chart, two coincide (Kummer theory + the `v`-adic valuation mod `N` of the
  radicands at the prime under `Q` + the local Kummer lemma `fix_of_inertia_local`).
* `exists_eq_mul_of_surj`: if one character `θ` is onto, every character is a multiple of `θ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

section Val

variable {B F : Type*} [CommRing B] [IsDedekindDomain B] [Field F] [Algebra B F] [IsFractionRing B F]

/-- T2: `N ∣ log v(x)` ⇒ `x · s = c^N · b` with `b, s ∉ v`. -/
theorem exists_pow_mul_of_dvd (v : HeightOneSpectrum B) {N : ℕ} {x : F} (hx : x ≠ 0)
    (hN : (N : ℤ) ∣ WithZero.log (v.valuation F x)) :
    ∃ (c : F) (b s : B), c ≠ 0 ∧ b ∉ v.asIdeal ∧ s ∉ v.asIdeal ∧
      x * algebraMap B F s = c ^ N * algebraMap B F b := by
  obtain ⟨k, hk⟩ := hN
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hvx : v.valuation F x = WithZero.exp ((N : ℤ) * k) := by
    rw [← hk, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]
  obtain ⟨u, hu⟩ : ∃ u : F, u = x * π ^ ((N : ℤ) * k) := ⟨_, rfl⟩
  have hvu : v.valuation F u = 1 := by
    rw [hu, map_mul, map_zpow₀, hvx, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_add, WithZero.exp_eq_one]
    simp
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer u hvu.le
  have hn : n ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := F), ← hnd, map_mul, hvu, one_mul]
    exact (v.valuation_eq_one_iff_notMem (K := F)).2 d.2
  refine ⟨π ^ (-k), n, d, zpow_ne_zero _ hπ0, hn, d.2, ?_⟩
  rw [← hnd, hu]
  have hpow : (π ^ (-k)) ^ N * π ^ ((N : ℤ) * k) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hπ0]
    rw [show -k * (N : ℤ) + (N : ℤ) * k = 0 by ring, zpow_zero]
  calc x * algebraMap B F d = ((π ^ (-k)) ^ N * π ^ ((N : ℤ) * k)) * (x * algebraMap B F d) := by
        rw [hpow, one_mul]
    _ = (π ^ (-k)) ^ N * (x * π ^ ((N : ℤ) * k) * algebraMap B F d) := by ring

end Val

section Up

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- Elements of `K_U` in the field generated by `Γ`-fixed elements are `Γ`-fixed. -/
theorem fixed_of_mem_adjoin {Γ : Subgroup (Pi1 A K)} {s : Set (AlgebraicClosure K)}
    (hs : ∀ y ∈ s, ∃ x : maxUnram A K, (x : AlgebraicClosure K) = y ∧ ∀ σ ∈ Γ, σ x = x)
    {x : maxUnram A K} (hx : (x : AlgebraicClosure K) ∈ IntermediateField.adjoin K s)
    (σ : Pi1 A K) (hσ : σ ∈ Γ) : σ x = x := by
  have hle : IntermediateField.adjoin K s ≤ (IntermediateField.fixedField Γ).map (maxUnram A K).val := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨x', rfl, hx'⟩ := hs y hy
    rw [IntermediateField.coe_map]
    exact ⟨x', (IntermediateField.mem_fixedField_iff _ _).2 hx', rfl⟩
  have h := hle hx
  rw [← SetLike.mem_coe, IntermediateField.coe_map] at h
  obtain ⟨y, hy, hyx⟩ := h
  have hyx' : y = x := Subtype.ext hyx
  subst hyx'
  exact (IntermediateField.mem_fixedField_iff _ _).1 hy σ hσ

end Up

section Cyc

variable {G : Type} [Group G] [TopologicalSpace G] {N : ℕ} [NeZero N]

/-- If the pigeonhole bound holds for `G` and `θ : G → ℤ/N` is an onto locally constant character, every locally
constant character is a multiple of `θ`. -/
theorem exists_eq_mul_of_surj
    (hpig : ∀ χ : Fin (N + 1) → G → ZMod N, (∀ i, IsLocallyConstant (χ i)) →
      (∀ i σ τ, χ i (σ * τ) = χ i σ + χ i τ) → ∃ i j, i ≠ j ∧ χ i = χ j)
    {θ : G → ZMod N} (hθc : IsLocallyConstant θ) (hθ : ∀ σ τ, θ (σ * τ) = θ σ + θ τ) {σ₀ : G} (hσ₀ : θ σ₀ = 1)
    {χ : G → ZMod N} (hχc : IsLocallyConstant χ) (hχ : ∀ σ τ, χ (σ * τ) = χ σ + χ τ) :
    ∃ k : ZMod N, ∀ σ, χ σ = k * θ σ := by
  classical
  let f : Fin (N + 1) → G → ZMod N := fun i => if (i : ℕ) = N then χ else fun σ => ((i : ℕ) : ZMod N) * θ σ
  have hfc : ∀ i, IsLocallyConstant (f i) := by
    intro i
    by_cases h : (i : ℕ) = N
    · simp only [f, h, if_true]; exact hχc
    · simp only [f, h, if_false]; exact hθc.comp (fun x => ((i : ℕ) : ZMod N) * x)
  have hf : ∀ i σ τ, f i (σ * τ) = f i σ + f i τ := by
    intro i σ τ
    by_cases h : (i : ℕ) = N
    · simp only [f, h, if_true]; exact hχ σ τ
    · simp only [f, h, if_false]; rw [hθ, mul_add]
  obtain ⟨i, j, hij, hfij⟩ := hpig f hfc hf
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  have hilt := i.isLt
  have hjlt := j.isLt
  by_cases hi : (i : ℕ) = N
  · have hj : (j : ℕ) ≠ N := fun h => hne (hi.trans h.symm)
    refine ⟨((j : ℕ) : ZMod N), fun σ => ?_⟩
    have := congrFun hfij σ
    simp only [f, hi, hj, if_true, if_false] at this
    exact this
  · by_cases hj : (j : ℕ) = N
    · refine ⟨((i : ℕ) : ZMod N), fun σ => ?_⟩
      have := congrFun hfij σ
      simp only [f, hi, hj, if_true, if_false] at this
      exact this.symm
    · exfalso
      have := congrFun hfij σ₀
      simp only [f, hi, hj, if_false, hσ₀, mul_one] at this
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact hne this

end Cyc

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Fix =====
section

/-!
# Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)

* `abhy p N f = X^(N(p+1)) - f X^N + 1 ∈ A[X]`; in characteristic `p`, `z · G'(z) = -N` at every root
  (`abhy_ud`), so every root lies in `K_U` when `N` is a unit of `A` (`mem_maxUnram_abhy`).
* `valuation_smul_lt_one`: an inertia element preserves `v_P(w) < 1`.
* `fix_small_root`: an inertia element fixes the unique root `w` with `v_P(w) < 1` of a split trinomial
  `X^(p+1) - F X + 1` with `1 < v_P(F)` and `F` fixed (Newton uniqueness, `trin_existsUnique_small`).
* `one_lt_valuation_level`: a pole of `a ∈ K` at `x = Q ∩ R0` is a pole at the prime `Q ∩ B_L` of every level.
* `fix_of_inertia_small`: pro-chart inertia elements fix the small root at a finite Galois level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

section Abhy

variable {A : Type} [CommRing A]

/-- The Abhyankar polynomial `X^(N(p+1)) - f X^N + 1`. -/
def abhy (p N : ℕ) (f : A) : A[X] := X ^ (N * (p + 1)) - C f * X ^ N + 1

end Abhy

section Gen

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
  {G : Type*} [Group G] [MulSemiringAction G B] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : B), σ • algebraMap B L s = algebraMap B L (σ • s))

include hc in
/-- Inertia elements preserve `v_P(w) < 1`. -/
theorem valuation_smul_lt_one (P : HeightOneSpectrum B) {σ : G} (hσ : σ ∈ P.asIdeal.inertia G) {w : L}
    (hw : P.valuation L w < 1) : P.valuation L (σ • w) < 1 := by
  obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer w hw.le
  have hd1 : P.valuation L (algebraMap B L d) = 1 := (P.valuation_eq_one_iff_notMem (K := L)).2 d.2
  have hn : n ∈ P.asIdeal := by
    refine (P.valuation_lt_one_iff_mem (K := L) n).1 ?_
    show P.valuation L (algebraMap B L n) < 1
    rw [← hnd, map_mul, hd1, mul_one]
    exact hw
  have hσn : σ • n ∈ P.asIdeal := by
    have h := P.asIdeal.add_mem (AddSubgroup.mem_inertia.1 hσ n) hn
    rwa [sub_add_cancel] at h
  have hσd : σ • (d : B) ∉ P.asIdeal := fun h => d.2 (by
    have h' := P.asIdeal.sub_mem h (AddSubgroup.mem_inertia.1 hσ (d : B))
    rwa [sub_sub_cancel] at h')
  have hmul : σ • w * algebraMap B L (σ • (d : B)) = algebraMap B L (σ • n) := by
    rw [← hc, ← hc, ← smul_mul', hnd]
  have h1 : P.valuation L (algebraMap B L (σ • (d : B))) = 1 :=
    (P.valuation_eq_one_iff_notMem (K := L)).2 hσd
  have h2 : P.valuation L (algebraMap B L (σ • n)) < 1 := (P.valuation_lt_one_iff_mem (K := L) _).2 hσn
  rw [← hmul, map_mul, h1, mul_one] at h2
  exact h2

end Gen

section Level

end Level

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_Herb =====
section

/-!
# S4-Swan (K2), part 1: ramification functions, lower and upper numbering, the Herbrand function

A *ramification function* on a group `G` (the inertia group of a totally ramified finite Galois extension of
discretely valued fields, so `G = G_0`) is `i : G → ℕ∞` with `i σ = ⊤ ↔ σ = 1`, `1 ≤ i σ`, the ultrametric
inequality `min (i σ) (i τ) ≤ i (σ τ)`, and invariance under inversion and conjugation (Serre, *Local Fields*
IV §1: `i_G(σ) = v_L(σ x - x)` for a generator `x` of the valuation ring).

* lower numbering `G_u = {σ | u + 1 ≤ i σ}` (`lower`), normal subgroups, `G_0 = G`;
* the Herbrand function, defined by Serre's sum formula (IV §3)
  `φ(m) = (1/|G|) ∑_σ min (i σ, m + 1) - 1` on `ℕ`; `φ(m+1) = φ(m) + |G_{m+1}|/|G|`, strictly monotone, unbounded;
* upper numbering `G^v = G_{ψ(v)}` with `ψ(v) = min {m | v ≤ φ m}` (`upper`), and
  `σ ∈ G^v ↔ v ≤ φ(i σ - 1)` for `σ ≠ 1` (`mem_upper`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

/-- A ramification function on a group (the totally ramified case `G = G_0`). -/
structure RamFn (G : Type*) [Group G] where
  /-- `i σ = v_L(σ π - π)`. -/
  i : G → ℕ∞
  i_eq_top : ∀ σ, i σ = ⊤ ↔ σ = 1
  one_le : ∀ σ, 1 ≤ i σ
  le_mul : ∀ σ τ, min (i σ) (i τ) ≤ i (σ * τ)
  i_inv : ∀ σ, i σ⁻¹ = i σ
  i_conj : ∀ σ τ, i (τ * σ * τ⁻¹) = i σ

namespace RamFn

variable {G : Type*} [Group G] (R : RamFn G)

theorem i_one : R.i 1 = ⊤ := (R.i_eq_top 1).2 rfl

theorem i_ne_top {σ : G} (h : σ ≠ 1) : R.i σ ≠ ⊤ := fun h' => h ((R.i_eq_top σ).1 h')

theorem exists_i_eq {σ : G} (h : σ ≠ 1) : ∃ n : ℕ, 1 ≤ n ∧ R.i σ = n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (R.i_ne_top h)
  refine ⟨n, ?_, hn.symm⟩
  have h1 := R.one_le σ
  rw [← hn] at h1
  exact_mod_cast h1

/-- Ultrametric equality: `i (σ τ) = i τ` when `i τ < i σ`. -/
theorem i_mul_of_lt {σ τ : G} (h : R.i τ < R.i σ) : R.i (σ * τ) = R.i τ := by
  apply le_antisymm
  · have h1 := R.le_mul σ⁻¹ (σ * τ)
    rw [R.i_inv, inv_mul_cancel_left] at h1
    by_contra hc
    exact absurd h1 (not_le.2 (lt_min h (not_le.1 hc)))
  · calc R.i τ = min (R.i σ) (R.i τ) := (min_eq_right h.le).symm
      _ ≤ _ := R.le_mul σ τ

/-- If `σ` has maximal `i` on `σ τ`, then `i (σ τ) = min (i τ) (i σ)` (Serre IV §3, proof of Lemma 5). -/
theorem i_mul_eq_min {σ τ : G} (hmax : R.i (σ * τ) ≤ R.i σ) :
    R.i (σ * τ) = min (R.i τ) (R.i σ) := by
  rcases lt_or_ge (R.i τ) (R.i σ) with h | h
  · rw [R.i_mul_of_lt h, min_eq_left h.le]
  · rw [min_eq_right h]
    exact le_antisymm hmax (le_trans (le_min le_rfl h) (R.le_mul σ τ))

/-- Lower numbering ramification groups `G_u = {σ | u + 1 ≤ i σ}`. -/
def lower (u : ℕ) : Subgroup G where
  carrier := {σ | ((u + 1 : ℕ) : ℕ∞) ≤ R.i σ}
  one_mem' := by
    show ((u + 1 : ℕ) : ℕ∞) ≤ R.i 1
    rw [R.i_one]; exact le_top
  mul_mem' := fun {a b} ha hb => le_trans (le_min ha hb) (R.le_mul a b)
  inv_mem' := fun {a} ha => by
    show ((u + 1 : ℕ) : ℕ∞) ≤ R.i a⁻¹
    rw [R.i_inv]; exact ha

theorem mem_lower {u : ℕ} {σ : G} : σ ∈ R.lower u ↔ ((u + 1 : ℕ) : ℕ∞) ≤ R.i σ := Iff.rfl

instance lower_normal (u : ℕ) : (R.lower u).Normal where
  conj_mem := fun σ hσ τ => by
    show ((u + 1 : ℕ) : ℕ∞) ≤ R.i (τ * σ * τ⁻¹)
    rw [R.i_conj]; exact hσ

theorem lower_antitone : Antitone R.lower := fun u v h σ hσ => by
  show ((u + 1 : ℕ) : ℕ∞) ≤ R.i σ
  exact le_trans (Nat.cast_le.2 (Nat.succ_le_succ h)) hσ

/-- The lower index `j σ = i σ - 1` (`σ ∈ G_u ↔ u ≤ j σ` for `σ ≠ 1`). -/
def jdx (σ : G) : ℕ := (R.i σ).toNat - 1

theorem mem_lower_iff {σ : G} (h : σ ≠ 1) (u : ℕ) : σ ∈ R.lower u ↔ u ≤ R.jdx σ := by
  obtain ⟨n, hn1, hn⟩ := R.exists_i_eq h
  rw [mem_lower, jdx, hn, ENat.toNat_coe, Nat.cast_le]
  omega

/-- The restriction of a ramification function to a subgroup. -/
def restrict (H : Subgroup G) : RamFn H where
  i := fun τ => R.i τ
  i_eq_top := fun τ => by
    rw [R.i_eq_top]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  one_le := fun τ => R.one_le τ
  le_mul := fun σ τ => R.le_mul σ τ
  i_inv := fun τ => R.i_inv τ
  i_conj := fun σ τ => R.i_conj σ τ

theorem restrict_i (H : Subgroup G) (τ : H) : (R.restrict H).i τ = R.i τ := rfl

/-! ## The Herbrand function -/

variable [Fintype G]

/-- `w σ m = min (i σ) (m + 1)` as a natural number. -/
def w (σ : G) (m : ℕ) : ℕ := (min (R.i σ) ((m + 1 : ℕ) : ℕ∞)).toNat

theorem w_one (m : ℕ) : R.w 1 m = m + 1 := by
  rw [w, R.i_one, min_eq_right le_top, ENat.toNat_coe]

theorem w_of_eq {σ : G} {n : ℕ} (h : R.i σ = n) (m : ℕ) : R.w σ m = min n (m + 1) := by
  rw [w, h]
  rcases le_total n (m + 1) with hh | hh
  · rw [min_eq_left (Nat.cast_le.2 hh), min_eq_left hh, ENat.toNat_coe]
  · rw [min_eq_right (Nat.cast_le.2 hh), min_eq_right hh, ENat.toNat_coe]

theorem w_zero (σ : G) : R.w σ 0 = 1 := by
  by_cases h : σ = 1
  · rw [h, R.w_one]
  · obtain ⟨n, hn1, hn⟩ := R.exists_i_eq h
    rw [R.w_of_eq hn]; omega

theorem w_succ_of_mem {σ : G} {m : ℕ} (h : σ ∈ R.lower (m + 1)) : R.w σ (m + 1) = R.w σ m + 1 := by
  by_cases h1 : σ = 1
  · rw [h1, R.w_one, R.w_one]
  · obtain ⟨n, hn1, hn⟩ := R.exists_i_eq h1
    rw [mem_lower, hn, Nat.cast_le] at h
    rw [R.w_of_eq hn, R.w_of_eq hn]; omega

theorem w_succ_of_not_mem {σ : G} {m : ℕ} (h : σ ∉ R.lower (m + 1)) : R.w σ (m + 1) = R.w σ m := by
  by_cases h1 : σ = 1
  · exact absurd (h1 ▸ (R.lower (m + 1)).one_mem) h
  · obtain ⟨n, hn1, hn⟩ := R.exists_i_eq h1
    rw [mem_lower, hn, Nat.cast_le] at h
    rw [R.w_of_eq hn, R.w_of_eq hn]; omega

/-- The Herbrand function `φ(m) = (1/|G|) ∑_σ min (i σ, m + 1) - 1` (Serre IV §3). -/
def phi (m : ℕ) : ℚ := (∑ σ : G, (R.w σ m : ℚ)) / Nat.card G - 1

theorem cardG_pos : (0 : ℚ) < Nat.card G := by exact_mod_cast Nat.card_pos

theorem phi_zero : R.phi 0 = 0 := by
  have h : (∑ σ : G, (R.w σ 0 : ℚ)) = Nat.card G := by
    simp [R.w_zero, Nat.card_eq_fintype_card]
  rw [phi, h, div_self ((cardG_pos (G := G))).ne', sub_self]

theorem phi_succ (m : ℕ) : R.phi (m + 1) = R.phi m + Nat.card (R.lower (m + 1)) / Nat.card G := by
  classical
  have h : (∑ σ : G, (R.w σ (m + 1) : ℚ)) =
      (∑ σ : G, (R.w σ m : ℚ)) + ∑ σ : G, (if σ ∈ R.lower (m + 1) then (1 : ℚ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ ∈ R.lower (m + 1)
    · rw [R.w_succ_of_mem hσ, if_pos hσ]; push_cast; ring
    · rw [R.w_succ_of_not_mem hσ, if_neg hσ, add_zero]
  have hc : (∑ σ : G, (if σ ∈ R.lower (m + 1) then (1 : ℚ) else 0)) = Nat.card (R.lower (m + 1)) := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [phi, phi, h, hc, add_div]; ring

theorem phi_lt_succ (m : ℕ) : R.phi m < R.phi (m + 1) := by
  rw [R.phi_succ]
  have : (0 : ℚ) < Nat.card (R.lower (m + 1)) := by exact_mod_cast Nat.card_pos
  linarith [div_pos this (cardG_pos (G := G))]

theorem phi_strictMono : StrictMono R.phi := strictMono_nat_of_lt_succ R.phi_lt_succ

theorem phi_le_iff {a b : ℕ} : R.phi a ≤ R.phi b ↔ a ≤ b := R.phi_strictMono.le_iff_le

theorem phi_ge (m : ℕ) : (m : ℚ) / Nat.card G ≤ R.phi m := by
  induction m with
  | zero => rw [R.phi_zero]; simp
  | succ m ih =>
    rw [R.phi_succ]
    have h1 : (1 : ℚ) ≤ Nat.card (R.lower (m + 1)) := by exact_mod_cast Nat.card_pos
    have h2 : (1 : ℚ) / Nat.card G ≤ Nat.card (R.lower (m + 1)) / Nat.card G :=
      div_le_div_of_nonneg_right h1 (cardG_pos (G := G)).le
    have h3 : ((m + 1 : ℕ) : ℚ) / Nat.card G = (m : ℚ) / Nat.card G + 1 / Nat.card G := by
      push_cast; ring
    linarith

theorem exists_le_phi (v : ℚ) : ∃ m : ℕ, v ≤ R.phi m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (v * Nat.card G)
  refine ⟨m, le_trans ?_ (R.phi_ge m)⟩
  rw [le_div_iff₀ (cardG_pos (G := G))]; exact hm.le

/-! ## Upper numbering -/

/-- `ψ(v) = min {m | v ≤ φ m}`. -/
def upperIdx (v : ℚ) : ℕ := Nat.find (R.exists_le_phi v)

/-- Upper numbering ramification groups `G^v = G_{ψ(v)}`. -/
def upper (v : ℚ) : Subgroup G := R.lower (R.upperIdx v)

instance upper_normal (v : ℚ) : (R.upper v).Normal := R.lower_normal _

theorem upperIdx_le_iff (v : ℚ) (n : ℕ) : R.upperIdx v ≤ n ↔ v ≤ R.phi n := by
  rw [upperIdx, Nat.find_le_iff]
  constructor
  · rintro ⟨m, hm, hv⟩; exact le_trans hv (R.phi_le_iff.2 hm)
  · intro h; exact ⟨n, le_rfl, h⟩

/-- `σ ∈ G^v ↔ v ≤ φ(i σ - 1)` for `σ ≠ 1`. -/
theorem mem_upper {σ : G} (h : σ ≠ 1) (v : ℚ) : σ ∈ R.upper v ↔ v ≤ R.phi (R.jdx σ) := by
  rw [upper, R.mem_lower_iff h, R.upperIdx_le_iff]

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_Loc =====
section

/-!
# S4-Swan (K2), part 6: local totally ramified data give a ramification function

`LocData G L`: a finite group `G` acting faithfully on a field `L`, a `G`-invariant discrete valuation
`v : L → ℤ ∪ {⊤}` with a uniformizer `ϖ` (`v ϖ = 1`), and the residue condition `res`: every integral `x` is
congruent mod `𝔭` to a `G`-invariant element (residue field of `L^G` = residue field of `L`, `G` acts trivially on it).
No completeness and no monogenicity are assumed: `res` gives the successive approximation that replaces
`B = A[ϖ]` (Serre, Local Fields IV §1). Then (`lb`) `v(σ ϖ_H - ϖ_H) ≤ v(σ x - x)` for every integral `H`-invariant
`x` and every element `ϖ_H` of `L^H` of minimal valuation, so `i(σ) = v(σ ϖ - ϖ)` is independent of `ϖ` and
defines a `RamFn G` (`LocData.ramFn`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

/-- `ℤ ∪ {⊤} → ℕ∞`, truncating negatives. -/
def toENat (w : WithTop ℤ) : ℕ∞ := WithTop.map Int.toNat w

theorem toENat_top : toENat ⊤ = ⊤ := rfl

theorem toENat_coe (m : ℤ) : toENat (m : WithTop ℤ) = (m.toNat : ℕ∞) := rfl

theorem toENat_eq_top_iff (w : WithTop ℤ) : toENat w = ⊤ ↔ w = ⊤ := WithTop.map_eq_top_iff

theorem toENat_mono : Monotone toENat := by
  intro a b h
  induction b with
  | top => rw [toENat_top]; exact le_top
  | coe b =>
    induction a with
    | top => exact absurd h (by simp)
    | coe a =>
      rw [toENat_coe, toENat_coe]
      exact_mod_cast Int.toNat_le_toNat (WithTop.coe_le_coe.1 h)

theorem eq_top_of_forall_nat_le {w : WithTop ℤ} (h : ∀ n : ℕ, (n : WithTop ℤ) ≤ w) : w = ⊤ := by
  induction w with
  | top => rfl
  | coe m =>
    exfalso
    have := h (m.toNat + 1)
    rw [← WithTop.coe_natCast, WithTop.coe_le_coe] at this
    omega

variable (G L : Type*) [Group G] [Field L] [MulSemiringAction G L]

/-- Local totally ramified data (see the module docstring). -/
structure LocData where
  v : AddValuation L (WithTop ℤ)
  v_smul : ∀ (σ : G) (x : L), v (σ • x) = v x
  faithful : ∀ σ : G, (∀ x : L, σ • x = x) → σ = 1
  ϖ : L
  v_ϖ : v ϖ = 1
  res : ∀ x : L, 0 ≤ v x → ∃ a : L, (∀ σ : G, σ • a = a) ∧ 1 ≤ v (x - a)

namespace LocData

variable {G L} (D : LocData G L)

theorem v_sub_smul_nonneg (σ : G) {x : L} (hx : 0 ≤ D.v x) : 0 ≤ D.v (σ • x - x) :=
  D.v.map_le_sub (by rw [D.v_smul]; exact hx) hx

/-- Successive approximation through `res`, the key estimate: for `ϖH ∈ L^H` with `v ϖH = e` and `res` at
level `e` on `L^H`, `v(σ ϖH - ϖH) ≤ v(σ x - x)` for integral `x ∈ L^H`. -/
theorem lb (H : Subgroup G) (e : ℕ) (he : 1 ≤ e) {ϖH : L} (hfix : ∀ h ∈ H, h • ϖH = ϖH)
    (hv : D.v ϖH = e)
    (resH : ∀ x : L, (∀ h ∈ H, h • x = x) → 0 ≤ D.v x →
      ∃ a : L, (∀ σ : G, σ • a = a) ∧ (e : WithTop ℤ) ≤ D.v (x - a))
    (σ : G) {x : L} (hxH : ∀ h ∈ H, h • x = x) (hx : 0 ≤ D.v x) :
    D.v (σ • ϖH - ϖH) ≤ D.v (σ • x - x) := by
  set V := D.v (σ • ϖH - ϖH)
  have hne : ϖH ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hv
    exact WithTop.top_ne_coe hv
  have hϖ0 : 0 ≤ D.v ϖH := by rw [hv]; exact_mod_cast Nat.zero_le e
  have hV0 : 0 ≤ V := D.v_sub_smul_nonneg σ hϖ0
  have step : ∀ n : ℕ, ∀ x : L, (∀ h ∈ H, h • x = x) → 0 ≤ D.v x →
      min V (n : WithTop ℤ) ≤ D.v (σ • x - x) := by
    intro n
    induction n with
    | zero =>
      intro x _ hx
      exact (min_le_right _ _).trans (by exact_mod_cast D.v_sub_smul_nonneg σ hx)
    | succ n ih =>
      intro x hxH hx
      obtain ⟨a, ha, hva⟩ := resH x hxH hx
      set y := (x - a) * ϖH⁻¹ with hy
      have hxy : x = a + ϖH * y := by rw [hy]; field_simp; ring
      have hyH : ∀ h ∈ H, h • y = y := fun h hh => by
        rw [hy, smul_mul', smul_sub, smul_inv'', hxH h hh, ha h, hfix h hh]
      have hy0 : 0 ≤ D.v y := by
        have h1 : D.v (x - a) = e + D.v y := by
          rw [show x - a = ϖH * y by rw [hxy]; ring, AddValuation.map_mul, hv]
        rw [h1] at hva
        have h2 : (e : WithTop ℤ) + 0 ≤ (e : WithTop ℤ) + D.v y := by rwa [add_zero]
        exact (WithTop.add_le_add_iff_left (WithTop.natCast_ne_top e)).1 h2
      have hσx : σ • x - x = (σ • ϖH - ϖH) * (σ • y) + ϖH * (σ • y - y) := by
        rw [hxy, smul_add, smul_mul', ha σ]; ring
      rw [hσx]
      refine le_trans ?_ (D.v.map_add _ _)
      refine le_min ?_ ?_
      · rw [AddValuation.map_mul, D.v_smul]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right hy0)
      · rw [AddValuation.map_mul, hv]
        have := ih y hyH hy0
        calc min V ((n + 1 : ℕ) : WithTop ℤ) ≤ (e : WithTop ℤ) + min V (n : WithTop ℤ) := by
              rcases min_choice V (n : WithTop ℤ) with h | h <;> rw [h]
              · exact (min_le_left _ _).trans (le_add_of_nonneg_left (by exact_mod_cast Nat.zero_le e))
              · refine (min_le_right _ _).trans ?_
                rw [← Nat.cast_add]; exact_mod_cast (by omega : n + 1 ≤ e + n)
          _ ≤ (e : WithTop ℤ) + D.v (σ • y - y) := add_le_add le_rfl this
  rcases eq_or_ne V ⊤ with hVt | hVt
  · have hall : ∀ n : ℕ, (n : WithTop ℤ) ≤ D.v (σ • x - x) := fun n => by
      have h := step n x hxH hx
      rwa [hVt, min_eq_right le_top] at h
    rw [eq_top_of_forall_nat_le hall]; exact le_top
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hVt
    have hm0 : 0 ≤ m := by rw [← hm] at hV0; exact_mod_cast hV0
    have h := step m.toNat x hxH hx
    have hc : ((m.toNat : ℕ) : WithTop ℤ) = (m : WithTop ℤ) := by
      rw [← WithTop.coe_natCast, Int.toNat_of_nonneg hm0]
    rw [← hm, hc, min_self] at h
    rw [← hm]; exact h

theorem mem_bot_fix (x : L) : ∀ h ∈ (⊥ : Subgroup G), h • x = x := fun h hh => by
  rw [Subgroup.mem_bot.1 hh, one_smul]

/-- `v(σ ϖ - ϖ) ≤ v(σ x - x)` for all integral `x`, for any uniformizer `ϖ'`. -/
theorem lb_bot {ϖ' : L} (hv : D.v ϖ' = 1) (σ : G) {x : L} (hx : 0 ≤ D.v x) :
    D.v (σ • ϖ' - ϖ') ≤ D.v (σ • x - x) :=
  D.lb ⊥ 1 le_rfl (mem_bot_fix ϖ') (by rw [hv]; rfl)
    (fun x _ hx => by obtain ⟨a, ha, h⟩ := D.res x hx; exact ⟨a, ha, by exact_mod_cast h⟩) σ
    (mem_bot_fix x) hx

/-- Independence of the uniformizer. -/
theorem v_unif_eq {ϖ₁ ϖ₂ : L} (h₁ : D.v ϖ₁ = 1) (h₂ : D.v ϖ₂ = 1) (σ : G) :
    D.v (σ • ϖ₁ - ϖ₁) = D.v (σ • ϖ₂ - ϖ₂) :=
  le_antisymm (D.lb_bot h₁ σ (by rw [h₂]; exact zero_le_one))
    (D.lb_bot h₂ σ (by rw [h₁]; exact zero_le_one))

theorem v_inv_nonneg {x : L} (hx : D.v x < 0) : 0 ≤ D.v x⁻¹ := by
  rw [AddValuation.map_inv]
  induction hvx : D.v x with
  | top => rw [hvx] at hx; exact absurd hx (not_lt.2 le_top)
  | coe m =>
    rw [hvx] at hx
    have : m < 0 := by exact_mod_cast hx
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]
    exact_mod_cast (by omega : (0 : ℤ) ≤ -m)

theorem eq_one_of_fix_ϖ {σ : G} (h : σ • D.ϖ = D.ϖ) : σ = 1 := by
  have hO : ∀ x : L, 0 ≤ D.v x → σ • x = x := fun x hx => by
    have := D.lb_bot D.v_ϖ σ hx
    rw [h, sub_self, AddValuation.map_zero, top_le_iff, AddValuation.top_iff] at this
    exact sub_eq_zero.1 this
  refine D.faithful σ fun x => ?_
  rcases le_or_gt 0 (D.v x) with hx | hx
  · exact hO x hx
  · have := hO x⁻¹ (D.v_inv_nonneg hx)
    rw [smul_inv''] at this
    exact inv_injective this

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobV =====
section

/-!
# S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group

For a Dedekind domain `S` with fraction field `L` and a height-one prime `P`, `adicAdd P` is the `P`-adic
valuation of `L` as an `AddValuation L (WithTop ℤ)` (`-log` of Mathlib's multiplicative `P.valuation L`).
It has a uniformizer, integral elements are approximated by elements of `S` modulo `P`, and it is invariant
under every automorphism of `S` (compatibly extended to `L`) that stabilizes `P`.

If a finite group `G` is a Galois group for `S / R` (`IsGaloisGroup G R S`) and `S ⧸ P` is finite, every element
of `S` is congruent mod `P` to an element fixed by the inertia group `I = P.inertia G` (the residue field
extension of `S` over `S^I` is trivial: `card_stabilizer_eq_card_inertia_mul_finrank` with stabilizer = inertia
= `I`). Hence `(I, L, adicAdd P)` is local data (`inertiaLocData`), so `Swan.LocData.ramFn` applies.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped Pointwise

namespace RamanujanPetersson.Swan

theorem withTop_eq_of_natCast_le_iff {a b : WithTop ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n : ℕ, (n : WithTop ℤ) ≤ a ↔ (n : WithTop ℤ) ≤ b) : a = b := by
  induction a with
  | top =>
    induction b with
    | top => rfl
    | coe b =>
      have := (h (b.toNat + 1)).1 le_top
      rw [← WithTop.coe_natCast, WithTop.coe_le_coe] at this
      omega
  | coe a =>
    induction b with
    | top =>
      have := (h (a.toNat + 1)).2 le_top
      rw [← WithTop.coe_natCast, WithTop.coe_le_coe] at this
      omega
    | coe b =>
      have ha' : 0 ≤ a := by exact_mod_cast ha
      have hb' : 0 ≤ b := by exact_mod_cast hb
      have h1 := (h a.toNat).1 (by rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; omega)
      have h2 := (h b.toNat).2 (by rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; omega)
      rw [← WithTop.coe_natCast, WithTop.coe_le_coe] at h1 h2
      congr 1
      omega

section AdicAdd

variable {S : Type*} [CommRing S] [IsDedekindDomain S] {L : Type*} [Field L] [Algebra S L]
  [IsFractionRing S L] (P : HeightOneSpectrum S)

open Classical in
/-- `-log` of the `P`-adic valuation, with `⊤` at `0`. -/
def negLogV (x : L) : WithTop ℤ :=
  if x = 0 then ⊤ else ((-log (P.valuation L x) : ℤ) : WithTop ℤ)

theorem negLogV_of_ne {x : L} (hx : x ≠ 0) :
    negLogV P x = ((-log (P.valuation L x) : ℤ) : WithTop ℤ) := if_neg hx

theorem negLogV_zero : negLogV P (0 : L) = ⊤ := if_pos rfl

theorem negLogV_mul (x y : L) : negLogV P (x * y) = negLogV P x + negLogV P y := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, negLogV_zero, WithTop.top_add]
  by_cases hy : y = 0
  · rw [hy, mul_zero, negLogV_zero, WithTop.add_top]
  have h1 : P.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h2 : P.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [negLogV_of_ne P (mul_ne_zero hx hy), negLogV_of_ne P hx, negLogV_of_ne P hy, map_mul,
    log_mul h1 h2, neg_add, WithTop.coe_add]

theorem negLogV_add (x y : L) : min (negLogV P x) (negLogV P y) ≤ negLogV P (x + y) := by
  by_cases hx : x = 0
  · rw [hx, zero_add]; exact min_le_right _ _
  by_cases hy : y = 0
  · rw [hy, add_zero]; exact min_le_left _ _
  by_cases hxy : x + y = 0
  · rw [hxy, negLogV_zero]; exact le_top
  have h := Valuation.map_add (P.valuation L) x y
  have h1 : P.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h2 : P.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h3 : P.valuation L (x + y) ≠ 0 := (Valuation.ne_zero_iff _).2 hxy
  rw [← exp_log h1, ← exp_log h2, ← exp_log h3, le_max_iff, exp_le_exp, exp_le_exp] at h
  rw [negLogV_of_ne P hx, negLogV_of_ne P hy, negLogV_of_ne P hxy, ← WithTop.coe_min,
    WithTop.coe_le_coe]
  rcases h with h | h
  · exact min_le_of_left_le (by omega)
  · exact min_le_of_right_le (by omega)

/-- The `P`-adic valuation of `L = Frac S` as an additive valuation with values in `ℤ ∪ {⊤}`. -/
def adicAdd : AddValuation L (WithTop ℤ) :=
  AddValuation.of (negLogV P) (negLogV_zero P)
    (by rw [negLogV_of_ne P one_ne_zero, map_one, log_one, neg_zero, WithTop.coe_zero])
    (negLogV_add P) (negLogV_mul P)

theorem adicAdd_apply (x : L) : adicAdd P x = negLogV P x := rfl

theorem natCast_le_adicAdd_iff (x : L) (n : ℕ) :
    (n : WithTop ℤ) ≤ adicAdd P x ↔ P.valuation L x ≤ exp (-(n : ℤ)) := by
  rw [adicAdd_apply]
  by_cases hx : x = 0
  · rw [hx, negLogV_zero, map_zero]; exact ⟨fun _ => zero_le, fun _ => le_top⟩
  have h1 : P.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [negLogV_of_ne P hx, ← WithTop.coe_natCast, WithTop.coe_le_coe]
  conv_rhs => rw [← exp_log h1]
  rw [exp_le_exp]
  constructor <;> intro h <;> omega

theorem natCast_le_adicAdd_algebraMap_iff (r : S) (n : ℕ) :
    (n : WithTop ℤ) ≤ adicAdd P (algebraMap S L r) ↔ r ∈ P.asIdeal ^ n := by
  rw [natCast_le_adicAdd_iff, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_le_pow_iff_mem]

theorem adicAdd_nonneg_iff (x : L) : 0 ≤ adicAdd P x ↔ P.valuation L x ≤ 1 := by
  have := natCast_le_adicAdd_iff P x 0
  simpa using this

theorem adicAdd_algebraMap_nonneg (r : S) : 0 ≤ adicAdd P (algebraMap S L r) := by
  have := (natCast_le_adicAdd_algebraMap_iff (L := L) P r 0).2 (by simp)
  simpa using this

theorem one_le_adicAdd_algebraMap_iff (r : S) :
    1 ≤ adicAdd P (algebraMap S L r) ↔ r ∈ P.asIdeal := by
  have := natCast_le_adicAdd_algebraMap_iff (L := L) P r 1
  simpa using this

variable (L) in
theorem exists_adicAdd_eq_one : ∃ π : L, adicAdd P π = 1 := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L
  have h0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact exp_ne_zero hπ.symm
  refine ⟨π, ?_⟩
  rw [adicAdd_apply, negLogV_of_ne P h0, hπ, log_exp, neg_neg, WithTop.coe_one]

section Smul

variable {G : Type*} [Group G] [MulSemiringAction G S] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
include hc

/-- `adicAdd P` is invariant under every `σ` with `σ • P = P`. -/
theorem adicAdd_smul (σ : G) (hσ : σ • P.asIdeal = P.asIdeal) (x : L) :
    adicAdd P (σ • x) = adicAdd P x := by
  have hpow : ∀ n : ℕ, σ • (P.asIdeal ^ n) = P.asIdeal ^ n := fun n => by
    rw [Ideal.pointwise_smul_def, Ideal.map_pow, ← Ideal.pointwise_smul_def, hσ]
  have hint : ∀ r : S, adicAdd P (algebraMap S L (σ • r)) = adicAdd P (algebraMap S L r) := by
    intro r
    refine withTop_eq_of_natCast_le_iff (adicAdd_algebraMap_nonneg P _)
      (adicAdd_algebraMap_nonneg P _) (fun n => ?_)
    rw [natCast_le_adicAdd_algebraMap_iff, natCast_le_adicAdd_algebraMap_iff]
    conv_lhs => rw [← hpow n]
    exact Ideal.smul_mem_pointwise_smul_iff
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  rw [smul_div₀', hc, hc, AddValuation.map_div, AddValuation.map_div, hint, hint]

end Smul

end AdicAdd

section Residue

end Residue

section Inertia

end Inertia

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Swan_GlobE =====
section

/-!
# S4-Swan (K2), part 14: ramification index = order of the inertia group, for adic valuations

Let `S / A` be a finite torsion-free extension of Dedekind domains with Galois group `H` (`IsGaloisGroup H A S`),
`Q` a height-one prime of `S` with finite residue field and `p = Q ∩ A`. Then the ramification index of `Q`
over `p` is `|Q.inertia H|` (`card_inertia_eq_ramificationIdxIn`), so the `Q`-adic valuation restricts to
`|Q.inertia H|` times the `p`-adic one (`intValuation_liesOver`, `valuation_liesOver`). We record this for the
additive valuations `adicAdd` of `GlobV`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero

namespace RamanujanPetersson.Swan

section Core

variable {A S : Type*} [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S]
  [Algebra A S] [Module.Finite A S] [Module.IsTorsionFree A S]
  (H : Type*) [Group H] [Finite H] [MulSemiringAction H S] [IsGaloisGroup H A S]
  (Q : HeightOneSpectrum S) [Finite (S ⧸ Q.asIdeal)]

omit [Module.IsTorsionFree A S] [Finite (S ⧸ Q.asIdeal)] in
theorem liesOver_under : Q.asIdeal.LiesOver (Q.under A).asIdeal := ⟨rfl⟩

end Core

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Swan_GlobF =====
section

/-!
# S4-Swan (K2), part 15: fixed rings of Dedekind domains, and fixed fractions

* `isDedekindDomain_fixed`: if `S` is a Dedekind domain, finite and torsion-free over a Dedekind domain `R`, and
  `H` is a group of `R`-automorphisms of `S`, then the fixed ring `S^H = FixedPoints.subalgebra R S H` is a
  Dedekind domain (Noetherian as an `R`-submodule of `S`, dimension one as an integral extension of `R`,
  integrally closed because `S` is and `H` fixes the integral closure inside `Frac (S^H)`), and `S` is finite
  over it.
* `exists_fixed_mul_eq`: for a finite group `H` acting compatibly on `S` and `L = Frac S`, every `H`-fixed
  `x ∈ L` is a quotient of `H`-fixed elements of `S` (multiply by the norm `∏_h h b` of a denominator `b`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.Swan

section FixedRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G)

theorem mem_fixedSubalgebra_iff (s : S) :
    s ∈ FixedPoints.subalgebra R S H ↔ ∀ h : H, h • s = s := Iff.rfl

variable [Module.Finite R S]

theorem isIntegral_fixedSubalgebra :
    Algebra.IsIntegral R (FixedPoints.subalgebra R S H) :=
  Algebra.IsIntegral.of_injective (FixedPoints.subalgebra R S H).val Subtype.val_injective

theorem finite_fixed : Module.Finite (FixedPoints.subalgebra R S H) S :=
  Module.Finite.of_restrictScalars_finite R _ S

end FixedRing

section NormTrick

end NormTrick

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Swan_LocQa =====
section

/-!
# S4-Swan (K2), part 7: tools for the quotient formula (Serre, Local Fields IV §1 Prop 3)

For `H` normal in `G` and `ϖH ∈ L^H` with `v ϖH = |H|`, where `v(L^H \ 0) ⊆ |H| ℤ` (`QData`):
`v(σ ϖH - ϖH) = ∑_{h ∈ H} v(σ h ϖ - ϖ)` for `σ ∉ H` (`v_quot`). Serre's proof with `f = ∏_{h ∈ H} (X - h ϖ)`;
monogenicity `B = A[ϖ]` is replaced by successive approximation through `res` (`approx`) plus the fact that
`∑_{k < |H|} c_k ϖ^k` with `c_k ∈ L^H` has the valuation of its smallest term (`v_sum_le_of_distinct`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Polynomial

namespace LocData

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)

/-- Integral `H`-fixed elements. -/
def intSub (H : Subgroup G) : Subring L where
  carrier := {x | (∀ h ∈ H, h • x = x) ∧ 0 ≤ D.v x}
  mul_mem' := fun ha hb => ⟨fun h hh => by rw [smul_mul', ha.1 h hh, hb.1 h hh],
    by rw [AddValuation.map_mul]; exact add_nonneg ha.2 hb.2⟩
  one_mem' := ⟨fun h _ => smul_one h, (AddValuation.map_one D.v).symm.le⟩
  add_mem' := fun ha hb => ⟨fun h hh => by rw [smul_add, ha.1 h hh, hb.1 h hh],
    D.v.map_le_add ha.2 hb.2⟩
  zero_mem' := ⟨fun h _ => smul_zero h, by rw [AddValuation.map_zero]; exact le_top⟩
  neg_mem' := fun ha => ⟨fun h hh => by rw [smul_neg, ha.1 h hh],
    by rw [AddValuation.map_neg]; exact ha.2⟩

theorem mem_intSub {H : Subgroup G} {x : L} :
    x ∈ D.intSub H ↔ (∀ h ∈ H, h • x = x) ∧ 0 ≤ D.v x := Iff.rfl

/-- All coefficients of `p` lie in `T`. -/
def CoeffIn (T : Subring L) (p : L[X]) : Prop := ∀ k, p.coeff k ∈ T

omit [MulSemiringAction G L] in
theorem coeffIn_mul {T : Subring L} {p q : L[X]} (hp : CoeffIn T p) (hq : CoeffIn T q) :
    CoeffIn T (p * q) := fun k => by
  rw [coeff_mul]; exact T.sum_mem fun x _ => T.mul_mem (hp _) (hq _)

omit [MulSemiringAction G L] in
theorem coeffIn_prod {ι : Type*} {T : Subring L} (s : Finset ι) (f : ι → L[X])
    (hf : ∀ i ∈ s, CoeffIn T (f i)) : CoeffIn T (∏ i ∈ s, f i) :=
  Finset.prod_induction f (CoeffIn T) (fun _ _ => coeffIn_mul)
    (fun k => by rw [coeff_one]; split_ifs; exacts [T.one_mem, T.zero_mem]) hf

omit [MulSemiringAction G L] in
theorem coeffIn_X_sub_C {T : Subring L} {c : L} (hc : c ∈ T) : CoeffIn T (X - C c) := fun k => by
  rw [coeff_sub, coeff_X, coeff_C]
  refine T.sub_mem ?_ ?_ <;> split_ifs
  exacts [T.one_mem, T.zero_mem, hc, T.zero_mem]

omit [MulSemiringAction G L] in
/-- Division by a monic polynomial stays inside a subring. -/
theorem coeffIn_div {T : Subring L} {p f : L[X]} (hf : f.Monic) (hp : CoeffIn T p)
    (hfT : CoeffIn T f) : CoeffIn T (p /ₘ f) ∧ CoeffIn T (p %ₘ f) := by
  have sub : ∀ q : L[X], CoeffIn T q → (↑q.coeffs : Set L) ⊆ T := fun q hq c hc => by
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc; exact hq n
  have hfS : (f.toSubring T (sub f hfT)).Monic := by rw [monic_toSubring]; exact hf
  have e1 := map_divByMonic (p := p.toSubring T (sub p hp)) T.subtype hfS
  have e2 := map_modByMonic (p := p.toSubring T (sub p hp)) T.subtype hfS
  rw [map_toSubring, map_toSubring] at e1 e2
  exact ⟨fun k => by rw [← e1, coeff_map]; exact SetLike.coe_mem _,
    fun k => by rw [← e2, coeff_map]; exact SetLike.coe_mem _⟩

theorem v_ϖ_ne_zero : D.ϖ ≠ 0 := fun h0 => by
  have h := D.v_ϖ; rw [h0, AddValuation.map_zero] at h; exact WithTop.top_ne_coe h

/-- Successive approximation: `x ≡ g(ϖ) mod 𝔭^N` with `g` having `G`-fixed integral coefficients. -/
theorem approx (N : ℕ) : ∀ x : L, 0 ≤ D.v x → ∃ g : L[X], CoeffIn (D.intSub ⊤) g ∧
    (N : WithTop ℤ) ≤ D.v (x - g.eval D.ϖ) := by
  induction N with
  | zero =>
    intro x hx
    exact ⟨0, fun k => by rw [coeff_zero]; exact (D.intSub ⊤).zero_mem,
      by rw [eval_zero, sub_zero, Nat.cast_zero]; exact hx⟩
  | succ N ih =>
    intro x hx
    obtain ⟨a, ha, hva⟩ := D.res x hx
    set y := (x - a) * D.ϖ⁻¹ with hy
    have hxa : x - a = D.ϖ * y := by
      rw [hy, mul_comm (x - a), ← mul_assoc, mul_inv_cancel₀ D.v_ϖ_ne_zero, one_mul]
    have hy0 : 0 ≤ D.v y := by
      rw [hxa, AddValuation.map_mul, D.v_ϖ] at hva
      have h2 : (1 : WithTop ℤ) + 0 ≤ 1 + D.v y := by rwa [add_zero]
      exact (WithTop.add_le_add_iff_left WithTop.one_ne_top).1 h2
    have ha0 : 0 ≤ D.v a := by
      have h := D.v.map_le_sub hx (zero_le_one.trans hva)
      rwa [sub_sub_cancel] at h
    obtain ⟨g, hg, hvg⟩ := ih y hy0
    refine ⟨C a + X * g, fun k => ?_, ?_⟩
    · rcases k with _ | k
      · rw [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
        exact (D.mem_intSub).2 ⟨fun σ _ => ha σ, ha0⟩
      · rw [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]; exact hg k
    · have he : x - (C a + X * g).eval D.ϖ = D.ϖ * (y - g.eval D.ϖ) := by
        rw [eval_add, eval_C, eval_mul, eval_X, mul_sub, ← hxa]; ring
      rw [he, AddValuation.map_mul, D.v_ϖ, Nat.cast_succ, add_comm (N : WithTop ℤ)]
      exact add_le_add le_rfl hvg

theorem v_prod {ι : Type*} (s : Finset ι) (f : ι → L) :
    D.v (∏ i ∈ s, f i) = ∑ i ∈ s, D.v (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.sum_empty, AddValuation.map_one]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul, ih]

theorem coe_add_one_le {m : ℤ} {w : WithTop ℤ} (h : (m : WithTop ℤ) < w) :
    ((m + 1 : ℤ) : WithTop ℤ) ≤ w := by
  induction w with
  | top => exact le_top
  | coe a => exact WithTop.coe_le_coe.2 (Int.add_one_le_of_lt (WithTop.coe_lt_coe.1 h))

/-- A sum whose nonzero terms have pairwise distinct valuations has the valuation of its smallest term. -/
theorem v_sum_le_of_distinct {ι : Type*} (s : Finset ι) (t : ι → L)
    (hd : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → t i ≠ 0 → D.v (t i) ≠ D.v (t k)) :
    ∀ k ∈ s, D.v (∑ i ∈ s, t i) ≤ D.v (t k) := by
  classical
  intro k hk
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s (fun i => D.v (t i)) ⟨k, hk⟩
  refine le_trans ?_ (hmin k hk)
  by_cases htj : t j = 0
  · rw [htj, AddValuation.map_zero]; exact le_top
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (fun h => htj ((D.v.top_iff).1 h))
  rw [← Finset.add_sum_erase s t hj]
  refine le_of_eq (AddValuation.map_add_eq_of_lt_left D.v ?_)
  rw [← hm]
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (lt_add_one m)) (D.v.map_le_sum fun i hi => ?_)
  have hi' := Finset.mem_of_mem_erase hi
  refine coe_add_one_le ?_
  rw [hm]
  exact lt_of_le_of_ne (hmin i hi') (hd j hj i hi' (Finset.ne_of_mem_erase hi).symm htj)

theorem le_v_eval (p : L[X]) {N : WithTop ℤ} (hp : ∀ k, N ≤ D.v (p.coeff k * D.ϖ ^ k)) :
    N ≤ D.v (p.eval D.ϖ) := by
  rw [eval_eq_sum, sum_def]; exact D.v.map_le_sum fun k _ => hp k

theorem v_mul_pow (c : L) (k : ℕ) : D.v (c * D.ϖ ^ k) = D.v c + (k : WithTop ℤ) := by
  rw [AddValuation.map_mul, AddValuation.map_pow, D.v_ϖ, nsmul_one]

variable (H : Subgroup G) [Fintype H]

/-- `f = ∏_{h ∈ H} (X - h ϖ)`. -/
def fpol : L[X] := ∏ h : H, (X - C ((h : G) • D.ϖ))

theorem fpol_monic : (D.fpol H).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_fpol : (D.fpol H).natDegree = Fintype.card H := by
  rw [fpol, natDegree_prod_of_monic _ _ (fun h _ => monic_X_sub_C _)]
  simp

theorem eval_fpol : (D.fpol H).eval D.ϖ = 0 := by
  rw [fpol, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)

theorem map_fpol (σ : G) : (D.fpol H).map (MulSemiringAction.toRingHom G L σ) =
    ∏ h : H, (X - C ((σ * h) • D.ϖ)) := by
  rw [fpol, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [Polynomial.map_sub, map_X, map_C, MulSemiringAction.toRingHom_apply, mul_smul]

theorem fpol_coeff_fix {h₀ : G} (hh₀ : h₀ ∈ H) (k : ℕ) :
    h₀ • (D.fpol H).coeff k = (D.fpol H).coeff k := by
  have e1 := D.map_fpol H h₀
  have e2 : ∏ h : H, (X - C ((h₀ * h) • D.ϖ)) = D.fpol H :=
    Equiv.prod_comp (Equiv.mulLeft (⟨h₀, hh₀⟩ : H)) (fun h : H => X - C ((h : G) • D.ϖ))
  rw [e2] at e1
  have := congrArg (fun p => p.coeff k) e1
  simpa [coeff_map] using this

theorem fpol_coeffIn : CoeffIn (D.intSub H) (D.fpol H) := by
  have hint : CoeffIn (D.intSub ⊥) (D.fpol H) := coeffIn_prod _ _ fun h _ => coeffIn_X_sub_C
    ((D.mem_intSub).2 ⟨mem_bot_fix _, by rw [D.v_smul, D.v_ϖ]; exact zero_le_one⟩)
  exact fun k => (D.mem_intSub).2
    ⟨fun h₀ hh₀ => D.fpol_coeff_fix H hh₀ k, ((D.mem_intSub).1 (hint k)).2⟩

/-- Hypotheses of the quotient formula: `ϖH ∈ L^H`, `v ϖH = |H|`, `v(L^H \ 0) ⊆ |H| ℤ`. -/
structure QData (ϖH : L) : Prop where
  fix : ∀ h ∈ H, h • ϖH = ϖH
  v_eq : D.v ϖH = (Fintype.card H : ℕ)
  val : ∀ x : L, (∀ h ∈ H, h • x = x) → x ≠ 0 →
    ∃ k : ℤ, D.v x = (((Fintype.card H : ℤ) * k : ℤ) : WithTop ℤ)

end LocData

end

end Swan
end RamanujanPetersson


end


