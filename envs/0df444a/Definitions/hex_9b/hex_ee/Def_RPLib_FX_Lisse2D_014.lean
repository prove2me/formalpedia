-- Prove2me | Definitions.hex_9b.hex_ee.Def_RPLib_FX_Lisse2D_014
-- name    : RPLib_FX_Lisse2D_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:45:48.508345+00:00
-- url     : https://prove2.me/theorems/9bee453d-d16f-51d6-8442-3b663c2e9f76
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 014
-- statement:
--   File 014 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
--   * `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
--   * `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
--   * `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
--   * `S3.SB_Count`: Twisted orbit counting (obligation E2, abstract part)
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
--   * `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
--   * `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
--   * `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
--   * `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
--   * `S4.Def_RP_CoreA_Basis`: S4-CoreA part S2a: compatible bases of `G[l^N]` for a divisible `l`-primary group
--   * `S4.Def_RP_JacAlg_Kernel`: Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)
--   * `S4.Def_RP_CoreA_Grow`: S4-CoreA part S4: growth of `det (1 - X ^ (l ^ j))` for `X ≡ 1 mod l ^ 2`
--   * `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
--   * `S4.Def_RP_CoreA_ValZ`: S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`
--   * `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
--   * `S4.Def_RP_JacSymA_B`: S4-JacSymA, file B: the `k`-points of the chart `Sym^g X` (lemma L8 of S4_COREB_ROUTE.md)
--   * `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
--   * `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
--   * `S4.Def_RP_JacLaw_Fam`: S4-JacLaw, file O6b: the Δ-ratio presentation in families
--   * `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
--   * `S4.Def_RP_JacLaw_Sep`: S4-JacLaw, file O9 (part Sep): Lagrange elements, separating elements, reduced quotients
--   * `S4.Def_RP_JacChunkA_Val`: Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid
--   * `S4.Def_RP_JacChunkA_Glue`: Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data
--   * `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
--   * `S4.Def_RP_JacChunkB_Uniq`: Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`
--   * `S4.Def_RP_JacChunkB_GPt`: Group chunk B6, part 2a (unit S4-JacChunkB): `k`-points and translations of a group scheme `G'` over `k`
--   * `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
--   * `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
--   * `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
--   * `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
--   * `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
--   * `S4.Def_RP_JacSymB_Cover`: S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)
--   * `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
--   * `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
--   * `S4.Def_RP_JacFrob_Sig`: S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_DegPoly`: Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)
--   * `S4.Def_RP_JacDivisors_I`: S4-JacDivisors I (O12 bridges: orders of sections at codimension-one points, affine charts)
--   * `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
--   * `S4.Def_RP_IsogDegA_FF`: S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)
--   * `S4.Def_RP_JacDivisors_L`: S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
--   * `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
--   * `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
--   * `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
--   * `S4.Def_RP_IsogDegA_Trans`: S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`
--   * `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
--   * `S4.Def_RP_IntersectA_Fam`: S4-IntersectA, file Fam: the family of translated intersections over `A^g`
--   * `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
--   * `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
--   * `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
--   * `S4.Def_RP_IntersectB_Alg`: S4-IntersectB, file Alg: the exact-sequence lemma behind additivity (L33, part 3)
--   * `S4.Def_RP_IntersectB_Ass`: S4-IntersectB, file Ass: associated points of an ideal sheaf (L33, part 4)
--   * `S4.Def_RP_IntersectB_Add_Ring`: S4-IntersectB, file Add_Ring: the chart step of additivity (L33, B3 core)
--   * `S4.Def_RP_IntersectB_Add`: S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)
--   * `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
--   * `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
--   * `S4.Def_RP_JacDivisors_B`: S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
--   * `S4.Def_RP_JacDivisors_F`: S4-JacDivisors F (O8: finite free resolutions)
--   * `S4.Def_RP_IntersectB_Form`: S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)
--   * `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
--   * `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
--   * `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
--   * `S4.Def_RP_IntersectB_Pen6`: S4-IntersectB, file Pen6: transport along isomorphisms (L34, B4)
--   * `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
--   * `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
--   * `S4.Def_RP_IsogDegA_Mult`: S4-IsogDegA, file Mult: the degree is multiplicative (O4)
--   * `S4.Def_RP_IsogDegA_Count`: S4-IsogDegA, file Count: a closed fibre of the right size (G2, part 2)
--   * `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
--   * `S4.Def_RP_IsogDegB_Der`: S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_DomA`: S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)
--   * `S4.Def_RP_IntersectC_Pit2`: S4-IntersectC, file Pit2: Krull at translated intersections; many `k`-points (L36, O8)
--   * `S4.Def_RP_IntersectC_Dense`: S4-IntersectC, file Dense: translates of a separating divisor are dense (L36, O7)
--   * `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
--   * `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
--   * `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
--   * `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
--   * `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
--   * `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
--   * `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
--   * `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
--   * `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
--   * `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
--   * `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
--   * `S4.Def_RP_Swan_GlobV`: S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group
--   * `S4.Def_RP_Swan_HerbQ`: S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula
--   * `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
--   * `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
--   * `S4.Def_RP_EtCompact_RelAlg`: S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)
--   * `S4.Def_RP_GOS_B_Loc`: S4-GOS-B, part Loc: local trace bounds from the different (Riemann-Hurwitz input F2)
--   * `S4.Def_RP_GOS_B_Loc2`: S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)
--   * `S4.Def_RP_CupDuality_Cover`: Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places
--   * `S4.Def_RP_GOS_A_Unr`: S4-GOS-A, part 5: the inertia ring is unramified
--   * `S4.Def_RP_GOS_A_Hilb`: S4-GOS-A, part 6: Hilbert's different formula
--   * `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
--   * `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
--   * `S4.Def_RP_Swan_GlobAS1`: S4-Swan (K2), part 21: the valuation at `∞` of `Fq(X)` is minus the degree
--   * `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_Lefschetz_PtLift`: S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers
--   * `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
--   * `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
--   * `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
--   * `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
--   * `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
--   * `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
--   * `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
--   * `S4.Def_RP_EtPi1Geo_InstF`: S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants
--   * `S4.Def_RP_GOS_B_Shf`: S4-GOS-B, part Shf: integer linear recurrences through the shift operator (O6d, algebra)
--   * `S4.Def_RP_GOS_C_C0`: S4-GOS-C, part C0: traces agree on two lifts of the same module
--   * `S4.Def_RP_EtOrth_LFib`: S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`
--   * `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_30.hex_e2.Def_RPLib_FX_Lisse2D_012
import Definitions.hex_54.hex_34.Def_RPLib_FX_Lisse2D_013

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 014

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
* `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
* `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
* `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
* `S3.SB_Count`: Twisted orbit counting (obligation E2, abstract part)
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
* `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
* `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
* `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
* `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
* `S4.Def_RP_CoreA_Basis`: S4-CoreA part S2a: compatible bases of `G[l^N]` for a divisible `l`-primary group
* `S4.Def_RP_JacAlg_Kernel`: Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)
* `S4.Def_RP_CoreA_Grow`: S4-CoreA part S4: growth of `det (1 - X ^ (l ^ j))` for `X ≡ 1 mod l ^ 2`
* `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
* `S4.Def_RP_CoreA_ValZ`: S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`
* `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
* `S4.Def_RP_JacSymA_B`: S4-JacSymA, file B: the `k`-points of the chart `Sym^g X` (lemma L8 of S4_COREB_ROUTE.md)
* `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
* `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
* `S4.Def_RP_JacLaw_Fam`: S4-JacLaw, file O6b: the Δ-ratio presentation in families
* `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
* `S4.Def_RP_JacLaw_Sep`: S4-JacLaw, file O9 (part Sep): Lagrange elements, separating elements, reduced quotients
* `S4.Def_RP_JacChunkA_Val`: Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid
* `S4.Def_RP_JacChunkA_Glue`: Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data
* `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
* `S4.Def_RP_JacChunkB_Uniq`: Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`
* `S4.Def_RP_JacChunkB_GPt`: Group chunk B6, part 2a (unit S4-JacChunkB): `k`-points and translations of a group scheme `G'` over `k`
* `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
* `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
* `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
* `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
* `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
* `S4.Def_RP_JacSymB_Cover`: S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)
* `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
* `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
* `S4.Def_RP_JacFrob_Sig`: S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_DegPoly`: Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)
* `S4.Def_RP_JacDivisors_I`: S4-JacDivisors I (O12 bridges: orders of sections at codimension-one points, affine charts)
* `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
* `S4.Def_RP_IsogDegA_FF`: S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)
* `S4.Def_RP_JacDivisors_L`: S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
* `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
* `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
* `S4.Def_RP_IsogDegA_Trans`: S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`
* `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
* `S4.Def_RP_IntersectA_Fam`: S4-IntersectA, file Fam: the family of translated intersections over `A^g`
* `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
* `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
* `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
* `S4.Def_RP_IntersectB_Alg`: S4-IntersectB, file Alg: the exact-sequence lemma behind additivity (L33, part 3)
* `S4.Def_RP_IntersectB_Ass`: S4-IntersectB, file Ass: associated points of an ideal sheaf (L33, part 4)
* `S4.Def_RP_IntersectB_Add_Ring`: S4-IntersectB, file Add_Ring: the chart step of additivity (L33, B3 core)
* `S4.Def_RP_IntersectB_Add`: S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)
* `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
* `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
* `S4.Def_RP_JacDivisors_B`: S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
* `S4.Def_RP_JacDivisors_F`: S4-JacDivisors F (O8: finite free resolutions)
* `S4.Def_RP_IntersectB_Form`: S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)
* `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
* `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
* `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
* `S4.Def_RP_IntersectB_Pen6`: S4-IntersectB, file Pen6: transport along isomorphisms (L34, B4)
* `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
* `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
* `S4.Def_RP_IsogDegA_Mult`: S4-IsogDegA, file Mult: the degree is multiplicative (O4)
* `S4.Def_RP_IsogDegA_Count`: S4-IsogDegA, file Count: a closed fibre of the right size (G2, part 2)
* `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
* `S4.Def_RP_IsogDegB_Der`: S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_DomA`: S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)
* `S4.Def_RP_IntersectC_Pit2`: S4-IntersectC, file Pit2: Krull at translated intersections; many `k`-points (L36, O8)
* `S4.Def_RP_IntersectC_Dense`: S4-IntersectC, file Dense: translates of a separating divisor are dense (L36, O7)
* `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
* `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
* `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
* `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
* `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
* `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
* `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
* `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
* `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
* `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
* `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
* `S4.Def_RP_Swan_GlobV`: S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group
* `S4.Def_RP_Swan_HerbQ`: S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula
* `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
* `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
* `S4.Def_RP_EtCompact_RelAlg`: S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)
* `S4.Def_RP_GOS_B_Loc`: S4-GOS-B, part Loc: local trace bounds from the different (Riemann-Hurwitz input F2)
* `S4.Def_RP_GOS_B_Loc2`: S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)
* `S4.Def_RP_CupDuality_Cover`: Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places
* `S4.Def_RP_GOS_A_Unr`: S4-GOS-A, part 5: the inertia ring is unramified
* `S4.Def_RP_GOS_A_Hilb`: S4-GOS-A, part 6: Hilbert's different formula
* `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
* `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
* `S4.Def_RP_Swan_GlobAS1`: S4-Swan (K2), part 21: the valuation at `∞` of `Fq(X)` is minus the degree
* `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_Lefschetz_PtLift`: S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers
* `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
* `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
* `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
* `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
* `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
* `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
* `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
* `S4.Def_RP_EtPi1Geo_InstF`: S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants
* `S4.Def_RP_GOS_B_Shf`: S4-GOS-B, part Shf: integer linear recurrences through the shift operator (O6d, algebra)
* `S4.Def_RP_GOS_C_C0`: S4-GOS-C, part C0: traces agree on two lifts of the same module
* `S4.Def_RP_EtOrth_LFib`: S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`
* `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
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

end CardQuot

section NormCard

end NormCard

section PolyCard

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

variable (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]

theorem mem_Oinf_iff (f : RatFunc Fq) : f ∈ Oinf Fq ↔ RatFunc.inftyValuation Fq f ≤ 1 :=
  Valuation.mem_valuationSubring_iff _ _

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

/-! ## Constants, the geometric subgroup, Frobenius on constants -/

section Constants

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

end Charts

/-! ### The two charts of a base curve inside `𝔸¹`: finite (`Fq[X]`) and infinity (`O_∞`) -/

section CurveCharts

open Polynomial

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)
variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable (L : Type) [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]

/-- The infinity chart: the integral closure in `L` of the valuation ring `O_∞ ⊆ Fq(X)` at `x = ∞`. Its nonzero
primes are the places of the cover over `∞`. -/
noncomputable abbrev infChart : Subalgebra (Places.Oinf Fq) L := integralClosure (Places.Oinf Fq) L

end CurveCharts

end GalCover

end RamanujanPetersson


end

-- ===== S4.Def_RP_EtSheaves_GalSurj =====
section

/-!
# S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf

For `π₁ = Pi1 A K = Gal(K_U/K)` and a finite unramified Galois `L ⊆ K_U` with cover `C = coverOf L`:
* `resL_surjective`, `isOpen_ker_resL`: restriction `resL : π₁ ↠ Gal(L/K)` is onto with open kernel;
* `exists_resL_ker_le`: every open subgroup of `π₁` contains `ker resL` for some such `L`;
* `factorRep`: a representation `ρ'` of `π₁` with `ker resL ≤ ker ρ'` factors as `ρ ∘ resL` (`factorRep_resL`);
* `isOpen_ker_piRep`: for every `G`-module `V`, the `π₁`-representation `ρ ∘ resL` has open kernel;
* **`exists_lisse_of_rep`**: a representation of `π₁` on a finite `Λ`-module with open kernel is, up to
  isomorphism of the stalk, the Galois representation on the generic stalk `(F_V)_η̄` of the lisse sheaf `F_V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- `ker (π₁ ↠ Gal(L/K))` is open: it contains the fixing group of the finite extension `L ⊆ K_U`. -/
theorem isOpen_ker_resL (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K) :
    IsOpen ((resL A K L hL).ker : Set (Pi1 A K)) := by
  haveI := hL.1
  haveI : FiniteDimensional K (IntermediateField.restrict (le_maxUnram A K L hL)) :=
    (IntermediateField.restrictAlgEquiv (le_maxUnram A K L hL)).toLinearEquiv.finiteDimensional
  refine Subgroup.isOpen_mono (H₁ := (IntermediateField.restrict (le_maxUnram A K L hL)).fixingSubgroup) ?_
    (IntermediateField.fixingSubgroup_isOpen _)
  intro σ hσ
  rw [MonoidHom.mem_ker]
  refine resL_eq_one_of_fix A K L hL σ fun y => ?_
  exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ _
    ((IntermediateField.mem_restrict (le_maxUnram A K L hL) _).2 y.2)

end RamanujanPetersson.EtSheaves.TorSec

end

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

end Triv

section Classes

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsIntegral K E] {N : ℕ} [NeZero N]
  {Γ : Subgroup (E ≃ₐ[K] E)} {ζ : E} (hζ : IsPrimitiveRoot ζ N) (hζΓ : ∀ σ ∈ Γ, σ ζ = ζ)

include hζ hζΓ

theorem kchar_mem_Z1 {α : Eˣ} (hα : α ∈ rad Γ N) : kchar hζ (Γ := Γ) α ∈ Z1 (triv K E N) Γ :=
  (mem_Z1_triv N Γ _).2 ⟨isLocallyConstant_kchar hζ α, kchar_mul hζ hζΓ hα⟩

end Classes

section Frob

end Frob

end

end Kummer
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

/-- **Constant extensions are unramified**: `K(𝔽_{p^k}) ∈ unramSet A K`. -/
theorem constLevel_mem_unramSet {k : ℕ} (hk : 0 < k) : constLevel K p k ∈ unramSet A K := by
  have hn : 1 < p ^ k := one_lt_pow_p hk
  have hsplit : ((X : K[X]) ^ (p ^ k) - X).IsSplittingField K (constLevel K p k) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hsep : ((X : K[X]) ^ (p ^ k) - X).Separable := galois_poly_separable p (p ^ k) (dvd_pow_self p hk.ne')
  set L := constLevel K p k with hL
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  refine ⟨hsplit.finiteDimensional _ _, IsGalois.of_separable_splitting_field hsep, fun Q hQ => ?_⟩
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  -- `σ` fixes every generator
  have hgen : ∀ y : L, ((y : AlgebraicClosure K)) ^ (p ^ k) = y → σ y = y := by
    intro y hy0
    have hyp : y ^ (p ^ k) = y := Subtype.ext hy0
    have hint : IsIntegral A y := by
      by_cases h0 : y = 0
      · rw [h0]
        exact isIntegral_zero
      · refine IsIntegral.of_pow (by omega : 0 < p ^ k - 1) ?_
        rw [pow_pred_eq_one hn.le hyp h0]
        exact isIntegral_one
    let yA : integralClosure A L := ⟨y, hint⟩
    have hd : σ • yA - yA ∈ Q := hσ yA
    have hdval : ((σ • yA - yA : integralClosure A L) : L) = σ y - y := rfl
    by_contra hne
    have hd0 : σ y - y ≠ 0 := sub_ne_zero.2 hne
    have hdp : (σ y - y) ^ (p ^ k) = σ y - y := by
      rw [sub_pow_char_pow, ← map_pow, hyp]
    have h1 : (σ • yA - yA) ^ (p ^ k - 1) ∈ Q := Ideal.pow_mem_of_mem Q hd _ (by omega)
    have h1' : (σ • yA - yA) ^ (p ^ k - 1) = 1 := by
      apply Subtype.val_injective
      change ((σ • yA - yA : integralClosure A L) : L) ^ (p ^ k - 1) = 1
      rw [hdval, pow_pred_eq_one hn.le hdp hd0]
    rw [h1'] at h1
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h1)
  have hext : (L.val.comp (σ : L →ₐ[K] L)) = L.val := by
    refine IntermediateField.algHom_ext_of_eq_adjoin K hL (fun x hx => ?_)
    have hx' : x ^ (p ^ k) = x := by
      have := ((mem_rootSet).1 hx).2
      simpa [sub_eq_zero] using this
    simp only [AlgHom.comp_apply, IntermediateField.coe_val]
    rw [AlgEquiv.coe_toAlgHom, hgen _ hx']
  ext y
  have := congrArg (fun f : L →ₐ[K] AlgebraicClosure K => f y) hext
  simp only [AlgHom.comp_apply, IntermediateField.coe_val, AlgEquiv.coe_toAlgHom] at this
  rw [AlgEquiv.one_apply]
  exact this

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

variable (A : Type*) [CommRing A] [Algebra Fq A] [Algebra A B] [IsScalarTower Fq A B]

variable [SMulCommClass G A B]

theorem res_twist (y : B →ₐ[Fq] L) (g : G) : res A (twist y g) = res A y := by
  ext a; simp [smul_algebraMap]

variable [Algebra.IsInvariant A B G]

/-- Transitivity: two points of `B` with the same restriction to `A = B^G` differ by an element of `G`. -/
theorem exists_twist_eq [Finite G] [Finite L] (y y' : B →ₐ[Fq] L) (h : res A y = res A y') :
    ∃ g : G, y' = twist y g := by
  classical
  have hQ : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  have hQ' : (RingHom.ker y').IsPrime := RingHom.ker_isPrime y'
  have hunder : (RingHom.ker y).under A = (RingHom.ker y').under A := by
    ext a
    simp only [Ideal.under_def, Ideal.mem_comap, RingHom.mem_ker]
    have := congrArg (fun z : A →ₐ[Fq] L => z a) h
    simp only [res_apply] at this
    rw [this]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G _ _ hunder
  set Q' : Ideal B := RingHom.ker y' with hQ'def
  set y1 : B →ₐ[Fq] L := twist y g⁻¹ with hy1
  have hker1 : ∀ b : B, b ∈ Q' ↔ y1 b = 0 := by
    intro b
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, RingHom.mem_ker, hy1, twist_apply]
  have hker2 : ∀ b : B, b ∈ Q' ↔ y' b = 0 := fun b => RingHom.mem_ker
  set P : Ideal A := Q'.under A with hPdef
  have : Q'.LiesOver P := ⟨rfl⟩
  -- the two induced embeddings of the residue ring
  let ι1 : B ⧸ Q' →+* L := Ideal.Quotient.lift Q' (y1 : B →+* L) (fun b hb => (hker1 b).mp hb)
  let ι2 : B ⧸ Q' →+* L := Ideal.Quotient.lift Q' (y' : B →+* L) (fun b hb => (hker2 b).mp hb)
  have hι1 : ∀ b, ι1 (Ideal.Quotient.mk Q' b) = y1 b := fun b => rfl
  have hι2 : ∀ b, ι2 (Ideal.Quotient.mk Q' b) = y' b := fun b => rfl
  have inj1 : Function.Injective ι1 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hι1] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker1 b).mpr hx)
  have inj2 : Function.Injective ι2 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hι2] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker2 b).mpr hx)
  -- the residue ring is a finite field
  have : Finite (B ⧸ Q') := Finite.of_injective ι1 inj1
  have : Q'.IsMaximal := Ideal.Quotient.maximal_of_isField Q' (Finite.isField_of_domain _)
  letI : Field (B ⧸ Q') := Ideal.Quotient.field Q'
  letI : Fintype (B ⧸ Q') := Fintype.ofFinite _
  letI : Fintype L := Fintype.ofFinite L
  set n := Fintype.card (B ⧸ Q') with hn
  have hn1 : 1 < n := Fintype.one_lt_card
  -- both images are the roots of X^n - X
  set S : Finset L := (Polynomial.X ^ n - Polynomial.X : Polynomial L).roots.toFinset with hS
  have hp0 : (Polynomial.X ^ n - Polynomial.X : Polynomial L) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hn1
  have hScard : S.card ≤ n := by
    calc S.card ≤ (Polynomial.X ^ n - Polynomial.X : Polynomial L).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ n - Polynomial.X : Polynomial L).natDegree := Polynomial.card_roots' _
      _ = n := FiniteField.X_pow_card_sub_X_natDegree_eq L hn1
  have himage : ∀ (ι : B ⧸ Q' →+* L), Function.Injective ι →
      Finset.univ.image ι = S := by
    intro ι hι
    have hsub : Finset.univ.image ι ⊆ S := by
      intro x hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, ← map_pow, FiniteField.pow_card, sub_self]
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ hι, Finset.card_univ]
    exact hScard
  have hrange : ∀ u : B ⧸ Q', ∃ v : B ⧸ Q', ι1 v = ι2 u := by
    intro u
    have : ι2 u ∈ Finset.univ.image ι1 := by
      rw [himage ι1 inj1, ← himage ι2 inj2]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp this
    exact ⟨v, hv⟩
  choose σf hσf using hrange
  have σinj : Function.Injective σf := by
    intro u u' huu
    apply inj2
    rw [← hσf u, ← hσf u', huu]
  have σbij : Function.Bijective σf := Finite.injective_iff_bijective.mp σinj
  have σmul : ∀ u v, σf (u * v) = σf u * σf v := by
    intro u v; apply inj1; rw [map_mul, hσf, hσf, hσf, map_mul]
  have σadd : ∀ u v, σf (u + v) = σf u + σf v := by
    intro u v; apply inj1; rw [map_add, hσf, hσf, hσf, map_add]
  have σone : σf 1 = 1 := by apply inj1; rw [hσf, map_one, map_one]
  have σzero : σf 0 = 0 := by apply inj1; rw [hσf, map_zero, map_zero]
  let σh : (B ⧸ Q') →+* (B ⧸ Q') :=
    { toFun := σf, map_one' := σone, map_mul' := σmul, map_zero' := σzero, map_add' := σadd }
  let σr : (B ⧸ Q') ≃+* (B ⧸ Q') := RingEquiv.ofBijective σh σbij
  have hσr : ∀ u, ι1 (σr u) = ι2 u := fun u => hσf u
  have σcomm : ∀ x : A ⧸ P, σr (algebraMap (A ⧸ P) (B ⧸ Q') x) = algebraMap (A ⧸ P) (B ⧸ Q') x := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply inj1
    rw [hσr, Ideal.Quotient.algebraMap_mk_of_liesOver, hι1, hι2, hy1, twist_apply, smul_algebraMap]
    have := congrArg (fun z : A →ₐ[Fq] L => z a) h
    simpa only [res_apply] using this.symm
  let σa : (B ⧸ Q') ≃ₐ[A ⧸ P] (B ⧸ Q') := AlgEquiv.ofRingEquiv (f := σr) σcomm
  obtain ⟨⟨s, hs⟩, hsσ⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q' σa
  refine ⟨g⁻¹ * s, ?_⟩
  ext b
  have h1 := congrArg (fun e : (B ⧸ Q') ≃ₐ[A ⧸ P] (B ⧸ Q') => e (Ideal.Quotient.mk Q' b)) hsσ
  simp only [Ideal.Quotient.stabilizerHom_apply] at h1
  -- h1 : mk (s • b) = σa (mk b)
  have h2 : ι1 (Ideal.Quotient.mk Q' (s • b)) = ι2 (Ideal.Quotient.mk Q' b) := by
    rw [show s • b = (⟨s, hs⟩ : MulAction.stabilizer G Q') • b from rfl, h1]; exact hσr _
  rw [hι1, hι2, hy1, twist_apply] at h2
  rw [twist_apply, mul_smul, ← h2]

/-- For a point `y` with `y ∘ t₀ = φ ∘ y`, the twisted solutions are a coset of the stabiliser. -/
theorem card_twistSet_eq [Fintype G] [DecidableEq (B →ₐ[Fq] L)] (φ : L →ₐ[Fq] L) (y : B →ₐ[Fq] L) (t0 : G)
    (ht0 : twist y t0 = φ.comp y) :
    (Finset.univ.filter fun t : G => twist y t = φ.comp y).card =
      (Finset.univ.filter fun s : G => twist y s = y).card := by
  symm
  refine Finset.card_nbij' (fun s => s * t0) (fun t => t * t0⁻¹) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_sigma, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    rw [← twist_twist, hs, ht0]
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_sigma, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    rw [← twist_twist, ht, ← ht0, twist_twist, mul_inv_cancel, twist_one]
  · intro s _; simp
  · intro t _; simp

end Abstract

end RamanujanPetersson.ZetaSB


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

theorem mem_ballG {P : HeightOneSpectrum S} {n : ℤ} {f : K} :
    f ∈ ballG P n ↔ P.valuation K f ≤ exp n := Iff.rfl

end LocalIndex

/-! ### The data of a function field -/

section FunctionField

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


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

section Closure

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The Galois closure `E0` of `F / K` (splitting field of the minimal polynomial of a primitive element). -/
abbrev GalE0 : Type _ := SplittingField (minpoly (RatFunc Fq) (primPB Fq F).gen)

end Closure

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

/-- Logarithmic derivative of `Π (1 - c_i X)`. -/
theorem deriv_prod (c : Multiset ℂ) :
    derivative ℂ (c.map fun r => 1 - C r * X).prod =
      -((c.map fun r => 1 - C r * X).prod * psumSeries c) := by
  induction c using Multiset.induction_on with
  | empty => simp [psumSeries_zero, Derivation.map_one_eq_zero]
  | cons r c ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Derivation.leibniz, ih, deriv_one_sub, smul_eq_mul, smul_eq_mul,
      psumSeries_cons]
    have hg := one_sub_mul_geom r
    linear_combination (c.map fun r => 1 - C r * X).prod * hg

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

/-- Isolation identity: `c z₀ P(z₀) z₀ ^ m` is a fixed finite combination of shifted sums. -/
theorem isolate (s : Finset ℂ) (c : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ∈ s) (m : ℕ) :
    c z₀ * (isoPoly s z₀).eval z₀ * z₀ ^ m =
      ∑ k ∈ Finset.range ((isoPoly s z₀).natDegree + 1),
        (isoPoly s z₀).coeff k * ∑ z ∈ s, c z * z ^ (m + k) := by
  rw [← sum_isoPoly s c hz₀ m, sum_mul_eval_mul_pow]

/-! ### (a) Vanishing -/

/-! ### (b) Growth -/

/-! ### (d) Sign forms -/

/-! ### (c) Multisets and integer multiplicities -/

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

theorem coeff_zero_prod_one_sub (c : Multiset ℂ) :
    coeff 0 ((c.map fun r => 1 - C r * X).prod : PowerSeries ℂ) = 1 := by
  rw [← coe_prod_one_sub, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_multiset_prod, Multiset.map_map]
  simp

end PS

section Pic

end Pic

end RamanujanPetersson.PicDescent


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

section Field

variable {L : Type} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p] (e : ℕ)

theorem isConst_common {x y : L} (hx : IsConst (p ^ e) x) (hy : IsConst (p ^ e) y) :
    ∃ n, 0 < n ∧ x ^ p ^ (e * n) = x ∧ y ^ p ^ (e * n) = y := by
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨m, hm, hy⟩ := hy
  refine ⟨n * m, Nat.mul_pos hn hm, ?_, ?_⟩
  · rw [pow_mul]; exact isConst_pow_mul hx m
  · rw [pow_mul, mul_comm n m]; exact isConst_pow_mul hy n

end Field

section Res

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  (p e : ℕ) [hp : Fact p.Prime] [CharP K p]

variable {A K R0 p e}

/-- Constants are integral over any chart. -/
theorem isIntegral_of_isConst (he : 0 < e) {y : maxUnram A K} (hy : IsConst (p ^ e) y) : IsIntegral R0 y := by
  obtain ⟨n, hn, hyn⟩ := hy
  have hn1 : 1 < p ^ (e * n) := one_lt_pow_p (p := p) (Nat.mul_pos he hn)
  have hyp : y ^ (p ^ (e * n)) = y := by rw [pow_mul]; exact hyn
  by_cases h0 : y = 0
  · rw [h0]; exact isIntegral_zero
  · refine IsIntegral.of_pow (by omega : 0 < p ^ (e * n) - 1) ?_
    rw [pow_pred_eq_one hn1.le hyp h0]
    exact isIntegral_one

end Res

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

variable {k0 M}

theorem mem_levelField {m : ℕ} {x : M} : x ∈ levelField k0 M m ↔ x ^ (Fintype.card k0 ^ m) = x := by
  show x ∈ AlgHom.equalizer _ _ ↔ _
  rw [AlgHom.mem_equalizer, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  rfl

/-- A `k0`-compatible ring hom with values in `𝔽_{q^m}`, as a `k0`-algebra hom. -/
def toLevelHom {R0 : Type} [CommRing R0] [Algebra k0 R0] {m : ℕ} (χ : R0 →+* M)
    (hmem : ∀ r, χ r ∈ levelField k0 M m) (hχ : ∀ a, χ (algebraMap k0 R0 a) = algebraMap k0 M a) :
    R0 →ₐ[k0] levelField k0 M m :=
  { χ.codRestrict (levelField k0 M m) hmem with commutes' := fun a => Subtype.ext (hχ a) }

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

/-- Z1, integrality: a product `Π (1 - c_i X)` equal to `(1 - X)(1 - q X) Σ A_k X^k` with `A_k, q ∈ ℤ` comes from
an integer polynomial. -/
theorem exists_int_poly (A : ℕ → ℤ) (q : ℤ) (c : Multiset ℂ)
    (h : (c.map fun r => 1 - C r * X).prod =
      (1 - C 1 * X) * ((1 - C (q : ℂ) * X) * PowerSeries.mk fun k => (A k : ℂ))) :
    ∃ L : ℤ[X], L.map (Int.castRingHom ℂ) = (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod := by
  set S : PowerSeries ℤ := (1 - C 1 * X) * ((1 - C q * X) * PowerSeries.mk A) with hSdef
  have hS : PowerSeries.map (Int.castRingHom ℂ) S = (c.map fun r => 1 - C r * X).prod := by
    rw [h, hSdef, map_mul, map_mul, map_mk_int]
    simp [map_sub, PowerSeries.map_X]
  set p : ℂ[X] := (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod with hpdef
  refine ⟨trunc (p.natDegree + 1) S, ?_⟩
  ext k
  rw [Polynomial.coeff_map, coeff_trunc]
  split_ifs with hk
  · have h2 := congrArg (coeff k) hS
    rw [coeff_map, ← coe_prod_one_sub, ← hpdef, Polynomial.coeff_coe] at h2
    exact h2
  · have hlt : p.natDegree < k := by omega
    rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

end PS

/-- The coefficient of `X^#c` in `Π (1 - c_i X)` is `(-1)^#c Π c_i`. -/
theorem coeff_card_prod_one_sub (c : Multiset ℂ) :
    ((c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod).coeff (Multiset.card c) =
      (-1) ^ Multiset.card c * c.prod := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons r c ih =>
    have hlt : ((c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod).natDegree < Multiset.card c + 1 := by
      have := natDegree_prod_one_sub_le c
      omega
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.prod_cons,
      show (1 - Polynomial.C r * Polynomial.X) * (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod =
        (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod -
          Polynomial.C r * (Polynomial.X * (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod) by ring,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    ring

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

theorem one_sub_X_smul_mul_geomMat (A : Matrix n n R) :
    (1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C) * geomMat A = 1 := by
  have hW : ∀ i j, (A.map PowerSeries.C * geomMat A) i j = PowerSeries.mk fun k => (A ^ (k + 1)) i j :=
    fun i j => by rw [mapC_mul_geomMat]
  rw [sub_mul, one_mul, smul_mul_assoc]
  ext i j k
  rw [Matrix.sub_apply, Matrix.smul_apply, hW, smul_eq_mul]
  rcases k with _ | k
  · by_cases h : i = j <;> simp [geomMat, Matrix.one_apply, h]
  · by_cases h : i = j <;> simp [geomMat, Matrix.one_apply, h, PowerSeries.coeff_succ_X_mul]

theorem trace_geomMat_mul (A : Matrix n n R) :
    trace (geomMat A * A.map PowerSeries.C) = PowerSeries.mk fun k => trace (A ^ (k + 1)) := by
  rw [geomMat_mul_mapC]
  refine PowerSeries.ext fun k => ?_
  simp [Matrix.trace, Matrix.diag, map_sum]

end Mat

section Transfer

end Transfer

end RamanujanPetersson.CP4a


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

/-- `‖x - 1‖ < ‖n‖` gives `‖x ^ n - 1‖ = ‖n‖ ‖x - 1‖`. -/
theorem norm_pow_sub_one_eq {x : K} {n : ℕ} (h : ‖x - 1‖ < ‖(n : K)‖) :
    ‖x ^ n - 1‖ = ‖(n : K)‖ * ‖x - 1‖ := by
  have hn1 : ‖(n : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K n
  have hx : ‖x‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (lt_of_lt_of_le h hn1)
  have hT := lt_of_le_of_lt (norm_geom_sum_sub_le hx n) h
  have hS : ‖∑ i ∈ range n, x ^ i‖ = ‖(n : K)‖ := by
    rw [geom_sum_eq_natCast_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hT.ne',
      max_eq_left hT.le]
  rw [← geom_sum_mul, norm_mul, hS]

theorem norm_pow_sub_one_le_mul_max {x : K} (h : ‖x - 1‖ < 1) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ ‖x - 1‖ * max ‖(n : K)‖ ‖x - 1‖ := by
  have hx := norm_eq_one_of_norm_sub_one_lt_one h
  rw [← geom_sum_mul, norm_mul, mul_comm, geom_sum_eq_natCast_add]
  exact mul_le_mul_of_nonneg_left
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl (norm_geom_sum_sub_le hx n)))
    (norm_nonneg _)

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

end Lift

variable {G : Type*} [AddCommGroup G] {l : ℕ}

section Basis

variable (hdiv : ∀ y : G, ∃ z, l • z = y) {s : ℕ} (b1 : Fin s → G)

theorem tateBasis_pow_smul (hb1 : ∀ i, l • b1 i = 0) (N k : ℕ) (i : Fin s) :
    l ^ N • tateBasis hdiv b1 (N + k) i = tateBasis hdiv b1 k i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show N + 1 + k = (N + k) + 1 by ring, pow_succ, mul_smul, tateBasis_succ hdiv b1 hb1, ih]

variable (hb1 : ∀ i, l • b1 i = 0)

include hb1 in
theorem smul_sum_tateBasis_succ (N : ℕ) (c : Fin s → ℤ) :
    l • ∑ i, c i • tateBasis hdiv b1 (N + 1) i = ∑ i, c i • tateBasis hdiv b1 N i := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_comm, tateBasis_succ hdiv b1 hb1]

end Basis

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

theorem card_quot_span (x : ℤ_[l]) (hx : x ≠ 0) :
    Nat.card (ℤ_[l] ⧸ Ideal.span {x}) = l ^ x.valuation := by
  have e := PadicInt.unitCoeff_spec hx
  have : Ideal.span {x} = Ideal.span {(l : ℤ_[l]) ^ x.valuation} :=
    (congrArg (fun y => Ideal.span {y}) e).trans
      (Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hx).isUnit _)
  rw [this, card_quot_span_pow]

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

theorem geom_sum_eq_nsmul {a : ℕ} {Y F : R} (hY : Y = 1 + (l ^ (a + 2)) • F) :
    ∃ U : R, ∑ k ∈ range l, Y ^ k = l • (1 + l • U) := by
  choose Fk hFk using pow_eq_one_add_nsmul l hY
  refine ⟨l ^ a • ∑ k ∈ range l, Fk k, ?_⟩
  rw [sum_congr rfl (fun k _ => hFk k), sum_add_distrib, sum_const, card_range, ← smul_sum,
    smul_add, smul_smul, smul_smul]
  congr 2
  ring

end Ring

section Matrix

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

/-- `pi` restricted to `n • A`. -/
def endD (pi : A →+ A) (n : ℕ) : AddMonoid.End (smulHom A n).range :=
  (pi.comp (smulHom A n).range.subtype).codRestrict _ (fun x => map_mem_range_smulHom pi x.2)

theorem exists_card_eq_pow {l : ℕ} [Fact l.Prime] {V : Type*} [AddCommGroup V] [Finite V]
    (hV : ∀ x : V, l • x = 0) : ∃ s, Nat.card V = l ^ s := by
  let _ : Module (ZMod l) V := AddCommGroup.zmodModule hV
  exact exists_card_eq_pow_aux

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

/-- Pigeonhole on the remainders `X ^ k %ₘ P` modulo `l`. -/
theorem exists_norm_pow_sub_one_lt {l : ℕ} (hl : l.Prime) (hl1 : ‖(l : K)‖ < 1) {P : ℤ[X]} (hP : P.Monic)
    {x : K} (hx : aeval x P = 0) (hx1 : ‖x‖ = 1) : ∃ M, 0 < M ∧ ‖x ^ M - 1‖ < 1 := by
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun (k : ℕ) (i : Fin P.natDegree) => (((X ^ k %ₘ P).coeff i : ℤ) : ZMod l))
  have key : ∀ a b : ℕ, a < b → (∀ i : Fin P.natDegree,
      (((X ^ a %ₘ P).coeff i : ℤ) : ZMod l) = (((X ^ b %ₘ P).coeff i : ℤ) : ZMod l)) →
      ‖x ^ (b - a) - 1‖ < 1 := by
    intro a b hab hfab
    have hdvd : ∀ i, (l : ℤ) ∣ (X ^ b %ₘ P - X ^ a %ₘ P).coeff i := by
      intro i
      rw [coeff_sub]
      by_cases hi : i < P.natDegree
      · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hfab ⟨i, hi⟩)
      · have hz : ∀ k : ℕ, (X ^ k %ₘ P).coeff i = 0 := fun k =>
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_modByMonic_lt _ hP)
            (by rw [degree_eq_natDegree hP.ne_zero]; exact_mod_cast not_lt.mp hi))
        rw [hz, hz, sub_zero]
        exact dvd_zero _
    obtain ⟨S, hS⟩ := (C_dvd_iff_dvd_coeff _ _).mpr hdvd
    have heval : x ^ b - x ^ a = (l : K) * aeval x S := by
      have h1 := congrArg (aeval x) hS
      rw [map_sub, aeval_modByMonic_eq_self_of_root hx, aeval_modByMonic_eq_self_of_root hx] at h1
      simp only [map_pow, aeval_X, map_mul, aeval_C] at h1
      rw [h1]
      simp
    have hxa : x ^ b - x ^ a = x ^ a * (x ^ (b - a) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab.le, mul_one]
    have hnorm : ‖x ^ b - x ^ a‖ < 1 := by
      rw [heval, norm_mul]
      calc ‖(l : K)‖ * ‖aeval x S‖ ≤ ‖(l : K)‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_aeval_int_le_one S hx1.le) (norm_nonneg _)
        _ < 1 := by rwa [mul_one]
    rwa [hxa, norm_mul, norm_pow, hx1, one_pow, one_mul] at hnorm
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨b - a, by omega, key a b h (fun i => congrFun hfab i)⟩
  · exact ⟨a - b, by omega, key b a h (fun i => (congrFun hfab i).symm)⟩

end Ultra

section Res

end Res

section Main

end Main

end RamanujanPetersson.CoreA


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

instance neZero_lev (j : ℕ) : NeZero (lev j) := ⟨Nat.factorial_ne_zero _⟩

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

theorem mset_comp_perm {α : Type*} {n : ℕ} (a : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    mset (a ∘ σ) = mset a := by
  apply Sym.coe_injective
  rw [mset_coe, mset_coe, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Tuples with the same multiset of entries differ by a permutation. -/
theorem exists_perm_of_mset_eq {α : Type*} {n : ℕ} (f h : Fin n → α) (hfh : mset f = mset h) :
    ∃ σ : Equiv.Perm (Fin n), h = f ∘ σ := by
  classical
  have e1 : ∀ (u : Fin n → α) (x : α),
      Fintype.card {i // u i = x} = Multiset.count x (Finset.univ.val.map u) := by
    intro u x
    rw [Fintype.card_subtype, Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr (fun i _ => eq_comm)
  have hc : ∀ x, Fintype.card {i // h i = x} = Fintype.card {i // f i = x} := by
    intro x
    rw [e1, e1, ← mset_coe, ← mset_coe, hfh]
  refine ⟨Equiv.ofFiberEquiv (fun x => Fintype.equivOfCardEq (hc x)), ?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map _ i).symm

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymA_D =====
section

/-!
# S4-JacSymA, file D: `X^g` is integral

For `k` algebraically closed and `B` a finitely generated `k`-algebra that is a domain (an affine chart of an
integral curve), the coordinate ring `XPow k B g = ⨂[k] B` of `X^g` is a domain. Proof: `B ⊗[k] A` is a domain for
every `k`-algebra domain `A` (coordinates in a `k`-basis of `A`, evaluation at `k`-points of `B` and the
Nullstellensatz), and `X^(n+1) → B ⊗ X^n` is injective (it has the left inverse `B ⊗ X^n → X^(n+1)`).
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section liftFam

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}
  {S : Type*} [CommRing S] [Algebra k S]

theorem famML_apply (f : Fin n → (B →ₐ[k] S)) (b : Fin n → B) : famML f b = ∏ i, f i (b i) := by
  simp [famML, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

end liftFam

section cons

end cons

section domain

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B]

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]

omit [IsAlgClosed k] [IsDomain B] [Algebra.FiniteType k B] [IsDomain A] in
theorem repr_evPt (x : B →ₐ[k] k) (f : B ⊗[k] A) (i : Module.Free.ChooseBasisIndex k A) :
    (Module.Free.chooseBasis k A).repr (evPt x f) i =
      x ((Algebra.TensorProduct.basis B (Module.Free.chooseBasis k A)).repr f i) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => simp [evPt, Algebra.TensorProduct.basis_repr_tmul]
  | add f h hf hh => simp [hf, hh]

end domain

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_Crit =====
section

/-!
# S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`

`R` reduced of finite type over an algebraically closed field `k`. A map `μ` from the `k`-points of `R` to the
`k`-points of `Sym^n(B)` comes from a (unique) `k`-algebra map `Sym^n(B) → R` as soon as the pullback of every
norm `N(w)` is a function in `R`. Reason: `R` embeds into functions on its `k`-points (Nullstellensatz), and the
norms span `Sym^n(B)` (file O1). Also: values of `N(w)` and of the generic polynomial `E(w)` at a point `symPt a`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym Polynomial

section Crit

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]

theorem evPts_apply (r : R) (x : R →ₐ[k] k) : evPts (k := k) r x = x r := rfl

variable {S : Type*} [CommRing S] [Algebra k S]

theorem pullPts_apply (μ : (R →ₐ[k] k) → (S →ₐ[k] k)) (s : S) (x : R →ₐ[k] k) : pullPts μ s x = μ x s := rfl

end Crit

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Fam =====
section

/-!
# S4-JacLaw, file O6b: the Δ-ratio presentation in families

`c : Fin n → S` (coefficients in a `k`-algebra `S`, e.g. the kernel vector in `S_d`) and `h : Fin n → B`
give at each `k`-point `x` of `S` the section `secAt c h x = Σ_l x(c_l) h_l`. With `h_l L' ⊆ L` the
presentation matrices of `O4b` (`Pres`) become matrices over `S` (`famPres`, `famDet`), polynomial in `c`,
whose values at `x` are `presDet` and the `Δ_{X - w}` determinant at `secAt c h x` (`map_famPres`,
`map_famDet`); with `det_pres_charpoly` this is `C presDet * charpoly` (`map_famDet_eq`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Polynomial Module Matrix

section Fam

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]
variable {S : Type*} [CommRing S] [Algebra k S]
variable {n : ℕ} (c : Fin n → S) (h : Fin n → B)

variable {L L' : Submodule k B} (hhL : ∀ l, ∀ y ∈ L', h l * y ∈ L)

variable {a N : ℕ} (α : Basis (Fin a) k L') (β : Basis (Fin a ⊕ Fin N) k L)
variable {e : Fin N → B}

theorem map_famBlock (x : S →ₐ[k] k) :
    (famBlock c h hhL α β).map x =
      β.toMatrix fun b => (⟨secAt c h x * α b, secAt_mul_mem c h hhL x _ (α b).2⟩ : L) := by
  ext r b
  have hsum : (⟨secAt c h x * α b, secAt_mul_mem c h hhL x _ (α b).2⟩ : L) =
      ∑ l, x (c l) • (⟨h l * α b, hhL l _ (α b).2⟩ : L) := by
    apply Subtype.ext
    simp [secAt, Finset.sum_mul, smul_mul_assoc]
  rw [Basis.toMatrix_apply, hsum, map_sum]
  simp only [famBlock, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

end Fam

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Diag =====
section

/-!
# S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element

`C` a commutative `k`-algebra of finite dimension `N`, `w : C`, and `N` eigenvectors `v i` of multiplication by `w`
with pairwise distinct eigenvalues `lam i`. Then `v` is a basis (`eigBasis`), every `c : C` acts diagonally
(`mul_eigen : c * v j = eigChar j c • v j`), the `eigChar j : C →ₐ[k] k` are the only `k`-points of `C`
(`exists_eq_eigChar`), they separate elements (`eq_zero_of_eigChar`), and
`charpoly (lmul c) = ∏ j, (X - C (eigChar j c))` (`charpoly_lmul_eq`).
`exists_eigen_of_separable`: over an algebraically closed field a separable `charpoly (lmul w)` gives such data,
indexed by its roots. `prod_divByMonic_image`: exact division of products of linear factors.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Polynomial Module

section Diag

variable {k : Type*} [Field k] {C : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {w : C} {lam : ι → k} {v : ι → C} (hlam : Function.Injective lam) (hv : ∀ i, v i ≠ 0)
  (hwv : ∀ i, w * v i = lam i • v i) (hcard : Fintype.card ι = finrank k C)

omit [DecidableEq ι] in
@[simp] theorem coe_eigBasis : ⇑(eigBasis hlam hv hwv hcard) = v := Basis.coe_mk _ _

theorem repr_v (j : ι) : (eigBasis hlam hv hwv hcard).repr (v j) = Finsupp.single j 1 := by
  have h := (eigBasis hlam hv hwv hcard).repr_self j
  rwa [coe_eigBasis] at h

include hlam hv hwv hcard in
theorem mul_w_eq (y : C) :
    w * y = ∑ i, (lam i * (eigBasis hlam hv hwv hcard).repr y i) • v i := by
  conv_lhs => rw [← (eigBasis hlam hv hwv hcard).sum_repr y]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_eigBasis, mul_smul_comm, hwv i, smul_smul, mul_comm]

end Diag

section Sep

end Sep

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Uniq =====
section

/-!
# S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps

* `ptSet y`: the support of a `k`-point `y` of `Sym^n` (a finset); `symPt_eq_of_image_eq` (reduced points with the same
  support are equal).
* `padMap φ c hd : Sym^d → R` with points `x ↦ φ(x) + c` and `sumMap φ ψ : Sym^(n+m) → R` with points
  `x ↦ φ(x) + ψ(x)`, both by the morphism criterion `liftPts`.
* `span_h`: the basis `h` of a `NuData` spans `L(Hn) ∩ B`; `nu_unique`: the zero set of the kernel section does not
  depend on the choice data, only on `Hn` and on any `d` of its zeros; `nuSet_eq_of_sub`: `ν(A') = Z \ A'` whenever
  `A' ⊆ Z = Z(s)` for a good section `s` with the same pole divisor.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Pts

open Classical

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B]

theorem image_enumF {α : Type*} (T : Finset α) {m : ℕ} (h : T.card = m) :
    Finset.univ.image (enumF T h) = T :=
  Finset.eq_of_subset_of_card_le (fun φ hφ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hφ
      exact enumF_mem _ _ i)
    (by rw [Finset.card_image_of_injective _ (enumF_injective _ _), Finset.card_univ, Fintype.card_fin, h])

end Pts

section Morph

end Morph

section Uniq

namespace NuData

end NuData

end Uniq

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

variable {X P : Scheme.{u}} {Ω : P.Opens} {Φ : Ω.toScheme ⟶ P} [IsOpenImmersion Φ]
  {m : Ω.toScheme ⟶ X} {i : X ⟶ P} {π : P ⟶ X}

lemma TransData.fwd_i (H : TransData Ω Φ m i π) : trR i Ω ≫ m ≫ i = trR i Ω ≫ Φ :=
  (H.fwd (trR i Ω) (i ⁻¹ᵁ Ω).ι (trR_ι i Ω)).symm

lemma TransData.bwd_i (H : TransData Ω Φ m i π) :
    trS i Φ ≫ Ω.ι ≫ π ≫ i = trS i Φ ≫ Ω.ι := by
  have := (H.bwd (trS i Φ) (i ⁻¹ᵁ Φ.opensRange).ι (trS_Φ i Φ)).symm
  simpa only [Category.assoc] using this

/-- The forward translation `i⁻¹Ω ⟶ i⁻¹(range Φ)`, `x ↦ m(i x)`. -/
noncomputable def TransData.fwdHom (H : TransData Ω Φ m i π) :
    (i ⁻¹ᵁ Ω).toScheme ⟶ (i ⁻¹ᵁ Φ.opensRange).toScheme :=
  liftO _ (trR i Ω ≫ m) (fun x => by
    have e := congrArg (fun f => f x) H.fwd_i
    exact (Scheme.Hom.mem_preimage _).2 (Scheme.Hom.mem_opensRange.2 ⟨trR i Ω x, e.symm⟩))

end Generic

section Chunk

variable {k : Type u} [Field k] [IsAlgClosed k]

variable {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]

namespace StrictChunk

end StrictChunk

lemma secR_apply_fst (b : X) (hb : IsClosed {b}) (x : X) : pullback.fst sX sX (secR b hb x) = x := by
  change (secR b hb ≫ pullback.fst sX sX) x = x
  simp

lemma secR_apply_snd (b : X) (hb : IsClosed {b}) (x : X) : pullback.snd sX sX (secR b hb x) = b := by
  change (secR b hb ≫ pullback.snd sX sX) x = b
  rw [secR_snd]
  exact pointOfClosedPoint_apply sX b hb _

lemma secL_isClosed (a : X) (ha : IsClosed {a}) (x : X) (hx : IsClosed {x}) :
    IsClosed {secL (sX := sX) a ha x} :=
  isClosed_singleton_apply sX (pullback.fst sX sX ≫ sX) (secL a ha) (by simp) x hx

lemma secR_isClosed (b : X) (hb : IsClosed {b}) (x : X) (hx : IsClosed {x}) :
    IsClosed {secR (sX := sX) b hb x} :=
  isClosed_singleton_apply sX (pullback.fst sX sX ≫ sX) (secR b hb) (by simp) x hx

lemma isClosed_fst (z : (pullback sX sX : Scheme.{u})) (hz : IsClosed {z}) :
    IsClosed {pullback.fst sX sX z} :=
  isClosed_singleton_apply (pullback.fst sX sX ≫ sX) sX (pullback.fst sX sX) rfl z hz

lemma isClosed_snd (z : (pullback sX sX : Scheme.{u})) (hz : IsClosed {z}) :
    IsClosed {pullback.snd sX sX z} :=
  isClosed_singleton_apply (pullback.fst sX sX ≫ sX) sX (pullback.snd sX sX) pullback.condition.symm z hz

namespace StrictChunk

end StrictChunk

end Chunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacLaw_Sep =====
section

/-!
# S4-JacLaw, file O9 (part Sep): Lagrange elements, separating elements, reduced quotients

Pure algebra over a field `K` for a commutative `K`-algebra `B` and its `K`-points `B →ₐ[K] K`.

* `exists_sep_pair`, `exists_lagrange` (`e` with `φ e = 1`, `ψ e = 0` for the other points of `Z`), `exists_delta`.
* `exists_injOn` (`K` infinite): an element `w` taking distinct values on a finite set of points.
* `charpoly_eq_prod_of_card`: if `Z` consists of zeros of `s` and `#Z = dim B/(s)`, then multiplication by `w` on
  `B/(s)` has characteristic polynomial `∏_{φ ∈ Z} (X - φ w)`.
* `resultant_prod_ne_zero`: `Res(c ∏ (X - φ w0), its derivative)` (in degrees `#Z`, `#Z`) is nonzero when `w0` separates `Z`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

section Sep

variable {K : Type*} [Field K] {B : Type*} [CommRing B] [Algebra K B]

/-- A Lagrange element: `1` at `φ`, `0` at every other point of `Z`. -/
theorem exists_lagrange (Z : Finset (B →ₐ[K] K)) (φ : B →ₐ[K] K) :
    ∃ e : B, φ e = 1 ∧ ∀ ψ ∈ Z, ψ ≠ φ → ψ e = 0 := by
  classical
  choose u hu1 hu0 using fun ψ : {ψ : B →ₐ[K] K // ψ ≠ φ} => exists_sep_pair (Ne.symm ψ.2)
  refine ⟨∏ ψ ∈ Z.subtype (· ≠ φ), u ψ, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun ψ _ => hu1 ψ
  · intro ψ hψ hne
    rw [map_prod]
    exact Finset.prod_eq_zero (i := ⟨ψ, hne⟩) (Finset.mem_subtype.mpr hψ) (hu0 ⟨ψ, hne⟩)

end Sep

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

omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] in
include k in
lemma isClosed_val (U : X.Opens) (x : U) (hx : IsClosed {x}) : IsClosed {x.1} := by
  have := lft_opens (k := k) U
  exact isClosed_singleton_apply (U.toScheme ↘ Spec (.of k)) (X ↘ Spec (.of k)) U.ι rfl x hx

end Identity

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_Glue =====
section

/-!
# Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data

`PtGlue k X`: opens `V i j` of `X` (`V i i = ⊤`) and `k`-morphisms `t i j : V i j ⟶ V j i` with the
gluing identities checked at points. `PtGlue.toGlueData` turns it into a `Scheme.GlueData` whose charts are
all `X` (morphism identities follow from `ext_of_apply_eq`, since `X` is reduced, lft and separated over `k`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

namespace PtGlue

variable (D : PtGlue k X)

include D in
omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
lemma P_val (i j l : D.J) (p : (pullback (D.V i j).ι (D.V i l).ι : Scheme.{u})) :
    (pullback.fst (D.V i j).ι (D.V i l).ι p).1 = (pullback.snd (D.V i j).ι (D.V i l).ι p).1 :=
  congrArg (fun φ => φ p) (pullback.condition (f := (D.V i j).ι) (g := (D.V i l).ι))

omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
lemma t_cocycle_val (i j l : D.J) (a : D.V i j) (b : D.V j l) (hil : a.1 ∈ D.V i l)
    (hb : b.1 = (D.t i j a).1) : (D.t j l b).1 = (D.t i l ⟨a.1, hil⟩).1 := by
  have hm : (D.t i j a).1 ∈ D.V j l := by rw [← hb]; exact b.2
  have e : b = ⟨(D.t i j a).1, hm⟩ := Subtype.ext hb
  rw [e]
  exact D.t_cocycle i j l a.1 a.2 hil hm

/-- The triple-overlap transition map. -/
noncomputable def t' (i j l : D.J) :
    pullback (D.V i j).ι (D.V i l).ι ⟶ pullback (D.V j l).ι (D.V j i).ι :=
  pullback.lift
    (liftO (D.V j l) (pullback.fst _ _ ≫ D.t i j ≫ (D.V j i).ι) (fun p => by
      have hil : (pullback.fst (D.V i j).ι (D.V i l).ι p).1 ∈ D.V i l := by
        rw [D.P_val]; exact (pullback.snd (D.V i j).ι (D.V i l).ι p).2
      exact D.t_mem i j l _ (pullback.fst (D.V i j).ι (D.V i l).ι p).2 hil))
    (pullback.fst _ _ ≫ D.t i j)
    ((liftO_ι _ _ _).trans (Category.assoc _ _ _).symm)

end PtGlue

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Ext =====
section

/-!
# Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise

* `G_ext`: two `k`-morphisms from a reduced `k`-scheme locally of finite type into `G H` that agree on closed
  points are equal (the charts of `G H` are separated, `G H` itself need not be known separated);
* `glueG`: morphisms into `G H` on the members of a family of open immersions covering the closed points glue,
  once they agree on closed points;
* `PtT`, `lamT`: total versions of `Pt` and `lamB` (value `1` away from closed points).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

section Ext

end Ext

section Glue

variable {T : Scheme.{u}} [IsReduced T] (sT : T ⟶ Spec (.of k)) [LocallyOfFiniteType sT] {J : Type u} (P : J → Scheme.{u}) (j : ∀ i, P i ⟶ T) [∀ i, IsOpenImmersion (j i)]

/-- The open cover of `T` by the `j i`, when their ranges contain every closed point. -/
noncomputable def coverOfClosed (hcov : ∀ t, IsClosed {t} → ∃ i, ∃ p : P i, j i p = t) : T.OpenCover :=
  Scheme.Cover.mkOfCovers J P j (by
    haveI : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace sT
    have htop : (⨆ i, (j i).opensRange) = ⊤ := by
      refine top_unique (opens_le_of_closedPoints _ _ fun t _ ht => ?_)
      obtain ⟨i, p, hp⟩ := hcov t ht
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, Scheme.Hom.mem_opensRange.2 ⟨p, hp⟩⟩
    intro t
    have ht : t ∈ (⨆ i, (j i).opensRange) := by rw [htop]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 ht
    obtain ⟨p, hp⟩ := Scheme.Hom.mem_opensRange.1 hi
    exact ⟨i, p, hp⟩)

end Glue

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Uniq =====
section

/-!
# Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`

* `Y_ext`: `k`-maps from a reduced lft `k`-scheme to a separated lft `k`-scheme agreeing on closed points agree;
* `glueY`: pointwise gluing of `k`-maps into a separated lft `k`-scheme `Y` (the `glueG` of B0 for any target);
* `hom_ext_ι1`: `k`-maps from `G` to a separated lft `k`-scheme are determined on the dense open `ι 1 : X ⟶ G`;
* `iso_ext_ι1`, `eq_id_of_ι1`: an isomorphism out of `G` is unique given its restriction to `X`, and a `k`-endomorphism
  of `G` fixing `X` is the identity ("unique up to unique isomorphism").
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

section GlueY

variable {T Y : Scheme.{u}} [IsReduced T] (sT : T ⟶ Spec (.of k)) [LocallyOfFiniteType sT]
  (sY : Y ⟶ Spec (.of k)) [IsSeparated sY] [LocallyOfFiniteType sY]

variable {J : Type u} (P : J → Scheme.{u}) (j : ∀ i, P i ⟶ T) [∀ i, IsOpenImmersion (j i)] (φ : ∀ i, P i ⟶ Y) (hφ : ∀ i, φ i ≫ sY = j i ≫ sT) (hcomp : ∀ i i' (p : P i) (p' : P i'), IsClosed {p} → IsClosed {p'} → j i p = j i' p' → φ i p = φ i' p')

include hφ hcomp in
lemma glueY_compat (a b : J) :
    pullback.fst (j a) (j b) ≫ φ a = pullback.snd (j a) (j b) ≫ φ b := by
  haveI : IsReduced (pullback (j a) (j b)) := isReduced_of_isOpenImmersion (pullback.fst (j a) (j b) ≫ j a)
  refine Y_ext (pullback.fst (j a) (j b) ≫ j a ≫ sT) sY _ _ ?_ ?_ ?_
  · rw [Category.assoc, hφ]
  · rw [Category.assoc, hφ, pullback.condition_assoc]
  · intro r hr
    have h1 : IsClosed {pullback.fst (j a) (j b) r} :=
      isClosed_singleton_apply (pullback.fst (j a) (j b) ≫ j a ≫ sT) (j a ≫ sT) _ rfl r hr
    have h2 : IsClosed {pullback.snd (j a) (j b) r} :=
      isClosed_singleton_apply (pullback.fst (j a) (j b) ≫ j a ≫ sT) (j b ≫ sT) _
        (by rw [← pullback.condition_assoc]) r hr
    have e : j a (pullback.fst (j a) (j b) r) = j b (pullback.snd (j a) (j b) r) :=
      congrArg (fun ψ => ψ r) (pullback.condition (f := j a) (g := j b))
    exact hcomp a b _ _ h1 h2 e

end GlueY

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_GPt =====
section

/-!
# Group chunk B6, part 2a (unit S4-JacChunkB): `k`-points and translations of a group scheme `G'` over `k`

For `G' : Over (Spec k)` locally of finite type (`k` algebraically closed), `k`-points `𝟙_ ⟶ G'` form a group when
`G'` is a group object (`open MonObj`). This file gives:
* `ev a`: the closed point named by a `k`-point; `ev_inj`, `kp` (the `k`-point at a closed point), `ev_kp`, `kp_ev`;
* `ev_mul`: the product of `k`-points is `μ` at the closed point of `G' ×_k G'` with the two coordinates;
* `tr θ = (toUnit ≫ θ) * 𝟙 : G' ⟶ G'` (left translation), `kp_tr : a ≫ tr θ = θ * a`, `tr_tr`, `tr_one`, `trIso`,
  `tr_ev : (tr θ).left (ev a) = ev (θ * a)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory MonObj

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

namespace GrpPt

variable (G' : Over (Spec (.of k))) [LocallyOfFiniteType G'.hom]

lemma isClosed_ev (a : 𝟙_ (Over (Spec (.of k))) ⟶ G') : IsClosed {ev G' a} :=
  isClosed_singleton_apply (𝟙 (Spec (.of k))) G'.hom a.left (Over.w a) _ (isClosed_specPt _)

end GrpPt

end RamanujanPetersson.JacChunk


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

theorem uc_mul_wt_mem (hx : Transcendental k x) {A D : Finset k} {c0 d : k} (hc0 : c0 ∈ A) (hd : d ∈ D) :
    uc x d * wt x c0 D ∈ polyA x A := by
  classical
  rw [wt, ← Finset.mul_prod_erase D _ hd, ← mul_assoc, ← mul_assoc]
  have h1 : uc x d * (x - algebraMap k F d) = 1 := inv_mul_cancel₀ (sub_ne_zero_of_tr hx d)
  rw [h1, one_mul]
  exact Subalgebra.mul_mem _ (uc_mem_polyA x hc0) (wt_mem hx hc0 _)

theorem wt_mem_chartRing (hx : Transcendental k x) {A : Finset k} {c0 : k} (hc0 : c0 ∈ A) (D : Finset k) :
    wt x c0 D ∈ chartRing x A :=
  polyA_le_chartRing x A (wt_mem hx hc0 D)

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

theorem not_isField_chartRing_single (hx : Transcendental k x) (c : k) : ¬IsField (chartRing x {c}) := by
  have key : ∀ P : Subalgebra k F, P = Algebra.adjoin k {uc x c} →
      ¬IsField ((integralClosure P F).restrictScalars k) := by
    intro P hP h
    subst hP
    have hinj : Function.Injective
        (algebraMap (Algebra.adjoin k {uc x c}) (integralClosure (Algebra.adjoin k {uc x c}) F)) := by
      intro a b hab
      apply Subtype.ext
      have := congrArg Subtype.val hab
      simpa using this
    exact not_isField_adjoin_uc hx c ((Algebra.IsIntegral.isField_iff_isField hinj).mpr h)
  exact key _ (polyA_singleton x c)

variable [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F]

theorem finite_integralClosure_uc (hx : Transcendental k x) (c : k) :
    Module.Finite (Algebra.adjoin k {uc x c}) (integralClosure (Algebra.adjoin k {uc x c}) F) := by
  have hK : k⟮uc x c⟯ = k⟮x⟯ := adjoin_uc_eq hx c
  have : FiniteDimensional k⟮uc x c⟯ F := hK ▸ inferInstance
  have : Algebra.IsSeparable k⟮uc x c⟯ F := hK ▸ inferInstance
  have := isPrincipalIdealRing_adjoin_uc hx c
  exact IsIntegralClosure.finite (Algebra.adjoin k {uc x c}) k⟮uc x c⟯ F _

theorem isDedekindDomain_chartRing_single (hx : Transcendental k x) (c : k) : IsDedekindDomain (chartRing x {c}) := by
  have hK : k⟮uc x c⟯ = k⟮x⟯ := adjoin_uc_eq hx c
  have : FiniteDimensional k⟮uc x c⟯ F := hK ▸ inferInstance
  have : Algebra.IsSeparable k⟮uc x c⟯ F := hK ▸ inferInstance
  have := isPrincipalIdealRing_adjoin_uc hx c
  have key : ∀ P : Subalgebra k F, P = Algebra.adjoin k {uc x c} →
      IsDedekindDomain ((integralClosure P F).restrictScalars k) := by
    intro P hP
    subst hP
    exact integralClosure.isDedekindDomain (Algebra.adjoin k {uc x c}) k⟮uc x c⟯ F
  exact key _ (polyA_singleton x c)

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

/-- The `K`-algebra endomorphism `X ↦ 1/(X - c)` of `K(X)`. -/
noncomputable def tau (c : K) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (aeval (mobU K c)) (le_comap_mobU K c)

theorem tau_algebraMap (c : K) (p : K[X]) :
    tau K c (algebraMap K[X] (RatFunc K) p) = aeval (mobU K c) p := by
  have h := RatFunc.liftAlgHom_apply_div (aeval (mobU K c)) (le_comap_mobU K c) p 1
  simp only [map_one, div_one] at h
  exact h

end Mob

section Syn

variable (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F]
  [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] (c : K)

/-- The new structure map `K(X) → F`, `X ↦ 1/(x - c)`. -/
noncomputable def synMap : RatFunc K →+* SynF K F c :=
  (algebraMap (RatFunc K) F).comp (tau K c).toRingHom

noncomputable instance : Algebra (RatFunc K) (SynF K F c) := (synMap K F c).toAlgebra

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

theorem ucPoly_surjective : Function.Surjective (ucPoly (F := F) c) := by
  rintro ⟨y, hy⟩
  have hy' : y ∈ Algebra.adjoin K {JacSym.uc (algebraMap K[X] F X) c} := by
    simpa [JacSym.polyA, Finset.coe_singleton, Set.image_singleton] using hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨p, rfl⟩ := hy'
  exact ⟨p, Subtype.ext (ucPoly_coe c p)⟩

end RfinSyn

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJVal =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values

* `specO K R`, `kptO x` (the `K`-point of `Spec R` at `x : R →ₐ[K] K`), `SpecMap_closedPoint`.
* `jMap φ : Spec R ⟶ J` (`Spec φ ≫ jX0`); its `K`-points have value `ψ(x ∘ φ)` (`jacPicEquiv_jMap`).
* `ajCls P0 Q = [Q] - [P0] ∈ Pic⁰`, `ajK P0 Q = jacPicEquiv⁻¹ (ajCls P0 Q)`, `ajPt P0 Q` (its point of `J`).
* **`ajMap P0 φ κ = const (κ - [Θ] - [P0]) * (jMap φ)⁻¹`** (group law on `Spec R ⟶ J`), with value
  `ajK P0 Q` at every `K`-point `x` with `ψ(x ∘ φ) = κ - [Θ] - [Q]` (`kptO_ajMap`, `ajMap_kpt`).
* **`ajPiece P0 c0 D c := ajMap P0 (lawMapP c0 D c) (kapP c0 D c)`** on the piece `Spec LocR`: value `ajPt P0 Q`
  (value lemmas for the piece: next file; see NOTES session 19).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section SpecPt

variable {K : Type u} [Field K]

theorem SpecMap_closedPoint {A : Type u} [CommRing A] [Algebra K A] (x : A →ₐ[K] K) :
    Spec.map (CommRingCat.ofHom (x : A →+* K)) (IsLocalRing.closedPoint K) = kpt x :=
  PrimeSpectrum.ext (R := A) (Ideal.ext fun a => by
    rw [kpt_asIdeal, RingHom.mem_ker]
    change (x : A →+* K) a ∈ IsLocalRing.maximalIdeal K ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    rfl)

end SpecPt

section JMap

end JMap

section Piece

open Classical

end Piece

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Cover =====
section

/-!
# S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)

`toSpecK` is induced by the `k`-algebra structures of the charts. It is locally of finite type (the chart rings are
finitely generated). `Sym^g X` is quasi-compact: for any `g + 1` distinct `c_j ∈ k` the singleton charts `{c_j}` cover
it. Algebraic core: for a prime `p` of `Sym^g B_A` some `N w_{c_j} ∉ p`, because a prime of `B_A` contains at most one of
the elements `w_c = (x - c)/(x - c0) = 1 + (c0 - c)/(x - c0)` (lying over + pigeonhole on the `g` factors).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace RamanujanPetersson.JacSym

section CoverAlg

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F}

theorem wt_singleton_eq (hx : Transcendental k x) (c0 c : k) :
    wt x c0 {c} = 1 + algebraMap k F (c0 - c) * uc x c0 := by
  rw [wt, Finset.prod_singleton, sub_mul_uc hx]

end CoverAlg

section CoverScheme

universe u

end CoverScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Sep =====
section

/-!
# S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)

Template: Mathlib `ProjectiveSpectrum/Proper.lean` (`isSeparated`). For charts `A, A'` the overlap of `Spec S_A` and
`Spec S_A'` in `Sym^g X` is `Spec S_{A ∪ A'}` (`isPullback_ι_ι`, from `ι_eq_ι_iff`), and
`S_A ⊗_k S_A' → S_{A ∪ A'}` is surjective: `S_{A ∪ A'} = S_A[1/N w]` and `1/N w = N(1/w)` comes from `S_A'`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section SepAlg

end SepAlg

section SepScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) [hx : Fact (Transcendental k x)]

/-- The chart `A ∪ A'`, i.e. the overlap of the charts `A` and `A'`. -/
abbrev unionIdx [DecidableEq k] (i j : (ChartIdx k)ᵒᵖ) : ChartIdx k :=
  ⟨i.unop.1 ∪ j.unop.1, i.unop.2.mono Finset.subset_union_left⟩

end SepScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacFrob_Setup =====
section

/-!
# S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`

`kbar = algebraicClosure Fq Ω` (an algebraic closure of `Fq`), `Fbar = F(kbar)` inside `Ω`, with the algebra
structures over `kbar`, `kbar[X]` and `RatFunc kbar` (`X ↦ x`) needed by `JacComplete.Jac kbar Fbar`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial RamanujanPetersson.PicDescent

section Setup

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

instance isAlgClosed_kbar [IsAlgClosed Ω] : IsAlgClosed (kbar Fq Ω) := IsAlgClosure.isAlgClosed Fq

section FF

end FF

end Setup

end RamanujanPetersson.JacFrob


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

theorem lev_dvd_lev {i j : ℕ} (h : i ≤ j) : lev i ∣ lev j :=
  Nat.factorial_dvd_factorial (Nat.succ_le_succ h)

end Lev

section Sig

end Sig

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_SigPl =====
section

/-!
# S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`

* `frK : k-bar ≃+* k-bar`, `c ↦ c ^ q`; `ratFr ρ` and `oinfMap ρ`: a ring endomorphism `ρ` of `K`
  acting coefficientwise on `K(x)` and on `O_∞(K)`;
* `sigRfin, sigRinf`: the arithmetic Frobenius `σ` preserves `Rfin` and `Rinf` (semilinearly);
* `sigPl : Place ≃ Place` with `ord_sigPl : (sigPl P).ord f = P.ord (σ⁻¹ f)` (so `sigPl = σ_*`);
* `sigD := Finsupp.domCongr sigPl` with `div_sig : div (σ f) = sigD (div f)` and `deg_sigD`;
* `sigPic : PicK ≃+ PicK` with `sigPic_mk`, `degPicK_sigPic`, `sigPic_mem_Pic0K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places RamanujanPetersson.JacComplete

section Generic

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]

theorem ratFr_div (ρ : K →+* K) (p d : K[X]) :
    ratFr ρ (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) d) =
      algebraMap K[X] (RatFunc K) (p.map ρ) / algebraMap K[X] (RatFunc K) (d.map ρ) :=
  RatFunc.map_apply_div _ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (Polynomial.map_injective _ ρ.injective)) p d

end Generic

section Frob

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω]

/-- The `q`-power Frobenius of `k-bar` (bijective: `k-bar` is algebraic over `Fq`). -/
noncomputable def frK : kbar Fq Ω ≃+* kbar Fq Ω :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic Fq (kbar Fq Ω)).toRingEquiv

end Frob

section Transport

end Transport

section SigPl

end SigPl

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrR =====
section

/-!
# S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`

* generic: `ratHom ρ : K(x) →+* K'(x)`, `oinfHom ρ`, `gen_comp_poly/rat/oinf`, `gen_int_fin/inf`
  (a map of function fields compatible with `ρ` on constants and fixing `x` preserves integrality);
* `incL j : Lc (lev j) →+* k-bar`, `incF j : Fc (lev j) →+* F-bar`;
* `finR j : Rfin (Fc (lev j)) →+* Rfin (F-bar)`, `infR j` likewise (injective);
* **`exists_finR`, `exists_infR`**: every element of `Rfin (F-bar)` (`Rinf (F-bar)`) comes from a level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section Gen

variable {K K' : Type*} [Field K] [Field K'] [DecidableEq (RatFunc K)] [DecidableEq (RatFunc K')]
variable {L L' : Type*} [Field L] [Field L'] [Algebra K L] [Algebra K[X] L] [Algebra (RatFunc K) L]
  [IsScalarTower K[X] (RatFunc K) L] [IsScalarTower K K[X] L]
  [Algebra K' L'] [Algebra K'[X] L'] [Algebra (RatFunc K') L']
  [IsScalarTower K'[X] (RatFunc K') L'] [IsScalarTower K' K'[X] L']

theorem ratHom_div (ρ : K →+* K') (p d : K[X]) :
    ratHom ρ (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) d) =
      algebraMap K'[X] (RatFunc K') (p.map ρ) / algebraMap K'[X] (RatFunc K') (d.map ρ) :=
  RatFunc.map_apply_div _ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (Polynomial.map_injective _ ρ.injective)) p d

end Gen

section Lev

end Lev

end RamanujanPetersson.JacFrob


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

theorem mem_numKer {I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ} {u : M} :
    u ∈ numKer I ↔ ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i u) = 0 :=
  Iff.rfl

variable (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ)

/-- Adding a numerically trivial class does not change the self-intersection. -/
theorem map_add_of_mem {u : M} (hu : u ∈ numKer I) (y : M) :
    I (fun _ => u + y) = I (fun _ => y) := by
  have h := I.map_add_univ (fun _ => u) (fun _ => y)
  rw [show ((fun _ : Fin g => u) + fun _ => y) = fun _ => u + y from rfl] at h
  rw [h, Finset.sum_eq_single (∅ : Finset (Fin g))]
  · simp
  · intro s _ hs
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have he : Function.update (s.piecewise (fun _ => u) (fun _ => y)) i u =
        s.piecewise (fun _ => u) (fun _ => y) :=
      Function.update_eq_self_iff.mpr (by simp [Finset.piecewise_eq_of_mem _ _ _ hi])
    rw [← he]
    exact hu _ i
  · intro h
    exact absurd (Finset.mem_univ _) h

end RamanujanPetersson.DegPoly


end

-- ===== S4.Def_RP_JacDivisors_I =====
section

/-!
# S4-JacDivisors I (O12 bridges: orders of sections at codimension-one points, affine charts)
* `ord_algebraMap_stalk`: `ord_z b = length (O_z ⧸ b)` for `b` in the stalk at a codimension-one point.
* `ord_germ_pos`: a nonzero section vanishing at `z` has positive order there.
* `ord_germ_eq_one`: a section whose germ generates the maximal ideal has order one.
* affine chart dictionary: `fromSpec_mem_basicOpen_iff`, `coheight_fromSpec`, `fromSpec_specializes_iff`,
  `fromSpec_mem`, `exists_fromSpec_eq`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

variable {X : Scheme.{u}}

section
variable [IsIntegral X] [IsLocallyNoetherian X]

lemma ord_algebraMap_stalk_pos {z : X} (hz : coheight z = 1) {b : X.presheaf.stalk z} (hb : b ≠ 0)
    (hbm : b ∈ maximalIdeal (X.presheaf.stalk z)) :
    0 < Scheme.ord (algebraMap (X.presheaf.stalk z) X.functionField b) z := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Ring.ord_ne_top (R := X.presheaf.stalk z) (mem_nonZeroDivisors_of_ne_zero hb))
  rw [ord_algebraMap_stalk hz hb hn.symm]
  have hnt : Nontrivial (X.presheaf.stalk z ⧸ Ideal.span {b}) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun h =>
      (maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hbm)))
  have hpos : 0 < Ring.ord (X.presheaf.stalk z) b := Module.length_pos
  rw [← hn] at hpos
  exact_mod_cast hpos

lemma ord_algebraMap_stalk_eq_one {z : X} (hz : coheight z = 1) {b : X.presheaf.stalk z}
    (hb : b ≠ 0) (hbm : Ideal.span {b} = maximalIdeal (X.presheaf.stalk z)) :
    Scheme.ord (algebraMap (X.presheaf.stalk z) X.functionField b) z = 1 := by
  have h1 : Ring.ord (X.presheaf.stalk z) b = ((1 : ℕ) : ℕ∞) := by
    have : IsSimpleModule (X.presheaf.stalk z) (X.presheaf.stalk z ⧸ Ideal.span {b}) := by
      rw [hbm]
      exact isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal _))
    show Module.length _ _ = _
    rw [Module.length_eq_one]
    rfl
  exact_mod_cast ord_algebraMap_stalk hz hb h1

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_K =====
section

/-!
# S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
* `ord_inv'`, `ord_zpow`, `ord_prod_zpow`: `ord` turns finite products of powers into sums.
* `exists_isOpen_eq_zero_of_specializes`: a cycle vanishing at every generalization of `x` vanishes near `x`.
* `exists_uniformizer`: for a codimension-one generalization `z` of `x = fromSpec y` with `O_x` a UFD there is
  a section `r` with `ord_w r = δ_{wz}` at every codimension-one generalization `w` of `x`.
* `exists_locally_principal`: a Weil divisor equals `div f` on a neighbourhood of a point with factorial stalk.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

variable {X : Scheme.{u}}

section
variable [IsIntegral X] [IsLocallyNoetherian X]

lemma ord_zpow {f : X.functionField} (hf : f ≠ 0) (z : X) (n : ℤ) :
    Scheme.ord (f ^ n) z = n * Scheme.ord f z := by
  refine Int.induction_on n ?_ ?_ ?_
  · rw [zpow_zero, ord_one, zero_mul]
  · intro k ih
    rw [zpow_add_one₀ hf, Scheme.ord_mul (zpow_ne_zero _ hf) hf, ih]; ring
  · intro k ih
    rw [zpow_sub_one₀ hf, Scheme.ord_mul (zpow_ne_zero _ hf) (inv_ne_zero hf), ih, ord_inv' hf]
    ring

end

end RamanujanPetersson.JacDivisors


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

theorem ffMap_id (X : Scheme.{u}) [IrreducibleSpace X] : ffMap (𝟙 X) = 𝟙 _ := by
  simp [ffMap]

theorem ffMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IrreducibleSpace X]
    [IrreducibleSpace Y] [IrreducibleSpace Z] [IsDominant f] [IsDominant g] :
    ffMap (f ≫ g) = ffMap g ≫ ffMap f := by
  simp only [ffMap, Category.assoc]
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_assoc, TopCat.Presheaf.stalkSpecializes_comp_assoc,
    Scheme.Hom.stalkMap_comp]
  rfl

/-- `K(X)` as a `K(Y)`-algebra through `f^*` (a `def`, never an instance). -/
noncomputable abbrev ffAlgebra {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] [IsDominant f] : Algebra Y.functionField X.functionField :=
  (ffMap f).hom.toAlgebra

end RamanujanPetersson.IsogDegA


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
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (φ : X ⟶ Y) [IsDominant φ]

/-- The pull-back of rational functions restricts to the stalk maps. -/
lemma ffMap_algebraMap (x : X) (a : Y.presheaf.stalk (φ x)) :
    (ffMap φ).hom (algebraMap _ Y.functionField a) =
      algebraMap _ X.functionField (φ.stalkMap x a) := by
  have h : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have key : Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial :
      genericPoint Y ⤳ φ x) ≫ ffMap φ = φ.stalkMap x ≫ X.presheaf.stalkSpecializes h := by
    rw [← Scheme.Hom.stalkSpecializes_stalkMap, ffMap, TopCat.Presheaf.stalkSpecializes_comp_assoc]
  exact congrArg (fun g => g.hom a) key

lemma ffMap_ne_zero {f : Y.functionField} (hf : f ≠ 0) : (ffMap φ).hom f ≠ 0 :=
  (map_ne_zero_iff _ (ffMap φ).hom.injective).mpr hf

end

section
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

lemma ord_algebraMap_isUnit (x : X) {u : X.presheaf.stalk x} (hu : IsUnit u) :
    Scheme.ord (algebraMap _ X.functionField u) x = 0 := by
  by_cases hx : coheight x = 1
  · have := ord_algebraMap_stalk hx (b := u) hu.ne_zero (n := 0) (by rw [Ring.ord_of_isUnit hu]; rfl)
    simpa using this
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _

end

section

end

section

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

/-- O-e: elements of the stalk at a codimension-one point have nonnegative order there. -/
lemma ord_algebraMap_nonneg [IsIntegral X] [IsLocallyNoetherian X] {z : X} (hz : coheight z = 1)
    (b : X.presheaf.stalk z) :
    0 ≤ Scheme.ord (algebraMap (X.presheaf.stalk z) X.functionField b) z := by
  by_cases hb : b = 0
  · simp [hb]
  have : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Ring.ord_ne_top (R := X.presheaf.stalk z) (mem_nonZeroDivisors_of_ne_zero hb))
  rw [ord_algebraMap_stalk hz hb hn.symm]
  exact_mod_cast Nat.zero_le n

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
variable {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y] (f : C ⟶ Y)

lemma fpull_one : fpull f 1 = 1 := by
  rw [← map_one (algebraMap (Y.presheaf.stalk (f (genericPoint C))) Y.functionField), fpull_algebraMap,
    map_one]

/-- On the stalk at `f x`, `fpull` is the stalk map at `x`. -/
lemma fpull_algebraMap_at (x : C) (a : Y.presheaf.stalk (f x)) :
    fpull f (algebraMap _ Y.functionField a) =
      algebraMap _ C.functionField ((f.stalkMap x).hom a) := by
  rw [← algebraMap_stalkSpecializes (xi_specializes f x) a, fpull_algebraMap]
  exact f.stalkSpecializes_stalkMap_apply (genericPoint C) x
    ((genericPoint_spec C).specializes trivial) a

lemma fpull_mul (u v : Y.presheaf.stalk (f (genericPoint C))) :
    fpull f (algebraMap _ Y.functionField u * algebraMap _ Y.functionField v) =
      fpull f (algebraMap _ Y.functionField u) * fpull f (algebraMap _ Y.functionField v) := by
  rw [← map_mul, fpull_algebraMap, fpull_algebraMap, fpull_algebraMap, map_mul]

lemma fpull_ne_zero {u : Y.presheaf.stalk (f (genericPoint C))} (hu : IsUnit u) :
    fpull f (algebraMap _ Y.functionField u) ≠ 0 := by
  rw [fpull_algebraMap]
  exact (hu.map _).ne_zero

end

section

end

section

end

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Det =====
section

/-!
# S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
General facts on `fpull` (pull-back of rational functions regular at `f (η_C)`):
* `algebraMap_generic`, `fpull_id`;
* `fpull_fpull`: pulling back twice through stalks;
* **`fpull_det`**: the determinant of a matrix of pulled-back functions is regular at `ℓ (η_C)` and its
  pull-back along `ℓ` is the determinant of the composite pull-backs; `fpull_det_eq`;
* `isUnit_of_stalkMap_ne_zero`, **`avoid_div_of_isUnit`** (for `cpull_div`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory Order Topology RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare

universe u

section Gen

variable {C P X : Scheme.{u}} [IsIntegral C] [IsIntegral P] [IsIntegral X]

lemma fpull_id (g : X.functionField) : fpull (𝟙 X) g = g := by
  have h := fpull_algebraMap (𝟙 X) (g : X.presheaf.stalk ((𝟙 X : X ⟶ X) (genericPoint X)))
  have e1 : algebraMap (X.presheaf.stalk ((𝟙 X : X ⟶ X) (genericPoint X))) X.functionField g = g :=
    algebraMap_generic g
  have e2 : ((𝟙 X : X ⟶ X).stalkMap (genericPoint X)).hom g = g := by
    rw [Scheme.Hom.stalkMap_id]
    rfl
  rw [e1] at h
  exact h.trans e2

end Gen

section Av

end Av

end RamanujanPetersson.ThetaCube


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

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

theorem transl_comp_transl (a b : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    transl A a ≫ transl A b = transl A (a * b) := by
  rw [comp_transl, transl, transl, comp_mul, _root_.mul_assoc]

theorem point_comp_transl (c a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    c ≫ transl A a = c * a := by
  rw [comp_transl, toUnit_unit, Category.id_comp]

/-- A homomorphism intertwines translations. -/
theorem transl_comp_hom (φ : A ⟶ A) [IsMonHom φ] (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    transl A a ≫ φ = φ ≫ transl A (a ≫ φ) := by
  rw [comp_transl, transl, mul_comp, Category.id_comp, Category.assoc]

end Group

section Points

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

variable [IsAlgClosed k] [LocallyOfFiniteType A.hom]

theorem exists_pt_eq (z : A.left) (hz : IsClosed {z}) : ∃ c, pt A c = z :=
  ⟨(ptEquiv A).symm ⟨z, hz⟩, by rw [← ptEquiv_apply, Equiv.apply_symm_apply]⟩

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

theorem isIso_ltransl_left (w : 𝟙_ (Over (Spec (.of k))) ⟶ A) : IsIso (ltransl A w).left :=
  ⟨⟨(ltransl A w⁻¹).left, by
    rw [← Over.comp_left, ltransl_comp_ltransl, _root_.inv_mul_cancel, ltransl_one, Over.id_left], by
    rw [← Over.comp_left, ltransl_comp_ltransl, _root_.mul_inv_cancel, ltransl_one, Over.id_left]⟩⟩

theorem ltransl_pt (c w : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (ltransl A w).left (pt A c) = pt A (w * c) := by
  rw [← pt_comp, point_comp_ltransl]

theorem coe_support_Zid {g : ℕ} (D : Fin g → A.left.IdealSheafData)
    (a : Fin g → (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    ((Zid A D a).support : Set A.left) = ⋂ i, (transl A (a i)).left ⁻¹' (D i).support := by
  ext x
  simp [Zid]

end Left

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [LocallyOfFiniteType A.hom]

omit [GrpObj A] in
/-- A nonempty locally closed set contains a `k`-point (Jacobson). -/
theorem exists_pt_mem (F : Set A.left) (hF : IsLocallyClosed F) (hne : F.Nonempty) :
    ∃ w, pt A w ∈ F := by
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  obtain ⟨z, hzF, hz⟩ := nonempty_inter_closedPoints hne hF
  obtain ⟨w, rfl⟩ := exists_pt_eq A z hz
  exact ⟨w, hzF⟩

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

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem proj_last (n : ℕ) : proj A (n + 1) (Fin.last n) = snd (Pw A n) A := by
  simp [proj]; rfl

theorem proj_castSucc (n : ℕ) (j : Fin n) :
    proj A (n + 1) j.castSucc = fst (Pw A n) A ≫ proj A n j := by
  simp [proj]; rfl

theorem ptOf_succ_fst (n : ℕ) (a : Fin (n + 1) → (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    ptOf A (n + 1) a ≫ fst (Pw A n) A = ptOf A n (Fin.init a) :=
  lift_fst _ _

theorem ptOf_succ_snd (n : ℕ) (a : Fin (n + 1) → (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    ptOf A (n + 1) a ≫ snd (Pw A n) A = a (Fin.last n) :=
  lift_snd _ _

end Pow

section Family

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- `mu A g i : A ⊗ A^g ⟶ A`, `(x, c) ↦ x * cᵢ`. -/
noncomputable def mu (g : ℕ) (i : Fin g) : A ⊗ Pw A g ⟶ A :=
  fst A (Pw A g) * (snd A (Pw A g) ≫ proj A g i)

/-- The family of translated intersections on `A × A^g`. -/
noncomputable def famI {g : ℕ} (D : Fin g → A.left.IdealSheafData) :
    (A ⊗ Pw A g).left.IdealSheafData :=
  ⨆ i, (D i).comap (mu A g i).left

theorem sec_mu {g : ℕ} (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g) (i : Fin g) :
    sec A c ≫ mu A g i = transl A (c ≫ proj A g i) := by
  simp only [mu, sec, transl, comp_mul, lift_fst, lift_snd_assoc, Category.assoc]

end Family

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA_PwInst =====
section

/-!
# S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it

`A^n` is proper over `k`, integral (`isIntegral_pullback`) and locally Noetherian; `A` is a
Noetherian space. The family `famP A D` is proper, and its fibre over the point with coordinates
`a0` is finite once the intersection `Zid A D a0` has finite support (`finite_fibre`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectA

open RamanujanPetersson.IsogDegA

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem isLocallyNoetherian_Pw [IsProper A.hom] (n : ℕ) : IsLocallyNoetherian (Pw A n).left := by
  have := isProper_Pw A n
  exact LocallyOfFiniteType.isLocallyNoetherian (Pw A n).hom

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA_Cons =====
section

/-!
# S4-IntersectA, file Cons: generic flatness of a finite morphism

`GoodNbhd p`: an open `j : T ⟶ Y` (nonempty) over which `p : Z ⟶ Y` becomes finite flat of constant rank.
`exists_free_away`: a finite algebra `S` over a Noetherian domain `R` becomes free after inverting one
`r ≠ 0`. Hence `goodNbhd_SpecMap` (finite `Spec S → Spec R`), `goodNbhd_of_isFinite` (finite `q` over an
integral locally Noetherian base) and `goodNbhd_of_isProper` (proper `p` with one finite fibre, by
Zariski's main theorem `exists_isFinite_morphismRestrict_of_finite_preimage_singleton`).
-/

set_option autoImplicit false

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace RamanujanPetersson.IntersectA

theorem goodNbhd_SpecMap {R S : CommRingCat.{u}} [IsDomain R] [IsNoetherianRing R] (φ : R ⟶ S)
    (hφ : φ.hom.Finite) : GoodNbhd (Spec.map φ) := by
  letI : Algebra R S := φ.hom.toAlgebra
  haveI : Module.Finite R S := hφ
  obtain ⟨r, hr, hfree⟩ := exists_free_away (R := R) (S := S)
  haveI : IsDomain (Localization.Away r) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  have hsq := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R (Localization.Away r) S)).flip
  have e : (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom :
      CommRingCat.of (Localization.Away r) ⟶ CommRingCat.of (Localization.Away r ⊗[R] S)) =
      CommRingCat.ofHom (algebraMap (Localization.Away r) (Localization.Away r ⊗[R] S)) := rfl
  rw [e] at hsq
  refine ⟨_, _, _, _, _, inferInstance, inferInstance, hsq, ?_, ?_,
    Module.finrank (Localization.Away r) (Localization.Away r ⊗[R] S), fun t => ?_⟩
  · exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  · exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  · refine (Scheme.Hom.finrank_SpecMap_algebraMap (Localization.Away r)
      (Localization.Away r ⊗[R] S) t).trans ?_
    rw [Module.rankAtStalk_eq_finrank_of_free]
    exact Pi.natCast_apply _ t

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectB_Sym =====
section

/-!
# S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)

`liftPw` builds maps into `A^n` from their coordinates (`liftPw_proj`, `Pw_hom_ext`).
`inum_eq_of_reparam`: an automorphism `ψ` of the parameter space `A^g` that carries the translated
intersections of `D'` to those of `D` gives `inum D' = inum D`. Applied to coordinate permutations
(`inum_perm`) and coordinatewise translations (`inum_shift`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Lift

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem liftPw_proj (n : ℕ) {X : Over (Spec (.of k))} (f : Fin n → (X ⟶ A)) (i : Fin n) :
    liftPw A n f ≫ proj A n i = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rw [proj_last]; exact lift_snd _ _
    | cast j =>
      rw [proj_castSucc]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ proj A n j) (lift_fst _ _))).trans (ih _ j)

theorem Pw_hom_ext (n : ℕ) {X : Over (Spec (.of k))} (f f' : X ⟶ Pw A n)
    (h : ∀ i, f ≫ proj A n i = f' ≫ proj A n i) : f = f' := by
  induction n with
  | zero => exact toUnit_unique _ _
  | succ n ih =>
    refine CartesianMonoidalCategory.hom_ext (X := Pw A n) (Y := A) _ _ ?_ ?_
    · refine ih _ _ fun j => ?_
      have hj := h j.castSucc
      rw [proj_castSucc] at hj
      exact (Category.assoc _ _ _).trans (hj.trans (Category.assoc _ _ _).symm)
    · have hl := h (Fin.last n)
      rw [proj_last] at hl
      exact hl

/-- Permutation of the coordinates of `A^g`. -/
noncomputable def permPw (g : ℕ) (σ : Equiv.Perm (Fin g)) : Pw A g ⟶ Pw A g :=
  liftPw A g (fun j => proj A g (σ.symm j))

/-- Coordinatewise right translation of `A^g`. -/
noncomputable def shiftPw (g : ℕ) (b : Fin g → (𝟙_ (Over (Spec (.of k))) ⟶ A)) [GrpObj A] :
    Pw A g ⟶ Pw A g :=
  liftPw A g (fun j => proj A g j ≫ transl A (b j))

end Lift

section Reparam

end Reparam

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Alg =====
section

/-!
# S4-IntersectB, file Alg: the exact-sequence lemma behind additivity (L33, part 3)

`finrank_quot_mul`: for ideals `I, I', J` of a `k`-algebra `R`, an element `u ∈ I'` and `s ∈ R`
with `s • I' ⊆ (u)`, `s` a unit modulo `X := I * I' ⊔ J`, and `u` a non-zero-divisor modulo `J`
after inverting `s`, the quotient dimensions add:
`dim R/X = dim R/(I ⊔ J) + dim R/(I' ⊔ J)` (short exact sequence `0 → R/(I⊔J) --u--> R/X → R/(I'⊔J) → 0`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.IntersectB

section Alg

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- B3 core: additivity of quotient dimensions along `0 → R/(I⊔J) --u--> R/X → R/(I'⊔J) → 0`. -/
theorem finrank_quot_mul (I I' J : Ideal R) (u s : R) (hu : u ∈ I')
    (hsu : ∀ y ∈ I', s * y ∈ Ideal.span {u})
    (hs : IsUnit (Ideal.Quotient.mk (I * I' ⊔ J) s))
    (hnzd : ∀ x, u * x ∈ J → ∃ n : ℕ, s ^ n * x ∈ J)
    [Module.Finite k (R ⧸ (I * I' ⊔ J))] :
    Module.finrank k (R ⧸ (I * I' ⊔ J)) =
      Module.finrank k (R ⧸ (I ⊔ J)) + Module.finrank k (R ⧸ (I' ⊔ J)) := by
  have hXY : I * I' ⊔ J ≤ I ⊔ J := sup_le_sup_right Ideal.mul_le_left J
  have hXZ : I * I' ⊔ J ≤ I' ⊔ J := sup_le_sup_right Ideal.mul_le_right J
  let ψ : R →ₗ[k] R ⧸ (I * I' ⊔ J) :=
    (Ideal.Quotient.mkₐ k (I * I' ⊔ J)).toLinearMap ∘ₗ LinearMap.mulLeft k u
  have hψ (r : R) : ψ r = Ideal.Quotient.mk (I * I' ⊔ J) (u * r) := rfl
  have hker : LinearMap.ker ψ = (I ⊔ J).restrictScalars k := by
    ext r
    rw [LinearMap.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem, Submodule.restrictScalars_mem]
    constructor
    · intro h
      obtain ⟨y, hy, j, hj, hyj⟩ := Submodule.mem_sup.mp h
      obtain ⟨i, hi, hi'⟩ := exists_mul_of_mem_mul hsu hy
      have h1 : u * (s * r - i) ∈ J := by
        have e : u * (s * r - i) = s * j := by linear_combination hi' - s * hyj
        rw [e]; exact J.mul_mem_left s hj
      obtain ⟨n, hn⟩ := hnzd _ h1
      have h2 : s ^ (n + 1) * r ∈ I ⊔ J := by
        have e : s ^ (n + 1) * r = s ^ n * (s * r - i) + s ^ n * i := by ring
        rw [e]
        exact add_mem (Submodule.mem_sup_right hn) (Submodule.mem_sup_left (I.mul_mem_left _ hi))
      refine mem_of_isUnit_mul_mem ?_ h2
      have := (isUnit_mk_of_le hXY hs).pow (n + 1)
      rwa [← map_pow] at this
    · intro h
      obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp h
      rw [mul_add]
      exact add_mem (Submodule.mem_sup_left (show u * i ∈ I * I' by
        rw [mul_comm u i]; exact Ideal.mul_mem_mul hi hu))
        (Submodule.mem_sup_right (J.mul_mem_left u hj))
  let π : (R ⧸ (I * I' ⊔ J)) →ₗ[k] R ⧸ (I' ⊔ J) := (Ideal.Quotient.factorₐ k hXZ).toLinearMap
  have hπmk (r : R) : π (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk (I' ⊔ J) r := rfl
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hXZ
  have hkr : LinearMap.ker π = LinearMap.range ψ := by
    ext q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [LinearMap.mem_ker, hπmk, Ideal.Quotient.eq_zero_iff_mem, LinearMap.mem_range]
    simp only [hψ]
    constructor
    · intro h
      have h1 : r ∈ Ideal.span {u} ⊔ (I * I' ⊔ J) := by
        apply mem_of_isUnit_mul_mem (isUnit_mk_of_le le_sup_right hs)
        obtain ⟨y, hy, j, hj, rfl⟩ := Submodule.mem_sup.mp h
        rw [mul_add]
        exact add_mem (Submodule.mem_sup_left (hsu y hy))
          (Submodule.mem_sup_right (Submodule.mem_sup_right (J.mul_mem_left s hj)))
      obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.mp h1
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      refine ⟨c, ?_⟩
      rw [Ideal.Quotient.eq]
      have e : u * c - (c * u + x) = -x := by ring
      rw [e]
      exact Submodule.neg_mem _ hx
    · rintro ⟨y, hy⟩
      rw [Ideal.Quotient.eq] at hy
      have e : r = u * y - (u * y - r) := by ring
      rw [e]
      exact sub_mem (Submodule.mem_sup_left (I'.mul_mem_right y hu)) (hXZ hy)
  have e1 := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top, hkr] at e1
  have e2 : Module.finrank k (LinearMap.range ψ) = Module.finrank k (R ⧸ (I ⊔ J)) := by
    rw [← (LinearMap.quotKerEquivRange ψ).finrank_eq, hker]
    exact (Submodule.Quotient.restrictScalarsEquiv k (I ⊔ J)).finrank_eq
  omega

end Alg

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Ass =====
section

/-!
# S4-IntersectB, file Ass: associated points of an ideal sheaf (L33, part 4)

* `IsAssPt C V x hx`: the prime of `x` in the affine chart `V` is associated to `Γ(V) ⧸ C(V)`.
* `assSet C`: the points that are associated in some affine chart.
* `isAssPt_basicOpen`: being associated does not change when passing to a basic open.
* `assSet_finite`: on a quasi-compact locally Noetherian scheme `assSet C` is finite.
* `not_le_of_ass`: if no associated point lies in `supp I`, then `I(V)` lies in no associated prime of `Γ(V)/C(V)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.IntersectB

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

section AssAlg

end AssAlg

section Ass

variable {X : Scheme} (C : X.IdealSheafData)

variable [IsLocallyNoetherian X]

theorem isAssPt_basicOpen (V : X.affineOpens) (f : Γ(X, V)) (x : X) (hx : x ∈ X.basicOpen f) :
    IsAssPt C V x (X.basicOpen_le f hx) ↔ IsAssPt C (X.affineBasicOpen f) x hx := by
  have hle : (X.affineBasicOpen f : X.Opens) ≤ V := X.basicOpen_le f
  let ρ := X.presheaf.map (homOfLE hle).op
  let _ := ρ.hom.toAlgebra
  have hloc : IsLocalization.Away f Γ(X, (X.affineBasicOpen f : X.Opens)) :=
    V.2.isLocalization_of_eq_basicOpen f (homOfLE hle) rfl
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian V
  have h0 := IsAffineOpen.comap_primeIdealOf_appLE (f := 𝟙 X) (x := x) V.1 V.2
    (X.affineBasicOpen f : X.Opens) (X.affineBasicOpen f).2 (fun y hy => hle hy) hx
  have hP : ((X.affineBasicOpen f).2.primeIdealOf ⟨x, hx⟩).asIdeal.comap (algebraMap _ _) =
      (V.2.primeIdealOf ⟨x, X.basicOpen_le f hx⟩).asIdeal := by
    have h1 := congrArg PrimeSpectrum.asIdeal h0
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app] at h1
    exact h1
  unfold IsAssPt
  rw [← hP, ass_localization (Submonoid.powers f) (C.ideal V)]
  have hm := C.map_ideal' (U := X.affineBasicOpen f) (V := V) (homOfLE hle).op
  exact Iff.of_eq (by rw [← hm]; rfl)

omit [IsLocallyNoetherian X] in
/-- If no associated point of `C` lies in `supp I`, then `I(V)` lies in no associated prime of
`Γ(V) ⧸ C(V)`. -/
theorem not_le_of_ass (I : X.IdealSheafData) (h : ∀ x ∈ assSet C, x ∉ I.support)
    (V : X.affineOpens) (p : Ideal Γ(X, V))
    (hp : p ∈ associatedPrimes Γ(X, V) (Γ(X, V) ⧸ C.ideal V)) : ¬ I.ideal V ≤ p := by
  intro hle
  have hpr : p.IsPrime := IsAssociatedPrime.isPrime hp
  let P : PrimeSpectrum Γ(X, V) := ⟨p, hpr⟩
  have hmem := fromSpec_mem V.2 P
  apply h (V.2.fromSpec P) ⟨V, hmem, by
    unfold IsAssPt; rw [primeIdealOf_fromSpec V.2 P hmem]; exact hp⟩
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hmem]
  exact (Set.ext_iff.1 (V.2.fromSpec_preimage_zeroLocus (I.ideal V : Set Γ(X, V))) P).2
    ((PrimeSpectrum.mem_zeroLocus _ _).2 hle)

end Ass

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Add_Ring =====
section

/-!
# S4-IntersectB, file Add_Ring: the chart step of additivity (L33, B3 core)

* `IsLocPrin I`: `I` is principal near every maximal ideal of every affine chart; stable under
  pullback along isomorphisms (`isLocPrin_comap`).
* `finrank_chart`: for ideals `I, I', J` of a Noetherian domain over an infinite field, with `I'`
  locally principal and contained in no associated prime of `R ⧸ J`,
  `dim R/(II'+J) = dim R/(I+J) + dim R/(I'+J)`.
* `len_mul`: the same for lengths of closed subschemes of `A` with finite support, when the
  support of `L'` avoids the associated points of `C`.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Ring

end Ring

section Sch

theorem isLocPrin_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) [IsIso f]
    (h : IsLocPrin I) : IsLocPrin (I.comap f) := by
  intro V m hm
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  refine locPrinAt_comap _ (f.appIso V).hom.hom (fun x => ?_) (fun x => ?_) (h _ _ ?_)
  · rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
  · rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
  · exact Ideal.comap_isMaximal_of_surjective _ fun y => ⟨(f.appIso V).inv.hom y, by
      rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl⟩

end Sch

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Add =====
section

/-!
# S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)

For a locally principal `I'` (`IsLocPrin`), `(I I' · E) = (I · E) + (I' · E)`.
Proof (slice trick): pick a `k`-point `c*` of `A^(n+1)` where all three intersections are generic,
freeze its last `n` coordinates (intersection `C`), and move the first coordinate inside the slice
so that the translate of `supp I'` avoids the finitely many associated points of `C`; then
`len_mul` applies.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Slice

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem Zid_cons [GrpObj A] {n : ℕ} (X : A.left.IdealSheafData) (E : Fin n → A.left.IdealSheafData)
    (a : Fin (n + 1) → (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    Zid A (Fin.cons X E : Fin (n + 1) → A.left.IdealSheafData) a =
      X.comap (transl A (a 0)).left ⊔ ⨆ j, (E j).comap (transl A (a j.succ)).left := by
  unfold Zid
  apply le_antisymm
  · refine iSup_le fun i => ?_
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact le_sup_left
    | succ j =>
      rw [Fin.cons_succ]
      exact le_sup_of_le_right (le_iSup (fun j => (E j).comap (transl A (a j.succ)).left) j)
  · refine sup_le ?_ (iSup_le fun j => ?_)
    · refine le_trans ?_ (le_iSup _ (0 : Fin (n + 1)))
      rw [Fin.cons_zero]
    · refine le_trans ?_ (le_iSup _ j.succ)
      rw [Fin.cons_succ]

/-- The slice of `A^(n+1)` through `c` along the first coordinate. -/
noncomputable def slice {n : ℕ} (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A (n + 1)) : A ⟶ Pw A (n + 1) :=
  liftPw A (n + 1) (X := A) (Fin.cons (𝟙 A) fun j => toUnit A ≫ c ≫ proj A (n + 1) j.succ)

end Slice

section B3

end B3

end RamanujanPetersson.IntersectB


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

variable [GrpObj G]

/-- E2: `Φ = (f ∘ pr₁) · (f ∘ pr₂)⁻¹ : sqOpen D ⟶ G` over `k`. -/
noncomputable def quotHom (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom) :
    sqOver f.domain ⟶ G :=
  prRes f hf (fst V V) (sqOpen_le_fst _) * (prRes f hf (snd V V) (sqOpen_le_snd _))⁻¹

/-- `Φ` as a partial map `V ×_k V ⇀ G`. -/
noncomputable def quotPM [IrreducibleSpace (V ⊗ V).left] [IrreducibleSpace V.left]
    (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom) :
    (V ⊗ V).left.PartialMap G.left where
  domain := sqOpen f.domain
  dense_domain := (sqOpen f.domain).isOpen.dense ⟨_, diag_mem f.dense_domain.nonempty.choose_spec⟩
  hom := (quotHom f hf).left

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

lemma slice_le (a : 𝟙_ (Over (Spec (.of k))) ⟶ V) (D : V.left.Opens) (ha : IsogDegA.pt V a ∈ D) :
    D ≤ (slice a).left ⁻¹ᵁ sqOpen D := fun v hv =>
  ⟨show (fst V V).left ((slice a).left v) ∈ D by rw [slice_fst_apply]; exact hv,
   show (snd V V).left ((slice a).left v) ∈ D by rw [slice_snd_apply]; exact ha⟩

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_B =====
section

/-!
# S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
* `hasPDLT_restrict`: if `x` is `R`-regular and `E` is an `R ⧸ (x)`-module with `pd < n + 1`, then
  `pd_R E < n + 2`.
* `exists_hasPDLT_of_isRegularLocalRing`: over a regular local ring every finite module has finite
  projective dimension.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal
open scoped Pointwise

universe u

variable {R : Type u} [CommRing R]

/-- `(R/x)^(ι)` has projective dimension `< 2` over `R` when `x` is `R`-regular. -/
theorem hasPDLT_restrict_finsupp {x : R} (hx : IsSMulRegular R x) (ι : Type u) :
    HasProjectiveDimensionLT ((ModuleCat.restrictScalars (Ideal.Quotient.mk (span {x}))).obj
      (ModuleCat.of (R ⧸ span {x}) (ι →₀ R ⧸ span {x}))) 2 := by
  have hS : (ModuleCat.smulShortComplex (ModuleCat.of R (ι →₀ R)) x).ShortExact :=
    IsSMulRegular.smulShortComplex_shortExact (isSMulRegular_finsupp hx ι)
  have : Projective (ModuleCat.of R (ι →₀ R)) :=
    ModuleCat.projective_of_free Finsupp.basisSingleOne
  have h3 : HasProjectiveDimensionLT (ModuleCat.of R (QuotSMulTop x (ι →₀ R))) 2 :=
    hS.hasProjectiveDimensionLT_X₃ 1
      (inferInstance : HasProjectiveDimensionLT (ModuleCat.of R (ι →₀ R)) 1)
      (hasProjectiveDimensionLT_of_ge (ModuleCat.of R (ι →₀ R)) 1 2 (by norm_num))
  let e : QuotSMulTop x (ι →₀ R) ≃ₗ[R] (ι →₀ R ⧸ span {x}) :=
    (Submodule.quotEquivOfEq _ _ (ker_mapRange_mkQ x ι).symm).trans
      (LinearMap.quotKerEquivOfSurjective (Finsupp.mapRange.linearMap (Submodule.mkQ (span {x})))
        (by exact Finsupp.mapRange_surjective _ (map_zero _) (Submodule.mkQ_surjective (span {x}))))
  have := hasProjectiveDimensionLT_of_iso e.toModuleIso 2
  exact hasProjectiveDimensionLT_of_iso (restrictOfIso (span {x}) (ι →₀ R ⧸ span {x})
    (fun r f => by rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul])).symm 2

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

theorem HasFFR.finite : ∀ {n : ℕ} {M : Type u} [AddCommGroup M] [Module A M],
    HasFFR A n M → Module.Finite A M
  | 0, _, _, _, h => h.1
  | _ + 1, _, _, _, h => by
    obtain ⟨F, _, _, _, _, f, hf, -⟩ := hasFFR_succ_iff.mp h
    exact Module.Finite.of_surjective f hf

theorem HasFFR.of_equiv : ∀ {n : ℕ} {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N], HasFFR A n M → (M ≃ₗ[A] N) → HasFFR A n N
  | 0, _, _, _, _, _, _, h, e => by
    obtain ⟨_, _⟩ := hasFFR_zero_iff.mp h
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | _ + 1, _, _, _, _, _, _, h, e => by
    obtain ⟨F, _, _, _, _, f, hf, hK⟩ := hasFFR_succ_iff.mp h
    refine hasFFR_succ_iff.mpr ⟨F, _, _, inferInstance, inferInstance, e.toLinearMap ∘ₗ f,
      e.surjective.comp hf, ?_⟩
    exact HasFFR.of_equiv hK (LinearEquiv.ofEq _ _ (LinearEquiv.ker_comp e f).symm)

end Basic

/-- Over a Noetherian local ring, a finite module with `pd < n + 1` has a free resolution of
length `n` by finite free modules. -/
theorem hasFFR_of_hasPDLT {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∀ (n : ℕ) (M : ModuleCat.{u} R), Module.Finite R M → HasProjectiveDimensionLT M (n + 1) →
      HasFFR R n M := by
  intro n
  induction n with
  | zero =>
    intro M _ hM
    have : Projective M := projective_iff_hasProjectiveDimensionLT_one.mpr hM
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    exact ⟨inferInstance, this⟩
  | succ n ih =>
    intro M _ hM
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    have hS := LinearMap.shortExact_shortComplexKer hf
    have : Projective (ModuleCat.of R (Fin k → R)) :=
      ModuleCat.projective_of_free (Pi.basisFun R (Fin k))
    have hK := (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hM
    exact hasFFR_succ_iff.mpr ⟨Fin k → R, _, _, inferInstance, inferInstance, f, hf,
      ih (ModuleCat.of R (LinearMap.ker f)) inferInstance hK⟩

/-- Finite free resolutions localize. -/
theorem hasFFR_of_isLocalizedModule {R : Type u} [CommRing R] (S : Submonoid R) (A : Type u)
    [CommRing A] [Algebra R A] [IsLocalization S A] :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M], HasFFR R n M →
      ∀ (M' : Type u) [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
        (g : M →ₗ[R] M') [IsLocalizedModule S g], HasFFR A n M' := by
  intro n
  induction n with
  | zero =>
    intro M _ _ hM M' _ _ _ _ g _
    obtain ⟨_, _⟩ := hasFFR_zero_iff.mp hM
    exact ⟨Module.Finite.of_isLocalizedModule S g, Module.free_of_isLocalizedModule S g⟩
  | succ n ih =>
    intro M _ _ hM M' _ _ _ _ g _
    obtain ⟨F, _, _, _, _, f, hf, hK⟩ := hasFFR_succ_iff.mp hM
    let gF : F →ₗ[R] A ⊗[R] F := TensorProduct.mk R A F 1
    have : IsLocalizedModule S gF :=
      (isLocalizedModule_iff_isBaseChange S A gF).mpr (TensorProduct.isBaseChange R F A)
    let f' : A ⊗[R] F →ₗ[A] M' :=
      (IsLocalizedModule.map S gF g f).extendScalarsOfIsLocalization S A
    have hf' : Function.Surjective f' := IsLocalizedModule.map_surjective S gF g f hf
    let e : (LinearMap.ker f).localized' A S gF ≃ₗ[A] LinearMap.ker f' :=
      LinearEquiv.ofEq _ _ (LinearMap.localized'_ker_eq_ker_localizedMap A S gF g f)
    let h : LinearMap.ker f →ₗ[R] LinearMap.ker f' :=
      (e.restrictScalars R).toLinearMap ∘ₗ (LinearMap.ker f).toLocalized' A S gF
    have : IsLocalizedModule S h := IsLocalizedModule.of_linearEquiv S _ _
    exact hasFFR_succ_iff.mpr ⟨A ⊗[R] F, _, _, Module.Finite.of_isLocalizedModule S gF,
      Module.free_of_isLocalizedModule S gF, f', hf',
      ih (LinearMap.ker f) hK (LinearMap.ker f') h⟩

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IntersectB_Form =====
section

/-!
# S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)

* `support_finite_of_compact`: a cycle on a quasi-compact scheme has finite support.
* `support_mul_ne_top`, `support_prod_mul_ne_top`: proper supports stay proper under products.
* `inumZ`: `inum` extended by `0`; `inumZ_perm` (B1), `inumZ_cons_top`, `inumZ_mul` (B3),
  `inumZ_pow_mul`, `inumZ_prod_mul`: `(∏ P_z^{f z}) · J · E = Σ f z (P_z · E) + (J · E)`.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Top

variable {X : Scheme.{u}}

lemma support_pow_mul_ne_top [IrreducibleSpace X] {P J : X.IdealSheafData}
    (hP : P.support ≠ ⊤) (hJ : J.support ≠ ⊤) (m : ℕ) : (P ^ m * J).support ≠ ⊤ := by
  induction m with
  | zero => simpa using hJ
  | succ m ih => rw [pow_succ, _root_.mul_right_comm]; exact support_mul_ne_top ih hP

end Top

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

lemma isPullback_secL (l : Γ(S, ⊤)) :
    IsPullback (secL π l) π (AffineSpace.map PUnit.{u+1} π) (ptL l) := by
  refine IsPullback.of_right ?_ ?_ (AffineSpace.isPullback_map (n := PUnit.{u+1}) π).flip
  · rw [secL_prL, ptL_prL]
    exact IsPullback.id_horiz π
  · refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      change (AffineSpace.homOfVector (𝟙 X) _).appTop
          ((AffineSpace.map PUnit.{u+1} π).appTop (AffineSpace.coord S i)) =
        π.appTop ((AffineSpace.homOfVector (𝟙 S) _).appTop (AffineSpace.coord S i))
      rw [AffineSpace.map_appTop_coord, AffineSpace.homOfVector_appTop_coord,
        AffineSpace.homOfVector_appTop_coord]

end Line

section Graph
variable {X S : Scheme.{u}} (C : X.IdealSheafData) (O : X.Opens)

/-- `g` restricted to `C ∩ O`. -/
noncomputable def gCO (g : Γ(X, O)) : Γ((COo C O).toScheme, ⊤) :=
  (ιCO C O).appLE O ⊤ (le_ιCO_preimage C O) g

/-- The graph of `g` on `C ∩ O`, a morphism to the affine line over `X`. -/
noncomputable def gam (g : Γ(X, O)) : (COo C O).toScheme ⟶ Ln X :=
  AffineSpace.homOfVector (ιCO C O) fun _ => gCO C O g

end Graph

end RamanujanPetersson.IntersectB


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

section Reg

end Reg

section Hid

variable {X S : Scheme.{u}} (π : X ⟶ S) (C : X.IdealSheafData) (O : X.Opens)

lemma ιCO_preimage_le (W : X.Opens) : ιCO C O ⁻¹ᵁ W ≤ ιCO C O ⁻¹ᵁ (O ⊓ W) := fun y hy =>
  ⟨le_ιCO_preimage C O (show y ∈ (⊤ : (COo C O).toScheme.Opens) from trivial), hy⟩

/-- An identity of sections on `O ⊓ W` gives the identity on `C ∩ O ∩ W` of `isPullback_fibre`. -/
lemma hid_of_res (g : Γ(X, O)) (l : Γ(S, ⊤)) (W : X.Opens) (a h : Γ(X, W))
    (hΓ : X.presheaf.map (homOfLE (inf_le_right : O ⊓ W ≤ W)).op a *
      (X.presheaf.map (homOfLE (inf_le_left : O ⊓ W ≤ O)).op g -
        X.presheaf.map (homOfLE (le_top : O ⊓ W ≤ ⊤)).op (π.appTop l)) =
      X.presheaf.map (homOfLE (inf_le_right : O ⊓ W ≤ W)).op h) :
    (ιCO C O).app W a * (COo C O).toScheme.presheaf.map (homOfLE le_top).op
        (gCO C O g - (ιCO C O ≫ π).appTop l) = (ιCO C O).app W h := by
  have e := congrArg ((ιCO C O).appLE (O ⊓ W) _ (ιCO_preimage_le C O W)) hΓ
  simp only [map_mul, map_sub, appLE_res] at e
  rw [map_sub, gCO, res_appLE, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, res_appTop,
    Scheme.Hom.app_eq_appLE]
  exact e

end Hid

section Pencil

end Pencil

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

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section NZD

end NZD

section Chart

variable {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (π : X ⟶ S)
  (C : X.IdealSheafData) (O : X.Opens)

omit [IsIntegral X] [IsLocallyNoetherian X] in
/-- `flat_famL`'s maximal-ideal hypothesis at a point of the fibre. -/
theorem hm_pencil (g : Γ(X, O)) (l : Γ(S, ⊤)) (J : X.IdealSheafData)
    (m : J.subscheme ⟶ (COo C O).toScheme) (hm : m ≫ ιCO C O = J.subschemeι)
    (hg : m.appTop (gCO C O g) = (J.subschemeι ≫ π).appTop l) (y : J.subscheme) :
    (COo C O).toScheme.presheaf.germ ⊤ (m y) trivial
      (gCO C O g - (ιCO C O ≫ π).appTop l) ∈ maximalIdeal _ := by
  have e : (m.stalkMap y).hom ((COo C O).toScheme.presheaf.germ ⊤ (m y) trivial
      (gCO C O g - (ιCO C O ≫ π).appTop l)) = 0 := by
    refine (Scheme.Hom.germ_stalkMap_apply m ⊤ y trivial _).trans ?_
    have h2 : m.app ⊤ ((ιCO C O ≫ π).appTop l) = (J.subschemeι ≫ π).appTop l := by
      rw [← hm]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Category.assoc]
      rfl
    rw [map_sub, h2, show m.app ⊤ (gCO C O g) = _ from hg]
    exact (congrArg _ (sub_self _)).trans (map_zero _)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h3 := hu.map (m.stalkMap y).hom
  rw [e] at h3
  exact not_isUnit_zero h3

end Chart

section Len

end Len

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen6 =====
section

/-!
# S4-IntersectB, file Pen6: transport along isomorphisms (L34, B4)

* `flat_isFinite_len`: a closed subscheme with finite support inside an affine open is finite
  and flat over `k`.
* `len_comap_iso`, `len_comap_iso'`: the length is unchanged by pulling back along an
  automorphism over `Spec k`.
* `assSet_comap_iso`: associated points move with an isomorphism.
(Pullback of ideal sheaves preserves `⊔` for every morphism: Mathlib's
`Scheme.IdealSheafData.comap_sup`.)
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Len

end Len

section AssIso

/-- (T3) Associated points move with an isomorphism. -/
theorem assSet_comap_iso {X Y : Scheme.{u}} [IsLocallyNoetherian Y] (C : Y.IdealSheafData)
    (e : X ⟶ Y) [IsIso e] (x : X) (hx : x ∈ assSet (C.comap e)) : e x ∈ assSet C := by
  obtain ⟨V, hxV, hA⟩ := hx
  let V' : Y.affineOpens := ⟨e ''ᵁ V, V.2.image_of_isOpenImmersion e⟩
  have hx' : e x ∈ (V' : Y.Opens) := ⟨x, hxV, rfl⟩
  refine ⟨V', hx', ?_⟩
  let φ := (e.appIso V.1).commRingCatIsoToRingEquiv
  letI : Algebra Γ(Y, V') Γ(X, V) := φ.toRingHom.toAlgebra
  haveI : IsNoetherianRing Γ(Y, V') := IsLocallyNoetherian.component_noetherian V'
  haveI : IsLocalization (⊥ : Submonoid Γ(Y, V')) Γ(X, V) := by
    haveI : IsLocalization (⊥ : Submonoid Γ(Y, V')) Γ(Y, V') := IsLocalization.self bot_le
    exact IsLocalization.isLocalization_of_algEquiv ⊥ (AlgEquiv.ofRingEquiv (f := φ) fun _ => rfl)
  have hI : (C.comap e).ideal V = (C.ideal V').map (algebraMap Γ(Y, V') Γ(X, V)) := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    exact (Ideal.map_comap_of_equiv φ).symm
  have hP : (V'.2.primeIdealOf ⟨e x, hx'⟩).asIdeal =
      (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal.comap (algebraMap Γ(Y, V') Γ(X, V)) := by
    ext a
    rw [Ideal.mem_comap, ← not_iff_not]
    refine (mem_basicOpen_iff_primeIdealOf V'.2 (e x) hx' a).symm.trans
      (Iff.trans ?_ (mem_basicOpen_iff_primeIdealOf V.2 x hxV _))
    have h1 := Scheme.image_basicOpen e (U := V.1) (algebraMap Γ(Y, V') Γ(X, V) a)
    have h2 : (e.appIso V.1).inv (algebraMap Γ(Y, V') Γ(X, V) a) = a := by
      simp [φ, RingHom.algebraMap_toAlgebra]
    rw [h2] at h1
    rw [← h1]
    exact e.isOpenEmbedding.injective.mem_set_image
  unfold IsAssPt at hA ⊢
  rw [hI] at hA
  rw [hP]
  exact (ass_localization ⊥ (C.ideal V') _).mpr hA

end AssIso

end RamanujanPetersson.IntersectB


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

theorem quasiFiniteAt_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] [IsDominant f] (hf : (ffMap f).hom.Finite) :
    f.QuasiFiniteAt (genericPoint X) :=
  (quasiFiniteAt_iff_of_eq f _ _ (map_genericPoint f)).2 (RingHom.QuasiFinite.of_finite hf)

section Abelian

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

variable (φ : A ⟶ A) [IsMonHom φ]

variable [IsAlgClosed k] [IsProper A.hom]

omit [GrpObj A] [IsMonHom φ] [IsAlgClosed k] in
/-- A dominant endomorphism is surjective. -/
theorem surjective_of_isDominant [IsDominant φ.left] : Surjective φ.left := by
  have := isProper_left A φ
  exact surjective_of_isDominant_of_isClosed_range φ.left φ.left.isClosedMap.isClosed_range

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

/-- `f^*` on global sections and on function fields agree. -/
theorem germ_ffMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X] [IrreducibleSpace Y]
    [IsDominant f] :
    Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ ffMap f =
      f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
  rw [appTop_germ, ffMap, ← Category.assoc]
  congr 1
  exact TopCat.Presheaf.germ_stalkSpecializes _ _ _

section Variety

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

/-- If `f ≫ g` is dominant and `g` is locally quasi-finite, `f` is dominant. -/
theorem isDominant_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IrreducibleSpace X]
    [IrreducibleSpace Y] [IrreducibleSpace Z] [LocallyQuasiFinite g] [IsDominant (f ≫ g)] :
    IsDominant f := by
  have : IsDominant g := IsDominant.of_comp (f := f) (g := g)
  have h1 := map_genericPoint (f ≫ g)
  have h2 := map_genericPoint g
  apply isDominant_of_map_genericPoint
  refine ((g.isDiscrete_preimage_singleton (genericPoint Z)).eq_of_specializes
    ((genericPoint_spec Y).specializes trivial) h2 ?_).symm
  simpa using h1

section Variety

end Variety

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_Count =====
section

/-!
# S4-IsogDegA, file Count: a closed fibre of the right size (G2, part 2)

For a dominant endomorphism `φ` of a proper integral group variety `A` over an algebraically
closed field, some closed point `y` has exactly `[K(A) : φ^* K(A)]_s` points in its fibre.
Proof: an affine open `V` (through the generic point) and `U = φ⁻¹ V` give a finite extension
`Γ(V) → Γ(U)` of domains with fraction field `K(A)` on both sides; O1 (prime form) gives `a ≠ 0`;
a closed point of the nonempty open `D(a)` (Jacobson) has the right number of primes over it,
and those are the fibre points (SpecFib).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology

namespace RamanujanPetersson.IsogDegA

/-- `f^*` on sections over `V` and on function fields agree. -/
theorem germ_ffMap_of_mem {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] [IsDominant f] (V : Y.Opens) (hη : genericPoint Y ∈ V)
    (hη' : genericPoint X ∈ f ⁻¹ᵁ V) :
    Y.presheaf.germ V (genericPoint Y) hη ≫ ffMap f =
      f.app V ≫ X.presheaf.germ (f ⁻¹ᵁ V) (genericPoint X) hη' := by
  rw [ffMap, ← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]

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

theorem Pmap_proj (n : ℕ) (i : Fin n) : Pmap A φ n ≫ proj A n i = proj A n i ≫ φ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rw [proj_last]; exact Pmap_succ_snd A φ n
    | cast j =>
      rw [proj_castSucc]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ proj A n j) (Pmap_succ_fst A φ n))).trans
        ((Category.assoc _ _ _).trans ((congrArg (fst (Pw A n) A ≫ ·) (ih j)).trans
          (Category.assoc _ _ _).symm))

end Pmap

section Variety

end Variety

end RamanujanPetersson.IntersectC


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

theorem dmap_algebraMap (ev : R →ₐ[k] k) (l : R →ₗ[k] k) (c : k) :
    dmap ev l (algebraMap k R c) = 0 := by
  simp [dmap_apply]

/-- Leibniz rule for `dmap`, given that `l` kills products of elements of `ker ev`. -/
theorem dmap_mul (ev : R →ₐ[k] k) (l : R →ₗ[k] k)
    (hl : ∀ a b : R, ev a = 0 → ev b = 0 → l (a * b) = 0) (a b : R) :
    dmap ev l (a * b) = ev a * dmap ev l b + ev b * dmap ev l a := by
  have key : a * b - algebraMap k R (ev (a * b)) =
      (a - algebraMap k R (ev a)) * (b - algebraMap k R (ev b)) +
      ev a • (b - algebraMap k R (ev b)) + ev b • (a - algebraMap k R (ev a)) := by
    rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]; ring
  rw [dmap_apply, key, map_add, map_add, map_smul, map_smul,
    hl _ _ (by simp) (by simp), zero_add, dmap_apply, dmap_apply, smul_eq_mul, smul_eq_mul]

theorem toDualLin_fst (ev : R →ₐ[k] k) (l : R →ₗ[k] k) (r : R) :
    (toDualLin ev l r).fst = ev r := by
  simp [toDualLin, TrivSqZeroExt.algebraMap_eq_inl]

theorem toDualLin_snd (ev : R →ₐ[k] k) (l : R →ₗ[k] k) (r : R) :
    (toDualLin ev l r).snd = dmap ev l r := by
  simp [toDualLin, TrivSqZeroExt.algebraMap_eq_inl]

end Der

section Lambda

end Lambda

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

theorem left_pt_one (φ : A ⟶ A) [IsMonHom φ] : φ.left (pt A 1) = pt A 1 := by
  rw [← pt_comp, MonObj.one_comp]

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

theorem tsze_eq_closedPoint {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M] [IsLocalRing (TrivSqZeroExt k M)] (x : PrimeSpectrum (TrivSqZeroExt k M)) :
    x = closedPoint _ := by
  have hle : maximalIdeal (TrivSqZeroExt k M) ≤ x.asIdeal := fun y hy ↦ by
    have h0 : y.fst = 0 := by
      by_contra h
      exact (mem_maximalIdeal _).1 hy (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (Ne.isUnit h))
    have hy' : y * y = 0 := by ext <;> simp [h0]
    rcases x.isPrime.mem_or_mem (show y * y ∈ x.asIdeal by rw [hy']; exact x.asIdeal.zero_mem)
      with h | h <;> exact h
  exact PrimeSpectrum.ext ((maximalIdeal.isMaximal _).eq_of_le x.isPrime.ne_top hle).symm

variable {M N L : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
  [AddCommGroup L] [Module k L] [Module kᵐᵒᵖ L] [IsCentralScalar k L]

/-- `TrivSqZeroExt.map f` in `CommRingCat`. -/
noncomputable abbrev mapC (f : M →ₗ[k] N) :
    CommRingCat.of (TrivSqZeroExt k M) ⟶ CommRingCat.of (TrivSqZeroExt k N) :=
  CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom

end Maps

section GroupLaw

end GroupLaw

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

theorem iter_succ_apply (n : ℕ) (x : X) : iter f (n + 1) x = iter f n (f x) :=
  Scheme.Hom.comp_apply f (iter f n) x

theorem lqf_iter [LocallyQuasiFinite f] : ∀ n, LocallyQuasiFinite (iter f n)
  | 0 => by show LocallyQuasiFinite (𝟙 X); infer_instance
  | n + 1 => by
    have := lqf_iter n
    show LocallyQuasiFinite (f ≫ iter f n); infer_instance

end Iterate

section Variety

end Variety

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IntersectC_Pit2 =====
section

/-!
# S4-IntersectC, file Pit2: Krull at translated intersections; many `k`-points (L36, O8)

* `infinite_pts`: a closed set containing a proper specialization `z ⤳ y` has infinitely many
  `k`-points (Jacobson).
* `locPrin_effI`: the ideal sheaf of an effective Weil divisor is locally principal.
* `pit_transl`: a point of codimension `> i` in the intersection of `i` translates of `effI D` has a
  proper generalization in that intersection.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

section Pts

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k)))
  [LocallyOfFiniteType A.hom]

/-- A closed set containing a proper specialization has infinitely many `k`-points. -/
theorem infinite_pts (S : Set A.left) (hS : IsClosed S) {y z : A.left} (hzS : z ∈ S)
    (hzy : z ⤳ y) (hne : z ≠ y) :
    {b : 𝟙_ (Over (Spec (.of k))) ⟶ A | pt A b ∈ S}.Infinite := by
  intro hfin
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  have hsub : closure {z} ∩ closedPoints A.left ⊆ pt A '' {b | pt A b ∈ S} := by
    rintro x ⟨hx, hxc⟩
    obtain ⟨b, rfl⟩ := exists_pt_eq A x hxc
    exact ⟨b, closure_minimal (Set.singleton_subset_iff.2 hzS) hS hx, rfl⟩
  have hT : (closure {z} ∩ closedPoints A.left).Finite := (hfin.image (pt A)).subset hsub
  have hTc : IsClosed (closure {z} ∩ closedPoints A.left) := by
    rw [← Set.biUnion_of_singleton (closure {z} ∩ closedPoints A.left)]
    exact hT.isClosed_biUnion fun x hx => hx.2
  have h1 := closure_inter_closedPoints (X := A.left) (isClosed_closure (s := {z}))
  rw [hTc.closure_eq] at h1
  have hz : z ∈ closure {z} ∩ closedPoints A.left := by
    rw [h1]; exact subset_closure (Set.mem_singleton z)
  have hzc : IsClosed ({z} : Set A.left) := hz.2
  have hy : y ∈ closure ({z} : Set A.left) := specializes_iff_mem_closure.mp hzy
  rw [hzc.closure_eq] at hy
  exact hne (Set.mem_singleton_iff.mp hy).symm

end Pts

section Transl

end Transl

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

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

section Top

end Top

section Dense

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

omit [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left] in
theorem ltransl_inv_apply (w : 𝟙_ (Over (Spec (.of k))) ⟶ A) (x : A.left) :
    (ltransl A w).left ((ltransl A w⁻¹).left x) = x := by
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ltransl_comp_ltransl, _root_.mul_inv_cancel,
    ltransl_one, Over.id_left]
  try rfl

end Dense

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_IntersectC_Pos =====
section

/-!
# S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)

* `le_coheight_closed`: closed points have codimension `≥ g` (homogeneity).
* `len_pos`: a closed subscheme with finite nonempty support has positive length.
* `zid_nonempty`: `i ≤ g` translates of `supp D` always meet, when translates separate points.
* **L36** `inum_pos`: `0 < (D^g)` for an effective Weil divisor whose translates separate points.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- The slice `b ↦ (a', b)` of `A^(i+1) = A^i × A` over the point with coordinates `a'`. -/
noncomputable def slice {i : ℕ} (a' : Fin i → (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    A ⟶ Pw A (i + 1) :=
  lift (toUnit A ≫ ptOf A i a') (𝟙 A)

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

/-- **Open immersions keep orders of stalk elements.** -/
lemma ord_algebraMap_stalkMap (x : U) (a : C.presheaf.stalk (ι x)) :
    Scheme.ord (algebraMap _ U.functionField ((ι.stalkMap x).hom a)) x =
      Scheme.ord (algebraMap _ C.functionField a) (ι x) := by
  have hco : coheight (ι x) = coheight x := ι.isOpenEmbedding.coheight_eq
  by_cases hx : coheight x = 1
  swap
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hx,
      Scheme.ord_eq_zero_of_coheight_neq_one (fun h => hx (hco ▸ h))]
  by_cases ha : a = 0
  · subst ha
    simp only [map_zero, Scheme.ord_zero, Pi.zero_apply]
  have hx' : coheight (ι x) = 1 := hco.trans hx
  have : Ring.KrullDimLE 1 (C.presheaf.stalk (ι x)) := krullDimLE_of_coheight_le hx'.le
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Ring.ord_ne_top (R := C.presheaf.stalk (ι x)) (mem_nonZeroDivisors_of_ne_zero ha))
  let e : C.presheaf.stalk (ι x) ≃+* U.presheaf.stalk x :=
    (asIso (ι.stalkMap x)).commRingCatIsoToRingEquiv
  have he : ∀ b, e b = (ι.stalkMap x).hom b := fun _ => rfl
  have hb : (ι.stalkMap x).hom a ≠ 0 := by
    rw [← he]
    exact (map_ne_zero_iff e e.injective).mpr ha
  have hn' : Ring.ord (U.presheaf.stalk x) ((ι.stalkMap x).hom a) = n := by
    rw [← he, ringOrd_ringEquiv]
    exact hn.symm
  rw [ord_algebraMap_stalk hx hb hn', ord_algebraMap_stalk hx' ha hn.symm]

variable [IsDominant ι]

variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] (f : C ⟶ Y)

/-- `fpull` along `ι ≫ f` is `fpull` along `f` followed by `ι^*`. -/
lemma fpull_comp_left (u : Y.presheaf.stalk (f (genericPoint C))) :
    fpull (ι ≫ f) (algebraMap _ Y.functionField u) =
      (ffMap ι).hom (fpull f (algebraMap _ Y.functionField u)) := by
  have h' : ι (genericPoint U) ⤳ genericPoint C := specializes_of_eq (map_genericPoint ι)
  have hs : (ι ≫ f) (genericPoint U) ⤳ f (genericPoint C) := f.base.hom.map_specializes h'
  rw [fpull_algebraMap f u, ← algebraMap_stalkSpecializes hs u, fpull_algebraMap]
  calc ((ι ≫ f).stalkMap (genericPoint U)).hom ((Y.presheaf.stalkSpecializes hs).hom u)
      = (ι.stalkMap (genericPoint U)).hom ((f.stalkMap (ι (genericPoint U))).hom
          ((Y.presheaf.stalkSpecializes hs).hom u)) := by
        rw [Scheme.Hom.stalkMap_comp]
        rfl
    _ = (ι.stalkMap (genericPoint U)).hom ((C.presheaf.stalkSpecializes h').hom
          ((f.stalkMap (genericPoint C)).hom u)) :=
        congrArg (ι.stalkMap (genericPoint U)).hom (f.stalkSpecializes_stalkMap_apply _ _ h' u)
    _ = _ := rfl

end

section

end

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
/-- **`R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`** inside `F`. -/
noncomputable def R1 : Subalgebra K F := Bc F c0 ⊔ (FunctionField.ringOfIntegers K F).restrictScalars K

theorem bc_le_R1 : Bc F c0 ≤ R1 F c0 := le_sup_left

/-- `B_{c0} → R1`. -/
noncomputable def inclB : Bc F c0 →ₐ[K] R1 F c0 := Subalgebra.inclusion (bc_le_R1 c0)

end PlusC

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_PlusJ =====
section

/-!
# Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula

For `g` points `a_i` of `Rfin` and a slot `i0`, `plusR = plusMap inclR a i0 : Sym^g Rfin → R1`; with `h = plusR(u0)`
and `R2 = R1[1/h]` it induces **`lawMapPlus : LawRing → R2`**, whose `K`-points have class
`[P] + [E] - [Θ]` (`psiJ_lawMapPlus`), `P` the point of `Rfin` under `x`, `E = Σ_{i ≠ i0} a_i` (`plusE`).
Also: the center of a `K`-point `y` of `R1` restricted to `B_{c0}` is the finite place of `y|Rfin` (`isCenter_R1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.RR

universe u

section PlusJ

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

variable [IsAlgClosed K]

/-- The chart index `{c0}`. -/
noncomputable abbrev idx0 : ChartIdx K := ⟨{c0}, Finset.singleton_nonempty c0⟩

end PlusJ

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

instance (π : A ⟶ A) [IsMonHom π] (n : ℕ) : IsMonHom (piter π n) := isMonHom_piter π n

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

lemma avoid_sub {D E : AlgebraicCycle Y ℤ} (hD : Avoid f D) (hE : Avoid f E) : Avoid f (D - E) := by
  rw [sub_eq_add_neg]
  exact avoid_add f hD (avoid_neg f hE)

end General

section Theta

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Ord =====
section

/-!
# S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders

* `val_chart_algebraMap`: on a singleton chart, the stalk valuation at `kpt ψ0` is `≤ 1` on the chart ring
  and `< 1` exactly on `ker ψ0`;
* `ord_chart_kpt`: `ord_{kpt ψ0} h = P.ord (psiA h)` for the center `P` of `ψ0`;
* **`ord_kpt`**: `ord_{q} g = (kPl q).ord (PsiX g)`; `ord_phiX_kpt`; `ord_genericPoint_X1 = 0`;
* `isClosed_of_coheight_X1`; **`eq_of_kpt_X1`**: Weil divisors on `X1` agree if they agree at `K`-points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.JacLaw RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Ord

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K) in
/-- The singleton chart `{c}`. -/
noncomputable abbrev Ac (c : K) : (ChartIdx K)ᵒᵖ := op ⟨{c}, Finset.singleton_nonempty c⟩

end Ord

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
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Asm1

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem tauS_iff (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (k : Fin n) :
    β k ∈ S ↔ ∃ j, tauS n β S j = k := by
  refine ⟨fun hk => ⟨(Finset.univ.filter (fun k => β k ∈ S)).equivFin
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩, by simp [tauS]⟩, ?_⟩
  rintro ⟨j, rfl⟩
  exact tauS_mem n β S j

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

variable {C : Scheme.{u}} [IsIntegral C] (f : C ⟶ Y)

lemma fpull_add_of {G H : Y.functionField} (hG : RegAt (f (genericPoint C)) G) (hH : RegAt (f (genericPoint C)) H) :
    fpull f (G + H) = fpull f G + fpull f H := by
  obtain ⟨w, rfl⟩ := (regAt_iff _ _).mp hG
  obtain ⟨v, rfl⟩ := (regAt_iff _ _).mp hH
  rw [← map_add, fpull_algebraMap, fpull_algebraMap, fpull_algebraMap, map_add]

end Reg

section Comp

end Comp

section Agree

end Agree

end RamanujanPetersson.ThetaCube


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

lemma norm_resultant_le_of_int {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) {P Q : ℤ_[l][X]} (hP : P.Monic)
    (hQ : Q.Monic) (H : ∀ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 →
      ‖resultant P (F.map (Int.castRingHom ℤ_[l]))‖ = ‖resultant Q (F.map (Int.castRingHom ℤ_[l]))‖)
    (G : ℤ_[l][X]) : ‖resultant P G‖ ≤ ‖resultant Q G‖ := by
  have hK : ∀ K : ℕ, ‖resultant P G‖ ≤ max ((l : ℝ) ^ (-(K : ℤ))) ‖resultant Q G‖ := by
    intro K
    obtain ⟨F, hF0, hFdeg, hFmod⟩ := exists_int_approx hp hpl G K
    have HF := H F hF0
    obtain ⟨Fl, hFl_def⟩ : ∃ Fl, Fl = F.map (Int.castRingHom ℤ_[l]) := ⟨_, rfl⟩
    rw [← hFl_def] at HF hFmod
    have hFl : Fl.natDegree ≤ G.natDegree := hFl_def ▸ natDegree_map_le.trans hFdeg
    have hc : ∀ S : ℤ_[l][X], S.Monic →
        ‖resultant S G - resultant S Fl‖ ≤ (l : ℝ) ^ (-(K : ℤ)) := by
      intro S hS
      rw [← resultant_monic_eq hS hFl]
      apply norm_sub_le_of_toZModPow_eq
      rw [← resultant_map_map, ← resultant_map_map, hFmod]
    have h1 := PadicInt.nonarchimedean (resultant P G - resultant P Fl) (resultant P Fl)
    have h2 := PadicInt.nonarchimedean (resultant Q Fl - resultant Q G) (resultant Q G)
    rw [sub_add_cancel] at h1 h2
    rw [norm_sub_rev] at h2
    rw [HF] at h1
    calc ‖resultant P G‖ ≤ max ‖resultant P G - resultant P Fl‖ ‖resultant Q Fl‖ := h1
      _ ≤ max ((l : ℝ) ^ (-(K : ℤ))) (max ((l : ℝ) ^ (-(K : ℤ))) ‖resultant Q G‖) :=
          max_le_max (hc P hP) (h2.trans (max_le_max (hc Q hQ) le_rfl))
      _ = max ((l : ℝ) ^ (-(K : ℤ))) ‖resultant Q G‖ := by rw [← max_assoc, max_self]
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < ‖resultant P G‖ := (norm_nonneg _).trans_lt hlt
  obtain ⟨K, hK'⟩ : ∃ K : ℕ, (l : ℝ) ^ (-(K : ℤ)) < ‖resultant P G‖ := by
    have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ hl1)
    refine ⟨K, ?_⟩
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  exact absurd (hK K) (not_le.mpr (max_lt hK' hlt))

namespace DegreeData

end DegreeData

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

/-- **Pullback**: `φ^* L_ψ(f) ≅ L_ψ(f ∘ φ)`. -/
def pullLpsiIso {X Y : Scheme.{0}} (φ : Y ⟶ X) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    (pull φ Λ).obj (Lpsi Fq Λ ψ X ι f) ≅ Lpsi Fq Λ ψ Y (φ.appTop.hom.comp ι) (φ.appTop.hom f) :=
  ((pullCompIso Λ φ (cls Fq X ι f)).app (Lu Fq Λ ψ)).symm ≪≫
    (pullCongr Λ (cls_comp Fq φ ι f)).app (Lu Fq Λ ψ)

/-- **Stalks are free of rank one**: `L_ψ(f)_s ≅ Λ` at every geometric point `s`. -/
def stalkIso (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) (s : GeomPt X) :
    (s.stalkF Λ).obj (Lpsi Fq Λ ψ X ι f) ≅ ModuleCat.of Λ Λ :=
  (pullStalkIso (cls Fq X ι f) Λ s).app (Lu Fq Λ ψ) ≪≫
    stalkFVAt Λ (asRep Fq Λ ψ) (s.map (cls Fq X ι f)) (liftOf Fq _) (liftOf_spec Fq _)

end RamanujanPetersson.EtLpsi

end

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

end Regular

section Lift

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N]
  (ρ : Representation k G M) (σ : Representation k G N) (Γ : Subgroup G)

/-- Under `H2All`, a cocycle with values in a subrepresentation `W` lifts along an equivariant `q` onto `W`. -/
theorem lift_of_values {l n : ℕ} (hall : H2All k G Γ l n) [Finite M] (hM : ∀ m : M, (l ^ n) • m = 0)
    (hρ : IsOpen (ρ.ker : Set G)) (q : M →ₗ[k] N) (hq : ∀ (g : G) (m : M), q (ρ g m) = σ g (q m))
    (W : Subrepresentation σ) (hqW : ∀ m, q m ∈ W.toSubmodule)
    (hsurj : ∀ w ∈ W.toSubmodule, ∃ m, q m = w)
    (z : Z1 σ Γ) (hz : ∀ g, (z : Γ → N) g ∈ W.toSubmodule) :
    ∃ c : Z1 ρ Γ, ∀ g, q ((c : Γ → M) g) = (z : Γ → N) g := by
  let q' : M →ₗ[k] W.toSubmodule := q.codRestrict W.toSubmodule hqW
  have hq' : ∀ (g : G) (m : M), q' (ρ g m) = W.toRepresentation g (q' m) := fun g m => Subtype.ext (hq g m)
  have hs' : Function.Surjective q' := fun w => by
    obtain ⟨m, hm⟩ := hsurj w w.2
    exact ⟨m, Subtype.ext hm⟩
  obtain ⟨hlc, hco⟩ := (mem_Z1 σ Γ _).1 z.2
  have hzW : (fun g => (⟨(z : Γ → N) g, hz g⟩ : W.toSubmodule)) ∈ Z1 W.toRepresentation Γ := by
    refine (mem_Z1 _ Γ _).2 ⟨IsLocallyConstant.desc _ Subtype.val hlc Subtype.val_injective,
      fun g h => Subtype.ext ?_⟩
    simpa [toRep_val] using hco g h
  obtain ⟨c, hc⟩ := z1Map_surjective_of_all ρ W.toRepresentation Γ hall hM hρ q' hq' hs' ⟨_, hzW⟩
  refine ⟨c, fun g => ?_⟩
  have := congrArg (fun z : Z1 W.toRepresentation Γ => (((z : Γ → W.toSubmodule) g : W.toSubmodule) : N)) hc
  exact this

end Lift

section Cocycles

end Cocycles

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

lemma avg_apply (f : P →ₗ[R] Q) (v : P) : avg ρ σ f v = ∑ g : G, σ g (f (ρ g⁻¹ v)) := by
  simp [avg, LinearMap.sum_apply]

end Avg

section SES

end SES

section Perm

end Perm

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

variable [AddCommGroup V0] [AddCommGroup V1] [AddCommGroup V2]

instance instAddCommGroupTri : ∀ i, AddCommGroup (Tri V0 V1 V2 i)
  | 0 => inferInstanceAs (AddCommGroup V0)
  | 1 => inferInstanceAs (AddCommGroup V1)
  | 2 => inferInstanceAs (AddCommGroup V2)
  | _ + 3 => inferInstanceAs (AddCommGroup PUnit)

end Tri

section Local

end Local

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

theorem sum_coeff_trunc [DecidableEq Gf] (a : MonoidAlgebra Λ Gf) (h : Gf) :
    ∑ s : S, (trunc S a).coeff (h * s) = a.coeff (QuotientGroup.mk h : Gf ⧸ S).out := by
  obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul S h
  have hmk : ∀ s : S, (QuotientGroup.mk (h * s) : Gf ⧸ S) = QuotientGroup.mk h := fun s =>
    QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact S.inv_mem s.2)
  have h0 : ∀ s ∈ (Finset.univ : Finset S), s ≠ t → (trunc S a).coeff (h * s) = 0 := fun s _ hs => by
    rw [trunc_coeff, hmk s, ht, if_neg fun h' => hs (Subtype.ext (mul_left_cancel h')).symm]
  rw [Finset.sum_eq_single t h0 (fun ht' => absurd (Finset.mem_univ t) ht'), trunc_coeff, hmk t, ht, if_pos rfl]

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

theorem toQCircle_natCast (j : ℕ) : toQCircle N (j : ZMod N) = ((j / N : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using toQCircle_intCast N j

theorem toQCircle_apply (j : ZMod N) : toQCircle N j = ((j.val / N : ℚ) : AddCircle (1 : ℚ)) := by
  rw [← toQCircle_natCast, ZMod.natCast_zmod_val]

/-- The `N`-torsion of `ℚ/ℤ` is the image of `ℤ/N`. -/
theorem exists_toQCircle_eq {y : AddCircle (1 : ℚ)} (hy : N • y = 0) : ∃ k : ZMod N, toQCircle N k = y := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℚ)) y
  have h : (((N : ℚ) * q : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
    exact hy
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 h
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hq : (m : ℚ) / N = q := by
    rw [zsmul_eq_mul, mul_one] at hm
    rw [hm, mul_div_cancel_left₀ _ hN]
  refine ⟨(m : ZMod N), ?_⟩
  rw [toQCircle_intCast, hq]

end Circ

section Gen

end Gen

end

end TameInertia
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

instance udField_isSplittingField (G : A[X]) :
    (G.map (algebraMap A K)).IsSplittingField K (udField A K G) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

end Unr

end

end TameInertia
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

section AdicAdd

variable {S : Type*} [CommRing S] [IsDedekindDomain S] {L : Type*} [Field L] [Algebra S L]
  [IsFractionRing S L] (P : HeightOneSpectrum S)

theorem exists_one_le_adicAdd_sub {x : L} (hx : 0 ≤ adicAdd P x) :
    ∃ r : S, 1 ≤ adicAdd P (x - algebraMap S L r) := by
  obtain ⟨r, hr⟩ := P.exists_valuation_sub_lt_of_integer ((adicAdd_nonneg_iff P x).1 hx) 1
  refine ⟨r, ?_⟩
  have key : P.valuation L (algebraMap S L r - x) ≤ exp (-((1 : ℕ) : ℤ)) := by
    by_cases h0 : P.valuation L (algebraMap S L r - x) = 0
    · rw [h0]; exact zero_le
    rw [Units.val_one] at hr
    rw [← exp_log h0] at hr ⊢
    rw [← exp_zero, exp_lt_exp] at hr
    rw [exp_le_exp]
    omega
  have := (natCast_le_adicAdd_iff P _ 1).2 key
  rw [← AddValuation.map_neg, neg_sub] at this
  simpa using this

section Smul

end Smul

end AdicAdd

section Residue

end Residue

section Inertia

end Inertia

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Swan_HerbQ =====
section

/-!
# S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula

`π : G →* Q` surjective with kernel `H`, ramification functions `R` on `G` and `S` on `Q` satisfying Serre's
quotient formula (IV §1 Prop 3) `i_Q(s) |H| = ∑_{π σ = s} i_G(σ)` for `s ≠ 1` (`QuotFormula`). Then
(Serre IV §3 Lemma 5, Prop 15, Herbrand's theorem):
* `i_Q(s) - 1 = φ_H(i_G(σ_s) - 1)` for a lift `σ_s` of maximal `i` (`toNat_i_eq`);
* `φ_Q(φ_H(m)) = φ_G(m)` whenever `φ_H(m)` is a natural number (`phi_trans`);
* `π(G^v) = Q^v` (`map_upper`): upper numbering is compatible with quotients.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

namespace RamFn

variable {G Q : Type*} [Group G] [Group Q] [Fintype G] [Fintype Q] [DecidableEq Q]
  (R : RamFn G) (S : RamFn Q) (π : G →* Q)

variable {π} (hπ : Function.Surjective π)
include R hπ

/-- Serre IV §3 Lemma 5: `i_Q(s) = φ_H(i_G(σ_s) - 1) + 1`. -/
theorem toNat_i_eq (hq : QuotFormula R S π) {s : Q} (hs : s ≠ 1) :
    ((S.i s).toNat : ℚ) = (R.restrict π.ker).phi (R.jdx (R.best hπ s)) + 1 := by
  obtain ⟨n, hn1, hn⟩ := R.exists_i_eq (R.best_ne_one hπ hs)
  have h1 := hq s hs
  rw [R.sum_fib hπ s] at h1
  have h2 : ∀ τ : π.ker, (R.i (R.best hπ s * τ)).toNat = (R.restrict π.ker).w τ (R.jdx (R.best hπ s)) := by
    intro τ
    rw [R.i_best_mul hπ s τ, w, restrict_i, jdx, hn, ENat.toNat_coe, Nat.sub_add_cancel hn1]
  simp_rw [h2] at h1
  have h3 := sum_w (R.restrict π.ker) (R.jdx (R.best hπ s))
  have hH : (0 : ℚ) < Nat.card π.ker := cardG_pos (G := π.ker)
  have h4 : ((S.i s).toNat : ℚ) * Nat.card π.ker = Nat.card π.ker * ((R.restrict π.ker).phi
      (R.jdx (R.best hπ s)) + 1) := by
    rw [← h3]; exact_mod_cast h1
  rw [mul_comm] at h4
  exact mul_left_cancel₀ hH.ne' h4

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResFrob =====
section

/-!
# S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees

* `isUnit_of_pow_eq_self`, `card_le_of_pow_eq`: elementary facts on `d ^ n = d`.
* `exists_frob_mem` (abstract, profinite `H` with invariants `A'`): some `h ∈ H` acts as `x ↦ x^(p^k)` modulo `P`.
* `exists_frob_level`: at the pro-chart, for a level `L` on whose ring `y^(p^k) ≡ y` modulo `P`.
* `mem_fix_sup`, `mem_fix_constLevel`: such an `h` fixes `L ⊔ K(𝔽_{p^k})`.
* `card_quot_sup_le`: the residue field of `L ⊔ K(𝔽_{p^k})` under `P` has at most `p^k` elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section AbsFrob

end AbsFrob

section AbsFrobFix

end AbsFrobFix

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-! ## Fixed levels of one element -/

theorem mem_fixF {h : Pi1 A K} {x : maxUnram A K} (hx : h x = x) : (x : AlgebraicClosure K) ∈ fixF A h := by
  refine (IntermediateField.mem_map _).2 ⟨x, (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => ?_, rfl⟩
  have hs : h ∈ MulAction.stabilizer (Pi1 A K) x := hx
  exact (Subgroup.zpowers_le.2 hs) hg

theorem fix_of_mem_fixF {h : Pi1 A K} {x : maxUnram A K} (hx : (x : AlgebraicClosure K) ∈ fixF A h) : h x = x := by
  obtain ⟨z, hz, hzx⟩ := (IntermediateField.mem_map _).1 hx
  have hzx' : z = x := Subtype.ext hzx
  subst hzx'
  exact (IntermediateField.mem_fixedField_iff _ _).1 hz h (Subgroup.mem_zpowers h)

end Chart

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

end Ext

/-! ## Degree 0 -/

/-! ## Degree 1: the map -/

theorem resEv_apply (c : Γ → coindV H.subtype σ) (h : geoU Γ H) :
    resEv Γ H σ c h = ((c (geoToΓ Γ H h) : coindV H.subtype σ) : G → M) 1 := rfl

/-! ## Degree 1: surjectivity (the Shapiro lift) -/

theorem exists_cosetReps [(H.subgroupOf Γ).FiniteIndex] : Nonempty (CosetReps Γ H) := by
  classical
  let K := H.subgroupOf Γ
  let q : Γ → Quotient (QuotientGroup.rightRel K) := Quotient.mk _
  have hq : ∀ y : Γ, (y : G) * ((q y).out : G)⁻¹ ∈ H := fun y => by
    have h1 : QuotientGroup.rightRel K (q y).out y := Quotient.exact (Quotient.out_eq (q y))
    have h2 := QuotientGroup.rightRel_apply.mp h1
    simpa [K, Subgroup.mem_subgroupOf] using h2
  haveI : Finite (Quotient (QuotientGroup.rightRel K)) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel K).symm
  refine ⟨⟨fun y => if (y : G) ∈ H then 1 else (q y).out, fun y => ?_, fun y y' hyy => ?_, ?_, ?_⟩⟩
  · split_ifs with hy
    · simpa using hy
    · exact hq y
  · have hiff : (y' : G) ∈ H ↔ (y : G) ∈ H := by
      constructor
      · intro h'
        have : (y : G) = ((y' : G) * (y : G)⁻¹)⁻¹ * y' := by group
        rw [this]; exact H.mul_mem (H.inv_mem hyy) h'
      · intro h'
        have : (y' : G) = ((y' : G) * (y : G)⁻¹) * y := by group
        rw [this]; exact H.mul_mem hyy h'
    have hqq : q y' = q y := (Quotient.sound (QuotientGroup.rightRel_apply.mpr
      (by simpa [K, Subgroup.mem_subgroupOf] using hyy))).symm
    simp only [hiff, hqq]
  · simp [H.one_mem]
  · refine ((Set.finite_range (Quotient.out : Quotient (QuotientGroup.rightRel K) → Γ)).insert 1).subset ?_
    rintro _ ⟨y, rfl⟩
    by_cases hy : (y : G) ∈ H
    · simp [hy]
    · simp only [hy, if_false]
      exact Set.mem_insert_of_mem _ ⟨q y, rfl⟩

variable {Γ H} (R : CosetReps Γ H)

/-- `η y = y * (r y)⁻¹ ∈ Γ ∩ H`. -/
def CosetReps.eta (y : Γ) : geoU Γ H :=
  ⟨⟨(y : G) * (R.r y : G)⁻¹, R.mem y⟩,
    Subgroup.mem_subgroupOf.mpr (Γ.mul_mem y.2 (Γ.inv_mem (R.r y).2))⟩

theorem CosetReps.r_r_mul (y g : Γ) : R.r (R.r y * g) = R.r (y * g) :=
  R.coset _ _ (by
    have h := H.inv_mem (R.mem y)
    convert h using 1
    push_cast; group)

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelAlg =====
section

/-!
# S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)

For an extension `0 → M →i E →p Λ → 0` of representations (`IsRepExt`), a lift `w` of `1` and, for every
boundary index `s`, an `I_s`-fixed lift `w'_s` of `1`:

* `relB` (`b_s := i⁻¹ (w - w'_s)`), `relPair` (`(c_w, b)` with `c_w = extCocycle`), **`relPair_mem`** (it is a
  relative cocycle of `CurveCoh.Z1c`), `relClass` (its class in `CurveCoh.H1c`);
* **`relClass_congr`**: the class does not depend on the lift `w`;
* **`relPair_eq_of`**: a characterization through any linear `φ : E → I₀` that restricts to an injective `ι` on `M`
  and intertwines the actions with operators `T τ`; consequences **`relPair_add`**, **`relPair_eq_zero`**,
  **`relClass_add`**.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtCompact.RelAlg

open RamanujanPetersson.EtCompact

variable {Λ : Type} [CommRing Λ] {P : Type} [Group P] [TopologicalSpace P]
  {M : Type} [AddCommGroup M] [Module Λ M] {ρ : Representation Λ P M}
  {E : Type} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ P E} {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}
  {S : Type}

section Phi

variable {I₀ : Type} [AddCommGroup I₀] [Module Λ I₀]

/-- **Characterization of the relative data** through `φ : E → I₀` with `φ ∘ i = ι` injective and
`φ ∘ ρE τ = T τ ∘ φ`. -/
theorem relPair_eq_of (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w)
    (ι : M →ₗ[Λ] I₀) (hι : Function.Injective ι) (φ : E →ₗ[Λ] I₀) (hφ : ∀ m, φ (i m) = ι m)
    (T : P → I₀ →ₗ[Λ] I₀) (hT : ∀ τ v, φ (ρE τ v) = T τ (φ v))
    (c₀ : (⊤ : Subgroup P) → M) (b₀ : S → M)
    (hc₀ : ∀ g : (⊤ : Subgroup P), ι (c₀ g) = T (g : P) (φ w) - φ w)
    (hb₀ : ∀ s, ι (b₀ s) = φ w - φ (w' s)) :
    relPair h w w' hp = (c₀, b₀) := by
  refine Prod.ext (funext fun g => hι ?_) (funext fun s => hι ?_)
  · show ι (extCocycle h w g.1) = ι (c₀ g)
    rw [hc₀, ← hφ, i_extCocycle, map_sub, hT]
  · show ι (relB h w w' hp s) = ι (b₀ s)
    rw [hb₀, ← hφ, i_relB, map_sub]

variable {E₁ E₂ : Type} [AddCommGroup E₁] [Module Λ E₁] [AddCommGroup E₂] [Module Λ E₂]

/-- **Vanishing of the relative data** when `w` and all `w'_s` have the same `T`-fixed image. -/
theorem relPair_eq_zero (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w)
    (ι : M →ₗ[Λ] I₀) (hι : Function.Injective ι) (φ : E →ₗ[Λ] I₀) (hφ : ∀ m, φ (i m) = ι m)
    (T : P → I₀ →ₗ[Λ] I₀) (hT : ∀ τ v, φ (ρE τ v) = T τ (φ v)) (y : I₀) (hy : ∀ τ, T τ y = y)
    (hw : φ w = y) (hw' : ∀ s, φ (w' s) = y) :
    relPair h w w' hp = 0 :=
  relPair_eq_of h w w' hp ι hι φ hφ T hT 0 0 (fun g => by rw [hw, hy, sub_self, Pi.zero_apply, map_zero])
    (fun s => by rw [hw, hw', sub_self, Pi.zero_apply, map_zero])

end Phi

end RamanujanPetersson.EtCompact.RelAlg

end

end

-- ===== S4.Def_RP_GOS_B_Loc =====
section

/-!
# S4-GOS-B, part Loc: local trace bounds from the different (Riemann-Hurwitz input F2)

For a Dedekind extension `A → B` (`B` the integral closure of `A` in `L`, `L / K` finite separable):
* `mul_mem_of_val_le`, `val_le_of_mul_mem`: `x · I ⊆ B` iff `v_Q(x) ≤ exp (ord_Q I)` for all `Q`;
* `mem_dual_one_iff`, `mem_dual_one_of_val`, `val_le_of_mem_dual_one`: the trace dual of `B` is `𝔇⁻¹`
  in valuation form (`d_Q = ordI Q (differentIdeal A B)`);
* **`val_trace_le`** (F2): if `v_Q(y) ≤ exp (e_Q n + d_Q)` for every `Q` over `P`, then `v_P(Tr y) ≤ exp n`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped nonZeroDivisors

namespace RamanujanPetersson.GOS

section ValCrit

end ValCrit

section Dual

variable (A K : Type*) {L : Type*} (B : Type*)
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
  [Module.IsTorsionFree A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
variable [Module.Finite A B] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]

theorem mem_dual_one_iff {x : L} :
    x ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) ↔
      ∀ δ ∈ differentIdeal A B, x * algebraMap B L δ ∈ (algebraMap B L).range := by
  have hD : ((differentIdeal A B : Ideal B) : FractionalIdeal B⁰ L) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact differentIdeal_ne_bot' (L := L) A K B
  rw [← inv_inv (FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)), ← coeIdeal_differentIdeal A K L B,
    FractionalIdeal.mem_inv_iff hD]
  constructor
  · intro h δ hδ
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff B⁰).1 (h _ (FractionalIdeal.mem_coeIdeal_of_mem B⁰ hδ))
    exact ⟨b, hb⟩
  · intro h y hy
    obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal B⁰).1 hy
    obtain ⟨b, hb⟩ := h δ hδ
    exact (FractionalIdeal.mem_one_iff B⁰).2 ⟨b, hb⟩

variable {A K B}

theorem mem_dual_one_of_val {x : L}
    (hx : ∀ Q : HeightOneSpectrum B, Q.valuation L x ≤ exp (ordI Q (differentIdeal A B) : ℤ)) :
    x ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) :=
  (mem_dual_one_iff A K B).2 fun _ hδ => mul_mem_of_val_le L hx hδ

end Dual

section Trace

end Trace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Loc2 =====
section

/-!
# S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)

Same setting as `Def_RP_GOS_B_Loc` (`A → B` Dedekind, `B` integral closure of `A` in `L`, `L / K` separable).
* `exists_mul_mem_not_mem`: for `v_P(x) ≤ 1` there is `s ∈ A \ P` with `s x ∈ A`;
* `exists_sub_mul_val_le` (R): if `v_P(z) ≤ exp (n+1) = v_P(w)` then `v_P(z - c w) ≤ exp n` for some `c ∈ A`;
* **`exists_val_trace_eq`** (F4): for `Q0` over `P` there is `y` with `v_Q(y) ≤ exp (e_Q n + d_Q)` over `P`
  (one more at `Q0`) and `v_P(Tr y) = exp (n + 1)`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped nonZeroDivisors

namespace RamanujanPetersson.GOS

section Resid

end Resid

section OrdLemmas

end OrdLemmas

section ValOne

end ValOne

section Sharp

variable {A K : Type*} {L : Type*} {B : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
  [Module.IsTorsionFree A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
variable [Module.Finite A B] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]

/-- An element of `(𝔇 Q0)⁻¹` whose trace is not integral. -/
theorem exists_trace_not_mem (Q0 : HeightOneSpectrum B) :
    ∃ x : L, (∀ δ ∈ differentIdeal A B * Q0.asIdeal, x * algebraMap B L δ ∈ (algebraMap B L).range) ∧
      Algebra.trace K L x ∉ (algebraMap A K).range := by
  classical
  have hD : differentIdeal A B ≠ ⊥ := differentIdeal_ne_bot' (L := L) A K B
  have hI : differentIdeal A B * Q0.asIdeal ≠ ⊥ := mul_ne_zero hD Q0.ne_bot
  have hDf : ((differentIdeal A B : Ideal B) : FractionalIdeal B⁰ L) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hD
  have hIf : ((differentIdeal A B * Q0.asIdeal : Ideal B) : FractionalIdeal B⁰ L) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI
  have hIle : ((differentIdeal A B * Q0.asIdeal : Ideal B) : FractionalIdeal B⁰ L) ≤
      ((differentIdeal A B : Ideal B) : FractionalIdeal B⁰ L) :=
    (FractionalIdeal.coeIdeal_le_coeIdeal L).2 Ideal.mul_le_left
  have hle := FractionalIdeal.inv_anti_mono hIf hDf hIle
  have hne : ((differentIdeal A B : Ideal B) : FractionalIdeal B⁰ L)⁻¹ ≠
      ((differentIdeal A B * Q0.asIdeal : Ideal B) : FractionalIdeal B⁰ L)⁻¹ := by
    intro h
    rw [inv_inj, FractionalIdeal.coeIdeal_inj] at h
    have h2 := congrArg (ordI Q0) h
    rw [ordI_mul_asIdeal_self Q0 hD] at h2
    omega
  obtain ⟨x, hxI, hxD⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  have hdual : ((differentIdeal A B : Ideal B) : FractionalIdeal B⁰ L)⁻¹ =
      FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) := by
    rw [coeIdeal_differentIdeal A K L B, inv_inv]
  rw [hdual, FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal B⁰ L) ≠ 0)] at hxD
  push Not at hxD
  obtain ⟨a, ha, hTr⟩ := hxD
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff B⁰).1 ha
  refine ⟨x * algebraMap B L b, fun δ hδ => ?_, by simpa [Algebra.traceForm_apply] using hTr⟩
  have h1 := (FractionalIdeal.mem_inv_iff hIf).1 hxI (algebraMap B L (b * δ))
    (FractionalIdeal.mem_coeIdeal_of_mem B⁰ (Ideal.mul_mem_left _ b hδ))
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff B⁰).1 h1
  exact ⟨c, by rw [hc, map_mul, mul_assoc]⟩

end Sharp

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_CupDuality_Cover =====
section

/-!
# Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places

For a finite extension `Y / F` of function fields over `K` (both carrying the `K[X] ⊆ RatFunc K` package, with
`F → Y` compatible):
* generic Dedekind pairs: `eUnder A w` (ramification index of `w` over `w.under A`), `valuation_under`, `ord_under`;
* the ring maps `Rfin K F → Rfin K Y`, `Rinf K F → Rinf K Y` (integral, torsion free);
* `contr : Place K Y → Place K F`, `eQ F Q`, **`placeVal_contr`** (`v_Q` on `F` is `v_(contr Q) ^ eQ`), `ord_contr`,
  `evU_contr`;
* `placeVal_eq_of_ord`, `eq_of_ord_mul` (two places with `e' ord' = e ord` coincide) and **`contr_placeEquiv`**
  (contraction is invariant under `F`-automorphisms of `Y`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped WithZero

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Oinf)

section Generic

end Generic

section Package

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]
variable {Y : Type*} [Field Y] [Algebra K Y] [Algebra K[X] Y] [Algebra (RatFunc K) Y]
  [IsScalarTower K[X] (RatFunc K) Y] [IsScalarTower K K[X] Y] [FunctionField K Y]
  [Algebra.IsSeparable (RatFunc K) Y]
variable [Algebra F Y] [IsScalarTower K F Y] [IsScalarTower K[X] F Y] [IsScalarTower (RatFunc K) F Y]

instance isScalarTower_Oinf_cover : IsScalarTower (Oinf K) F Y :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (Oinf K) (RatFunc K) F, IsScalarTower.algebraMap_apply (Oinf K) (RatFunc K) Y,
      ← IsScalarTower.algebraMap_apply (RatFunc K) F Y]

end Package

end RamanujanPetersson.CupDuality


end

-- ===== S4.Def_RP_GOS_A_Unr =====
section

/-!
# S4-GOS-A, part 5: the inertia ring is unramified

For `S / R` Dedekind with Galois group `G` and `Q` a height-one prime of `S` with finite residue field, the inertia
ring `S ^ (I_Q)` (`inertiaRing R G Q`) is Dedekind and finite over `R` (global instances `fixed_*`), the prime
`Q ∩ S^(I_Q)` has ramification index one over `R` (`ramificationIdx_inertiaRing`), so `Q` does not divide the
extended different of `S^(I_Q) / R` (`not_dvd_map_differentIdeal`).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain
open scoped Classical Pointwise nonZeroDivisors

namespace RamanujanPetersson.GOS

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section Instances

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {G : Type*} [Group G]
  [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) [Module.Finite R S]

instance fixed_finite_top : Module.Finite (FixedPoints.subalgebra R S H) S := Swan.finite_fixed H

instance fixed_isIntegral : Algebra.IsIntegral R (FixedPoints.subalgebra R S H) :=
  Swan.isIntegral_fixedSubalgebra H

end Instances

section Unr

end Unr

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_A_Hilb =====
section

/-!
# S4-GOS-A, part 6: Hilbert's different formula

`S / R` finite torsion-free extension of Dedekind domains with Galois group `G`, `Q` a height-one prime of `S` with
finite residue field and inertia group `I_Q`. The different of `S / R` has the same `Q`-exponent as that of
`S / S^(I_Q)` (part 5: `S^(I_Q)` is unramified at `Q`), and `S / S^(I_Q)` is totally ramified (part 4), so
* `ordI_differentIdeal`: `v_Q(𝔇_{S/R}) = ∑_{σ ∈ I_Q, σ ≠ 1} v_Q(ϖ - σ ϖ)` for any uniformizer `ϖ`;
* `ordI_differentIdeal_eq_sum_ramFn`: `v_Q(𝔇_{S/R}) = ∑_{σ ∈ I_Q, σ ≠ 1} i_Q(σ)` with S4-Swan's ramification
  function of `Swan.inertiaLocData`;
* `ordI_differentIdeal_eq_sum_lower`: `v_Q(𝔇_{S/R}) = ∑_{u ≥ 0} (|G_u| - 1)` (lower numbering).
The subgroup version (`S^H ⊆ S`) is the case `R := FixedPoints.subalgebra R S H`, `G := H` (instances of part 5).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain
open scoped Classical Pointwise nonZeroDivisors

namespace RamanujanPetersson.GOS

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section Hilb

end Hilb

section Lower

end Lower

section Ram

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] {G : Type*} [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S] {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L] (Q : HeightOneSpectrum S) [Finite (S ⧸ Q.asIdeal)] [Fintype (Q.asIdeal.inertia G)]

omit [IsDedekindDomain R] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  [MulSemiringAction G S] [IsGaloisGroup G R S] [MulSemiringAction G L] [Finite (S ⧸ Q.asIdeal)]
  [Fintype (Q.asIdeal.inertia G)] in
theorem adicAdd_algebraMap_eq {x : S} (hx : x ≠ 0) :
    Swan.adicAdd Q (algebraMap S L x) = ((ordI Q (Ideal.span {x}) : ℤ) : WithTop ℤ) := by
  refine Swan.withTop_eq_of_natCast_le_iff (Swan.adicAdd_algebraMap_nonneg Q x)
    (WithTop.coe_nonneg.2 (Int.natCast_nonneg _)) fun n => ?_
  rw [Swan.natCast_le_adicAdd_algebraMap_iff, ← le_ordI_span_iff Q hx, ← WithTop.coe_natCast,
    WithTop.coe_le_coe, Int.ofNat_le]

end Ram

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Swan_GlobP =====
section

/-!
# S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level

For a morphism of Galois covers `f : CoverHom C C'` with function fields `L ⊆ L'` (compatible with `f`), the
infinity charts form a tower `O_∞ → infChart L → infChart L'` (`infChartAlg`), every place `Q'` of `L'` over `∞`
lies over the place `underInf Q'` of `L`, and the inertia local data at the two places form a `LocData.Tower`
along `f.grpHom` (`infTower`, from `GlobS.inertiaTower`). Hence (`swanInf_comp`, `allBrkInf_comp`):

* `Sw_{Q'}(ρ ∘ f) = Sw_{Q' ∩ L}(ρ)` for every representation `ρ` of the cover group of `C`;
* `ρ ∘ f` has all breaks `x` at `Q'` iff `ρ` has all breaks `x` at `Q' ∩ L` (Herbrand's theorem).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson

namespace Swan.LocData

end Swan.LocData

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ChartMap

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] (L L' : Type) [Field L] [Field L']
  [Algebra (RatFunc Fq) L] [Algebra (RatFunc Fq) L'] [Algebra L L'] [IsScalarTower (RatFunc Fq) L L']

theorem isScalarTower_Oinf : IsScalarTower (Places.Oinf Fq) L L' :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (Places.Oinf Fq) (RatFunc Fq) L,
      IsScalarTower.algebraMap_apply (Places.Oinf Fq) (RatFunc Fq) L',
      IsScalarTower.algebraMap_apply (RatFunc Fq) L L']

end ChartMap

section Action

end Action

section Level

end Level

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Swan_GlobPc =====
section

/-!
# S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place

If `τ • P = P'` for two height-one primes of a Dedekind domain with a Galois action, then
`v_{P'}(τ x) = v_P(x)` (`adicAdd_smul_eq`), conjugation `σ ↦ τ⁻¹ σ τ` maps the inertia group of `P'` onto that
of `P` (`conjInertia`), and the two inertia local data form a `LocData.Tower` along `τ` with trivial kernel
(`conjTower`). Isomorphic representations have equal Swan conductors and breaks (`RamFn.swan_equiv`,
`RamFn.allBrk_equiv`), so the Swan conductor and breaks of `ρ` restricted to inertia agree at `P` and `P'`.
At `∞` the base `O_∞` is local, so the cover group acts transitively on the places over `∞`
(`GalCover.exists_smul_inf`), giving `GalCover.swanInf_eq` and `GalCover.allBrkInf_eq`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson

namespace Swan

section AdicConj

variable {S : Type*} [CommRing S] [IsDedekindDomain S] {L : Type*} [Field L] [Algebra S L]
  [IsFractionRing S L] {G : Type*} [Group G] [MulSemiringAction G S] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
include hc

/-- The Galois action transports valuations: `v_{τP}(τ x) = v_P(x)`. -/
theorem adicAdd_smul_eq (τ : G) {P P' : HeightOneSpectrum S} (h : τ • P.asIdeal = P'.asIdeal) (x : L) :
    adicAdd P' (τ • x) = adicAdd P x := by
  have hpow : ∀ n : ℕ, τ • (P.asIdeal ^ n) = P'.asIdeal ^ n := fun n => by
    rw [Ideal.pointwise_smul_def, Ideal.map_pow, ← Ideal.pointwise_smul_def, h]
  have hint : ∀ r : S, adicAdd P' (algebraMap S L (τ • r)) = adicAdd P (algebraMap S L r) := by
    intro r
    refine withTop_eq_of_natCast_le_iff (adicAdd_algebraMap_nonneg P' _)
      (adicAdd_algebraMap_nonneg P _) (fun n => ?_)
    rw [natCast_le_adicAdd_algebraMap_iff, natCast_le_adicAdd_algebraMap_iff, ← hpow n]
    exact Ideal.smul_mem_pointwise_smul_iff
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  rw [smul_div₀', hc, hc, AddValuation.map_div, AddValuation.map_div, hint, hint]

end AdicConj

section ConjInertia

end ConjInertia

section ConjTower

end ConjTower

section RepEquiv

namespace RamFn

end RamFn

end RepEquiv

section ConjRep

end ConjRep

section ConjSwan

end ConjSwan

end Swan

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Place

end Place

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Swan_GlobAS1 =====
section

/-!
# S4-Swan (K2), part 21: the valuation at `∞` of `Fq(X)` is minus the degree

For the (unique) height-one prime `p` of `O_∞ ⊆ Fq(X)`, `adicAdd p x = -deg x` (`adicAdd_inf_eq`): `p = (1/X)`,
`v_p(1/X) = 1`, and `x / X^{deg x}` is a unit of `O_∞`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain Polynomial

namespace RamanujanPetersson

namespace Swan

section InfVal

variable {Fq : Type} [Field Fq] [DecidableEq (RatFunc Fq)] (p : HeightOneSpectrum (Places.Oinf Fq))

theorem adicAdd_eq_zero_of_mem {u : RatFunc Fq} (hu : u ∈ Places.Oinf Fq) (hu' : u⁻¹ ∈ Places.Oinf Fq)
    (h0 : u ≠ 0) : adicAdd p u = 0 := by
  have ha : 0 ≤ adicAdd p u := adicAdd_algebraMap_nonneg p (⟨u, hu⟩ : Places.Oinf Fq)
  have hb : 0 ≤ adicAdd p u⁻¹ := adicAdd_algebraMap_nonneg p (⟨u⁻¹, hu'⟩ : Places.Oinf Fq)
  have hs : adicAdd p u + adicAdd p u⁻¹ = 0 := by
    rw [← AddValuation.map_mul, mul_inv_cancel₀ h0, AddValuation.map_one]
  exact ((add_eq_zero_iff_of_nonneg ha hb).1 hs).1

end InfVal

end Swan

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

variable (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Algebra Fq k]

theorem conjPoly_prod_fixed (Q : k[X]) (hQ : Q ≠ 0) :
    (∏ j ∈ Finset.range (Module.finrank Fq k), conjPoly Fq k Q j).map
        ((frobK Fq k : k ≃ₐ[Fq] k) : k →+* k) =
      ∏ j ∈ Finset.range (Module.finrank Fq k), conjPoly Fq k Q j := by
  rw [Polynomial.map_prod]
  simp only [conjPoly_succ]
  have h1 := Finset.prod_range_succ' (conjPoly Fq k Q) (Module.finrank Fq k)
  have h2 := Finset.prod_range_succ (conjPoly Fq k Q) (Module.finrank Fq k)
  have h3 := h1.symm.trans h2
  rw [conjPoly_zero, conjPoly_finrank] at h3
  exact mul_right_cancel₀ hQ h3

end Frob

section OinfInt

variable (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Algebra Fq k] [DecidableEq (RatFunc Fq)] [DecidableEq (RatFunc k)] [Algebra (RatFunc Fq) (RatFunc k)]

theorem isIntegral_const (c : k) : IsIntegral (Oinf Fq) (algebraMap k (RatFunc k) c) := by
  refine ⟨X ^ Fintype.card k - X, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Fintype.one_lt_card)
  · rw [eval₂_sub, eval₂_X_pow, eval₂_X, ← map_pow, FiniteField.pow_card, sub_self]

end OinfInt

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pi1Geo =====
section

/-!
# S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`

* `fixConst_iff_of_conj` / `frobConst_iff_of_conj`: "fixes the constants" and "acts as `x ↦ x^q` on the constants"
  are invariant under conjugation by a ring isomorphism.
* `kE : K_U ≃+* K_U(E)` with `theta σ = kE⁻¹ σ kE`; `theta_mem_pi1geo_iff`, `theta_isFrobLift_iff`.
* `isConst_pow_iff`, `pi1geo_pow`: the constants of level `q^d` are those of level `q` (`d ≥ 1`);
  `IsFrobLift.pow'`: `φ^d` is a `q^d`-Frobenius lift.
* `pi1Congr h : π₁(A) ≃ₜ* π₁(B)` for `h : K_U(A) = K_U(B)`, compatible with `pi1geo` and `IsFrobLift`.
* `pi1Kc : π₁(Rfin k' E) ≃ₜ* π₁(𝔽_q[X], E)` for the full constant field `k' = Kc 𝔽_q E`, with
  `pi1Kc_mem_pi1geo_iff` (level `#k'` on the left, `q` on the right) and `pi1Kc_isFrobLift_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

theorem isConst_pow_of {L : Type} [Field L] {q : ℕ} {x : L} (d : ℕ) (hx : IsConst q x) :
    IsConst (q ^ d) x := by
  obtain ⟨n, hn, h⟩ := hx
  refine ⟨n, hn, ?_⟩
  rw [← pow_mul, mul_comm]
  exact pow_pow_mul_self h d

end Pow

/-! ### `theta` -/

section Theta

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

end Congr

/-! ### The full constant field -/

section KcPi1

end KcPi1

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtLift =====
section

/-!
# S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers

* `liftHom r hr π hker : G →* Gf` (`π` through a surjection `r` with `ker r ≤ ker π`), `liftHom_apply`;
* `card_fixed_blk_lift`: `card_fixed_blk` with `Γ`, `F`, `π` given upstairs (in `P`, e.g. `π₁(U)`), through
  `r : P →* G`: the count is `#{p ∈ π(Γ) | (p a)⁻¹ π(F) (p a) = γ}`;
* `mem_blkH_of_fix_iff` (`x ζ = ζ`: `x ∈ H_ω ↔ π x = 1`), `mem_blkH_of_ginv_iff` (`x ζ = g⁻¹ ζ`:
  `x ∈ H_ω ↔ π x = π g⁻¹`);
* `mem_fixRestrict_iff`, `isOpen_fixRestrict`, `resPt_eq_one_of_fix`: the fixer of a finite level `L ≤ K_U` is open
  and is `ker resPt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section LiftHom

variable {P G Gf : Type} [Group P] [Group G] [Group Gf]

/-- `π` through a surjection `r` with `ker r ≤ ker π`. -/
def liftHom (r : P →* G) (hr : Function.Surjective r) (π : P →* Gf) (hker : ∀ σ, r σ = 1 → π σ = 1) :
    G →* Gf where
  toFun g := π (hr g).choose
  map_one' := hker _ (hr 1).choose_spec
  map_mul' g h := by
    rw [← map_mul]
    apply eq_of_lift_eq r π hker
    rw [map_mul, (hr _).choose_spec, (hr g).choose_spec, (hr h).choose_spec]

end LiftHom

section PtLift

end PtLift

section BlkFix

end BlkFix

section FixRestrict

end FixRestrict

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_ShapiroCone =====
section

/-!
# S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)

Setting of part 4 (`Def_RP_CurveCoh_Shapiro`): a finite etale cover `f : U → V` with `H = π₁(U) ≤ G = π₁(V)`,
`Γ = π₁^geo(V)`, `Γ ∩ H = π₁^geo(U)` (`geoU Γ H`), `f_* M = pushRep H σ` (coinduction).

Boundary data. `I s` (`s : S`) is the inertia at the boundary point `s` of `V`. The boundary points of `U` over `s`
are the double cosets `(Γ ∩ H) \ Γ / (I s ∩ Γ)`; we index them by `t : T` with `π t = s` and a representative
`x_t = xT t ∈ Γ`, and `J t ≤ H` is the inertia at `t`. The three hypotheses say exactly this:
* `InertiaLift`: on `Γ ∩ H`, `J t = x_t I_{π t} x_t⁻¹`;
* `DCover`: every `y ∈ Γ` is `h * x_t * g` with `h ∈ Γ ∩ H`, `π t = s`, `g ∈ I s ∩ Γ`;
* `DDisj`: the double cosets of distinct `x_t` over the same `s` are disjoint.

Results (any commutative ring `k`):
* `shapiroH1c : H¹_c(Γ, {I_s}; f_* M) →ₗ H¹_c(Γ ∩ H, {J_t}; M)`, `(c, b) ↦ (c|_{Γ∩H}(·)(1), (b_{π t}(x_t) - c(x_t)(1))_t)`;
* `shapiroH1c_injective` (`hcov`, `DCover`), `shapiroH1c_surjective` (+ `DDisj`, `H` open, coset representatives),
  `shapiroH1cEquiv`;
* `h1cToH1_shapiroH1c`: compatible with the forgetful map `H¹_c → H¹` and degree-1 Shapiro (part 4).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

open Representation

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) (σ : Representation k H M) {S T : Type} (I : S → Subgroup G) (π : T → S) (xT : T → Γ)

/-! ## Identities for cocycles with values in `f_* M` -/

/-! ## The map -/

/-- The cone Shapiro map on cochains: `(c, b) ↦ (resEv c, (b_{π t}(x_t) - c(x_t)(1))_t)`. -/
def resEvc : ((Γ → coindV H.subtype σ) × (S → coindV H.subtype σ)) →ₗ[k] ((geoU Γ H → M) × (T → M)) where
  toFun p := (resEv Γ H σ p.1, fun t => ((p.2 (π t) : coindV H.subtype σ) : G → M) (xT t) -
    ((p.1 (xT t) : coindV H.subtype σ) : G → M) 1)
  map_add' p q := by
    refine Prod.ext (map_add (resEv Γ H σ) p.1 q.1) (funext fun t => ?_)
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add]
    abel
  map_smul' a p := by
    refine Prod.ext (map_smul (resEv Γ H σ) a p.1) (funext fun t => ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_sub]

/-! ## Injectivity -/

/-! ## Surjectivity -/

/-- The boundary correction `β_s(y) = σ(h) b'_t - c'(h)` for the chosen decomposition `y = h x_t g`. -/
def betaVal (hT : DCover Γ H I π xT) (q : (geoU Γ H → M) × (T → M)) (s : S) (y : Γ) : M :=
  σ ((Classical.choose (Classical.choose_spec (hT s y)).2 : geoU Γ H) : H) (q.2 (Classical.choose (hT s y))) -
    q.1 (Classical.choose (Classical.choose_spec (hT s y)).2)

end

end CurveCoh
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

theorem kap_mem (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H) (y : G') : kap π hcov y ∈ Γ.map π := by
  obtain ⟨c, hc, -, he⟩ := kap_spec π hcov y
  rw [he]
  exact Subgroup.mem_map_of_mem π hc

theorem kap_eq (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H) (y : G')
    {c : G} (hc : c ∈ Γ) (hyc : (y : G) * c⁻¹ ∈ H) : kap π hcov y = π c := by
  obtain ⟨c', hc', hyc', he⟩ := kap_spec π hcov y
  rw [he]
  have h1 : c * c'⁻¹ ∈ H := by
    have h := H.mul_mem (H.inv_mem hyc) hyc'
    have e : ((y : G) * c⁻¹)⁻¹ * ((y : G) * c'⁻¹) = c * c'⁻¹ := by group
    rwa [e] at h
  have h2 := (hHΓ _ (Γ.mul_mem hc (Γ.inv_mem hc'))).1 h1
  rw [map_mul, map_inv, mul_inv_eq_one] at h2
  exact h2.symm

end BlockIso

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

theorem retr_subtype {s : (P ⧸ Q) →ₗ[R] P} (hs : Q.mkQ ∘ₗ s = LinearMap.id) :
    retr Q hs ∘ₗ Q.subtype = LinearMap.id :=
  LinearMap.ext fun q => Subtype.ext (by
    simp [retr, (Submodule.Quotient.mk_eq_zero Q).2 q.2])

theorem subtype_retr_add {s : (P ⧸ Q) →ₗ[R] P} (hs : Q.mkQ ∘ₗ s = LinearMap.id) :
    Q.subtype ∘ₗ retr Q hs + s ∘ₗ Q.mkQ = LinearMap.id :=
  LinearMap.ext fun x => by simp [retr]

end Quot

section Euler

variable {R : Type*} [CommRing R] {K0 K1 K2 : Type*} [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1]
  [AddCommGroup K2] [Module R K2] (d0 : K0 →ₗ[R] K1) (d1 : K1 →ₗ[R] K2) (hd : ∀ x, d1 (d0 x) = 0)

variable {d0 d1} {f0 : K0 →ₗ[R] K0} {f1 : K1 →ₗ[R] K1} {f2 : K2 →ₗ[R] K2}

theorem mem_range_d0Z (h0 : ∀ x, f1 (d0 x) = d0 (f0 x)) (h1 : ∀ x, f2 (d1 x) = d1 (f1 x)) :
    ∀ z ∈ LinearMap.range (d0Z d0 d1 hd), fZ h1 z ∈ LinearMap.range (d0Z d0 d1 hd) := by
  rintro z ⟨x, rfl⟩
  exact ⟨f0 x, Subtype.ext (h0 x).symm⟩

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

variable {e : Δ₁ ≃ₜ* Δ₂}

theorem b1_comp (h : Intw ρ₁ ρ₂ e) {c : Δ₂ → M} (hc : c ∈ B1 ρ₂ Δ₂) : c ∘ e ∈ B1 ρ₁ Δ₁ := by
  obtain ⟨hz, m, hm⟩ := (mem_B1 ρ₂ Δ₂ c).1 hc
  exact (mem_B1 ρ₁ Δ₁ _).2 ⟨z1_comp h hz, m, fun g => by simp only [Function.comp_apply, hm, h g]⟩

/-- `Z¹` transported along `e`: `c ↦ c ∘ e⁻¹`. -/
def z1Tr (h : Intw ρ₁ ρ₂ e) : Z1 ρ₁ Δ₁ ≃ₗ[k] Z1 ρ₂ Δ₂ where
  toFun c := ⟨(c : Δ₁ → M) ∘ e.symm, z1_comp h.symm c.2⟩
  invFun c := ⟨(c : Δ₂ → M) ∘ e, z1_comp h c.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext (comp_comp_symm (e := e) _)
  right_inv _ := Subtype.ext (comp_symm_comp (e := e) _)

/-! ## The compactly supported part -/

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] {Γ H G' : Subgroup G}
  {S T : Type} {I : S → Subgroup G} {J : T → Subgroup H} {π : T → S} {xT : T → Γ}

/-! ## Shapiro data inside `G'` -/

theorem inertiaLift_sub (hΓ : Γ ≤ G') (hJ : InertiaLift Γ H I J π xT) :
    InertiaLift (geoU Γ G') (H.subgroupOf G') (fun s => (I s).subgroupOf G') (fun t => (J t).comap (downH H G'))
      π (fun t => liftΓ hΓ (xT t)) := by
  intro t h
  exact hJ t (downGeo h)

theorem dCover_sub (hΓ : Γ ≤ G') (hH : H ≤ G') (hT : DCover Γ H I π xT) :
    DCover (geoU Γ G') (H.subgroupOf G') (fun s => (I s).subgroupOf G') π (fun t => liftΓ hΓ (xT t)) := by
  intro s y
  obtain ⟨t, ht, h, g, hg, hy⟩ := hT s (downΓ y)
  exact ⟨t, ht, upGeo hH h, liftΓ hΓ g, hg, Subtype.ext hy⟩

theorem dDisj_sub (hΓ : Γ ≤ G') (hD : DDisj Γ H I π xT) :
    DDisj (geoU Γ G') (H.subgroupOf G') (fun s => (I s).subgroupOf G') π (fun t => liftΓ hΓ (xT t)) := by
  intro t t' hπ h g hg he
  exact hD t t' hπ (downGeo h) (downΓ g) hg (congrArg Subtype.val he)

/-- Coset representatives of `Γ / (Γ ∩ H)` inside `G'`. -/
def cosetReps_sub (hΓ : Γ ≤ G') (R : CosetReps Γ H) : CosetReps (geoU Γ G') (H.subgroupOf G') where
  r y := liftΓ hΓ (R.r (downΓ y))
  mem y := R.mem (downΓ y)
  coset y y' hyy := congrArg (liftΓ hΓ) (R.coset (downΓ y) (downΓ y') hyy)
  one := by
    show liftΓ hΓ (R.r 1) = 1
    rw [R.one]
    rfl
  fin := (R.fin.image (liftΓ hΓ)).subset (by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, ⟨downΓ y, rfl⟩, rfl⟩)

theorem bdryCompat_geo_sub (hH : H ≤ G') (ψ : H) (τ' : T → T) (h' : T → geoU Γ H)
    (hI' : BdryCompat (geoU Γ H) J ψ τ' h') :
    BdryCompat (geoU (geoU Γ G') (H.subgroupOf G')) (fun t => (J t).comap (downH H G')) (upH hH ψ) τ'
      (fun t => upGeo hH (h' t)) := by
  intro t g hg
  exact hI' t (downGeo g) hg

section Top

variable [IsTopologicalGroup G]

theorem frobMatch_sub (hΓ : Γ ≤ G') (hH : H ≤ G') (ψ : H) (τ : S → S) (h : S → Γ) (τ' : T → T)
    (h' : T → geoU Γ H) (hM : FrobMatch Γ H I π xT ψ τ h τ' h') :
    FrobMatch (geoU Γ G') (H.subgroupOf G') (fun s => (I s).subgroupOf G') π (fun t => liftΓ hΓ (xT t))
      (upH hH ψ) τ (fun s => liftΓ hΓ (h s)) τ' (fun t => upGeo hH (h' t)) := by
  intro t
  exact hM t

variable (Γ) in
/-- `Γ ∩ H` computed inside `G'` is `Γ ∩ H`. -/
def eGeoT (hH : H ≤ G') : geoU (geoU Γ G') (H.subgroupOf G') ≃ₜ* geoU Γ H where
  toFun := downGeo
  invFun := upGeo hH
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_induced_rng.2 (continuous_induced_rng.2
    (show Continuous fun x : geoU (geoU Γ G') (H.subgroupOf G') => (((x : H.subgroupOf G') : G') : G) from
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
  continuous_invFun := continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_induced_rng.2
    (show Continuous fun x : geoU Γ H => ((x : H) : G) from continuous_subtype_val.comp continuous_subtype_val)))

theorem downGeo_coe (x : geoU (geoU Γ G') (H.subgroupOf G')) :
    ((downGeo x : geoU Γ H) : H) = downH H G' (x : H.subgroupOf G') := rfl

theorem EH_apply (hH : H ≤ G') (x : H.subgroupOf G') : EH hH x = downH H G' x := rfl

end Top

end AmbSub

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_H2Sh =====
section

/-!
# S4-Lefschetz, L4i3: `H²_c` of an induced trivial module

For `G = H·Γ` with finitely many cosets (`R : CosetReps Γ H`) and `σ` the trivial representation of `H` on `k`,
`H²_c(Γ; Ind_H^G k) = (Ind_H^G k)_Γ ≃ k` by summing over the coset representatives, and every Frobenius
`frobH2c ψ χ` acts there as `χ`.

* `indH` (the indicator of `H`), `sumMap`, `coind_decomp`, `sumMap_rho`, `mk_eq_smul`;
* `h2ShEquiv : H2c (pushRep H σ) Γ ≃ₗ[k] k`, `frobH2c_ind : frobH2c (pushRep H σ) Γ ψ χ = χ • 1`;
* **`trace_frobH2c_ind`**: `Tr(frobH2c ψ χ ^ m | H²_c(Γ; Ind_H^G k)) = χ ^ m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation

section H2Sh

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {Γ H : Subgroup G} (σ : Representation k H k)

variable (R : CosetReps Γ H)

/-- Sum over the coset representatives. -/
def sumMap : coindV H.subtype σ →ₗ[k] k where
  toFun F := ∑ c ∈ R.fin.toFinset, (F : G → k) c
  map_add' F F' := by
    simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a F := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

end H2Sh

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtSum =====
section

/-!
# S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count

* `ptCount S f γ`: the number of `u ∈ S` with `f u` conjugate to `γ`;
* group counting: `card_conj_fiber`, `card_conj_fiber_zero`, `sum_card_conj_eq`, `card_coset_conj`,
  `sum_fixed_blk_card`;
* `pi_mem_geo_of_fix`: an element of `π₁` fixing a primitive `(q^N0 - 1)`-th root of unity (`|Gf| ∣ N0`) maps into
  `π(π₁^geo)`;
* `euler_eq_count`: `Σ_i (-1)^i Tr(ρPC γ⁻¹ ∘ frobPC^m | PC^i) = |Z(γ)| · #{u ∈ S | π(F_u) ~ γ}` (the `hcount`
  hypothesis of `lefschetz_pow_eq_count`), `S` the `F_{q^m}`-points of `U` and `F_u` normalized Frobenius elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation

section Count

variable {G : Type} [Group G]

theorem card_coset_conj (P : Subgroup G) (a X γ : G) :
    Nat.card {p : G // p ∈ P ∧ (p * a)⁻¹ * X * (p * a) = γ} =
      Nat.card {b : G // blk P b = blk P a ∧ b⁻¹ * X * b = γ} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight a) fun p => ?_)
  show p ∈ P ∧ (p * a)⁻¹ * X * (p * a) = γ ↔ blk P (p * a) = blk P a ∧ (p * a)⁻¹ * X * (p * a) = γ
  refine and_congr_left' ?_
  rw [blk_eq_iff, show a * (p * a)⁻¹ = p⁻¹ by group, inv_mem_iff]

end Count

section Main

end Main

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_InstF =====
section

/-!
# S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants

For `k` algebraic over a finite field (so every `c : k` is a constant, `isConst_of_isIntegral`) and
`FK = F(k)` (`hFK`): `hgen_of` (`FK` generated by constants), `isAlgebraic_of`; for `k` algebraically closed
`hcl_of_isAlgClosed` (every constant of `F̄K` lies in `FK`); `isIntegral_polyMap` (`R[X] → k[X]` integral).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

section InstF

variable (p : ℕ) [Fact p.Prime]

/-- Constants of `F̄K` come from an algebraically closed field `k → FK`. -/
theorem hcl_of_isAlgClosed (FK k : Type) [Field FK] [Field k] [Algebra k FK] [IsAlgClosed k]
    (x : AlgebraicClosure FK) (hx : IsConst p x) : ∃ c : FK, algebraMap FK _ c = x := by
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_isConst p k (AlgebraicClosure FK) x hx
  exact ⟨algebraMap k FK a, by rw [← IsScalarTower.algebraMap_apply]; exact ha⟩

end InstF

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Shf =====
section

/-!
# S4-GOS-B, part Shf: integer linear recurrences through the shift operator (O6d, algebra)

* `shiftE R`: the shift `s ↦ (k ↦ s (k + 1))` on `ℕ → R`; `aeval_shiftE_apply`:
  `aeval (shiftE R) P s k = Σ_{j ≤ deg P} P_j s (k + j)`.
* closure: `aeval_add_of`, `aeval_sub_of`, `aeval_prod_sum` (a product annihilates a sum);
  annihilators: `aeval_X_sub_C_geom` (`c^k`), `aeval_X_pow_sub_one` (`n`-periodic), `aeval_prod_powsum`
  (power sums of a multiset); `aeval_int_of_complex` (descent from `ℂ` to `ℤ`).
* `dil d a m = [d ∣ m] d a(m/d)`; `aeval_expand_dil_eq_zero`: `P(X)` kills `a` ⟹ `P(X^d)` kills `dil d a`.
* **`exists_rec_weil`**: for `a k = 1 + Q^k - Σ_{α ∈ c} α^k` with `Π α = Q^g` and `Π (X - α) ∈ ℤ[X]`, the sequence
  `dil d a - Σ_i [n_i ∣ m] n_i` satisfies an integer recurrence with leading coefficient `± Q^(g+1)`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

section Shift

variable (R : Type) [CommRing R]

variable {R}

theorem aeval_prod_powsum (c : Multiset R) :
    aeval (shiftE R) (c.map fun r => X - C r).prod (fun k => (c.map (· ^ k)).sum) = 0 := by
  induction c using Multiset.induction_on with
  | empty =>
    funext k
    simp
  | cons r c ih =>
    have h : (fun k => ((r ::ₘ c).map (· ^ k)).sum) = (fun k => r ^ k) + (fun k => (c.map (· ^ k)).sum) := by
      funext k
      simp
    rw [Multiset.map_cons, Multiset.prod_cons, h]
    exact aeval_add_of _ _ (aeval_X_sub_C_geom r) ih

end Shift

section Dil

end Dil

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_C_C0 =====
section

/-!
# S4-GOS-C, part C0: traces agree on two lifts of the same module

A *lift* of a `Λ`-module `Y` with `G`-action `σ` is a `G`-equivariant surjection `f : X → Y` with `ker f ⊆ t • X`
(`t` nilpotent). **`trace_eq_of_lifts`**: if `X₁`, `X₂` are free finite lifts and `X₁` is projective (Higman), then
`Tr(ρ₁ g) = Tr(ρ₂ g)` for every `g`: an equivariant lift `X₁ → X₂` of the identity of `Y` is bijective, since it is
invertible up to endomorphisms with range in `t • X` (nilpotent).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings

section Nil

variable {Λ : Type*} [CommRing Λ] {X : Type*} [AddCommGroup X] [Module Λ X]

/-- A map between two lifts that lifts the identity, with a linear quasi-inverse, is bijective. -/
theorem bijective_of_lifts {X₁ X₂ Y : Type*} [AddCommGroup X₁] [Module Λ X₁] [AddCommGroup X₂] [Module Λ X₂]
    [AddCommGroup Y] [Module Λ Y] {t : Λ} {N : ℕ} (ht : t ^ N = 0) {f₁ : X₁ →ₗ[Λ] Y} {f₂ : X₂ →ₗ[Λ] Y}
    (hk₁ : ∀ x, f₁ x = 0 → ∃ y, x = t • y) (hk₂ : ∀ x, f₂ x = 0 → ∃ y, x = t • y)
    {φ : X₁ →ₗ[Λ] X₂} {ψ : X₂ →ₗ[Λ] X₁} (hφ : f₂ ∘ₗ φ = f₁) (hψ : f₁ ∘ₗ ψ = f₂) :
    Function.Bijective φ := by
  have h1 : IsUnit (ψ ∘ₗ φ : Module.End Λ X₁) := by
    have hn : IsNilpotent (ψ ∘ₗ φ - 1 : Module.End Λ X₁) := isNilpotent_of_range_smul ht (fun x => hk₁ _ (by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Module.End.one_apply, map_sub]
      rw [← LinearMap.comp_apply f₁ ψ, hψ, ← LinearMap.comp_apply f₂ φ, hφ, sub_self]))
    simpa using hn.isUnit_one_add
  have h2 : IsUnit (φ ∘ₗ ψ : Module.End Λ X₂) := by
    have hn : IsNilpotent (φ ∘ₗ ψ - 1 : Module.End Λ X₂) := isNilpotent_of_range_smul ht (fun x => hk₂ _ (by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Module.End.one_apply, map_sub]
      rw [← LinearMap.comp_apply f₂ φ, hφ, ← LinearMap.comp_apply f₁ ψ, hψ, sub_self]))
    simpa using hn.isUnit_one_add
  have hb1 := (Module.End.isUnit_iff _).mp h1
  have hb2 := (Module.End.isUnit_iff _).mp h2
  refine ⟨fun a b hab => hb1.1 ?_, fun y => ?_⟩
  · show ψ (φ a) = ψ (φ b)
    rw [hab]
  · obtain ⟨x, hx⟩ := hb2.2 y
    exact ⟨ψ x, hx⟩

end Nil

end RamanujanPetersson.GOS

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

theorem exists_fibSec_liftP (g : Γ(S, ⊤)) : ∃ a : K, (fibSec K gS s).appTop.hom (liftP K gS g) = γA K[X] (C a) := by
  rw [liftP, ← appTop_comp_apply, fibSec_snd, appTop_comp_apply]
  obtain ⟨a, ha⟩ := exists_const_of_field K
    (((fibA1Iso K gS s).eX.inv ≫ cptfs (A1.cptOver K gS) s).appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of s.Ω)).inv.hom)
    ((Scheme.ΓSpecIso (CommRingCat.of s.Ω)).hom.hom (s.pt.appTop.hom g))
  refine ⟨a, ?_⟩
  rw [← ha, RingHom.comp_apply, (Scheme.ΓSpecIso (CommRingCat.of s.Ω)).hom_inv_id_apply]

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_LineFam =====
section

/-!
# S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`

* `liftT Q` (the function `Q(T)` on `A¹_T × S`), `famSh Fn M := L_ψ(Fn) ⊗ pr_T^* M`;
* `lineMap_fst`, `lineMap_snd`, `lineMap_ι`: `1 × g` on coordinates;
* **`lineFamIso`**: `(1 × g)^* famSh Fn M ≅ lineSh P l M` when `(1 × g)^* Fn = P(T) + s·l(T)`;
* **`fovLine_fam`**: `H⁰_c(A¹_s, g^* R¹ pr_! famSh Fn M) = 0` under that hypothesis;
* `famFn P₀ Q₁ Q₂ z₁ z₂ := P₀(T) + z₁·Q₁(T) + z₂·Q₂(T)` and **`fovLine_famFn`**: the line hypothesis for every line
  `g` with `g^* z_i = a_i + s·b_i` (instances (a), (b) take `P₀ = T^N`, `Q₁ = T`, `Q₂ = T^2` or `T^3`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtLpsi

section Coord

end Coord

section Swap

end Swap

section Fam

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]

/-- The family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S` (first factor `T`). -/
abbrev famSh (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) (M : EtSh Λ (A1 K)) :
    EtSh Λ (pullback (A1.toSpecK K) gS) :=
  Lpsi Fq Λ ψ _ (ιP Fq K gS) Fn ⊗ (pull (pullback.fst (A1.toSpecK K) gS) Λ).obj M

/-- The family function `P₀(T) + z₁·Q₁(T) + z₂·Q₂(T)` on `A¹_T × S`. -/
def famFn (P₀ Q₁ Q₂ : K[X]) (z₁ z₂ : Γ(S, ⊤)) : Γ(pullback (A1.toSpecK K) gS, ⊤) :=
  liftT K gS P₀ + liftP K gS z₁ * liftT K gS Q₁ + liftP K gS z₂ * liftT K gS Q₂

end Fam

section Line

end Line

end RamanujanPetersson.EtOrth

end

end


