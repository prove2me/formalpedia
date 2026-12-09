-- Prove2me | Definitions.hex_19.hex_85.Def_RPLib_FX_Lisse2D_002
-- name    : RPLib_FX_Lisse2D_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:38:12.906098+00:00
-- url     : https://prove2.me/theorems/1985b848-cfc2-5beb-8f58-29e751d361a4
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 002
-- statement:
--   File 002 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
--   * `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
--   * `S4.Def_RP_JacComplete_Sep`: The Jacobian (unit S4-JacComplete), part `Sep` (tools for separating elements; Mathlib only)
--   * `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
--   * `S4.Def_RP_JacComplete_PlaceVal`: The Jacobian (unit S4-JacComplete), part `PlaceVal` (dictionary D1, generic valuation theory)
--   * `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
--   * `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
--   * `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
--   * `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
--   * `S4.Def_RP_IsogDegA_Fib1`: S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
--   * `S4.Def_RP_IsogDegA_Fib3`: S4-IsogDegA, file Fib3: generic fibre count, part 3 (choice of a generic primitive element)
--   * `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
--   * `S4.Def_RP_JacSymA_B`: S4-JacSymA, file B: the `k`-points of the chart `Sym^g X` (lemma L8 of S4_COREB_ROUTE.md)
--   * `S4.Def_RP_JacSymA_C`: S4-JacSymA, file C: points of the chart are effective divisors (L8, divisor form)
--   * `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
--   * `S4.Def_RP_JacLaw_Span`: S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)
--   * `S4.Def_RP_JacSymB_GenPoly`: S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)
--   * `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
--   * `S4.Def_RP_JacLaw_LinAlg`: S4-JacLaw, file O3: linear algebra for the negation step
--   * `S4.Def_RP_JacLaw_Gram`: S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line
--   * `S4.Def_RP_JacLaw_Pres`: S4-JacLaw, file O4b: the Δ-ratio presentation of `B ⧸ (s)`
--   * `S4.Def_RP_JacLaw_Fam`: S4-JacLaw, file O6b: the Δ-ratio presentation in families
--   * `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
--   * `S4.Def_RP_JacLaw_MonPts`: S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacLaw_Bridge`: S4-JacLaw, file O10a: open immersions from maps that are inverse at points
--   * `S4.Def_RP_JacChunkA_Pts`: Group chunk A0 (unit S4-JacChunkA): closed points over an algebraically closed field
--   * `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
--   * `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
--   * `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
--   * `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
--   * `S4.Def_RP_JacLaw_Sep`: S4-JacLaw, file O9 (part Sep): Lagrange elements, separating elements, reduced quotients
--   * `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
--   * `S4.Def_RP_JacLaw_GenRole`: S4-JacLaw, file O9f (G5 GenRole): one role of the configuration, and the witness steps
--   * `S4.Def_RP_JacLaw_GenCfg`: S4-JacLaw, file O9g (G5 GenCfg): the configuration
--   * `S4.Def_RP_JacChunkA_Val`: Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid
--   * `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
--   * `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
--   * `S4.Def_RP_JacChunkA_Glue`: Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data
--   * `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
--   * `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
--   * `S4.Def_RP_JacChunkB_Uniq`: Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`
--   * `S4.Def_RP_JacChunkB_GPt`: Group chunk B6, part 2a (unit S4-JacChunkB): `k`-points and translations of a group scheme `G'` over `k`
--   * `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
--   * `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
--   * `S4.Def_RP_JacComplete_AJGreedy`: The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`
--   * `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
--   * `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
--   * `S4.Def_RP_JacSymB_GenInt`: S4-JacSymB, file H2d: integrality of `X^g(B)` over the coefficients of `E(w)` (L12, valuative criterion)
--   * `S4.Def_RP_JacSymB_ValAlg`: S4-JacSymB, file H2a: a valuation-ring lemma for the valuative criterion (L12)
--   * `S4.Def_RP_CoreB_Dim`: Core B, O1: the heights on the Jacobian are bounded
--   * `S4.Def_RP_JacAlg_Defs`: Core B algebra, part 1: the `DegreeData` interface (unit S4-JacAlg, lemma L1)
--   * `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
--   * `S4.Def_RP_DegPoly`: Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)
--   * `S4.Def_RP_JacDivisors_H`: S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
--   * `S4.Def_RP_JacDivisors_I`: S4-JacDivisors I (O12 bridges: orders of sections at codimension-one points, affine charts)
--   * `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
--   * `S4.Def_RP_IsogDegA_FF`: S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)
--   * `S4.Def_RP_JacDivisors_M`: S4-JacDivisors M (O14, step E1: rational maps into proper targets are defined in codimension one)
--   * `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
--   * `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
--   * `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
--   * `S4.Def_RP_ThetaCube_SmDed`: S4-ThetaCube, file SmDed (D-B0, part 1): a Dedekind domain of finite type over an algebraically closed field is smooth
--   * `S4.Def_RP_IntersectA_Top`: S4-IntersectA, file Top: general position by a dimension count (topology only)
--   * `S4.Def_RP_IsogDegA_Trans`: S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`
--   * `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
--   * `S4.Def_RP_IntersectA_Fam`: S4-IntersectA, file Fam: the family of translated intersections over `A^g`
--   * `S4.Def_RP_IntersectA_GI`: S4-IntersectA, file GI: integral varieties over an algebraically closed field are geometrically integral
--   * `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
--   * `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
--   * `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
--   * `S4.Def_RP_IntersectB_Aff`: S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)
--   * `S4.Def_RP_IntersectB_Alg`: S4-IntersectB, file Alg: the exact-sequence lemma behind additivity (L33, part 3)
--   * `S4.Def_RP_IntersectB_Gen`: S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)
--   * `S4.Def_RP_IntersectB_Ass`: S4-IntersectB, file Ass: associated points of an ideal sheaf (L33, part 4)
--   * `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
--   * `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
--   * `S4.Def_RP_JacDivisors_A`: S4-JacDivisors A (O1): first facts on regular local rings
--   * `S4.Def_RP_JacDivisors_B`: S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
--   * `S4.Def_RP_JacDivisors_C`: S4-JacDivisors C (O2 and helpers for Serre's hard direction)
--   * `S4.Def_RP_JacDivisors_D`: S4-JacDivisors D (O3a and O4: Serre's hard direction)
--   * `S4.Def_RP_JacDivisors_E`: S4-JacDivisors E (O6: localizations of regular local rings)
--   * `S4.Def_RP_JacDivisors_F`: S4-JacDivisors F (O8: finite free resolutions)
--   * `S4.Def_RP_JacDivisors_G`: S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
--   * `S4.Def_RP_IntersectB_Prime`: S4-IntersectB, file Prime: prime divisors as locally principal ideal sheaves (O6)
--   * `S4.Def_RP_IntersectB_Form`: S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)
--   * `S4.Def_RP_IntersectB_Form2`: S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)
--   * `S4.Def_RP_IntersectB_Pen3`: S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function
--   * `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
--   * `S4.Def_RP_ThetaCube_Pull`: S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor
--   * `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_20.hex_78.Def_RPLib_FX_EtFinite_003

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 002

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
* `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
* `S4.Def_RP_JacComplete_Sep`: The Jacobian (unit S4-JacComplete), part `Sep` (tools for separating elements; Mathlib only)
* `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
* `S4.Def_RP_JacComplete_PlaceVal`: The Jacobian (unit S4-JacComplete), part `PlaceVal` (dictionary D1, generic valuation theory)
* `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
* `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
* `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
* `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
* `S4.Def_RP_IsogDegA_Fib1`: S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
* `S4.Def_RP_IsogDegA_Fib3`: S4-IsogDegA, file Fib3: generic fibre count, part 3 (choice of a generic primitive element)
* `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
* `S4.Def_RP_JacSymA_B`: S4-JacSymA, file B: the `k`-points of the chart `Sym^g X` (lemma L8 of S4_COREB_ROUTE.md)
* `S4.Def_RP_JacSymA_C`: S4-JacSymA, file C: points of the chart are effective divisors (L8, divisor form)
* `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
* `S4.Def_RP_JacLaw_Span`: S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)
* `S4.Def_RP_JacSymB_GenPoly`: S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)
* `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
* `S4.Def_RP_JacLaw_LinAlg`: S4-JacLaw, file O3: linear algebra for the negation step
* `S4.Def_RP_JacLaw_Gram`: S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line
* `S4.Def_RP_JacLaw_Pres`: S4-JacLaw, file O4b: the Δ-ratio presentation of `B ⧸ (s)`
* `S4.Def_RP_JacLaw_Fam`: S4-JacLaw, file O6b: the Δ-ratio presentation in families
* `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
* `S4.Def_RP_JacLaw_MonPts`: S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacLaw_Bridge`: S4-JacLaw, file O10a: open immersions from maps that are inverse at points
* `S4.Def_RP_JacChunkA_Pts`: Group chunk A0 (unit S4-JacChunkA): closed points over an algebraically closed field
* `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
* `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
* `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
* `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
* `S4.Def_RP_JacLaw_Sep`: S4-JacLaw, file O9 (part Sep): Lagrange elements, separating elements, reduced quotients
* `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
* `S4.Def_RP_JacLaw_GenRole`: S4-JacLaw, file O9f (G5 GenRole): one role of the configuration, and the witness steps
* `S4.Def_RP_JacLaw_GenCfg`: S4-JacLaw, file O9g (G5 GenCfg): the configuration
* `S4.Def_RP_JacChunkA_Val`: Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid
* `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
* `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
* `S4.Def_RP_JacChunkA_Glue`: Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data
* `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
* `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
* `S4.Def_RP_JacChunkB_Uniq`: Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`
* `S4.Def_RP_JacChunkB_GPt`: Group chunk B6, part 2a (unit S4-JacChunkB): `k`-points and translations of a group scheme `G'` over `k`
* `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
* `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
* `S4.Def_RP_JacComplete_AJGreedy`: The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`
* `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
* `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
* `S4.Def_RP_JacSymB_GenInt`: S4-JacSymB, file H2d: integrality of `X^g(B)` over the coefficients of `E(w)` (L12, valuative criterion)
* `S4.Def_RP_JacSymB_ValAlg`: S4-JacSymB, file H2a: a valuation-ring lemma for the valuative criterion (L12)
* `S4.Def_RP_CoreB_Dim`: Core B, O1: the heights on the Jacobian are bounded
* `S4.Def_RP_JacAlg_Defs`: Core B algebra, part 1: the `DegreeData` interface (unit S4-JacAlg, lemma L1)
* `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
* `S4.Def_RP_DegPoly`: Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)
* `S4.Def_RP_JacDivisors_H`: S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
* `S4.Def_RP_JacDivisors_I`: S4-JacDivisors I (O12 bridges: orders of sections at codimension-one points, affine charts)
* `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
* `S4.Def_RP_IsogDegA_FF`: S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)
* `S4.Def_RP_JacDivisors_M`: S4-JacDivisors M (O14, step E1: rational maps into proper targets are defined in codimension one)
* `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
* `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
* `S4.Def_RP_ThetaCube_SmDed`: S4-ThetaCube, file SmDed (D-B0, part 1): a Dedekind domain of finite type over an algebraically closed field is smooth
* `S4.Def_RP_IntersectA_Top`: S4-IntersectA, file Top: general position by a dimension count (topology only)
* `S4.Def_RP_IsogDegA_Trans`: S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`
* `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
* `S4.Def_RP_IntersectA_Fam`: S4-IntersectA, file Fam: the family of translated intersections over `A^g`
* `S4.Def_RP_IntersectA_GI`: S4-IntersectA, file GI: integral varieties over an algebraically closed field are geometrically integral
* `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
* `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
* `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
* `S4.Def_RP_IntersectB_Aff`: S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)
* `S4.Def_RP_IntersectB_Alg`: S4-IntersectB, file Alg: the exact-sequence lemma behind additivity (L33, part 3)
* `S4.Def_RP_IntersectB_Gen`: S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)
* `S4.Def_RP_IntersectB_Ass`: S4-IntersectB, file Ass: associated points of an ideal sheaf (L33, part 4)
* `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
* `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
* `S4.Def_RP_JacDivisors_A`: S4-JacDivisors A (O1): first facts on regular local rings
* `S4.Def_RP_JacDivisors_B`: S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
* `S4.Def_RP_JacDivisors_C`: S4-JacDivisors C (O2 and helpers for Serre's hard direction)
* `S4.Def_RP_JacDivisors_D`: S4-JacDivisors D (O3a and O4: Serre's hard direction)
* `S4.Def_RP_JacDivisors_E`: S4-JacDivisors E (O6: localizations of regular local rings)
* `S4.Def_RP_JacDivisors_F`: S4-JacDivisors F (O8: finite free resolutions)
* `S4.Def_RP_JacDivisors_G`: S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
* `S4.Def_RP_IntersectB_Prime`: S4-IntersectB, file Prime: prime divisors as locally principal ideal sheaves (O6)
* `S4.Def_RP_IntersectB_Form`: S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)
* `S4.Def_RP_IntersectB_Form2`: S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)
* `S4.Def_RP_IntersectB_Pen3`: S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function
* `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
* `S4.Def_RP_ThetaCube_Pull`: S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor
* `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
-/

set_option autoImplicit false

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

open PicDescent CurveCoh Kummer GalCover

noncomputable section

section FrobSet

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- `T_m`: the automorphisms acting as `x ↦ x ^ q` on `𝔽_{q^m}`. -/
def frobSet (q m : ℕ) : Set (Pi1 A K) := {σ | ∀ x : maxUnram A K, x ^ q ^ m = x → σ x = x ^ q}

end FrobSet

section Exist

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
theorem cast_ne_zero_of_not_dvd {l : ℕ} [hl : Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) (n : ℕ) :
    ((l ^ n : ℕ) : F) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff F p] at h
  have hpl : p ∣ l := (Fact.out : p.Prime).dvd_of_dvd_pow h
  have hpl' : p = l := (Nat.prime_dvd_prime_iff_eq Fact.out hl.out).1 hpl
  apply hlq
  rw [hq, ← hpl']
  exact dvd_pow_self p he.ne'

end Exist

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_BdS =====
section

/-!
# S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty

* `bdrySetoid`, `BdryS`, `bdryData`: for any chart `R0`, the `π₁^geo`-orbits of nonzero primes of the pro-chart
  with chosen representatives form a `BdryData` whose `B` is exactly `IsBdryPrime` (`bdryData_B`).
* For `R0 = Rinf` of a function field `F/𝔽_q`: `piInf_mem` (`π_∞` lies under every boundary prime),
  `bres_pow_card` (all residues lie in `𝔽_{q^M}`, `M = (#Rinf/(π_∞))!`), `finite_bdry` (any boundary data over `∞`
  has finitely many points: `s ↦ sres s` factors through the finite ring `Rinf/(π_∞)` into `𝔽_{q^M}`) and
  `nonempty_bdry` (lying over a place at `∞`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson.CP4a

open PicDescent CurveCoh Kummer GalCover

noncomputable section

section Orb

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) (P : X → Prop)

/-- The orbit relation of a subgroup `H` on a subtype `{x // P x}`. -/
def orbSetoid : Setoid {x // P x} where
  r x y := ∃ g ∈ H, y.1 = g • x.1
  iseqv := {
    refl := fun x => ⟨1, H.one_mem, (one_smul G x.1).symm⟩
    symm := fun {x y} ⟨g, hg, h⟩ => ⟨g⁻¹, H.inv_mem hg, by rw [h, inv_smul_smul]⟩
    trans := fun {x y z} ⟨g, hg, h⟩ ⟨g', hg', h'⟩ => ⟨g' * g, H.mul_mem hg' hg, by rw [h', h, mul_smul]⟩ }

end Orb

section Setoid

end Setoid

section Fin

end Fin

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacComplete_Sep =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Sep` (tools for separating elements; Mathlib only)

* `finiteDimensional_adjoin_of_transcendental`: if `F` is finite over `K⟮x⟯` and `h` is transcendental
  over `K`, then `F` is finite over `K⟮h⟯` (transcendence degree one);
* `eq_zero_of_sum_pow_mul`: if a valuation has `v h = exp (-1)`, the elements `1, h, ..., h^(p-1)`
  are linearly independent over the `p`-th powers.
-/

set_option autoImplicit false

open IntermediateField Polynomial Cardinal
open scoped WithZero

universe u

namespace RamanujanPetersson.JacComplete

section Fin

variable {K : Type*} {F : Type u} [Field K] [Field F] [Algebra K F]

/-- Transcendence degree one: `F` finite over `K⟮x⟯` and `h` transcendental give `F` finite over `K⟮h⟯`. -/
theorem finiteDimensional_adjoin_of_transcendental {x h : F} [FiniteDimensional K⟮x⟯ F]
    (hh : Transcendental K h) : FiniteDimensional K⟮h⟯ F := by
  open scoped algebraAdjoinAdjoin in
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin K ({x} : Set F)) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 (Algebra.IsAlgebraic.of_finite K⟮x⟯ F)
  have h2 : Algebra.trdeg K F ≤ #({x} : Set F) := Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({x} : Set F)
  have hind : AlgebraicIndependent K (fun _ : PUnit.{u+1} => h) := algebraicIndependent_unique_type_iff.2 hh
  have hb : IsTranscendenceBasis K (fun _ : PUnit.{u+1} => h) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite
      (h2.trans (by rw [Cardinal.mk_singleton, Cardinal.mk_punit]))
  have halg := hb.isAlgebraic_field
  have hr : Set.range (fun _ : PUnit.{u+1} => h) = {h} := Set.range_const
  rw [hr] at halg
  have hxi : IsIntegral K⟮h⟯ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let L : IntermediateField K⟮h⟯ F := K⟮h⟯⟮x⟯
  have hL : FiniteDimensional K⟮h⟯ L := IntermediateField.adjoin.finiteDimensional hxi
  have hle : K⟮x⟯ ≤ L.restrictScalars K :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self K⟮h⟯ x)
  letI : Algebra K⟮x⟯ L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower K⟮x⟯ L F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite K⟮x⟯ L F
  exact Module.Finite.trans L F

end Fin

section Val

variable {F : Type*} [Field F]

/-- The value of `h ^ r * c ^ p` when `v h = exp (-1)` and `c ≠ 0`. -/
theorem val_pow_mul_pow (v : Valuation F ℤᵐ⁰) {h c : F} (hv : v h = WithZero.exp (-1 : ℤ)) (hc : c ≠ 0)
    (r p : ℕ) : ∃ n : ℤ, v (h ^ r * c ^ p) = WithZero.exp (-(r : ℤ) + p * n) := by
  have h0 : v c ≠ 0 := (Valuation.ne_zero_iff v).2 hc
  refine ⟨WithZero.log (v c), ?_⟩
  rw [map_mul, map_pow, map_pow, hv, ← WithZero.exp_log h0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
    ← WithZero.exp_add, WithZero.log_exp]
  congr 1
  simp only [nsmul_eq_mul, mul_neg, mul_one]

end Val

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_Sep2 =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)

* `fp K F p`: the field of `p`-th powers of `F`, as an intermediate field over the perfect field `K`;
* `adjoin_fp_eq_top`, `finrank_fp_le`: `F = F^p⟮x⟯` and `[F : F^p] ≤ p` when `F / K⟮x⟯` is separable;
* `exists_sum_pow`: every `y` is `Σ_{r<p} h^r c_r^p` when a valuation has `v h = exp (-1)`;
* `mem_range_of_sum_pow`, `isSeparable_of_sum_pow`: then `F` is separable over `K⟮h⟯`;
* **`isSeparable_adjoin_of_val`**: `F / K⟮h⟯` is separable for every `h` of valuation `exp (-1)` (any
  characteristic, `K` perfect, `F` finite separable over `K⟮x⟯`, `h` transcendental).
-/

set_option autoImplicit false

open IntermediateField Polynomial Module
open scoped WithZero

universe u

namespace RamanujanPetersson.JacComplete

section Fp

variable (K : Type*) (F : Type u) [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]
  [CharP K p] [PerfectRing K p] [CharP F p]

/-- The field of `p`-th powers of `F`, as an intermediate field over the perfect field `K`. -/
noncomputable def fp : IntermediateField K F :=
  (frobenius F p).fieldRange.toIntermediateField fun k => by
    obtain ⟨k', hk'⟩ := surjective_frobenius K p k
    exact RingHom.mem_fieldRange.2 ⟨algebraMap K F k', by
      rw [← hk', frobenius_def, frobenius_def, map_pow]⟩

end Fp

section Pinsep

variable {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- A finite purely inseparable `F / L` with `F = F^p[h]` and `h ∈ L` is trivial. -/
theorem mem_range_of_sum_pow {L : Type*} [Field L] [Algebra L F] [FiniteDimensional L F]
    [IsPurelyInseparable L F] [ExpChar L p] {h : F} (hh : h ∈ (algebraMap L F).range)
    (hsp : ∀ y : F, ∃ c : Fin p → F, ∑ r : Fin p, h ^ (r : ℕ) * c r ^ p = y) (y : F) :
    y ∈ (algebraMap L F).range := by
  obtain ⟨a, ha⟩ := hh
  let A : ℕ → Subalgebra L F := fun n => Algebra.adjoin L (Set.range fun z : F => z ^ p ^ n)
  have hA : ∀ n, ∀ y : F, y ∈ A n := by
    intro n
    induction n with
    | zero => intro y; exact Algebra.subset_adjoin ⟨y, by simp⟩
    | succ n ih =>
      intro y
      have hle : A n ≤ A (n + 1) := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨z, rfl⟩
        show z ^ p ^ n ∈ A (n + 1)
        obtain ⟨c, hc⟩ := hsp z
        rw [← hc, sum_pow_char_pow]
        refine Subalgebra.sum_mem _ fun r _ => ?_
        rw [mul_pow, ← pow_mul (c r) p (p ^ n), ← pow_succ' p n]
        refine Subalgebra.mul_mem _ ?_ (Algebra.subset_adjoin ⟨c r, rfl⟩)
        rw [← ha, ← map_pow, ← map_pow]
        exact Subalgebra.algebraMap_mem _ _
      exact hle (ih y)
  have hbot : A (IsPurelyInseparable.exponent L F) ≤ ⊥ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨b, hb⟩ := IsPurelyInseparable.exponent_def' L p z
    exact Algebra.mem_bot.2 ⟨b, hb⟩
  obtain ⟨b, hb⟩ := Algebra.mem_bot.1 (hbot (hA _ y))
  exact ⟨b, hb⟩

end Pinsep

section Main

end Main

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PlaceVal =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PlaceVal` (dictionary D1, generic valuation theory)

* `val_le_one_of_isIntegral`: `w ≤ 1` on the image of `S` and `y` integral over `S` give `w y ≤ 1`;
* `val_eq_of_isEquiv`: two equivalent `ℤᵐ⁰`-valuations with `exp (-1)` uniformizers are equal;
* `valuation_eq_of_le`: if `w ≤ 1` on a Dedekind domain `R ⊆ F` and `w = 1` off the prime `p`, then `v_p = w`;
* **`exists_heightOneSpectrum_valuation_eq`**: a normalized discrete valuation `w ≤ 1` on `R` is `v_p` for
  `p = {r | w r < 1}`.
-/

set_option autoImplicit false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

section PlaceVal

theorem val_le_one_of_isIntegral {F S : Type*} [Field F] [CommRing S] [Algebra S F] (w : Valuation F ℤᵐ⁰)
    (hS : ∀ s : S, w (algebraMap S F s) ≤ 1) {y : F} (hy : IsIntegral S y) : w y ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := hy
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hm hn, eval₂_one] at hf
    exact absurd hf one_ne_zero
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun w at hf
  simp only [Valuation.map_neg, map_pow] at hf
  contrapose! hf
  refine ne_of_lt (w.map_sum_lt ?_ ?_)
  · simp [hn, (hf.trans' (zero_lt_one)).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro _ hi
    exact mul_lt_of_le_one_of_lt (hS _) <| pow_lt_pow_right₀ hf hi

/-- Equivalent `ℤᵐ⁰`-valuations with `exp (-1)` uniformizers are equal. -/
theorem val_eq_of_isEquiv {F : Type*} [Field F] {v w : Valuation F ℤᵐ⁰} (h : v.IsEquiv w)
    {π : F} (hπ : v π = WithZero.exp (-1 : ℤ)) {ϖ : F} (hϖ : w ϖ = WithZero.exp (-1 : ℤ)) : v = w := by
  have hπ0 : π ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hπ]; exact WithZero.exp_ne_zero)
  have key : ∀ f : F, f ≠ 0 → w f = w π ^ (-(WithZero.log (v f))) := by
    intro f hf
    have hvf : v f = v (π ^ (-(WithZero.log (v f)))) := by
      rw [map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_eq_mul,
        show -WithZero.log (v f) * (-1 : ℤ) = WithZero.log (v f) by ring]
      exact (WithZero.exp_log ((Valuation.ne_zero_iff v).2 hf)).symm
    rw [h.eq_iff.1 hvf, map_zpow₀]
  have hwπ0 : w π ≠ 0 := (Valuation.ne_zero_iff w).2 hπ0
  have hwπ : w π = WithZero.exp (-1 : ℤ) := by
    have hl : w π = WithZero.exp (WithZero.log (w π)) := (WithZero.exp_log hwπ0).symm
    have hlt : w π < 1 := by
      have : v π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
      exact h.lt_one_iff_lt_one.1 this
    have hneg : WithZero.log (w π) < 0 := by
      rw [hl, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      exact hlt
    have hϖ0 : ϖ ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hϖ]; exact WithZero.exp_ne_zero)
    have e := key ϖ hϖ0
    rw [hϖ, hl, ← WithZero.exp_zsmul, smul_eq_mul, WithZero.exp_inj] at e
    have hml : WithZero.log (v ϖ) * WithZero.log (w π) = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hml with ⟨_, h2⟩ | ⟨_, h2⟩
    · omega
    · rw [hl, h2]
  ext f
  by_cases hf : f = 0
  · rw [hf, map_zero, map_zero]
  rw [key f hf, hwπ, ← WithZero.exp_zsmul, smul_eq_mul,
    show -WithZero.log (v f) * (-1 : ℤ) = WithZero.log (v f) by ring]
  exact (WithZero.exp_log ((Valuation.ne_zero_iff v).2 hf)).symm

end PlaceVal

end RamanujanPetersson.JacComplete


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

/-- The codimension of `H ∩ H'` in `H'`, as an element of `ℕ∞` (`⊤` when infinite). -/
noncomputable def cd (H H' : Submodule K V) : ℕ∞ :=
  Cardinal.toENat (Module.rank K (H' ⧸ H.comap H'.subtype))

theorem enat_add_eq {m n : ℕ} {b : ℕ∞} (h : (m : ℕ∞) + b = n) :
    m ≤ n ∧ b = ((n - m : ℕ) : ℕ∞) := by
  have hb : b ≠ ⊤ := by
    rintro rfl
    simp at h
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hb
  have : m + k = n := by exact_mod_cast h
  refine ⟨by omega, ?_⟩
  congr 1
  omega

end Codim

/-! ### The axioms over an arbitrary field and the global index -/

namespace Data

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_D =====
section

/-!
# Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients

`FDQ K S`: every `S ⧸ (a)`, `a ≠ 0`, is finite-dimensional over `K`. Then `deg K P = dim_K S/P > 0`,
`ord`, `divS` (Fintype-free copies of S3-Places), and `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). For `Oinf K`: `dim_K Oinf/(y) = -intDegree y` (`finrank_quot_Oinf`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

section Generic

variable (K : Type*) [Field K] (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra K S]

/-- Nonzero principal quotients are finite-dimensional over `K`. -/
class FDQ : Prop where
  finite : ∀ a : S, a ≠ 0 → Module.Finite K (S ⧸ Ideal.span {a})

end Generic

section OinfDim

end OinfDim

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacRRFam_E =====
section

/-!
# Places over an arbitrary field, part E: function fields over `K` and the product formula

For a function field `F / K(x)` over an arbitrary field `K`: the rings `Rfin`, `Rinf` of S3-Places have
finite-dimensional quotients (`FDQ`), `dim_K Rfin/(a) = deg_x N(a)`, `dim_K Rinf/(c) = -deg_x N(c)`
(Smith normal form over the PIDs `K[X]` and `Oinf K`), hence the product formula
`degS_fin_add_degS_inf` with no finiteness assumption on `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

section Smith

end Smith

theorem moduleFinite_polyQuot {K : Type*} [Field K] {d : K[X]} (hd : d ≠ 0) :
    Module.Finite K (K[X] ⧸ Ideal.span {d}) :=
  PowerBasis.finite (AdjoinRoot.powerBasis hd)

section FunctionFieldSetup

end FunctionFieldSetup

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacComplete_PlaceF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)

* `placeVal P : Valuation F ℤᵐ⁰` (the valuation of a place), `ord_eq_neg_log`;
* `placeVal_algebraMap` (trivial on `K^×`), `exists_placeVal_unif` (normalized);
* `placeVal_inl_x_le` / `one_lt_placeVal_inr_x`: finite places see `x` as integral, infinite ones as a pole;
* **`placeVal_injective`** and **`exists_placeVal_eq`**: the places of `F` are exactly the normalized discrete
  valuations of `F` trivial on `K^×` (independent of the coordinate `x`);
* **`placeEquiv σ`** for `σ : F ≃ₐ[K] F'` (two function-field structures): a bijection of places with
  `ord_placeEquiv : (placeEquiv σ P).ord (σ f) = P.ord f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

section PlaceF

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

section Range

variable (w : Valuation F ℤᵐ⁰) (hK : ∀ c : K, c ≠ 0 → w (algebraMap K F c) = 1)
include hK

theorem val_const_le (c : K) : w (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le'
  · exact (hK c hc).le

end Range

section Equiv

end Equiv

end PlaceF

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_GenF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)

* `ratHom K hh : K(X) →ₐ[K] F`, `X ↦ h` (`h` transcendental), `ratEquiv K hh : K(X) ≃+* K⟮h⟯`;
* bridge for the package coordinate `x`: `FiniteDimensional K⟮x⟯ F`, `Algebra.IsSeparable K⟮x⟯ F`;
* `GenF K F h`: a type synonym of `F` with the function-field package whose coordinate is `h`
  (`genAlg_apply`, `genAlg_X`, `FunctionField`, separability from `Algebra.IsSeparable K⟮h⟯ F`);
* `genEquiv`, `genPlace` (places of `F` and of `GenF K F h`, preserving `ord`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.JacComplete

section RatHom

variable (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F] {h : F}

theorem le_comap_aeval (hh : Transcendental K h) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors F).comap (aeval h : K[X] →ₐ[K] F) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.1 hh)

theorem aeval_mem_adjoin (p : K[X]) : aeval h p ∈ K⟮h⟯ :=
  IntermediateField.algebra_adjoin_le_adjoin K {h} (Polynomial.aeval_mem_adjoin_singleton K h)

end RatHom

section Bridge

end Bridge

section Gen

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacRRFam_G =====
section

/-!
# Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`

`ballK K P n = {f | v_P f ≤ exp n}` as a `K`-subspace, with codimension
`cd (ballK P n) (ballK P (n+1)) = deg P = dim_K S/P` (`cd_ballK`, the dimension version of
S3's `relIndex_ballG`). The data `ffDataK K F` of a function field `F / K(x)` over an arbitrary
field `K` satisfies the local axioms `AxiomsK0` (`ffDataK_axioms0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section LocalIndexK

variable (K : Type*) [Field K] {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra K S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [IsScalarTower K S L]

/-- The `K`-subspace `{f | v_P f ≤ exp n}`. -/
def ballK (P : HeightOneSpectrum S) (n : ℤ) : Submodule K L where
  carrier := {f | P.valuation L f ≤ exp n}
  add_mem' {a b} ha hb := ((P.valuation L).map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c f hf := by
    show P.valuation L (c • f) ≤ exp n
    rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K S L]
    exact (mul_le_of_le_one_left' (P.valuation_le_one _)).trans hf

end LocalIndexK

/-! ### The data of a function field over an arbitrary field -/

section FunctionFieldK

end FunctionFieldK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_I =====
section

/-!
# Riemann-Roch over an arbitrary field, part I: the classical statements for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (e.g. `K = k(V)`, non-perfect and infinite):
`L(D)`, `ℓ(D) = dim_K L(D)`, the genus, canonical divisors; Riemann-Roch
`ℓ(D) - ℓ(W - D) = deg D + ℓ(0) - g`; and when the full constant field is `K` (`constField K F = ⊥`,
e.g. a geometrically integral curve over `K`): `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section ConcreteK

/-! #### Full constant field `K` (`ℓ(0) = 1`), e.g. a geometrically integral curve over `K` -/

section FullConstantFieldK

end FullConstantFieldK

end ConcreteK

/-! ### The pole-divisor family and constant field extensions (port of S3 `RR_D` to any `K`) -/

theorem mem_range_iff_valuation_le_oneK {S : Type*} [CommRing S] [IsDedekindDomain S] {L : Type*}
    [Field L] [Algebra S L] [IsFractionRing S L] (f : L) :
    f ∈ (algebraMap S L).range ↔ ∀ P : HeightOneSpectrum S, P.valuation L f ≤ 1 := by
  refine ⟨?_, HeightOneSpectrum.mem_integers_of_valuation_le_one L f⟩
  rintro ⟨r, rfl⟩ P
  exact P.valuation_le_one r

section PoleFamilyK

end PoleFamilyK

section ConstantFieldExtensionK

end ConstantFieldExtensionK

end RamanujanPetersson.RR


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

variable {R B K L : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Algebra R B] [Module.Finite R B]
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R B L]

omit [IsDomain R] [IsDomain B] [IsFractionRing R K] in
include R B in
/-- If `B` is a finite `R`-algebra (domains), then `Frac B` is finite dimensional over `Frac R`. -/
theorem finiteDimensional_of_finite : FiniteDimensional K L := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := B)
  set S : Set L := (algebraMap B L) '' (s : Set B) with hSdef
  have hint : ∀ x ∈ S, IsIntegral K x := by
    rintro _ ⟨b, -, rfl⟩
    have hb : IsIntegral R b := Algebra.IsIntegral.isIntegral b
    exact (hb.map (IsScalarTower.toAlgHom R B L)).tower_top
  have hfin : FiniteDimensional K (IntermediateField.adjoin K S) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hB : ∀ c : B, algebraMap B L c ∈ IntermediateField.adjoin K S := by
    intro c
    have hc : c ∈ Submodule.span R (s : Set B) := hs ▸ Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem y hy => exact IntermediateField.subset_adjoin K S ⟨y, hy, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R K L]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) hy
  have htop : IntermediateField.adjoin K S = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    exact div_mem (hB a) (hB b)
  rw [htop] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

end FinDim

section Fibre

variable (k : Type*) [Field k]
variable {R : Type*} (B : Type*) [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

/-- The `k`-points of `Spec B` lying over the `k`-point `χ` of `Spec R`. -/
abbrev fiber (χ : R →ₐ[k] k) : Type _ :=
  {ψ : B →ₐ[k] k // ψ.comp (IsScalarTower.toAlgHom k R B) = χ}

end Fibre

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_Fib3 =====
section

/-!
# S4-IsogDegA, file Fib3: generic fibre count, part 3 (choice of a generic primitive element)
-/

set_option autoImplicit false

open Polynomial IntermediateField

namespace RamanujanPetersson.IsogDegA

section Adjoin

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem adjoin_simple_mul_eq {e : K} (he : e ≠ 0) (θ : L) :
    K⟮algebraMap K L e * θ⟯ = K⟮θ⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ e) (mem_adjoin_simple_self K θ)
  · rw [adjoin_simple_le_iff]
    have h : algebraMap K L e⁻¹ * (algebraMap K L e * θ) ∈ K⟮algebraMap K L e * θ⟯ :=
      mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self K _)
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one, one_mul] at h

theorem exists_adjoin_eq_separableClosure [FiniteDimensional K L] :
    ∃ θ : L, K⟮θ⟯ = separableClosure K L := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (separableClosure K L)
  exact ⟨α.1, by rw [← lift_adjoin_simple, hα, lift_top]⟩

end Adjoin

section Lift

variable {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]

omit [IsDomain R] in
/-- A monic lift of a minimal polynomial divides every polynomial relation. -/
theorem dvd_of_aeval_eq_zero {B : Type*} [CommRing B] [Algebra R B] [Algebra B L]
    [IsScalarTower R B L] (β : B) (f0 : R[X]) (hf0 : f0.Monic)
    (hmap : f0.map (algebraMap R K) = minpoly K (algebraMap B L β)) (g : R[X])
    (hg : aeval β g = 0) : f0 ∣ g := by
  have h1 : minpoly K (algebraMap B L β) ∣ g.map (algebraMap R K) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, hg, map_zero]
  have h2 : (g %ₘ f0).map (algebraMap R K) = 0 := by
    rw [map_modByMonic _ hf0, (modByMonic_eq_zero_iff_dvd (hf0.map _)).2 (hmap ▸ h1)]
  have h3 : g %ₘ f0 = 0 :=
    map_injective _ (IsFractionRing.injective R K) (by rw [h2, Polynomial.map_zero])
  exact (modByMonic_eq_zero_iff_dvd hf0).1 h3

/-- Separability of `f0` over `Frac R` spreads out: it holds modulo every `χ` with `χ a ≠ 0`. -/
theorem exists_sep_witness (k : Type*) [Field k] (f0 : R[X])
    (hsep : (f0.map (algebraMap R K)).Separable) :
    ∃ a : R, a ≠ 0 ∧ ∀ χ : R →+* k, χ a ≠ 0 → (f0.map χ).Separable := by
  classical
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨bu, hbu, hu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨bv, hbv, hv⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  set U := IsLocalization.integerNormalization (nonZeroDivisors R) u
  set V := IsLocalization.integerNormalization (nonZeroDivisors R) v
  have hu' : U.map (algebraMap R K) = C (algebraMap R K bu) * u := by
    rw [hu, ← smul_eq_C_mul, algebraMap_smul]
  have hv' : V.map (algebraMap R K) = C (algebraMap R K bv) * v := by
    rw [hv, ← smul_eq_C_mul, algebraMap_smul]
  have key : (C (bu * bv) : R[X]) = C bv * U * f0 + C bu * V * derivative f0 := by
    apply map_injective (algebraMap R K) (IsFractionRing.injective R K)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu', hv',
      ← derivative_map, map_mul]
    linear_combination (-(C (algebraMap R K bu) * C (algebraMap R K bv))) * huv
  refine ⟨bu * bv, mul_ne_zero (nonZeroDivisors.ne_zero hbu) (nonZeroDivisors.ne_zero hbv), ?_⟩
  intro χ hχ
  have hk := congrArg (Polynomial.map χ) key
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hk
  have hinv : C (χ (bu * bv))⁻¹ * C (χ (bu * bv)) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hχ, C_1]
  rw [Separable, derivative_map]
  refine ⟨C (χ (bu * bv))⁻¹ * (C (χ bv) * U.map χ), C (χ (bu * bv))⁻¹ * (C (χ bu) * V.map χ), ?_⟩
  linear_combination (-C (χ (bu * bv))⁻¹) * hk + hinv

end Lift

section Generic

end Generic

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

/-- The coordinate ring of `X^g`: the `g`-fold tensor power of `B` over `k`. -/
abbrev XPow : Type _ := PiTensorProduct k (fun _ : Fin g => B)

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

/-- Two `k`-points with the same kernel are equal. -/
theorem algHom_eq_of_ker_eq {k A : Type*} [Field k] [CommRing A] [Algebra k A] {f h : A →ₐ[k] k}
    (H : RingHom.ker f = RingHom.ker h) : f = h := by
  ext x
  have hx : x - algebraMap k A (f x) ∈ RingHom.ker f := by simp [RingHom.mem_ker]
  rw [H, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] at hx
  exact (sub_eq_zero.1 hx).symm

/-- The multiset of a tuple. -/
def mset {α : Type*} {n : ℕ} (a : Fin n → α) : Sym α n := ⟨Finset.univ.val.map a, by simp⟩

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymA_C =====
section

/-!
# S4-JacSymA, file C: points of the chart are effective divisors (L8, divisor form)

For `B` of finite type over an algebraically closed field `k`, the `k`-points of `Spec B` are its maximal ideals
(Nullstellensatz). If `B` is a Dedekind domain that is not a field (an affine chart of a smooth curve), these are the
height-one primes, i.e. the prime divisors supported on the chart. Combined with `symPtsEquiv` (file B): the
`k`-points of `Sym^g = Spec (⨂ B)^(S_g)` are the effective divisors of degree `g` supported on the chart.
-/

set_option autoImplicit false

open IsDedekindDomain

namespace RamanujanPetersson.JacSym

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

theorem ker_isMaximal (φ : B →ₐ[k] k) : (RingHom.ker φ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective φ (fun c => ⟨algebraMap k B c, by simp⟩)

/-- Nullstellensatz: for `B` of finite type over algebraically closed `k`, every maximal ideal is the kernel of a
`k`-point. -/
theorem exists_algHom_ker_eq [IsAlgClosed k] [Algebra.FiniteType k B] (m : Ideal B) [m.IsMaximal] :
    ∃ φ : B →ₐ[k] k, RingHom.ker φ = m := by
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ m)
  let e : k ≃ₐ[k] B ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m)) hbij
  refine ⟨(e.symm : B ⧸ m →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext x
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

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

/-- The multilinear map `(b_i) ↦ ∏ f_i (b_i)` into a commutative `k`-algebra `S`. -/
noncomputable def famML (f : Fin n → (B →ₐ[k] S)) : MultilinearMap k (fun _ : Fin n => B) S :=
  (MultilinearMap.mkPiAlgebra k (Fin n) S).compLinearMap (fun i => (f i).toLinearMap)

end liftFam

section cons

end cons

section domain

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B]

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]

/-- Evaluation of the first factor at a `k`-point `x`: `B ⊗ A → A`, `c ⊗ a ↦ x(c) a`. -/
noncomputable def evPt (x : B →ₐ[k] k) : B ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.lid k A).toAlgHom.comp (Algebra.TensorProduct.map x (AlgHom.id k A))

end domain

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_Span =====
section

/-!
# S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)

For an infinite field `k` and any commutative `k`-algebra `B`, the symmetric tensors
`SymRing k B g ⊆ ⨂^g B` are the `k`-span of the norms `N(w) = ∏_l w_l = w ⊗ ... ⊗ w`.
Proof: a functional `ℓ` killing every `w ⊗ ... ⊗ w` gives, for `w = Σ_j x_j b_j`, a polynomial identity in
the `x_j`; over an infinite field all its coefficients vanish, i.e. `ℓ` kills every orbit sum of basis
tensors; a symmetric tensor is a combination of orbit sums.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym

section Span

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

theorem sum_single_apply {ι : Type*} [DecidableEq ι] (f : Fin g → ι) (a : ι) :
    (∑ i, Finsupp.single (f i) 1 : ι →₀ ℕ) a = Multiset.count a (Finset.univ.val.map f) := by
  rw [Finsupp.finsetSum_apply, Multiset.count_map]
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
  rw [Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr (fun i _ => eq_comm)

end Span

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacSymB_GenPoly =====
section

/-!
# S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)

For `w ∈ B`, `E(w) = ∏_l (1 - inc_l(w) X) ∈ X^g(B)[X]` has symmetric coefficients, so it comes from
`genPoly w ∈ Sym^g(B)[X]`. Facts: naturality in `B`; `E(w)(t) = N(1 - t w)`; the Taylor identity
`N(1 - t a) · E(b) = E(a)(X + t)` when `(1 - t a) b = a`; and `reflect g E(w) = ∏_l (X - w_l)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section GenPoly

open Polynomial

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

theorem reflect_prod_one_sub {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R) :
    reflect s.card (∏ i ∈ s, (1 - C (f i) * X)) = ∏ i ∈ s, (X - C (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | insert a s ha ih =>
    have hdeg : (∏ i ∈ s, (1 - C (f i) * X)).natDegree ≤ s.card := by
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => (?_ : (1 - C (f i) * X).natDegree ≤ 1)).trans (by simp)
      compute_degree!
    have h1 : reflect 1 (1 - C (f a) * X) = X - C (f a) := by
      rw [reflect_sub, reflect_one, show (C (f a) * X : R[X]) = C (f a) * X ^ 1 by rw [pow_one],
        reflect_C_mul_X_pow, revAt_le (le_refl 1)]
      simp
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      show s.card + 1 = 1 + s.card from add_comm _ _, reflect_mul _ _ (by compute_degree!) hdeg, ih, h1]

end GenPoly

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

/-- Evaluation of `R` at its `k`-points. -/
noncomputable def evPts : R →ₐ[k] ((R →ₐ[k] k) → k) := AlgHom.pi (fun x => x)

variable {S : Type*} [CommRing S] [Algebra k S]

/-- Pullback of functions along a map of `k`-points. -/
noncomputable def pullPts (μ : (R →ₐ[k] k) → (S →ₐ[k] k)) : S →ₐ[k] ((R →ₐ[k] k) → k) := AlgHom.pi μ

end Crit

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_LinAlg =====
section

/-!
# S4-JacLaw, file O3: linear algebra for the negation step

* `crossVec M`: the cofactor vector of an `m × (m+1)` matrix (`M *ᵥ crossVec M = 0`, entries are signed maximal
  minors, compatible with ring maps). Over a field, if `crossVec M' ≠ 0` for `M'` made of `m` rows of `M` and
  `ker M ≠ 0`, then `ker M = K ∙ crossVec M'` (Cramer's rule for the kernel line).
* `det_fromCols_eq`: if `V = Aα F + Z E` then `det [Aα | V] = det [Aα | Z] · det E` (block triangular).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Matrix

section Cross

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The cofactor vector of an `m × (m+1)` matrix. -/
def crossVec (M : Matrix (Fin m) (Fin (m + 1)) R) : Fin (m + 1) → R :=
  fun j => (-1) ^ (j : ℕ) * (M.submatrix id j.succAbove).det

end Cross

section Field

end Field

section Block

variable {R : Type*} [CommRing R] {a N : ℕ}

/-- Block-triangular determinant: `det [Aα | Aα F + Z E] = det [Aα | Z] · det E`. -/
theorem det_fromCols_eq (Aα : Matrix (Fin a ⊕ Fin N) (Fin a) R) (Z V : Matrix (Fin a ⊕ Fin N) (Fin N) R)
    (F : Matrix (Fin a) (Fin N) R) (E : Matrix (Fin N) (Fin N) R) (hV : V = Aα * F + Z * E) :
    (Matrix.fromCols Aα V).det = (Matrix.fromCols Aα Z).det * E.det := by
  have h : Matrix.fromCols Aα V = Matrix.fromCols Aα Z * Matrix.fromBlocks 1 F 0 E := by
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, hV]
  rw [h, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

end Block

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Gram =====
section

/-!
# S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line

For `χ : Fin d → B` and `h : Fin (d+1) → B` the trace matrix `M[m, l] = tr(χ_m h_l)` has entries in
`S_d = SymRing k B d`. At the point `a_1 + ... + a_d` it equals `Eᵀ F` with `E[i, m] = a_i(χ_m)`,
`F[i, l] = a_i(h_l)`, so its cofactor vector is `det E • crossVec F` (`symPt_kerVec`). The section
`sPt = Σ_l c_l(A) h_l` vanishes at every `a_i`, and when one cofactor is nonzero every combination of
the `h_l` vanishing at all `a_i` is a multiple of it (`exists_eq_smul_sPt`).
Also: Nullstellensatz units (`isUnit_of_forall_ne_zero`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym Matrix

section CrossMul

end CrossMul

section Unit

end Unit

section Trace

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {d : ℕ}

/-- The evaluation matrix `E[i, m] = a_i(f_m)`. -/
def evMat {n : ℕ} (a : Fin d → (B →ₐ[k] k)) (f : Fin n → B) : Matrix (Fin d) (Fin n) k :=
  Matrix.of fun i m => a i (f m)

end Trace

end RamanujanPetersson.JacLaw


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
variable {a N : ℕ} (α : Basis (Fin a) k L')
variable {e : Fin N → B} (he : ∀ i, e i ∈ L)

/-- The family `s α_b, e_i` in `L`. -/
noncomputable def presFam : Fin a ⊕ Fin N → L :=
  Sum.elim (fun b => ⟨s * α b, hsL _ (α b).2⟩) (fun i => ⟨e i, he i⟩)

end Pres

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

/-- The section `Σ_l x(c_l) h_l` at the point `x`. -/
noncomputable def secAt (x : S →ₐ[k] k) : B := ∑ l, x (c l) • h l

variable {L L' : Submodule k B} (hhL : ∀ l, ∀ y ∈ L', h l * y ∈ L)

variable {a N : ℕ} (α : Basis (Fin a) k L') (β : Basis (Fin a ⊕ Fin N) k L)
variable {e : Fin N → B}

/-- The block `[s α]` with entries in `S`. -/
noncomputable def famBlock : Matrix (Fin a ⊕ Fin N) (Fin a) S :=
  Matrix.of fun r b => ∑ l, c l * algebraMap k S (β.repr ⟨h l * α b, hhL l _ (α b).2⟩ r)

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
variable {w : C} {lam : ι → k} {v : ι → C} (hlam : Function.Injective lam) (hv : ∀ i, v i ≠ 0) (hwv : ∀ i, w * v i = lam i • v i)

omit [FiniteDimensional k C] [Fintype ι] [DecidableEq ι] in
include hlam hv hwv in
theorem linearIndependent_eigen : LinearIndependent k v :=
  Module.End.eigenvectors_linearIndependent' (Algebra.lmul k C w) lam hlam v fun i =>
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hwv i), hv i⟩

end Diag

section Sep

variable {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k] {C : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C]

/-- Eigen-data from a separable characteristic polynomial, indexed by its roots. -/
theorem exists_eigen_of_separable (w : C) (hsep : (LinearMap.charpoly (Algebra.lmul k C w)).Separable) :
    ∃ v : (LinearMap.charpoly (Algebra.lmul k C w)).roots.toFinset → C,
      (∀ μ, v μ ≠ 0) ∧ (∀ μ, w * v μ = (μ : k) • v μ) ∧
      Fintype.card (LinearMap.charpoly (Algebra.lmul k C w)).roots.toFinset = finrank k C := by
  set p := LinearMap.charpoly (Algebra.lmul k C w)
  have hex : ∀ μ : p.roots.toFinset, ∃ x : C, x ≠ 0 ∧ w * x = (μ : k) • x := by
    intro μ
    have hr : p.IsRoot μ := by
      have := μ.2
      rw [Multiset.mem_toFinset, mem_roots (LinearMap.charpoly_monic _).ne_zero] at this
      exact this
    obtain ⟨x, hx⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hr).exists_hasEigenvector
    exact ⟨x, hx.2, by simpa using Module.End.mem_eigenspace_iff.mp hx.1⟩
  choose v hv0 hv using hex
  refine ⟨v, hv0, hv, ?_⟩
  rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
    LinearMap.charpoly_natDegree]

end Sep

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

/-- Exact division `∏_{φ ∈ Z} (X - u φ) /ₘ ∏_i (X - u (a i)) = ∏_{φ ∈ Z \ a} (X - u φ)`. -/
theorem prod_divByMonic_sdiff {R ι : Type*} [CommRing R] [DecidableEq ι] {d : ℕ} (Z : Finset ι)
    (a : Fin d → ι) (ha : Function.Injective a) (haZ : ∀ i, a i ∈ Z) (u : ι → R) :
    (∏ φ ∈ Z, (X - C (u φ))) /ₘ (∏ i, (X - C (u (a i)))) =
      ∏ φ ∈ Z \ Finset.univ.image a, (X - C (u φ)) := by
  have hsub : Finset.univ.image a ⊆ Z := by
    intro φ hφ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hφ
    exact haZ i
  have hprod : ∏ i, (X - C (u (a i))) = ∏ φ ∈ Finset.univ.image a, (X - C (u φ)) := by
    rw [Finset.prod_image fun x _ y _ h => ha h]
  rw [hprod, ← Finset.prod_sdiff hsub, mul_comm (∏ φ ∈ Z \ Finset.univ.image a, (X - C (u φ)))]
  exact mul_divByMonic_cancel_left _ (monic_prod_of_monic _ _ fun φ _ => monic_X_sub_C (u φ))

theorem prod_eq_sign_coeff_zero {R ι : Type*} [CommRing R] (T : Finset ι) (u : ι → R) :
    ∏ φ ∈ T, u φ = (-1) ^ T.card * (∏ φ ∈ T, (X - C (u φ))).coeff 0 := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  rw [Finset.prod_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- An enumeration of a finset of known cardinality. -/
noncomputable def enumF {α : Type*} (T : Finset α) {n : ℕ} (h : T.card = n) : Fin n → α :=
  fun l => ((Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans h)).symm l : α)

end Div

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Good =====
section

/-!
# S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`

`NuData K F d` fixes, for `N = d + g`: an effective divisor `Hn` at infinity of degree `N`, a basis `h` of
`V_N = L(Hn) ∩ B`, test elements `χ`, an index `l0`, functionals `lam P'` killing `L(Hn - P')`, a divisor `H` at infinity
with elements `e_1..e_N ∈ L(H)`, and `w0 ∈ B`. The element `good ∈ Sym^d(B)` is the product of the
kernel coordinate `l0`, the `lam` values, `Δ_1` and the resultant of `Δ_{X - w0}` with its derivative.
At a point `y` of `Sym^d` with `y good ≠ 0`, the section `s = sec y` (the kernel line of `L(Hn - A)`)
has exact pole divisor `Hn` and `N` simple zeros, among them the `d` distinct points of `A`
(`zero_spec`, `map_det`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

theorem finiteType_away {k : Type*} [Field k] {S : Type*} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (r : S) : Algebra.FiniteType k (Localization.Away r) := by
  have : Algebra.FinitePresentation S (Localization.Away r) := IsLocalization.Away.finitePresentation r
  exact Algebra.FiniteType.trans (S := S) inferInstance Algebra.FiniteType.of_finitePresentation

/-- The zero set of `s` as a finset (empty if it is infinite). -/
noncomputable def zeroFin {k B : Type*} [Field k] [CommRing B] [Algebra k B] (s : B) : Finset (B →ₐ[k] k) := by
  classical
  exact if hf : {φ : B →ₐ[k] k | φ s = 0}.Finite then hf.toFinset else ∅

section Abs

/-! Abstract wrappers: over an abstract `B` the `Module.Free` instances on subspaces and quotients are found at once
(over `Places.Rfin K F` instance search fails or times out), so finiteness enters as an explicit argument. -/

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

/-- A basis of a finite-dimensional subspace indexed by `Fin n`, `n = finrank`. -/
noncomputable def finBasisSub (L : Submodule k B) (hL : FiniteDimensional k L) {n : ℕ} (hn : finrank k L = n) :
    Basis (Fin n) k L :=
  Module.finBasisOfFinrankEq k L hn

end Abs

section Good

namespace NuData

end NuData

end Good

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

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}

theorem image_cast_append {r d : ℕ} {α : Type*} (a : Fin n → α) (c : Fin r → α) (hd : n + r = d) :
    Finset.univ.image (fun i : Fin d => Fin.append a c (Fin.cast hd.symm i)) =
      Finset.univ.image a ∪ Finset.univ.image c := by
  subst hd
  ext φ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Fin.cast_eq_self]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨j, by simp⟩
    · exact Or.inr ⟨j, by simp⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd r j, by simp⟩
    · exact ⟨Fin.natAdd n j, by simp⟩

end Pts

section Morph

end Morph

section Uniq

namespace NuData

end NuData

end Uniq

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Step =====
section

/-!
# S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`

* `nuF D y = Z(sec y) \ A` for a point `y = A` of `Sym^d` (the negation `ν` as a finset); `card_nuF`,
  `zeroFin_eq_union`, `disjoint_nuF`.
* `swap_step`: if `A = P ⊔ Q` and `A' = P ∪ ν(A)` then `ν'(A') = Q` (any choice data with the same `Hn`): every law
  identity `r(a, m(a,b)) = b`, `m(a, r(a,c)) = c`, ... is two applications of it.
* `nuStep D ψ : Sym^g → T[1/ψ(good)]` for any `ψ : Sym^d → T` (`T` reduced f.g.): the composite of `ψ` and `ν`;
  `ptSet_nuStep` (its points are `nuF D (ψ x)`), `baseAway`, `exists_baseAway`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

theorem disjoint_of_card_union {α : Type*} [DecidableEq α] {s t : Finset α} {m n : ℕ} (hs : s.card ≤ m)
    (ht : t.card ≤ n) (h : (s ∪ t).card = m + n) : Disjoint s t ∧ s.card = m ∧ t.card = n := by
  have h1 := Finset.card_union_add_card_inter s t
  have h0 : (s ∩ t).card = 0 := by omega
  exact ⟨Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 h0), by omega, by omega⟩

section Away

end Away

namespace NuData

end NuData

section Step

namespace NuData

end NuData

end Step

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

/-- The structure map `T → T[1/ω]` as a `K`-algebra map. -/
noncomputable abbrev awayι (ω : T) : T →ₐ[K] Localization.Away ω := IsScalarTower.toAlgHom K T _

end Away

section OI

end OI

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkA_Pts =====
section

/-!
# Group chunk A0 (unit S4-JacChunkA): closed points over an algebraically closed field

For `k` algebraically closed and `k`-schemes locally of finite type:
* `isClosed_singleton_apply`: `k`-morphisms send closed points to closed points;
* `exists_closedPoint_pullback`, `closedPoint_pullback_ext`: closed points of `X ×_k Y` are exactly the pairs of
  closed points;
* `opens_le_of_closedPoints`, `opens_eq_of_closedPoints`: opens of a Jacobson scheme are determined by closed points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- `k`-morphisms between `k`-schemes locally of finite type send closed points to closed points. -/
lemma isClosed_singleton_apply {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] (f : X ⟶ Y) (hf : f ≫ sY = sX)
    (x : X) (hx : IsClosed {x}) : IsClosed {f x} := by
  have h1 : (pointOfClosedPoint sX x hx ≫ f) ≫ sY = 𝟙 _ := by
    rw [Category.assoc, hf, pointOfClosedPoint_comp]
  have h2 := ((pointEquivClosedPoint sY) ⟨_, h1⟩).2
  have h3 : (pointOfClosedPoint sX x hx ≫ f) (IsLocalRing.closedPoint k) = f x := by
    exact congrArg f (pointOfClosedPoint_apply sX x hx _)
  rw [← h3]; exact h2

/-- Every pair of closed points of `X`, `Y` comes from a closed point of `X ×_k Y`. -/
lemma exists_closedPoint_pullback {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] (x : X) (hx : IsClosed {x}) (y : Y)
    (hy : IsClosed {y}) :
    ∃ z : (pullback sX sY : Scheme.{u}), IsClosed {z} ∧ pullback.fst sX sY z = x ∧
      pullback.snd sX sY z = y := by
  obtain ⟨r, hr1, hr2⟩ : ∃ r : Spec (.of k) ⟶ pullback sX sY,
      r ≫ pullback.fst sX sY = pointOfClosedPoint sX x hx ∧
      r ≫ pullback.snd sX sY = pointOfClosedPoint sY y hy :=
    ⟨pullback.lift _ _ (by simp), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hr : r ≫ (pullback.fst sX sY ≫ sX) = 𝟙 _ := by
    rw [← Category.assoc, hr1, pointOfClosedPoint_comp]
  refine ⟨r (IsLocalRing.closedPoint k), ?_, ?_, ?_⟩
  · exact ((pointEquivClosedPoint (pullback.fst sX sY ≫ sX)) ⟨r, hr⟩).2
  · calc (pullback.fst sX sY) (r (IsLocalRing.closedPoint k))
        = (r ≫ pullback.fst sX sY) (IsLocalRing.closedPoint k) := rfl
      _ = pointOfClosedPoint sX x hx (IsLocalRing.closedPoint k) := by rw [hr1]
      _ = x := pointOfClosedPoint_apply sX x hx _
  · calc (pullback.snd sX sY) (r (IsLocalRing.closedPoint k))
        = (r ≫ pullback.snd sX sY) (IsLocalRing.closedPoint k) := rfl
      _ = pointOfClosedPoint sY y hy (IsLocalRing.closedPoint k) := by rw [hr2]
      _ = y := pointOfClosedPoint_apply sY y hy _

/-- Two closed points of `X ×_k Y` with the same projections are equal. -/
lemma closedPoint_pullback_ext {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] (z z' : (pullback sX sY : Scheme.{u}))
    (hz : IsClosed {z}) (hz' : IsClosed {z'})
    (h1 : pullback.fst sX sY z = pullback.fst sX sY z')
    (h2 : pullback.snd sX sY z = pullback.snd sX sY z') : z = z' := by
  obtain ⟨r, hr, hrz⟩ : ∃ r : Spec (.of k) ⟶ pullback sX sY,
      r ≫ (pullback.fst sX sY ≫ sX) = 𝟙 _ ∧ r (IsLocalRing.closedPoint k) = z :=
    ⟨_, pointOfClosedPoint_comp _ z hz, pointOfClosedPoint_apply _ z hz _⟩
  obtain ⟨r', hr', hrz'⟩ : ∃ r : Spec (.of k) ⟶ pullback sX sY,
      r ≫ (pullback.fst sX sY ≫ sX) = 𝟙 _ ∧ r (IsLocalRing.closedPoint k) = z' :=
    ⟨_, pointOfClosedPoint_comp _ z' hz', pointOfClosedPoint_apply _ z' hz' _⟩
  have hs : pullback.snd sX sY ≫ sY = pullback.fst sX sY ≫ sX := pullback.condition.symm
  have e : r = r' := by
    apply pullback.hom_ext
    · refine ext_of_apply_closedPoint_eq sX ?_ ?_ ?_
      · rw [Category.assoc, hr]
      · rw [Category.assoc, hr']
      · exact (congrArg (pullback.fst sX sY) hrz).trans (h1.trans (congrArg _ hrz').symm)
    · refine ext_of_apply_closedPoint_eq sY ?_ ?_ ?_
      · rw [Category.assoc, hs, hr]
      · rw [Category.assoc, hs, hr']
      · exact (congrArg (pullback.snd sX sY) hrz).trans (h2.trans (congrArg _ hrz').symm)
  rw [← hrz, ← hrz', e]

/-- In a Jacobson space, an open set is contained in another one as soon as its closed points are. -/
lemma opens_le_of_closedPoints {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    (U V : TopologicalSpace.Opens X) (h : ∀ x ∈ U, IsClosed ({x} : Set X) → x ∈ V) : U ≤ V := by
  intro x hx
  by_contra hxV
  obtain ⟨y, ⟨hyU, hyV⟩, hy⟩ := nonempty_inter_closedPoints (Z := (U : Set X) ∩ (V : Set X)ᶜ)
    ⟨x, hx, hxV⟩ (U.2.isLocallyClosed.inter V.2.isClosed_compl.isLocallyClosed)
  exact hyV (h y hyU hy)

end RamanujanPetersson.JacChunk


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

/-- Lift a morphism landing (pointwise) in an open subscheme to that open subscheme. -/
noncomputable def liftO {T Z : Scheme.{u}} (U : Z.Opens) (f : T ⟶ Z) (h : ∀ x, f x ∈ U) :
    T ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι f (by rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact h x)

/-- Generic translation data (see the module docstring). -/
structure TransData {X P : Scheme.{u}} (Ω : P.Opens) (Φ : Ω.toScheme ⟶ P) (m : Ω.toScheme ⟶ X)
    (i : X ⟶ P) (π : P ⟶ X) : Prop where
  sec : i ≫ π = 𝟙 X
  comp : Φ ≫ π = m
  fwd : ∀ {T : Scheme.{u}} (g : T ⟶ Ω.toScheme) (t : T ⟶ X), g ≫ Ω.ι = t ≫ i → g ≫ Φ = g ≫ m ≫ i
  bwd : ∀ {T : Scheme.{u}} (h : T ⟶ Ω.toScheme) (t : T ⟶ X), h ≫ Φ = t ≫ i →
    h ≫ Ω.ι = (h ≫ Ω.ι ≫ π) ≫ i

section Generic

variable {X P : Scheme.{u}} {Ω : P.Opens} {Φ : Ω.toScheme ⟶ P} [IsOpenImmersion Φ] {i : X ⟶ P}

/-- `i` restricted to `i⁻¹Ω`, as a map into `Ω`. -/
noncomputable def trR {X P : Scheme.{u}} (i : X ⟶ P) (Ω : P.Opens) :
    (i ⁻¹ᵁ Ω).toScheme ⟶ Ω.toScheme :=
  i.resLE Ω (i ⁻¹ᵁ Ω) le_rfl

/-- `Φ⁻¹ ∘ i` on `i⁻¹(range Φ)`. -/
noncomputable def trS {X P : Scheme.{u}} {Ω : P.Opens} (i : X ⟶ P) (Φ : Ω.toScheme ⟶ P)
    [IsOpenImmersion Φ] : (i ⁻¹ᵁ Φ.opensRange).toScheme ⟶ Ω.toScheme :=
  IsOpenImmersion.lift Φ ((i ⁻¹ᵁ Φ.opensRange).ι ≫ i) (by
    rintro _ ⟨x, rfl⟩
    exact x.2)

end Generic

section Chunk

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A strict group chunk on a `k`-scheme `X` with structure map `sX`: a law `m : Ω ⟶ X` on an open
`Ω ⊆ X ×_k X` such that `(x, y) ↦ (x, xy)` and `(x, y) ↦ (xy, y)` are open immersions `Φ`, `Ψ`, every closed
point occurs as a first and as a second coordinate of a closed point of `Ω`, and `m` is associative on closed
points: `m(m(a,b),c) = m(a,m(b,c))` whenever all four pairs are closed points of `Ω`. -/
structure StrictChunk {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) where
  Ω : (pullback sX sX).Opens
  m : Ω.toScheme ⟶ X
  Φ : Ω.toScheme ⟶ pullback sX sX
  Φ_fst : Φ ≫ pullback.fst sX sX = Ω.ι ≫ pullback.fst sX sX
  Φ_snd : Φ ≫ pullback.snd sX sX = m
  isOpenImmersion_Φ : IsOpenImmersion Φ
  Ψ : Ω.toScheme ⟶ pullback sX sX
  Ψ_fst : Ψ ≫ pullback.fst sX sX = m
  Ψ_snd : Ψ ≫ pullback.snd sX sX = Ω.ι ≫ pullback.snd sX sX
  isOpenImmersion_Ψ : IsOpenImmersion Ψ
  fib_left : ∀ a : X, IsClosed ({a} : Set X) →
    ∃ z ∈ Ω, IsClosed ({z} : Set (pullback sX sX : Scheme.{u})) ∧ pullback.fst sX sX z = a
  fib_right : ∀ b : X, IsClosed ({b} : Set X) →
    ∃ z ∈ Ω, IsClosed ({z} : Set (pullback sX sX : Scheme.{u})) ∧ pullback.snd sX sX z = b
  assoc : ∀ z₁ z₂ z₃ z₄ : Ω, IsClosed {z₁.1} → IsClosed {z₂.1} → IsClosed {z₃.1} → IsClosed {z₄.1} →
    pullback.snd sX sX z₁.1 = pullback.fst sX sX z₂.1 →
    pullback.fst sX sX z₃.1 = m z₁ → pullback.snd sX sX z₃.1 = pullback.snd sX sX z₂.1 →
    pullback.fst sX sX z₄.1 = pullback.fst sX sX z₁.1 → pullback.snd sX sX z₄.1 = m z₂ →
    m z₃ = m z₄

attribute [instance] StrictChunk.isOpenImmersion_Φ StrictChunk.isOpenImmersion_Ψ

variable {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]

/-- The section `x ↦ (a, x)` of the second projection. -/
noncomputable def secL (a : X) (ha : IsClosed {a}) : X ⟶ pullback sX sX :=
  pullback.lift (sX ≫ pointOfClosedPoint sX a ha) (𝟙 X) (by simp)

namespace StrictChunk

end StrictChunk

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

/-- The point of `Spec A` of a `K`-point (its kernel). -/
def kpt (x : A →ₐ[K] K) : Spec (.of A) := (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum A)

end Kpt

section Sch

variable {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]

theorem SpecMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B]
    [Algebra K C] (f : A →ₐ[K] B) (g : B →ₐ[K] C) :
    Spec.map (CommRingCat.ofHom (g : B →+* C)) ≫ Spec.map (CommRingCat.ofHom (f : A →+* B)) =
      Spec.map (CommRingCat.ofHom ((g.comp f : A →ₐ[K] C) : A →+* C)) := by
  rw [← Spec.map_comp]; rfl

namespace AffChunk

end AffChunk

end Sch

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_ShrinkA =====
section

/-!
# S4-JacLaw, file O10d-1: tools for shrinking a chunk

* `pair a b`: the `K`-point `(a, b)` of `S ⊗ S`; slices `slL a` (`t ↦ t(a, ·)`), `slR b`.
* Nullstellensatz on a domain: three nonempty basic opens meet (`exists_pt_ne3`).
* `numA e`: a numerator of `e ∈ T[1/ω]` vanishing off `D(ω)`.
* `liftPt`: extend `A → B` to `A[1/ω]` when `ω` vanishes at no point of `B`.
* Base change to `R = S[1/u]`: `jj`, `extW`, `extK`, `extN` and their point lemmas.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Pair

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S]

theorem tensor_ext {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C]
    [Algebra K C] {f g : A ⊗[K] B →ₐ[K] C} (h1 : f.comp includeLeft = g.comp includeLeft)
    (h2 : f.comp includeRight = g.comp includeRight) : f = g :=
  Algebra.TensorProduct.ext h1 (AlgHom.ext fun s => DFunLike.congr_fun h2 s)

/-- The `K`-point `(a, b)` of `S ⊗ S`. -/
noncomputable def pair (a b : S →ₐ[K] K) : S ⊗[K] S →ₐ[K] K :=
  Algebra.TensorProduct.lift a b fun _ _ => Commute.all _ _

theorem ne_zero_of_pt {f : S} (h : ∃ x : S →ₐ[K] K, x f ≠ 0) : f ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := h
  exact hx (map_zero x)

end Pair

section Num

variable {K : Type u} [Field K] {T : Type u} [CommRing T] [Algebra K T]

/-- A numerator of `e ∈ T[1/ω]`, times `ω` so that it also vanishes off `D(ω)`. -/
noncomputable def numA {ω : T} (e : Localization.Away ω) : T :=
  ω * (IsLocalization.surj (Submonoid.powers ω) e).choose.1

end Num

section Lift

end Lift

section Ext

end Ext

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Inst =====
section

/-!
# S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`

* `nestK v : T[1/w][1/v] → T[1/(w·num v)]` (`numA v`), `nestK_base`; `nestC f`, `tgtW f` read `v` off the type of `f`.
* `TT K S := S ⊗[K] S` with `iLg`, `iRg`: every `S`-instance through `CommRing S` (the path of `PreChunk K S`;
  a tensor product elaborated directly at `S_g` takes Subalgebra instances and its defeq checks time out).
* `LawData`: `mOutL rOutL lOutL`, `mU rU lU`, `ωm μm ωr ρr ωl lal`, bases `mB rB lB`.
  Base lemmas are in `Def_RP_JacLaw_InstBase`, the point relations in `Def_RP_JacLaw_InstL`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Nest

end Nest

section NestC

variable {K : Type u} [Field K] [IsAlgClosed K] {T : Type u} [CommRing T] [Algebra K T] [Algebra.FiniteType K T]
  {w : T} {A : Type u} [CommRing A] [Algebra K A]

/-- The element `v` inverted in the target of `f`. -/
abbrev tgtW {v : Localization.Away w} (_f : A →ₐ[K] Localization.Away v) : Localization.Away w := v

end NestC

section TT

variable (K : Type u) [Field K] (S : Type u) [CommRing S] [Algebra K S]

/-- `S ⊗ S`, with every `S`-instance taken through `CommRing S` (the instance path of `PreChunk K S`). -/
abbrev TT : Type u := S ⊗[K] S

end TT

section Inst

namespace LawData

end LawData

end Inst

end RamanujanPetersson.JacLaw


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

/-- Two distinct points are separated by an element equal to `1` at the first and `0` at the second. -/
theorem exists_sep_pair {φ ψ : B →ₐ[K] K} (h : φ ≠ ψ) : ∃ u : B, φ u = 1 ∧ ψ u = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, φ t ≠ ψ t := by
    by_contra hc
    exact h (AlgHom.ext fun t => by_contra fun ht => hc ⟨t, ht⟩)
  have hne : φ t - ψ t ≠ 0 := sub_ne_zero.mpr ht
  refine ⟨(t - algebraMap K B (ψ t)) * algebraMap K B (φ t - ψ t)⁻¹, ?_, ?_⟩
  · simp only [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact mul_inv_cancel₀ hne
  · simp only [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self, zero_mul]

/-- The resultant of `c ∏_{φ ∈ Z} (X - φ w0)` and its derivative (degrees `#Z`, `#Z`) is nonzero when `c ≠ 0` and `w0`
separates `Z`. -/
theorem resultant_prod_ne_zero (Z : Finset (B →ₐ[K] K)) (w0 : B) (hw : Set.InjOn (fun φ : B →ₐ[K] K => φ w0) Z)
    {c : K} (hc : c ≠ 0) :
    resultant (C c * ∏ φ ∈ Z, (X - C (φ w0))) (derivative (C c * ∏ φ ∈ Z, (X - C (φ w0)))) Z.card Z.card ≠ 0 := by
  set q : K[X] := ∏ φ ∈ Z, (X - C (φ w0)) with hq
  have hmon : q.Monic := monic_prod_of_monic _ _ fun φ _ => monic_X_sub_C (φ w0)
  have hdeg : q.natDegree = Z.card := by
    rw [hq, natDegree_prod_of_monic _ _ fun φ _ => monic_X_sub_C (φ w0)]
    simp
  have hsep : q.Separable := (separable_prod_X_sub_C_iff' (f := fun φ : B →ₐ[K] K => φ w0)).mpr hw
  have hres : resultant q (derivative q) ≠ 0 := resultant_ne_zero q (derivative q) hsep
  have hd' : (derivative q).natDegree ≤ Z.card := (natDegree_derivative_le q).trans (by omega)
  have hres' : resultant q (derivative q) Z.card Z.card ≠ 0 := by
    have key := resultant_add_right_deg (f := q) (g := derivative q) (m := Z.card)
      (n := (derivative q).natDegree) (Z.card - (derivative q).natDegree) le_rfl
    have e1 : (derivative q).natDegree + (Z.card - (derivative q).natDegree) = Z.card := by omega
    rw [e1] at key
    rw [key]
    have hc1 : q.coeff Z.card = 1 := by
      rw [← hdeg]
      exact hmon.coeff_natDegree
    rw [hc1, one_pow, one_mul, ← hdeg]
    exact hres
  rw [derivative_mul, derivative_C, zero_mul, zero_add, resultant_C_mul_left, resultant_C_mul_right]
  exact mul_ne_zero (pow_ne_zero _ hc) (mul_ne_zero (pow_ne_zero _ hc) hres')

end Sep

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenNu =====
section

/-!
# S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point

* `crossVec_ne_zero_of_finrank_ker`: an `m × (m+1)` matrix with kernel of dimension `≤ 1` has a nonzero cofactor vector.
* `crossVec_evMat_ne_zero`: if every element of `L` vanishing at `a_1..a_d` is a multiple of `s ≠ 0`, the evaluation
  matrix of a basis of `L` has a nonzero cofactor vector.
* `exists_dual_sep`, `exists_lift_li`: separating functionals, lifts of a basis of `B/(s)`.
* `NuData.good_ne_zero_of`: the four factors of `good` at `symPt a` from hyperplane, independence and separation data.
* `exists_nuData`: given `Hn ≥ 0` at infinity of degree `d + g`, `s` with exact pole divisor `Hn`, distinct points
  `a_1..a_d` such that `L(Hn) ∩ B` vanishing at them is the line of `s`, and the `d + g` zeros `Z` of `s`, there is
  `D : NuData` with `D.Hn = Hn`, `symPt a D.good ≠ 0` and `D.sec (symPt a) = c • s`, `c ≠ 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section AbsNu

variable {k : Type*} [Field k]

theorem exists_dual_sep {B : Type*} [AddCommGroup B] [Module k B] {n : ℕ} (h : Fin n → B) (W : Submodule k B)
    (v : Fin n → k) (hv : ∑ l, v l • h l ∉ W) :
    ∃ f : (Fin n → k) →ₗ[k] k, f v ≠ 0 ∧ ∀ y : Fin n → k, ∑ l, y l • h l ∈ W → f y = 0 := by
  set P : Submodule k (Fin n → k) := W.comap (Fintype.linearCombination k h) with hP
  have hvP : v ∉ P := hv
  obtain ⟨f, hf, hfP⟩ := P.exists_dual_map_eq_bot_of_notMem hvP inferInstance
  refine ⟨f, hf, fun y hy => ?_⟩
  have h1 : f y ∈ P.map f := Submodule.mem_map_of_mem (p := P) hy
  rw [hfP, Submodule.mem_bot] at h1
  exact h1

theorem exists_lift_li {B : Type*} [CommRing B] [Algebra k B] (s : B) (hfin : Module.Finite k (B ⧸ Ideal.span {s}))
    {N : ℕ} (hN : finrank k (B ⧸ Ideal.span {s}) = N) :
    ∃ e : Fin N → B, LinearIndependent k (fun i => Ideal.Quotient.mkₐ k (Ideal.span {s}) (e i)) := by
  let bq := Module.finBasisOfFinrankEq k (B ⧸ Ideal.span {s}) hN
  choose e he using fun i => Ideal.Quotient.mkₐ_surjective k (Ideal.span {s}) (bq i)
  refine ⟨e, ?_⟩
  have h1 : (fun i => Ideal.Quotient.mkₐ k (Ideal.span {s}) (e i)) = bq := funext he
  rw [h1]
  exact bq.linearIndependent

end AbsNu

section GenNu

namespace NuData

end NuData

end GenNu

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenRole =====
section

/-!
# S4-JacLaw, file O9f (G5 GenRole): one role of the configuration, and the witness steps

* `exists_enum`: an injective tuple enumerating a finset.
* **`exists_role`**: from a section `s` with exact pole divisor `Hn` and full reduced zero set `Z`, and `A ⊆ Z`
  with `#A = d` and `Z \ A` nonspecial: a `NuData` with `Hn` that is good on `A` with `ν(A) = Z \ A`.
* `ne_u3`, **`ne_numA_m`**, **`ne_numA_r`**: a point `z` of `T` where the inner and outer units of `mOut` /
  `rOut` do not vanish (so `z` lifts to `D(numA _)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

theorem exists_enum {α : Type*} (A : Finset α) {d : ℕ} (hA : A.card = d) :
    ∃ t : Fin d → α, Function.Injective t ∧ ∀ φ, φ ∈ A ↔ ∃ i, t i = φ := by
  let e : Fin d ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA])).symm
  refine ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h), fun φ => ?_⟩
  constructor
  · intro hφ; exact ⟨e.symm ⟨φ, hφ⟩, by simp⟩
  · rintro ⟨i, rfl⟩; exact (e i).2

section GenRole

open Classical

section Wit

end Wit

end GenRole

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenCfg =====
section

/-!
# S4-JacLaw, file O9g (G5 GenCfg): the configuration

* `role_sub`, `role_card`, `role_sdiff`: finset bookkeeping for one role `X ∪ (Z \ U)` with `X ∪ W = U`.
* `RoleOn D A W`: `D` is good on every point with point set `A`, and `ν = W` there.
* `exists_role_of`: `exists_role` in the configuration shape.
* `exists_pool`: fibre sections over any finset of good points, and a pool of `≥ 5g - 1` good points.
* **`exists_cfg`**: a `LawData` with point tuples `ta`, `tb` and the six roles of the law at `(ta, tb)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Sets

variable {α : Type*} [DecidableEq α]

theorem role_sub {Z U X W : Finset α} (hU : U ⊆ Z) (hXW : X ∪ W = U) : X ∪ (Z \ U) ⊆ Z := by
  refine Finset.union_subset (fun φ hφ => hU ?_) Finset.sdiff_subset
  rw [← hXW]
  exact Finset.mem_union_left W hφ

theorem role_card {Z U X W : Finset α} (hXW : X ∪ W = U) :
    (X ∪ (Z \ U)).card = X.card + (Z \ U).card := by
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro φ hX hZ
  refine (Finset.mem_sdiff.1 hZ).2 ?_
  rw [← hXW]
  exact Finset.mem_union_left W hX

theorem role_sdiff {Z U X W : Finset α} (hU : U ⊆ Z) (hXW : X ∪ W = U) (hd : Disjoint X W) :
    Z \ (X ∪ (Z \ U)) = W := by
  ext φ
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not]
  constructor
  · rintro ⟨hZ, hX, hU'⟩
    have h := hU' hZ
    rw [← hXW, Finset.mem_union] at h
    exact h.resolve_left hX
  · intro hW
    have hWU : φ ∈ U := by
      rw [← hXW]
      exact Finset.mem_union_right X hW
    exact ⟨hU hWU, Finset.disjoint_right.1 hd hW, fun _ => hWU⟩

theorem image_enum {n : ℕ} (t : Fin n → α) (S : Finset α) (hS : ∀ φ, φ ∈ S ↔ ∃ i, t i = φ) :
    Finset.univ.image t = S := by
  ext φ
  rw [Finset.mem_image, hS φ]
  simp only [Finset.mem_univ, true_and]

end Sets

section GenCfg

open Classical

end GenCfg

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

variable {X Y Z : Scheme.{u}}

lemma val_eq_of_comp_ι {A : Scheme.{u}} {U : X.Opens} {φ : A ⟶ U.toScheme} {ψ : A ⟶ X}
    (h : φ ≫ U.ι = ψ) (a : A) : (φ a).1 = ψ a :=
  congrArg (fun f => f a) h

lemma id_hom_apply (x : X) (hx : x ∈ (Scheme.PartialMap.id X).domain) :
    (Scheme.PartialMap.id X).hom ⟨x, hx⟩ = x := by
  simp only [Scheme.Hom.toPartialMap_hom, Category.comp_id, Scheme.topIso_hom]
  rfl

variable [PreirreducibleSpace X] [Nonempty Y]

lemma mem_comp_domain (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) {x : X} :
    x ∈ (f.comp g).domain ↔ ∃ hx : x ∈ f.domain, f.hom ⟨x, hx⟩ ∈ g.domain := by
  change x ∈ f.domain.ι '' ((f.hom ⁻¹ᵁ g.domain : f.domain.toScheme.Opens) : Set f.domain.toScheme) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

end Values

section Identity

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] in
include k in
lemma lft_opens (U : X.Opens) : LocallyOfFiniteType (U.toScheme ↘ Spec (.of k)) := by
  rw [← Scheme.Opens.ι_comp_over]; infer_instance

end Identity

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_Germ =====
section

/-!
# Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup

* `comp_isOver`, `comp_eq_comp_of_apply`: composition of partial `k`-maps, checked on closed points.
* `DomRat k X`: the monoid of dominant rational `k`-self-maps of `X` (`a * b = a ∘ b`); `Bir k X` its units.
* `toBir f hf`: a partial `k`-isomorphism `X ⇢ X` as an element of `Bir k X`.
* `StrictChunk.lamB` / `rhoB`: the left and right translations of a strict chunk in `Bir k X`; they commute,
  and every element of the subgroup `C.H` generated by the left translations commutes with every `rhoB`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

section Germ

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable (k X) in
/-- Dominant rational `k`-self-maps of `X`. -/
def DomRat : Type u := {f : X ⤏ X // f.IsDominant ∧ f.IsOver (Spec (.of k))}

end Germ

section PartialIso

end PartialIso

section Chunk

namespace StrictChunk

end StrictChunk

end Chunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_Dom =====
section

/-!
# Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle

For `σ : Bir k X`, `rep σ` is the representative of `σ` on its maximal domain of definition.
* `rep_of_rep` (KL): any representative of `σ` defined at `x` shows `x ∈ dom σ`, with the same value.
* `rep_comp_apply`: KL for a composite `τ ∘ σ`.
* `W σ`: the open where `σ` is defined and `σ⁻¹` is defined at the image; `tW σ τ h : W σ ⟶ W τ`
  (`τ = σ⁻¹`), `x ↦ σ x`.
* `mem_W_cocycle` / `apply_cocycle`: for `ρ = τσ` and `x ∈ W σ ∩ W ρ`: `σ x ∈ W τ` and `τ (σ x) = ρ x`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

omit [IsReduced X] in
lemma hom_congr {Y : Scheme.{u}} (f : X.PartialMap Y) {x y : X} (h : x = y) (hx : x ∈ f.domain)
    (hy : y ∈ f.domain) : f.hom ⟨x, hx⟩ = f.hom ⟨y, hy⟩ := by
  subst h; rfl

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

omit [IsReduced X] in
/-- Morphisms into `X` from a reduced lft `k`-scheme are determined by their values at closed points. -/
lemma ext_X {T : Scheme.{u}} [IsReduced T] (sT : T ⟶ Spec (.of k)) [LocallyOfFiniteType sT]
    (f g : T ⟶ X) (hf : f ≫ X ↘ Spec (.of k) = sT) (hg : g ≫ X ↘ Spec (.of k) = sT)
    (h : ∀ x, IsClosed {x} → f x = g x) : f = g := by
  have : LocallyOfFiniteType (f ≫ X ↘ Spec (.of k)) := by rw [hf]; infer_instance
  exact ext_of_apply_eq (X ↘ Spec (.of k)) Set.univ isOpen_univ.isLocallyClosed dense_univ
    (fun x _ hx => h x hx) (hf.trans hg.symm)

variable (k X) in
/-- Pointwise gluing data for copies of `X`. -/
structure PtGlue where
  J : Type u
  V : J → J → X.Opens
  V_self : ∀ i, V i i = ⊤
  t : ∀ i j, (V i j).toScheme ⟶ (V j i).toScheme
  t_over : ∀ i j, t i j ≫ (V j i).ι ≫ X ↘ Spec (.of k) = (V i j).ι ≫ X ↘ Spec (.of k)
  t_self : ∀ i (x : V i i), (t i i x).1 = x.1
  t_mem : ∀ i j l (x : X) (hij : x ∈ V i j), x ∈ V i l → (t i j ⟨x, hij⟩).1 ∈ V j l
  t_cocycle : ∀ i j l (x : X) (hij : x ∈ V i j) (hil : x ∈ V i l) (h : (t i j ⟨x, hij⟩).1 ∈ V j l),
    (t j l ⟨(t i j ⟨x, hij⟩).1, h⟩).1 = (t i l ⟨x, hil⟩).1

namespace PtGlue

end PtGlue

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_RC =====
section

/-!
# Group chunk A6, part 1 (unit S4-JacChunkA): re-charting

`Takes σ x y` says that the maximal representative of `σ : Bir k X` is defined at `x` with value `y`.
For a strict chunk `C`, `σ ∈ C.H` and closed points `x y`:
* `RC_fwd`: `Takes σ x y → σ * λ_x = λ_y`;
* `RC_bwd`: `σ * λ_x = λ_y → Takes σ x y`;
* `RC_W`: `Takes σ x y → x ∈ W σ`, and `lamB_inj`: `λ_x = λ_y → x = y`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

/-- Two nonempty opens of an irreducible Jacobson space share a closed point. -/
lemma exists_closed_inter {T : Type*} [TopologicalSpace T] [JacobsonSpace T] [PreirreducibleSpace T]
    (U V : TopologicalSpace.Opens T) (hU : (U : Set T).Nonempty) (hV : (V : Set T).Nonempty) :
    ∃ z, z ∈ U ∧ z ∈ V ∧ IsClosed ({z} : Set T) := by
  obtain ⟨z, ⟨hzU, hzV⟩, hz⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter U.2 V.2 hU hV) (U.2.inter V.2).isLocallyClosed
  exact ⟨z, hzU, hzV, hz⟩

lemma pi_symm_apply {X : Scheme.{u}} (f : X.PartialIso X) (u : X) (hu : u ∈ f.toPartialMap.domain)
    (h : f.toPartialMap.hom ⟨u, hu⟩ ∈ f.symm.toPartialMap.domain) :
    f.symm.toPartialMap.hom ⟨f.toPartialMap.hom ⟨u, hu⟩, h⟩ = u := by
  have h' := congrArg (fun φ => (φ ⟨u, hu⟩ : f.source.toScheme)) f.iso.hom_inv_id
  exact congrArg Subtype.val h'

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Grp =====
section

/-!
# Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`

* `GO := Over.mk (sG H)`; `kval a := PtT (a (closed point))` for a `k`-point `a : 𝟙_ ⟶ GO`;
* `hom_ext_kpt`: maps `B ⟶ GO` out of a reduced `B` locally of finite type agree once they agree on `k`-points;
* `kval_mul`, `kval_inv`, `kval_one'`: the values of `μ`, `ginv`, `η` on `k`-points;
* `grpObj`: `GrpObj GO` with `one := η`, `mul := μ`, `inv := ginv`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

lemma isClosed_specPt (s : Spec (.of k)) : IsClosed ({s} : Set (Spec (.of k))) := by
  rw [show ({s} : Set (Spec (.of k))) = Set.univ from Set.eq_univ_of_forall fun x => Subsingleton.elim x s]
  exact isClosed_univ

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

/-- `k`-maps from a reduced lft `k`-scheme to a separated lft `k`-scheme agreeing on closed points agree. -/
lemma Y_ext (f g : T ⟶ Y) (hf : f ≫ sY = sT) (hg : g ≫ sY = sT) (h : ∀ t, IsClosed {t} → f t = g t) :
    f = g := by
  haveI : LocallyOfFiniteType (f ≫ sY) := by rw [hf]; infer_instance
  exact ext_of_apply_eq sY Set.univ isOpen_univ.isLocallyClosed dense_univ (fun t _ ht => h t ht)
    (hf.trans hg.symm)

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

/-- The closed point named by a `k`-point. -/
noncomputable def ev (a : 𝟙_ (Over (Spec (.of k))) ⟶ G') : G'.left := a.left (IsLocalRing.closedPoint k)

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

/-- The coordinate `1 / (x - c)`. -/
noncomputable def uc (x : F) (c : k) : F := (x - algebraMap k F c)⁻¹

theorem sub_ne_zero_of_tr {x : F} (hx : Transcendental k x) (c : k) : x - algebraMap k F c ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  exact hx (by rw [h]; exact isAlgebraic_algebraMap c)

theorem isIntegral_of_subalgebra_le {R R' : Subalgebra k F} (h : R ≤ R') {y : F} (hy : IsIntegral R y) :
    IsIntegral R' y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [eval₂_map]
  exact hpy

theorem pow_mul_mem_of_le {R : Subalgebra k F} {w y : F} (hw : w ∈ R) {m n : ℕ} (hmn : m ≤ n)
    (h : w ^ m * y ∈ R) : w ^ n * y ∈ R := by
  rw [← Nat.sub_add_cancel hmn, pow_add, mul_assoc]
  exact R.mul_mem (R.pow_mem hw _) h

end Chart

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

theorem algebraMap_eq_aeval_X (p : K[X]) :
    algebraMap K[X] (RatFunc K) p = aeval (RatFunc.X : RatFunc K) p := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

end Mob

section Syn

variable (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F]
  [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] (c : K)

/-- The function field `F` with the coordinate `1/(x - c)` (a type synonym of `F`). -/
def SynF (K : Type*) [Field K] (F : Type*) (_c : K) : Type _ := F

noncomputable instance : Field (SynF K F c) := inferInstanceAs (Field F)

noncomputable instance : Algebra K (SynF K F c) := inferInstanceAs (Algebra K F)

end Syn

section SynPlace

end SynPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJConv =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`

`F' = SynF K F c0` has coordinate `x' = 1/(x - c0)`. Every `w ∈ Rfin K F` has `x'^n w ∈ Rfin K F'`
(`exists_uc_pow_mul_chartRing`), so a `K`-point `e'` of `Rfin K F'` with `e'(x') ≠ 0` gives the `K`-point
`tpH e' : w ↦ e'(x'^n w)/e'(x')^n` of `Rfin K F` (`tp_eq`: independent of `n`), with the same place
(`synPlace_tpH`). `convSym`: a map `Sym^n(Rfin F') → R` with `N(x')` a unit becomes `Sym^n(Rfin F) → R`
(`liftPts`), with `divMap_Zdiv_convSym` for the divisors of its points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym

universe u

section AJConv

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (K F) in
/-- `K[x] ⊆ F` as a `K`-subalgebra. -/
noncomputable abbrev polyX : Subalgebra K F := Algebra.adjoin K {algebraMap K[X] F X}

section ConvSym

end ConvSym

end AJConv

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

theorem SpecMap_sR {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ sR K A = sR K B := by
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]

variable (K) in
/-- `Spec R` as an object over `Spec K`. -/
noncomputable abbrev specO (R : Type u) [CommRing R] [Algebra K R] : Over (Spec (.of K)) := Over.mk (sR K R)

end SpecPt

section JMap

end JMap

section Piece

open Classical

end Piece

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJGreedy =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`

* `exists_update_elt`: moving one entry of a tuple, `Q ↦ symPt (update t j Q) u` is a function on `B`.
* **`exists_greedy`**: if `u` does not vanish at some point of `Sym^n`, and good finite sets of candidates
  (`τ : Y ↪ Spec_max B`) can always be extended off any finite set, there is a good injective `n`-tuple `a`
  of candidates with `u(τ ∘ a) ≠ 0` (one point at a time).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.JacLaw

section Greedy

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] [IsReduced B]
  [Algebra.FiniteType k B]

theorem map_univ_succAbove {α : Type*} {r : ℕ} (f : Fin (r + 1) → α) (j : Fin (r + 1)) :
    (Finset.univ.val.map f : Multiset α) = f j ::ₘ Finset.univ.val.map (f ∘ j.succAbove) := by
  rw [Fin.univ_succAbove r j]
  simp
  exact List.Perm.refl _

end Greedy

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Glue =====
section

/-!
# S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)

The charts `Spec Sym^g B_A` (`A` a nonempty finite subset of `k`) form a diagram of open immersions
(`Sym^g B_A' = (Sym^g B_A)[1/N w]`, file SymLoc), and the diagram is locally directed: a prime of `Sym^g B_K` that
avoids `N w_{K,I}` and `N w_{K,J}` avoids `N w_{K,I ∪ J}`, because `w_{K,I} w_{K,J} = w_{K,I ∪ J} w_{K,(I∖K) ∩ (J∖K)}`.
`Sym^g X` is the colimit (Mathlib's locally directed gluing).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace RamanujanPetersson.JacSym

section GlueAlg

end GlueAlg

section GlueScheme

universe u

variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]

/-- Index category of the charts: nonempty finite subsets of `k`. -/
abbrev ChartIdx (k : Type u) : Type u := {A : Finset k // A.Nonempty}

end GlueScheme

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

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F]

omit [Field k] in
theorem sdiff_subset_union_right [DecidableEq k] (A A' : Finset k) : (A ∪ A') \ A ⊆ A' := by
  intro d hd
  rw [Finset.mem_sdiff, Finset.mem_union] at hd
  tauto

end SepAlg

section SepScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) [hx : Fact (Transcendental k x)]

/-- Generic closing step: a map into `Spec S ×_{Spec R} Spec T` that is `Spec` of a surjection `S ⊗_R T → U` on both
factors is a closed immersion. Stated with bare variables so all tensor-product instances are the canonical ones. -/
theorem isClosedImmersion_of_tensor {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R S] [Algebra R T] (F : S ⊗[R] T →+* U) (hF : Function.Surjective F)
    (f : Spec (.of S) ⟶ Spec (.of R)) (f' : Spec (.of T) ⟶ Spec (.of R))
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap R S))) (hf' : f' = Spec.map (CommRingCat.ofHom (algebraMap R T)))
    {P : Scheme.{u}} (e : P ≅ Spec (.of U)) (m : P ⟶ pullback f f')
    (h1 : m ≫ pullback.fst f f' = e.hom ≫ Spec.map (CommRingCat.ofHom (F.comp Algebra.TensorProduct.includeLeftRingHom)))
    (h2 : m ≫ pullback.snd f f' = e.hom ≫ Spec.map (CommRingCat.ofHom (F.comp
      (Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T).toRingHom))) :
    IsClosedImmersion m := by
  subst hf hf'
  have hm : m = e.hom ≫ Spec.map (CommRingCat.ofHom F) ≫ (pullbackSpecIso R S T).inv := by
    apply pullback.hom_ext
    · rw [h1, Category.assoc, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rfl
    · rw [h2, Category.assoc, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rfl
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom F) hF
  rw [hm]
  infer_instance

end SepScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_GenInt =====
section

/-!
# S4-JacSymB, file H2d: integrality of `X^g(B)` over the coefficients of `E(w)` (L12, valuative criterion)

If every `b ∈ B` is integral over `k[w]`, then every element of `X^g(B)` is a root of a monic polynomial whose
coefficients are polynomials (over `k`) in the coefficients of `E(w)`: the `w_l` are roots of
`reflect g E(w) = ∏ (X - w_l)`, the `b_l` are integral over `k[w_l]`, and the `b_l` generate `X^g(B)`.
`mem_range_of_monic`: such an element is sent into `O` by any ring map to `Frac O` that sends `k` and the coefficients
into the valuation ring `O`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section GenInt

open Polynomial

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

/-- The valuation step: an element satisfying a monic equation over `k[e_j]` maps into `O` when `k` and the `e_j` do. -/
theorem mem_range_of_monic {O K S : Type*} [CommRing S] [Algebra k S] [CommRing O] [IsDomain O] [ValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] (μ : k →+* O) (Φ : S →+* K)
    (hμ : ∀ c, algebraMap O K (μ c) = Φ (algebraMap k S c)) (e : ℕ → S) (o : ℕ → O)
    (ho : ∀ j, algebraMap O K (o j) = Φ (e j)) (s : S)
    (hs : ∃ p : (MvPolynomial ℕ k)[X], p.Monic ∧ p.eval₂ (MvPolynomial.aeval e).toRingHom s = 0) :
    ∃ y : O, algebraMap O K y = Φ s := by
  obtain ⟨p, hpm, hp⟩ := hs
  let ψ : MvPolynomial ℕ k →+* O := MvPolynomial.eval₂Hom μ o
  have hψ : (algebraMap O K).comp ψ = Φ.comp (MvPolynomial.aeval e).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, hμ]
      change Φ (algebraMap k S c) = Φ (MvPolynomial.aeval e (MvPolynomial.C c))
      rw [MvPolynomial.aeval_C]
    · intro j
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, ho]
      change Φ (e j) = Φ (MvPolynomial.aeval e (MvPolynomial.X j))
      rw [MvPolynomial.aeval_X]
  have hint : IsIntegral O (Φ s) := by
    refine ⟨p.map ψ, hpm.map ψ, ?_⟩
    rw [eval₂_map, hψ]
    exact (hom_eval₂ p (MvPolynomial.aeval e).toRingHom Φ s).symm.trans (by rw [hp, map_zero])
  have hv : (ValuationRing.valuation O K).Integers O :=
    { hom_inj := IsFractionRing.injective O K
      map_le_one := fun r => (Valuation.mem_integer_iff _ _).mp ((ValuationRing.mem_integer_iff O K _).mpr ⟨r, rfl⟩)
      exists_of_le_one := fun r hr => (ValuationRing.mem_integer_iff O K r).mp ((Valuation.mem_integer_iff _ _).mpr hr) }
  exact (ValuationRing.mem_integer_iff O K _).mp (hv.mem_of_integral hint)

end GenInt

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_ValAlg =====
section

/-!
# S4-JacSymB, file H2a: a valuation-ring lemma for the valuative criterion (L12)

`O` a valuation ring with fraction field `K`, `μ : k →+* O` with `k` an infinite field. For a nonzero `p : K[X]` there is
`t : k` such that, with `λ = μ t ∈ O ⊆ K`, `p(λ) ≠ 0` and every coefficient of the Taylor shift `p(X + λ)` is an
`O`-multiple of `p(λ)`. Proof: scale `p` so its largest coefficient (for the valuation) is `1`; then it lies in `O[X]`
with nonzero reduction mod the maximal ideal, and an infinite field `k ⊆ O/𝔪` contains a non-root `t`, so `p(μ t)` is a
unit of `O` after scaling.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section ValAlg

open Polynomial

theorem exists_taylor_integral {k O K : Type*} [Field k] [Infinite k] [CommRing O] [IsDomain O] [ValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] (μ : k →+* O) (p : K[X]) (hp : p ≠ 0) :
    ∃ t : k, p.eval (algebraMap O K (μ t)) ≠ 0 ∧
      ∀ j, ∃ o : O, algebraMap O K o * p.eval (algebraMap O K (μ t)) = (taylor (algebraMap O K (μ t)) p).coeff j := by
  classical
  set v := ValuationRing.valuation O K
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image p.support (fun j => v (p.coeff j))
    (Finset.nonempty_of_ne_empty (by simpa using hp))
  set a := p.coeff j0 with ha_def
  have ha : a ≠ 0 := mem_support_iff.mp hj0
  have hle : ∀ j, v (a⁻¹ * p.coeff j) ≤ 1 := by
    intro j
    by_cases hj : j ∈ p.support
    · rw [map_mul, map_inv₀]
      have hva : v a ≠ 0 := by simpa using ha
      calc (v a)⁻¹ * v (p.coeff j) ≤ (v a)⁻¹ * v a := by gcongr; exact hmax j hj
        _ = 1 := inv_mul_cancel₀ hva
    · rw [notMem_support_iff.mp hj, mul_zero, map_zero]; exact zero_le
  have hlift : C a⁻¹ * p ∈ lifts (algebraMap O K) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    rw [coeff_C_mul]
    obtain ⟨o, ho⟩ := (ValuationRing.mem_integer_iff O K _).mp ((Valuation.mem_integer_iff _ _).mpr (hle j))
    exact ⟨o, ho⟩
  obtain ⟨q0, hq0⟩ := (mem_lifts _).mp hlift
  have hq0j : q0.coeff j0 = 1 := by
    apply IsFractionRing.injective O K
    rw [map_one, ← coeff_map, hq0, coeff_C_mul, ← ha_def, inv_mul_cancel₀ ha]
  have hp_eq : p = C a * q0.map (algebraMap O K) := by
    rw [hq0, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
  set ρ : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  have hqbar : q0.map ρ ≠ 0 := by
    intro h
    have := congrArg (fun r => r.coeff j0) h
    simp only [coeff_map, hq0j, map_one, coeff_zero] at this
    exact one_ne_zero this
  obtain ⟨t, ht⟩ : ∃ t : k, (q0.map ρ).eval (ρ (μ t)) ≠ 0 := by
    by_contra! H
    apply hqbar
    apply eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := Set.range (ρ.comp μ)) ?_ (Set.infinite_range_of_injective (ρ.comp μ).injective)
    rintro _ ⟨t, rfl⟩
    exact H t
  rw [eval_map, eval₂_hom, IsLocalRing.residue_ne_zero_iff_isUnit] at ht
  obtain ⟨u, hu⟩ := ht
  refine ⟨t, ?_, fun j => ⟨(taylor (μ t) q0).coeff j * ↑u⁻¹, ?_⟩⟩
  · rw [hp_eq, eval_mul, eval_C, eval_map, eval₂_hom, ← hu]
    exact mul_ne_zero ha ((IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero u.ne_zero)))
  · rw [hp_eq, taylor_mul, taylor_C, coeff_C_mul, ← map_taylor, coeff_map, eval_mul, eval_C, eval_map, eval₂_hom, ← hu,
      map_mul]
    have h1 : algebraMap O K (↑u⁻¹ : O) * algebraMap O K (↑u : O) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    linear_combination (algebraMap O K ((taylor (μ t) q0).coeff j) * a) * h1

end ValAlg

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_CoreB_Dim =====
section

/-!
# Core B, O1: the heights on the Jacobian are bounded

* `ringKrullDim_le_of_finiteType`: a finite type algebra over a field has finite Krull dimension.
* `exists_coheight_le_of_isAffineOpen`: on an affine open of a scheme locally of finite type over a field,
  the coheights are bounded.
* `exists_height_le`: a quasi-compact scheme locally of finite type over a field has bounded heights
  (for the specialization order).
* `exists_height_max`: a bound on heights is attained by a least bound `g`.
* `exists_dim_Jac`: `∃ g, (∀ x, height x ≤ g) ∧ ∃ x, g ≤ height x` on `Jac K F`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open CategoryTheory AlgebraicGeometry Order

universe u

lemma ringKrullDim_le_of_finiteType {K B : Type*} [Field K] [CommRing B] (φ : K →+* B)
    (hφ : φ.FiniteType) : ∃ n : ℕ, ringKrullDim B ≤ n := by
  let _ := φ.toAlgebra
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hφ
  refine ⟨n, (ringKrullDim_le_of_surjective f.toRingHom hf).trans ?_⟩
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

lemma exists_height_max {α : Type*} [Preorder α] [Nonempty α] (N : ℕ) (h : ∀ x : α, height x ≤ N) :
    ∃ g : ℕ, (∀ x : α, height x ≤ g) ∧ ∃ x : α, (g : ℕ∞) ≤ height x := by
  let S : Set ℕ := {n | ∃ x : α, (n : ℕ∞) ≤ height x}
  have hbdd : BddAbove S := ⟨N, fun n ⟨x, hx⟩ => by exact_mod_cast hx.trans (h x)⟩
  have h0 : S.Nonempty := ⟨0, Classical.arbitrary α, by simp⟩
  refine ⟨sSup S, fun x => ?_, Nat.sSup_mem h0 hbdd⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, height x = k :=
    ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top N) (h x)) |>.imp fun _ h => h.symm
  rw [hk]
  exact_mod_cast le_csSup hbdd ⟨x, hk.ge⟩

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_JacAlg_Defs =====
section

/-!
# Core B algebra, part 1: the `DegreeData` interface (unit S4-JacAlg, lemma L1)

`A` is an abelian group (in the application `Pic⁰(X̄) = J(F̄_q)`), `π` an additive endomorphism of `A`
(the arithmetic Frobenius) and `deg F` the degree of the endomorphism `F(π_J)` of the Jacobian, for
`F ∈ ℤ[X]`. The fields are (D1)-(D3) of `S4_COREB_ROUTE.md` (reduction F1):
* (D1) `deg` is multiplicative with `deg 1 = 1`;
* (D2) `deg (n • F + G)` is a polynomial in `n ∈ ℤ` of degree `≤ 2g`, and `deg n = n ^ (2g)`;
* (D3) `deg F = 0` iff `Ker F(π)` is infinite, and `deg F = #Ker F(π)` when `p ∤ F(0)`.
Every geometric Core B unit delivers exactly this structure.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial

/-- Degree data on `ℤ[π]` (S4_COREB_ROUTE.md, F1). -/
structure DegreeData {A : Type*} [AddCommGroup A] (π : Module.End ℤ A) (g p : ℕ) where
  /-- `deg F` = degree of the isogeny `F(π)` (`0` if `F(π)` is not an isogeny). -/
  deg : ℤ[X] → ℕ
  deg_one : deg 1 = 1
  deg_mul : ∀ F G : ℤ[X], deg (F * G) = deg F * deg G
  deg_natCast : ∀ n : ℕ, deg (n : ℤ[X]) = n ^ (2 * g)
  deg_poly : ∀ F G : ℤ[X], ∃ P : ℚ[X], P.natDegree ≤ 2 * g ∧
    ∀ n : ℤ, (deg (n • F + G) : ℚ) = P.eval (n : ℚ)
  deg_eq_zero_iff : ∀ F : ℤ[X], deg F = 0 ↔ (LinearMap.ker (aeval π F) : Set A).Infinite
  deg_eq_card_ker : ∀ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 →
    deg F = Nat.card (LinearMap.ker (aeval π F))

namespace DegreeData

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A}

theorem mem_ker_natCast (n : ℕ) (x : A) :
    x ∈ LinearMap.ker (aeval π (n : ℤ[X])) ↔ n • x = 0 := by
  simp [map_natCast]

end DegreeData

end RamanujanPetersson.JacAlg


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

/-- `k-bar`: the algebraic closure of `Fq` inside `Ω`. -/
noncomputable abbrev kbar : IntermediateField Fq Ω := algebraicClosure Fq Ω

section FF

end FF

end Setup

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

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent RamanujanPetersson.JacComplete

section Generic

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]

/-- A ring endomorphism of `K` acting on the coefficients of `K(x)`. -/
noncomputable def ratFr (ρ : K →+* K) : RatFunc K →+* RatFunc K :=
  RatFunc.mapRingHom (Polynomial.mapRingHom ρ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective _ ρ.injective))

/-- A ring automorphism preserving a subring (both ways) restricts to it. -/
def restrEquiv {L S : Type*} [Ring L] [SetLike S L] [SubringClass S L] (s : S) (τ : L ≃+* L)
    (h1 : ∀ z ∈ s, τ z ∈ s) (h2 : ∀ z ∈ s, τ.symm z ∈ s) : s ≃+* s where
  toFun z := ⟨τ z, h1 z z.2⟩
  invFun z := ⟨τ.symm z, h2 z z.2⟩
  left_inv _ := Subtype.ext (τ.symm_apply_apply _)
  right_inv _ := Subtype.ext (τ.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul τ _ _)
  map_add' _ _ := Subtype.ext (map_add τ _ _)

/-- `w ↦ σ⁻¹ w` as a bijection of `HeightOneSpectrum B`. -/
noncomputable def hosEquiv {B : Type*} [CommRing B] [IsDedekindDomain B] (σ : B ≃+* B) :
    HeightOneSpectrum B ≃ HeightOneSpectrum B where
  toFun := pullH σ
  invFun := pullH σ.symm
  left_inv w := by
    apply HeightOneSpectrum.ext
    ext b
    show σ (σ.symm b) ∈ w.asIdeal ↔ b ∈ w.asIdeal
    rw [RingEquiv.apply_symm_apply]
  right_inv w := by
    apply HeightOneSpectrum.ext
    ext b
    show σ.symm (σ b) ∈ w.asIdeal ↔ b ∈ w.asIdeal
    rw [RingEquiv.symm_apply_apply]

end Generic

section Frob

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

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent

section Gen

variable {K K' : Type*} [Field K] [Field K'] [DecidableEq (RatFunc K)] [DecidableEq (RatFunc K')]
variable {L L' : Type*} [Field L] [Field L'] [Algebra K L] [Algebra K[X] L] [Algebra (RatFunc K) L]
  [IsScalarTower K[X] (RatFunc K) L] [IsScalarTower K K[X] L]
  [Algebra K' L'] [Algebra K'[X] L'] [Algebra (RatFunc K') L']
  [IsScalarTower K'[X] (RatFunc K') L'] [IsScalarTower K' K'[X] L']

/-- A field map `ρ : K → K'` acting on the coefficients of rational functions. -/
noncomputable def ratHom (ρ : K →+* K') : RatFunc K →+* RatFunc K' :=
  RatFunc.mapRingHom (Polynomial.mapRingHom ρ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective _ ρ.injective))

variable (ψ : L →+* L') (ρ : K →+* K') (hc : ∀ c, ψ (algebraMap K L c) = algebraMap K' L' (ρ c))
  (hx : ψ (algebraMap K[X] L X) = algebraMap K'[X] L' X)

include hc hx

theorem gen_comp_poly : (algebraMap K'[X] L').comp (mapRingHom ρ) = ψ.comp (algebraMap K[X] L) := by
  have e1 : ∀ c : K, algebraMap K[X] L (C c) = algebraMap K L c :=
    fun c => (IsScalarTower.algebraMap_apply K K[X] L c).symm
  have e2 : ∀ c : K', algebraMap K'[X] L' (C c) = algebraMap K' L' c :=
    fun c => (IsScalarTower.algebraMap_apply K' K'[X] L' c).symm
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, e1, e2, hc]
  · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X]
    exact hx.symm

end Gen

/-- Coefficients of a polynomial over a directed union lie in one member. -/
theorem exists_coeff_mem {R : Type*} [Semiring R] (A : ℕ → Set R) (hA : Monotone A)
    (h0 : ∀ j, (0 : R) ∈ A j) (hcov : ∀ r, ∃ j, r ∈ A j) (p : R[X]) : ∃ j, ∀ n, p.coeff n ∈ A j := by
  choose f hf using hcov
  refine ⟨p.support.sup fun n => f (p.coeff n), fun n => ?_⟩
  by_cases hn : n ∈ p.support
  · exact hA (Finset.le_sup (f := fun n => f (p.coeff n)) hn) (hf _)
  · rw [Polynomial.notMem_support_iff.mp hn]; exact h0 _

section Lev

end Lev

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrD =====
section

/-!
# S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count

* generic: `deg_eq_one_of_const` (a place all of whose residues are constants has degree `1`),
  `exists_const_of_isAlgClosed` (over an algebraically closed field every residue is a constant);
* generic (constant field extensions): `exists_sum_fin/inf` (`A' = Σ L · A`), `const_of_base_fin/inf`;
* `degOne`: every place of `F-bar` contracts to a degree-1 place at all large levels;
* `sepB`, `contB_ne_mono`: places of `F-bar` are separated by their contractions;
* `uniqB`, `fibreB`, `exists_fibreB_singleton`: over a degree-1 level place there is exactly one place of `F-bar`;
* **`card_fibreB`**: `#{P | contB j P = Q} = deg Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent

section GenDeg

variable {L : Type*} [Field L] {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra L A]

theorem exists_not_mem_of_ne {w1 w2 : HeightOneSpectrum A} (h : w1 ≠ w2) :
    ∃ z ∈ w1.asIdeal, z ∉ w2.asIdeal := by
  by_contra hc
  push_neg at hc
  exact h (HeightOneSpectrum.ext (w1.isMaximal.eq_of_le w2.isPrime.ne_top hc))

end GenDeg

section Gen

end Gen

section DegOne

end DegOne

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

/-- The numerical kernel of a `g`-linear form: the classes `u` with `I (w₁, …, u, …, w_g) = 0` in every slot. -/
def numKer (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ) : AddSubgroup M where
  carrier := {u | ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i u) = 0}
  zero_mem' := fun w i => I.map_update_zero w i
  add_mem' {u v} hu hv w i := by
    have hu' : ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i u) = 0 := hu
    have hv' : ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i v) = 0 := hv
    rw [I.map_update_add, hu' w i, hv' w i, add_zero]
  neg_mem' {u} hu w i := by
    have hu' : ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i u) = 0 := hu
    rw [I.map_update_neg, hu' w i, neg_zero]

/-- A `g`-linear form over `ℤ` from a function that is additive in each slot (for example `IntersectB.iform`). -/
def formOfAdd (f : (Fin g → M) → ℤ)
    (hf : ∀ (w : Fin g → M) (i : Fin g) (x y : M),
      f (Function.update w i (x + y)) = f (Function.update w i x) + f (Function.update w i y)) :
    MultilinearMap ℤ (fun _ : Fin g => M) ℤ :=
  MultilinearMap.mk' f hf (fun w i k x =>
    map_zsmul (AddMonoidHom.mk' (fun y => f (Function.update w i y)) (hf w i)) k x)

variable (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ)

/-- Milne 10.12, the algebraic core: `n ↦ ((n² x + n y + z)^g)` is a polynomial of degree `≤ 2g`. -/
theorem exists_poly (x y z : M) : ∃ P : ℤ[X], P.natDegree ≤ 2 * g ∧
    ∀ n : ℤ, I (fun _ => n ^ 2 • x + n • y + z) = P.eval n := by
  let v : Fin 3 → M := ![z, y, x]
  refine ⟨∑ r : Fin g → Fin 3, C (I (fun i => v (r i))) * X ^ (∑ i, (r i : ℕ)), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun r _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
    calc ∑ i, (r i : ℕ) ≤ ∑ _i : Fin g, 2 :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (r i).isLt
      _ = 2 * g := by simp [mul_comm]
  · intro n
    have hv : (fun _ : Fin g => n ^ 2 • x + n • y + z) =
        fun _ => ∑ j : Fin 3, n ^ (j : ℕ) • v j := by
      funext _
      simp [v, Fin.sum_univ_succ]
      abel
    rw [hv, I.map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [I.map_smul_univ (fun i => n ^ (r i : ℕ)) (fun i => v (r i))]
    simp [Finset.prod_pow_eq_pow_sum, mul_comm]

variable {R : Type*} [Ring R]

/-- `deg 1 = 1` from the projection formula. -/
theorem deg_one_of_proj (c : R → M) (deg : R → ℕ) (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ a, I (fun _ => c a) = deg a * I (fun _ => c 1)) : deg 1 = 1 := by
  have h := hproj 1
  have h1 : ((deg 1 : ℕ) : ℤ) = 1 := by
    have := mul_right_cancel₀ hD (h.symm.trans (one_mul _).symm)
    exact this
  exact_mod_cast h1

end RamanujanPetersson.DegPoly


end

-- ===== S4.Def_RP_JacDivisors_H =====
section

/-!
# S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
* `finite_coheight_one_not_mem_basicOpen`: on an affine open `U`, a nonzero section `a` vanishes at only
  finitely many codimension-one points.
* `div f : AlgebraicCycle X ℤ`: the principal divisor `z ↦ ord_z f` (locally finite support).
* `div_mul`, `div_one`, `div_inv`, `div_isWeil`, `div_germ_nonneg`.
* `weilDivisors X`, `principalDivisors X`, `LinEquiv` (linear equivalence, an equivalence relation).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- A nonzero section on an affine open vanishes at finitely many codimension-one points. -/
lemma finite_coheight_one_not_mem_basicOpen {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (a : Γ(X, U)) (ha : a ≠ 0) :
    {z : X | z ∈ U ∧ coheight z = 1 ∧ z ∉ X.basicOpen a}.Finite := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hS : {y : Spec Γ(X, U) | y.asIdeal ∈ (Ideal.span {a}).minimalPrimes}.Finite :=
    (Ideal.span {a}).finite_minimalPrimes_of_isNoetherianRing.preimage
      (fun y _ y' _ h => PrimeSpectrum.ext h)
  refine (hS.image hU.fromSpec).subset ?_
  rintro z ⟨hzU, hz1, hza⟩
  have hzU' : z ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hzU
  obtain ⟨y, rfl⟩ := hzU'
  refine ⟨y, ?_, rfl⟩
  have hy1 : y.asIdeal.height = 1 := by
    rw [idealHeight_eq_coheight, ← coheight_eq_of_isOpenImmersion hU.fromSpec]
    exact hz1
  have hay : a ∈ y.asIdeal := by
    have h : y ∉ hU.fromSpec ⁻¹ᵁ X.basicOpen a := hza
    rw [hU.fromSpec_preimage_basicOpen] at h
    by_contra hn
    exact h hn
  have : y.asIdeal.IsPrime := y.isPrime
  have : y.asIdeal.FiniteHeight :=
    Ideal.finiteHeight_iff_lt.mpr (Or.inr (lt_of_eq_of_lt hy1 ENat.one_lt_top))
  refine Ideal.mem_minimalPrimes_of_height_le ((Ideal.span_singleton_le_iff_mem _).mpr hay) ?_
  rw [hy1]
  exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero ha)

/-- A section has order zero wherever it is a unit. -/
lemma ord_germ_eq_zero {U : X.Opens} [Nonempty U] (a : Γ(X, U)) {z : X}
    (hz : z ∈ X.basicOpen a) : Scheme.ord (X.germToFunctionField U a) z = 0 := by
  have : Nonempty (X.basicOpen a) := ⟨⟨z, hz⟩⟩
  have : Nonempty (X.toRingedSpace.basicOpen a) := ⟨⟨z, hz⟩⟩
  have h := Scheme.ord_of_isUnit (X.toRingedSpace.isUnit_res_basicOpen a) hz
  convert h using 2
  exact (X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le a)) _ _ a).symm

lemma ord_one (z : X) : Scheme.ord (1 : X.functionField) z = 0 := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have h := Scheme.ord_of_isUnit (U := ⊤) (f := 1) isUnit_one (x := z) trivial
  rwa [map_one] at h

variable (X) in
/-- Weil divisors: cycles supported on codimension-one points. -/
def weilDivisors : AddSubgroup (AlgebraicCycle X ℤ) where
  carrier := {D | ∀ z, D z ≠ 0 → coheight z = 1}
  zero_mem' z h := (h rfl).elim
  add_mem' {D E} hD hE z h := by
    by_contra hz
    exact h (by simp [Function.locallyFinsuppWithin.coe_add, not_not.mp (mt (hD z) hz),
      not_not.mp (mt (hE z) hz)])
  neg_mem' {D} hD z h := hD z (by simp at h; exact h)

end RamanujanPetersson.JacDivisors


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

lemma ord_algebraMap_stalk {z : X} (hz : coheight z = 1) {b : X.presheaf.stalk z} (hb : b ≠ 0)
    {n : ℕ} (hn : Ring.ord (X.presheaf.stalk z) b = n) :
    Scheme.ord (algebraMap (X.presheaf.stalk z) X.functionField b) z = n := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  have hK : algebraMap (X.presheaf.stalk z) X.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb
  rw [Scheme.ord_eq_iff hz hK]
  change Ring.ordFrac (X.presheaf.stalk z) (algebraMap _ X.functionField b) = _
  rw [Ring.ordFrac_eq_ord _ hb]
  exact Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero hb) hn

lemma germ_ne_zero {U : X.Opens} {z : X} (hz : z ∈ U) {r : Γ(X, U)} (hr : r ≠ 0) :
    X.presheaf.germ U z hz r ≠ 0 := by
  intro h
  exact hr (germ_injective_of_isIntegral X z hz (h.trans (map_zero _).symm))

end

lemma fromSpec_mem_basicOpen_iff {U : X.Opens} (hU : IsAffineOpen U) (r : Γ(X, U))
    (y : Spec Γ(X, U)) : hU.fromSpec y ∈ X.basicOpen r ↔ r ∉ y.asIdeal := by
  change y ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen r ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  rfl

lemma coheight_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (y : Spec Γ(X, U)) :
    coheight (hU.fromSpec y) = y.asIdeal.height := by
  rw [idealHeight_eq_coheight, ← coheight_eq_of_isOpenImmersion hU.fromSpec]

lemma fromSpec_specializes_iff {U : X.Opens} (hU : IsAffineOpen U) (y y' : Spec Γ(X, U)) :
    hU.fromSpec y ⤳ hU.fromSpec y' ↔ y.asIdeal ≤ y'.asIdeal := by
  rw [hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff]
  exact (PrimeSpectrum.le_iff_specializes y y').symm

lemma fromSpec_mem {U : X.Opens} (hU : IsAffineOpen U) (y : Spec Γ(X, U)) :
    hU.fromSpec y ∈ U := by
  show hU.fromSpec y ∈ (U : Set X)
  rw [← hU.range_fromSpec]; exact ⟨y, rfl⟩

lemma exists_fromSpec_eq {U : X.Opens} (hU : IsAffineOpen U) {z : X} (hz : z ∈ U) :
    ∃ y : Spec Γ(X, U), hU.fromSpec y = z := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec] at hz; exact hz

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

/-- A cycle vanishing at every generalization of `x` vanishes on an open neighbourhood of `x`. -/
lemma exists_isOpen_eq_zero_of_specializes (E : AlgebraicCycle X ℤ) (x : X)
    (hE : ∀ w, w ⤳ x → E w = 0) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ w ∈ V, E w = 0 := by
  obtain ⟨t, ht, hfin⟩ := E.supportLocallyFiniteWithinDomain' x (Set.mem_univ x)
  refine ⟨interior t \ ⋃ w ∈ t ∩ Function.support E, closure {w},
    isOpen_interior.sdiff (hfin.isClosed_biUnion fun _ _ => isClosed_closure),
    ⟨mem_interior_iff_mem_nhds.mpr ht, ?_⟩, ?_⟩
  · simp only [Set.mem_iUnion, not_exists]
    intro w hw hxw
    exact (Function.mem_support.mp hw.2) (hE w (specializes_iff_mem_closure.mpr hxw))
  · rintro w ⟨hwt, hw⟩
    by_contra h
    exact hw (Set.mem_biUnion (⟨interior_subset hwt, Function.mem_support.mpr h⟩ :
      w ∈ t ∩ Function.support E) (subset_closure rfl))

section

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

/-- A dominant morphism of irreducible schemes sends the generic point to the generic point. -/
theorem map_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec Y)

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

lemma fromSpecStalkOfMem_specializes (f : X.PartialMap Y) {x y : X} (h : x ⤳ y) (hx : x ∈ f.domain)
    (hy : y ∈ f.domain) :
    Spec.map (X.presheaf.stalkSpecializes h) ≫ f.fromSpecStalkOfMem hy = f.fromSpecStalkOfMem hx := by
  have e : Spec.map (X.presheaf.stalkSpecializes h) ≫ f.domain.fromSpecStalkOfMem y hy =
      f.domain.fromSpecStalkOfMem x hx := by
    rw [← cancel_mono f.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  rw [Scheme.PartialMap.fromSpecStalkOfMem, Scheme.PartialMap.fromSpecStalkOfMem, ← Category.assoc, e]

end

section
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- A codimension-one point with factorial stalk has a discrete valuation ring as stalk. -/
theorem isDiscreteValuationRing_stalk {z : X} (hz : coheight z = 1)
    [UniqueFactorizationMonoid (X.presheaf.stalk z)] :
    IsDiscreteValuationRing (X.presheaf.stalk z) := by
  have hdim : ringKrullDim (X.presheaf.stalk z) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hz]; rfl
  have hnf : ¬ IsField (X.presheaf.stalk z) := fun h => by
    have := ringKrullDim_eq_zero_of_isField h
    rw [hdim] at this
    exact absurd this (by decide)
  have hm : (maximalIdeal (X.presheaf.stalk z)).height = 1 := by
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := X.presheaf.stalk z)
    rw [hdim] at h
    exact_mod_cast h
  exact ((IsDiscreteValuationRing.TFAE (X.presheaf.stalk z) hnf).out 0 4).mpr
    (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hm)

end

section
variable {X Y S : Scheme.{u}}

/-- The generic point is in the domain. -/
lemma genericPoint_mem_domain [IrreducibleSpace X] (f : X.PartialMap Y) :
    genericPoint X ∈ f.toRationalMap.domain :=
  f.le_domain_toRationalMap ((genericPoint_spec X).specializes trivial |>.mem_open f.domain.2
    f.dense_domain.nonempty.choose_spec)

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

/-- O-a: a morphism from an affine scheme whose image lies in an affine open factors through it. -/
lemma exists_specMap_of_range {Y : Scheme.{u}} {W : Y.Opens} (hW : IsAffineOpen W) {R : CommRingCat.{u}}
    (t : Spec R ⟶ Y) (ht : Set.range t ⊆ (W : Set Y)) :
    ∃ θ : Γ(Y, W) ⟶ R, t = Spec.map θ ≫ hW.fromSpec := by
  refine ⟨Spec.preimage (IsOpenImmersion.lift hW.fromSpec t (by rw [hW.range_fromSpec]; exact ht)), ?_⟩
  rw [Spec.map_preimage, IsOpenImmersion.lift_fac]

lemma specMap_comp_fromSpec_inj {Y : Scheme.{u}} {W : Y.Opens} (hW : IsAffineOpen W) {R : CommRingCat.{u}}
    {θ₁ θ₂ : Γ(Y, W) ⟶ R} (h : Spec.map θ₁ ≫ hW.fromSpec = Spec.map θ₂ ≫ hW.fromSpec) : θ₁ = θ₂ :=
  Spec.map_injective ((cancel_mono hW.fromSpec).mp h)

/-- O-b: cancellation of `Spec K ⟶ Spec R` (for `R ⟶ K` injective) against maps into an affine scheme. -/
lemma specMap_cancel {A R K : CommRingCat.{u}} (ι : R ⟶ K) (hι : Function.Injective ι)
    {g₁ g₂ : Spec R ⟶ Spec A} (h : Spec.map ι ≫ g₁ = Spec.map ι ≫ g₂) : g₁ = g₂ := by
  obtain ⟨a₁, rfl⟩ : ∃ a, Spec.map a = g₁ := ⟨_, Spec.map_preimage g₁⟩
  obtain ⟨a₂, rfl⟩ : ∃ a, Spec.map a = g₂ := ⟨_, Spec.map_preimage g₂⟩
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h
  congr 1
  ext a
  apply hι
  have := ConcreteCategory.congr_hom h a
  simpa only [CommRingCat.comp_apply] using this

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
variable {X : Scheme.{u}} [IsIntegral X]

/-- The algebra map of a stalk factors through any generization. -/
lemma algebraMap_stalkSpecializes {z y : X} (h : z ⤳ y) (a : X.presheaf.stalk y) :
    algebraMap _ X.functionField ((X.presheaf.stalkSpecializes h).hom a) =
      algebraMap _ X.functionField a :=
  congrArg (fun g => g.hom a) (TopCat.Presheaf.stalkSpecializes_comp X.presheaf
    ((genericPoint_spec X).specializes trivial : genericPoint X ⤳ z) h)

end

section
variable {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y] (f : C ⟶ Y)

/-- `ξ = f (η_C)` specializes to every `f x`. -/
lemma xi_specializes (x : C) : f (genericPoint C) ⤳ f x :=
  f.base.hom.map_specializes ((genericPoint_spec C).specializes trivial)

open Classical in
/-- Pull-back to `K(C)` of the rational functions that are regular at `ξ = f (η_C)` (junk `0` otherwise). -/
noncomputable def fpull (g : Y.functionField) : C.functionField :=
  if h : ∃ u : Y.presheaf.stalk (f (genericPoint C)), algebraMap _ Y.functionField u = g
  then (f.stalkMap (genericPoint C)).hom h.choose else 0

end

section
variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

/-- The support of `D` avoids `ξ = f (η_C)`. -/
def Avoid (D : AlgebraicCycle Y ℤ) : Prop :=
  ∃ V : Set Y, IsOpen V ∧ f (genericPoint C) ∈ V ∧ ∀ w ∈ V, D w = 0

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

/-- On the generic stalk, `algebraMap` to the function field is the identity. -/
lemma algebraMap_generic (v : X.presheaf.stalk (genericPoint X)) :
    @algebraMap (X.presheaf.stalk (genericPoint X)) X.functionField _ _
      (stalkFunctionFieldAlgebra X (genericPoint X)) v = v := by
  have h : (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial :
      genericPoint X ⤳ genericPoint X)) = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
  exact (congrArg (fun t => t.hom v) h).trans rfl

variable (ℓ : C ⟶ P)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A germ at `ℓ (η_C)` with nonzero pull-back is a unit. -/
lemma isUnit_of_stalkMap_ne_zero {v : P.presheaf.stalk (ℓ (genericPoint C))}
    (hv : (ℓ.stalkMap (genericPoint C)).hom v ≠ 0) : IsUnit v := by
  have h : IsUnit ((ℓ.stalkMap (genericPoint C)).hom v : C.functionField) := isUnit_iff_ne_zero.mpr hv
  exact isUnit_of_map_unit (ℓ.stalkMap (genericPoint C)).hom v h

end Gen

section Av

end Av

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_SmDed =====
section

/-!
# S4-ThetaCube, file SmDed (D-B0, part 1): a Dedekind domain of finite type over an algebraically closed field is smooth

Let `B` be a Dedekind domain (not a field) of finite type over an algebraically closed field `K`.
* `exists_unif`: at a nonzero prime `q`, some `x : B` generates the maximal ideal of `B_q`.
* `aeval_injective`: such an `x` is transcendental over `K`.
* `isSmoothAt_of_isMaximal`: `K[X] → B`, `X ↦ x`, is flat (torsion free over a PID), finitely presented and
  unramified at `q` (Mathlib `isUnramifiedAt_iff_map_eq`), hence etale at `q`
  (Mathlib `IsEtaleAt.of_isUnramifiedAt_of_flat`); so `B` is smooth over `K` at `q`.
* `smooth_of_dedekind`: `Algebra.Smooth K B` (the smooth locus is open and contains every closed point).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RamanujanPetersson.ThetaCube

open Polynomial IsLocalRing

section SmoothDedekind

variable {K : Type*} [Field K] [IsAlgClosed K] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra K B]
  [Algebra.FiniteType K B]

/-- A uniformizer at a nonzero prime of a Dedekind domain can be chosen in `B`. -/
theorem exists_unif (q : Ideal B) [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ x : B, maximalIdeal (Localization.AtPrime q) = Ideal.span {algebraMap B _ x} := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq (Localization.AtPrime q)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime q)
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective q.primeCompl ϖ
  refine ⟨x, ?_⟩
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hϖ, ← hxs,
    ← IsLocalization.mk'_spec (Localization.AtPrime q) x s,
    Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ s)]

theorem mem_of_unif (q : Ideal B) [q.IsPrime] {x : B}
    (hx : maximalIdeal (Localization.AtPrime q) = Ideal.span {algebraMap B _ x}) : x ∈ q := by
  have h : algebraMap B (Localization.AtPrime q) x ∈ maximalIdeal (Localization.AtPrime q) := by
    rw [hx]
    exact Ideal.subset_span rfl
  rw [← Localization.AtPrime.under_maximalIdeal (I := q)]
  exact h

theorem ne_zero_of_unif (q : Ideal B) [q.IsPrime] (hq : q ≠ ⊥) {x : B}
    (hx : maximalIdeal (Localization.AtPrime q) = Ideal.span {algebraMap B _ x}) : x ≠ 0 := by
  rintro rfl
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq (Localization.AtPrime q)
  exact IsDiscreteValuationRing.not_a_field _ (by rw [hx, map_zero, Ideal.span_singleton_eq_bot.mpr rfl])

omit [IsDedekindDomain B] [Algebra.FiniteType K B] in
/-- A nonzero element of a proper prime is transcendental over the algebraically closed field `K`. -/
theorem aeval_injective [IsDomain B] (q : Ideal B) [q.IsPrime] {x : B} (hxq : x ∈ q) (hx0 : x ≠ 0) :
    Function.Injective (aeval x : K[X] →ₐ[K] B) := by
  by_contra h
  have halg : IsAlgebraic K x := by
    by_contra h'
    exact h (transcendental_iff_injective.mp h')
  obtain ⟨c, hc⟩ := RingHom.mem_range.mp (minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible halg.isIntegral)))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [← hc, map_zero])
  apply Ideal.IsPrime.ne_top ‹q.IsPrime›
  apply Ideal.eq_top_of_isUnit_mem q hxq
  rw [← hc]
  exact (IsUnit.mk0 c hc0).map (algebraMap K B)

omit [IsDedekindDomain B] in
/-- Nullstellensatz: every element is congruent to a constant modulo a maximal ideal. -/
theorem exists_sub_mem (q : Ideal B) [q.IsMaximal] (b : B) : ∃ c : K, b - algebraMap K B c ∈ q := by
  letI := Ideal.Quotient.field q
  have : Module.Finite K (B ⧸ q) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ q)
  obtain ⟨c, hc⟩ :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := B ⧸ q)).2 (Ideal.Quotient.mk q b)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hc, Ideal.Quotient.mk_algebraMap, sub_self]

/-- A field extension whose algebra map is surjective is separable. -/
theorem isSeparable_of_surjective {F E : Type*} [Field F] [Field E] [Algebra F E]
    (h : Function.Surjective (algebraMap F E)) : Algebra.IsSeparable F E :=
  ⟨fun y => by
    obtain ⟨a, rfl⟩ := h y
    exact isSeparable_algebraMap a⟩

end SmoothDedekind

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_IntersectA_Top =====
section

/-!
# S4-IntersectA, file Top: general position by a dimension count (topology only)

`X` a Noetherian scheme (points ordered by specialization, `x ≤ y ↔ y ⤳ x`, so `Order.height x` is the
dimension of `closure {x}`). If `height x ≤ g` everywhere and, for each `i < g`, the closed sets `H i a`
(`a : α`) can be chosen to avoid any finite set of points, then some choice makes `⋂ i < g, H i (a i)`
a finite set of closed points. This is the dimension half of L31 (S4_COREB_ROUTE.md section 3).
-/

set_option autoImplicit false

universe u

open Topology TopologicalSpace AlgebraicGeometry

namespace RamanujanPetersson.IntersectA

variable {X : Scheme.{u}} [NoetherianSpace X]

/-- A closed set is a finite union of closures of its own points (its generic points of components). -/
theorem exists_finset_closure (F : Set X) (hF : IsClosed F) :
    ∃ S : Finset X, (∀ η ∈ S, η ∈ F) ∧ F = ⋃ η ∈ S, closure {η} := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, by simp, by rw [Set.eq_empty_of_isEmpty F]; simp⟩
  obtain ⟨T, hTf, hTc, hTi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hF
  choose! gp hgp using fun t (ht : t ∈ T) => QuasiSober.sober (hTi t ht) (hTc t ht)
  refine ⟨(hTf.image gp).toFinset, ?_, ?_⟩
  · intro η hη
    rw [Set.Finite.mem_toFinset] at hη
    obtain ⟨t, ht, rfl⟩ := hη
    exact ⟨t, ht, (hgp t ht).mem⟩
  · ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨gp t, ⟨t, ht, rfl⟩, by rw [(hgp t ht).def]; exact hx⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
      exact ⟨t, ht, by rwa [(hgp t ht).def] at hx⟩

omit [NoetherianSpace X] in
/-- A point of height `0` is closed. -/
theorem isClosed_singleton_of_height_eq_zero (x : X) (hx : Order.height x = 0) :
    IsClosed ({x} : Set X) := by
  rw [Order.height_eq_zero] at hx
  refine isClosed_of_closure_subset fun y hy => ?_
  have h1 : x ⤳ y := specializes_iff_mem_closure.mpr hy
  have h2 : y ⤳ x := hx (show y ≤ x from h1)
  exact Set.mem_singleton_iff.mpr (h1.antisymm h2).eq.symm

end RamanujanPetersson.IntersectA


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

/-- Right translation by the `k`-point `a`. -/
noncomputable def transl (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) : A ⟶ A :=
  𝟙 A * (toUnit A ≫ a)

end Group

section Points

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

variable (k) in
/-- The unique point of `Spec k`. -/
noncomputable def pt0 : Spec (.of k) := IsLocalRing.closedPoint k

variable [IsAlgClosed k] [LocallyOfFiniteType A.hom]

/-- `k`-points are the closed points. -/
noncomputable def ptEquiv : (𝟙_ (Over (Spec (.of k))) ⟶ A) ≃ closedPoints A.left :=
  (Equiv.mk (fun c ↦ ⟨c.left, Over.w c⟩) (fun p ↦ Over.homMk p.1 p.2) (fun _ ↦ rfl)
    (fun _ ↦ rfl)).trans (pointEquivClosedPoint A.hom)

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

/-- Finitely many nonempty opens of an irreducible space meet. -/
theorem nonempty_biInter_finset {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] {I : Type*}
    (S : Finset I) (U : I → Set X) (ho : ∀ i ∈ S, IsOpen (U i)) (hn : ∀ i ∈ S, (U i).Nonempty) :
    (⋂ i ∈ S, U i).Nonempty := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at ho hn
    rw [Finset.set_biInter_insert]
    exact nonempty_preirreducible_inter ho.1 (isOpen_biInter_finset ho.2) hn.1 (ih ho.2 hn.2)

section Left

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- Left translation by the `k`-point `w`. -/
noncomputable def ltransl (w : 𝟙_ (Over (Spec (.of k))) ⟶ A) : A ⟶ A :=
  (toUnit A ≫ w) * 𝟙 A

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

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

/-- `Pw A n = A^n` as an iterated tensor power. -/
noncomputable def Pw : ℕ → Over (Spec (.of k))
  | 0 => 𝟙_ _
  | n + 1 => Pw n ⊗ A

end Pow

section Family

end Family

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA_GI =====
section

/-!
# S4-IntersectA, file GI: integral varieties over an algebraically closed field are geometrically integral

`geometricallyIntegral_of_isAlgClosed`: `X` integral and locally of finite type over `Spec k`, `k`
algebraically closed. Over a field `K ⊇ k`, the base change is covered by the opens
`Spec (B ⊗[k] K)` (charts `Spec B` of `X`), domains by `isDomain_tensor`; these opens are irreducible
and pairwise meet (the projection is surjective and `X` is irreducible), so the base change is integral.
-/

set_option autoImplicit false

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace RamanujanPetersson.IntersectA

theorem irreducibleSpace_of_cover {Y : Type*} [TopologicalSpace Y] [Nonempty Y] {ι : Type*}
    (V : ι → Set Y) (hVo : ∀ i, IsOpen (V i)) (hV : ∀ i, IsPreirreducible (V i))
    (hcov : ∀ y, ∃ i, y ∈ V i) (hmeet : ∀ i j, (V i ∩ V j).Nonempty) : IrreducibleSpace Y := by
  refine { isPreirreducible_univ := ?_, toNonempty := ‹_› }
  rintro u v hu hv ⟨x, -, hx⟩ ⟨y, -, hy⟩
  obtain ⟨i, hxi⟩ := hcov x
  obtain ⟨j, hyj⟩ := hcov y
  obtain ⟨z, hzi, hzu, hzj⟩ := hV i u (V j) hu (hVo j) ⟨x, hxi, hx⟩ (hmeet i j)
  obtain ⟨w, -, ⟨hwu, -⟩, hwv⟩ :=
    hV j (u ∩ V i) v (hu.inter (hVo i)) hv ⟨z, hzj, hzu, hzi⟩ ⟨y, hyj, hy⟩
  exact ⟨w, trivial, hwu, hwv⟩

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

theorem noetherianSpace_left [IsProper A.hom] : NoetherianSpace A.left := by
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : IsNoetherian A.left := by constructor
  infer_instance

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

theorem exists_free_away {R S : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] :
    ∃ r : R, r ≠ 0 ∧ Module.Free (Localization.Away r) (Localization.Away r ⊗[R] S) := by
  haveI : Module.FinitePresentation R S := Module.finitePresentation_of_finite R S
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (nonZeroDivisors R) (LocalizedModule.mkLinearMap (nonZeroDivisors R) S) (FractionRing R)
  refine ⟨r, nonZeroDivisors.ne_zero hr, ?_⟩
  exact Module.Free.of_equiv (IsLocalizedModule.isBaseChange (Submonoid.powers r)
    (Localization.Away r) (LocalizedModule.mkLinearMap (Submonoid.powers r) S)).equiv.symm

/-- A nonempty open `j : T ⟶ Y` over which `p` is finite flat of constant rank `n`. -/
def GoodNbhd {Z Y : Scheme.{u}} (p : Z ⟶ Y) : Prop :=
  ∃ (T W : Scheme.{u}) (j : T ⟶ Y) (i : W ⟶ Z) (q : W ⟶ T), IsOpenImmersion j ∧ Nonempty T ∧
    IsPullback i q p j ∧ Flat q ∧ IsFinite q ∧ ∃ n : ℕ, ∀ t, q.finrank t = n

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

variable {k : Type u} [Field k]

theorem surjective_left_of_comp_eq_id {X Y : Over (Spec (.of k))} (ψ : X ⟶ Y) (ψ' : Y ⟶ X)
    (h : ψ' ≫ ψ = 𝟙 Y) : Function.Surjective ψ.left := by
  intro y
  refine ⟨ψ'.left y, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h]
  rfl

end Lift

section Reparam

end Reparam

end RamanujanPetersson.IntersectB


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

/-- The `k`-algebra structure on the sections of `A` over an affine open. -/
noncomputable def algV (V : A.left.affineOpens) : CommRingCat.of k ⟶ Γ(A.left, V) :=
  Spec.preimage (V.2.fromSpec ≫ A.hom)

/-- (c) Pulling back along an isomorphism preserves products of ideal sheaves. -/
theorem comap_mul_of_isIso {X Y : Scheme.{u}} (I I' : Y.IdealSheafData) (f : X ⟶ Y) [IsIso f] :
    (I * I').comap f = I.comap f * I'.comap f := by
  ext U : 2
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  let e := (f.appIso U).commRingCatIsoToRingEquiv
  have h (K : Ideal Γ(Y, f ''ᵁ U)) : K.comap (f.appIso U).inv.hom = K.map e := by
    rw [← Ideal.comap_symm]; rfl
  rw [h, h, h, Ideal.map_mul]

end Aff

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

theorem mem_of_isUnit_mul_mem {X : Ideal R} {s x : R} (hs : IsUnit (Ideal.Quotient.mk X s))
    (h : s * x ∈ X) : x ∈ X := by
  obtain ⟨t, ht⟩ := hs.exists_left_inv
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  calc Ideal.Quotient.mk X x
      = (Ideal.Quotient.mk X t * Ideal.Quotient.mk X s) * Ideal.Quotient.mk X x := by
        rw [ht, one_mul]
    _ = Ideal.Quotient.mk X t * Ideal.Quotient.mk X (s * x) := by rw [map_mul, mul_assoc]
    _ = 0 := by rw [h, mul_zero]

theorem isUnit_mk_of_le {X Y : Ideal R} (hXY : X ≤ Y) {s : R}
    (hs : IsUnit (Ideal.Quotient.mk X s)) : IsUnit (Ideal.Quotient.mk Y s) := by
  have := hs.map (Ideal.Quotient.factor hXY)
  simpa using this

theorem exists_mul_of_mem_mul {I I' : Ideal R} {u s : R}
    (hsu : ∀ y ∈ I', s * y ∈ Ideal.span {u}) {y : R} (hy : y ∈ I * I') :
    ∃ i ∈ I, s * y = u * i := by
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) ?_
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hsu b hb)
    exact ⟨a * c, I.mul_mem_right c ha, by linear_combination (-a) * hc⟩
  · rintro y₁ y₂ ⟨i₁, hi₁, e₁⟩ ⟨i₂, hi₂, e₂⟩
    exact ⟨i₁ + i₂, I.add_mem hi₁ hi₂, by rw [mul_add, e₁, e₂, mul_add]⟩

end Alg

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

/-- `I'` is principal near `m`: some `v ∈ I'` and `t ∉ m` with `t • I' ⊆ (v)`. -/
def LocPrinAt (I' m : Ideal R) : Prop :=
  ∃ v ∈ I', ∃ t ∉ m, ∀ y ∈ I', t * y ∈ span ({v} : Set R)

theorem mem_mul_of_mul_mem {m I' : Ideal R} (hm : m.IsMaximal) {t u : R} (ht : t ∉ m)
    (hu : u ∈ I') (h : t * u ∈ m * I') : u ∈ m * I' := by
  obtain ⟨y, i, hi, e⟩ := hm.exists_inv ht
  have : u = y * (t * u) + i * u := by
    calc u = (y * t + i) * u := by rw [e, one_mul]
      _ = y * (t * u) + i * u := by ring
  rw [this]
  exact add_mem (mul_mem_left _ _ h) (mul_mem_mul hi hu)

theorem isUnit_mk_of_forall {X : Ideal R} {s : R}
    (h : ∀ m : Ideal R, m.IsMaximal → X ≤ m → s ∉ m) : IsUnit (Ideal.Quotient.mk X s) := by
  by_contra hs
  obtain ⟨M, hM, hsM⟩ :=
    exists_max_ideal_of_mem_nonunits (show Ideal.Quotient.mk X s ∈ nonunits _ from hs)
  refine h (M.comap (Ideal.Quotient.mk X))
    (comap_isMaximal_of_surjective _ Quotient.mk_surjective) (fun x hx => ?_) hsM
  rw [mem_comap, Quotient.eq_zero_iff_mem.2 hx]; exact M.zero_mem

theorem finite_maximal_of_finite (k : Type*) [Field k] [Algebra k R] (X : Ideal R)
    [Module.Finite k (R ⧸ X)] : {m : Ideal R | m.IsMaximal ∧ X ≤ m}.Finite := by
  have : IsArtinianRing (R ⧸ X) := IsArtinianRing.of_finite k (R ⧸ X)
  refine ((IsArtinianRing.setOfPred_isMaximal_finite (R := R ⧸ X)).image
    (Ideal.comap (Ideal.Quotient.mk X))).subset ?_
  rintro m ⟨hm, hXm⟩
  have := hm
  exact ⟨m.map (Ideal.Quotient.mk X), IsMaximal.map_of_surjective_of_ker_le Quotient.mk_surjective
    (by rw [mk_ker]; exact hXm), comap_map_mk hXm⟩

/-- O4 (algebra): the weak non-zero-divisor condition from associated primes. -/
theorem weak_nzd [IsNoetherianRing R] (J : Ideal R) (u s : R)
    (H : ∀ p ∈ associatedPrimes R (R ⧸ J), u ∈ p → s ∈ p) :
    ∀ x, u * x ∈ J → ∃ n : ℕ, s ^ n * x ∈ J := by
  intro x hux
  have hsm : ∀ r y : R, r • Ideal.Quotient.mk J y = Ideal.Quotient.mk J (r * y) := fun _ _ => rfl
  let N : Submodule R (R ⧸ J) := Submodule.span R {Ideal.Quotient.mk J x}
  have : Module.Finite R N := Module.Finite.iff_fg.2 (Submodule.fg_span_singleton _)
  have hu : u ∈ Module.annihilator R N := by
    rw [Module.mem_annihilator]
    rintro ⟨n, hn⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hn
    apply Subtype.ext
    change u • a • Ideal.Quotient.mk J x = 0
    rw [smul_comm, hsm u x, Quotient.eq_zero_iff_mem.2 hux, smul_zero]
  have hsrad : s ∈ (Module.annihilator R N).radical := by
    rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
    intro p hp
    have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R N hp
    exact H p (associatedPrimes.subset_of_injective (f := N.subtype) N.injective_subtype hass)
      (hp.1.2 hu)
  obtain ⟨n, hn⟩ := hsrad
  have := congrArg Subtype.val
    (Module.mem_annihilator.1 hn ⟨_, Submodule.mem_span_singleton_self (Ideal.Quotient.mk J x)⟩)
  change s ^ n • Ideal.Quotient.mk J x = 0 at this
  exact ⟨n, Quotient.eq_zero_iff_mem.1 (by rw [← hsm]; exact this)⟩

end Gen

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

/-- Associated primes of `R ⧸ J` and of `R' ⧸ J R'` for a localisation `R'` of `R`. -/
theorem ass_localization {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    [IsNoetherianRing R] (S : Submonoid R) [IsLocalization S R'] (J : Ideal R) (P : Ideal R') :
    P.comap (algebraMap R R') ∈ associatedPrimes R (R ⧸ J) ↔
      P ∈ associatedPrimes R' (R' ⧸ J.map (algebraMap R R')) := by
  have h := Module.associatedPrimes.preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
    (S := S) (R' := R') (f := J.toLocalizedQuotient' R' S (Algebra.linearMap R R'))
  have hJ : J.localized' R' S (Algebra.linearMap R R') = J.map (algebraMap R R') := by
    rw [Submodule.localized'_eq_span]; rfl
  rw [hJ] at h
  exact Set.ext_iff.1 h P

end AssAlg

section Ass

variable {X : Scheme} (C : X.IdealSheafData)

/-- `x ∈ V` is an associated point of `C` in the affine chart `V`. -/
def IsAssPt (V : X.affineOpens) (x : X) (hx : x ∈ (V : X.Opens)) : Prop :=
  (V.2.primeIdealOf ⟨x, hx⟩).asIdeal ∈ associatedPrimes Γ(X, V) (Γ(X, V) ⧸ C.ideal V)

theorem primeIdealOf_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (P : PrimeSpectrum Γ(X, U))
    (h : hU.fromSpec P ∈ U) : hU.primeIdealOf ⟨hU.fromSpec P, h⟩ = P := by
  have e : (⟨hU.fromSpec P, h⟩ : U) = hU.isoSpec.inv P := by
    apply Subtype.ext
    rfl
  rw [e]
  dsimp only [IsAffineOpen.primeIdealOf]
  change (hU.isoSpec.inv ≫ hU.isoSpec.hom) P = P
  rw [Iso.inv_hom_id]
  rfl

theorem fromSpec_mem {U : X.Opens} (hU : IsAffineOpen U) (P : PrimeSpectrum Γ(X, U)) :
    hU.fromSpec P ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨P, rfl⟩

end Ass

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

/-- The diagonal `V ⟶ V ×_k V`. -/
noncomputable abbrev diag (V : Over (Spec (.of k))) : V ⟶ V ⊗ V := lift (𝟙 V) (𝟙 V)

/-- `pr₁⁻¹ D ∩ pr₂⁻¹ D`. -/
noncomputable def sqOpen (D : V.left.Opens) : (V ⊗ V).left.Opens :=
  (fst V V).left ⁻¹ᵁ D ⊓ (snd V V).left ⁻¹ᵁ D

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

/-- The maximal representative of a rational map between `S`-schemes is again an `S`-map. -/
lemma toPartialMap_comp {X Y S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) [IsReduced X] [Y.IsSeparated]
    [S.IsSeparated] (f : X.PartialMap Y) (hf : f.hom ≫ sY = f.domain.ι ≫ sX) :
    f.toRationalMap.toPartialMap.hom ≫ sY = f.toRationalMap.toPartialMap.domain.ι ≫ sX := by
  letI : X.Over S := ⟨sX⟩
  letI : Y.Over S := ⟨sY⟩
  haveI : f.IsOver S := Scheme.PartialMap.isOver_iff.mpr hf
  exact Scheme.PartialMap.isOver_iff.mp inferInstance

section
variable {k : Type u} [Field k] {V G : Over (Spec (.of k))}

/-- The slice `v ↦ (v, a)` through a `k`-point `a`. -/
noncomputable abbrev slice (a : 𝟙_ (Over (Spec (.of k))) ⟶ V) : V ⟶ V ⊗ V := lift (𝟙 V) (toUnit V ≫ a)

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_A =====
section

/-!
# S4-JacDivisors A (O1): first facts on regular local rings
For `x ∈ m \ m²` in a regular local ring `R`, `R ⧸ (x)` is regular local with one generator fewer;
regular local rings are domains; such `x` generate prime ideals.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open IsLocalRing Ideal

universe u

section Cotangent

end Cotangent

variable {R : Type u} [CommRing R]

/-- For `x ∈ m \ m²` in a regular local ring, `(x)` is prime. -/
theorem isPrime_span_of_not_mem_sq [IsRegularLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) : (span {x}).IsPrime := by
  haveI : IsLocalRing (R ⧸ span {x}) := isLocalRing_quotient_span hx
  haveI := (isRegularLocalRing_quotient hx hx2).1
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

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

/-- Restriction of `ModuleCat.of (R ⧸ I) M` along `R → R ⧸ I`, for compatible actions. -/
noncomputable def restrictOfIso (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M]
    [Module (R ⧸ I) M] (h : ∀ (r : R) (m : M), Ideal.Quotient.mk I r • m = r • m) :
    (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (ModuleCat.of (R ⧸ I) M) ≅
      ModuleCat.of R M :=
  let e : ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (ModuleCat.of (R ⧸ I) M)) ≃ₗ[R] M :=
    { toFun := fun m => m
      invFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun r m => h r m
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e.toModuleIso

theorem isSMulRegular_finsupp {x : R} (hx : IsSMulRegular R x) (ι : Type u) :
    IsSMulRegular (ι →₀ R) x := fun f g h => Finsupp.ext fun i => hx (by
  simpa using DFunLike.congr_fun h i)

theorem ker_mapRange_mkQ (x : R) (ι : Type u) :
    LinearMap.ker (Finsupp.mapRange.linearMap (Submodule.mkQ (span {x})) :
      (ι →₀ R) →ₗ[R] (ι →₀ R ⧸ span {x})) = x • (⊤ : Submodule R (ι →₀ R)) := by
  rw [Finsupp.ker_mapRange, Submodule.ker_mkQ, ← (span {x}).mul_top, ← smul_eq_mul,
    Finsupp.submodule_smul]
  simp [Submodule.ideal_span_singleton_smul]

/-- `x ∈ m \ m²` exists when `m` needs at least one generator. -/
theorem exists_mem_maximalIdeal_not_mem_sq [IsLocalRing R] [IsNoetherianRing R]
    (h : (maximalIdeal R).spanFinrank ≠ 0) : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 := by
  refine SetLike.not_le_iff_exists.mp fun hle => h ?_
  have hb : maximalIdeal R = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (maximalIdeal R).fg_of_isNoetherianRing (by rwa [pow_two] at hle)
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  rw [hb, Submodule.spanFinrank_bot]

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_C =====
section

/-!
# S4-JacDivisors C (O2 and helpers for Serre's hard direction)
* `coeff_mem_maximalIdeal_of_minimal`: relations among a minimal generating set have all
  coefficients in `m`.
* `free_of_depth_zero` (O2): if `s ≠ 0` kills `m`, every finite module of finite projective dimension
  is free; `maximalIdeal_eq_bot_of_depth_zero`: then `pd k < ∞` forces `m = 0`.
* `exists_nonZeroDivisor_not_mem_sq`: prime avoidance over the associated primes and `m²`.
* `spanFinrank_maximalIdeal_le_quotient_add_one`: lifting generators from `R ⧸ (x)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal

universe u

variable {R : Type u} [CommRing R]

theorem coeff_mem_maximalIdeal_of_minimal [IsLocalRing R] {M : Type u} [AddCommGroup M]
    [Module R M] (t : Finset M) (ht : Submodule.span R (t : Set M) = ⊤)
    (hmin : ∀ t' : Finset M, Submodule.span R (t' : Set M) = ⊤ → t.card ≤ t'.card)
    (c : t →₀ R) (hc : Finsupp.linearCombination R (Subtype.val : t → M) c = 0) (i : t) :
    c i ∈ maximalIdeal R := by
  classical
  by_contra hi
  have hu : IsUnit (c i) := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hi
  set N := Submodule.span R ((t.erase i : Finset M) : Set M)
  have h1 : Finsupp.linearCombination R (Subtype.val : t → M) (c.erase i) ∈ N := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hji : j ≠ i := by
      rintro rfl
      simp at hj
    exact Finset.mem_erase.mpr ⟨fun h => hji (Subtype.ext h), j.2⟩
  have h2 : c i • (i : M) ∈ N := by
    have hsplit : c = c.erase i + Finsupp.single i (c i) := (Finsupp.erase_add_single i c).symm
    rw [hsplit, map_add, Finsupp.linearCombination_single] at hc
    rw [eq_neg_of_add_eq_zero_right hc]
    exact N.neg_mem h1
  have h3 : (i : M) ∈ N := (Submodule.smul_mem_iff_of_isUnit N hu).mp h2
  have h4 : N = ⊤ := by
    rw [eq_top_iff, ← ht, Submodule.span_le]
    intro y hy
    by_cases hyi : y = i
    · rw [hyi]; exact h3
    · exact Submodule.subset_span (Finset.mem_erase.mpr ⟨hyi, hy⟩)
  have h5 := hmin _ h4
  rw [Finset.card_erase_of_mem i.2] at h5
  have : 0 < t.card := Finset.card_pos.mpr ⟨i, i.2⟩
  omega

/-- Prime avoidance: a nonzerodivisor in `m \ m²`, unless `m` consists of zero divisors. -/
theorem exists_nonZeroDivisor_not_mem_sq [IsLocalRing R] [IsNoetherianRing R]
    (hm : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2)
    (hd : ¬ Disjoint (maximalIdeal R : Set R) (nonZeroDivisors R)) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ x ∈ nonZeroDivisors R := by
  by_contra hcon
  push Not at hcon
  have hsub : (maximalIdeal R : Set R) ⊆
      ⋃ i ∈ insert (maximalIdeal R ^ 2) (associatedPrimes R R), id i := by
    intro y hy
    by_cases hy2 : y ∈ maximalIdeal R ^ 2
    · exact Set.mem_biUnion (Set.mem_insert _ _) hy2
    · have : y ∈ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
        rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]; exact hcon y hy hy2
      obtain ⟨P, hP, hyP⟩ := Set.mem_iUnion₂.mp this
      exact Set.mem_biUnion (Set.mem_insert_of_mem _ hP) hyP
  obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime_finite ((associatedPrimes.finite R R).insert _)
    (f := id) (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
    (fun P hP h1 _ => ((Set.mem_insert_iff.mp hP).resolve_left h1).1)).mp hsub
  rcases Set.mem_insert_iff.mp hP with rfl | hP
  · exact hm hle
  · apply hd
    rw [Set.disjoint_left]
    intro a ha hnz
    have : a ∈ ⋃ p ∈ associatedPrimes R R, (p : Set R) := Set.mem_biUnion hP (hle ha)
    rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at this
    exact this hnz

theorem mem_maximalIdeal_iff_quotient [IsLocalRing R] {x : R} [IsLocalRing (R ⧸ span {x})]
    (y : R) : y ∈ maximalIdeal R ↔ Ideal.Quotient.mk (span {x}) y ∈ maximalIdeal (R ⧸ span {x}) := by
  have h := IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective
    (Ideal.Quotient.mk (span {x})) Ideal.Quotient.mk_surjective (K := maximalIdeal (R ⧸ span {x})))
  rw [← h, Ideal.mem_comap]

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_D =====
section

/-!
# S4-JacDivisors D (O3a and O4: Serre's hard direction)
* `hasPDLT_quotSMulTop` (O3a): `pd_{R/x} (M / x M) ≤ pd_R M` for `x` regular on `R` and `M`.
* `hasPDLT_residue_of_quotSMulTop`: for `x ∈ m \ m²`, the residue field of `R ⧸ (x)` is a retract
  of `m / x m`, so it inherits finite projective dimension.
* `isRegularLocalRing_of_hasPDLT` (O4): a Noetherian local ring whose residue field has finite
  projective dimension is regular.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal
open scoped Pointwise

universe u

variable {R : Type u} [CommRing R]

theorem isSMulRegular_pi {x : R} (hx : IsSMulRegular R x) (k : ℕ) :
    IsSMulRegular (Fin k → R) x := fun _ _ h => funext fun i => hx (congr_fun h i)

theorem isSMulRegular_submodule {M : Type u} [AddCommGroup M] [Module R M] {x : R}
    (hx : IsSMulRegular M x) (N : Submodule R M) : IsSMulRegular N x :=
  fun _ _ h => Subtype.ext (hx (congrArg Subtype.val h))

theorem isSMulRegular_of_mem_nonZeroDivisors {x : R} (hx : x ∈ nonZeroDivisors R) :
    IsSMulRegular R x := fun a b h => by
  have h' : (a - b) * x = 0 := by
    simp only [smul_eq_mul] at h
    rw [sub_mul, mul_comm a, mul_comm b, h, sub_self]
  exact sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hx).mp h')

theorem isRegularLocalRing_of_maximalIdeal_eq_bot [IsLocalRing R] [IsNoetherianRing R]
    (hb : maximalIdeal R = ⊥) : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hb, Submodule.spanFinrank_bot, Nat.cast_zero]
  exact ringKrullDim_nonneg_of_nontrivial

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_E =====
section

/-!
# S4-JacDivisors E (O6: localizations of regular local rings)
* `localizedModule_quotient_iso`: `(R ⧸ Q)_Q ≅ R_Q ⧸ m_{R_Q}` as `R_Q`-modules.
* `isRegularLocalRing_localization` (O6): `R` regular local, `Q` prime ⟹ `R_Q` regular local
  (Serre: `pd_R (R ⧸ Q) < ∞` localizes to `pd_{R_Q} k(Q) < ∞`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal

universe u

variable {R : Type u} [CommRing R]

/-- `(R ⧸ Q)_Q ≅ R_Q ⧸ m` as `R_Q`-modules. -/
noncomputable def localizedModule_quotient_iso (Q : Ideal R) [Q.IsPrime] :
    (ModuleCat.of R (R ⧸ Q)).localizedModule Q.primeCompl ≅
      ModuleCat.of (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ maximalIdeal (Localization.AtPrime Q)) :=
  let e1 := Shrink.linearEquiv.{u} (Localization.AtPrime Q)
    (LocalizedModule Q.primeCompl (R ⧸ Q))
  let e2 := (IsLocalizedModule.iso Q.primeCompl
    (Q.toLocalizedQuotient' (Localization.AtPrime Q) Q.primeCompl
      (Algebra.linearMap R (Localization.AtPrime Q)))).extendScalarsOfIsLocalization
        Q.primeCompl (Localization.AtPrime Q)
  let e3 := Submodule.quotEquivOfEq _ _ (by
    rw [Ideal.localized'_eq_map, Localization.AtPrime.map_eq_maximalIdeal])
  (e1.trans (e2.trans e3)).toModuleIso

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

/-- `HasFFR A n M`: a resolution `0 → F_n → ⋯ → F_0 → M → 0` by finite free modules. -/
def HasFFR (A : Type u) [CommRing A] : ℕ → (M : Type u) → [AddCommGroup M] → [Module A M] → Prop
  | 0 => fun M => Module.Finite A M ∧ Module.Free A M
  | n + 1 => fun M => ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module A F),
      Module.Finite A F ∧ Module.Free A F ∧ ∃ f : F →ₗ[A] M, Function.Surjective f ∧
        HasFFR A n (LinearMap.ker f)

section Basic

end Basic

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_G =====
section

/-!
# S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
* `invertible_of_forall_isMaximal`: a nonzero ideal of a domain that is principal near every
  maximal ideal is an invertible module.
* `exists_dvd_of_ufd_localization`: a height-one prime `p` is principal near `Q` when `R_Q` is a UFD.
* `uniqueFactorizationMonoid_of_isRegularLocalRing` (O9).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal

universe u

/-- A (nonzero) ideal of a domain that is "principal near every maximal ideal" is invertible. -/
theorem invertible_of_forall_isMaximal {A : Type u} [CommRing A] [IsDomain A] (P : Ideal A)
    (hP : ∀ M : Ideal A, M.IsMaximal → ∃ a ∈ P, a ≠ 0 ∧ ∃ s ∉ M, ∀ y ∈ P, a ∣ s * y) :
    Module.Invertible A P := by
  have hinj : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  have hIJ : Submodule.map (Algebra.linearMap A (FractionRing A)) P *
      (1 / Submodule.map (Algebra.linearMap A (FractionRing A)) P) = 1 := by
    refine le_antisymm Submodule.mul_one_div_le_one ?_
    let L : Ideal A := Submodule.comap (Algebra.linearMap A (FractionRing A))
      (Submodule.map (Algebra.linearMap A (FractionRing A)) P *
        (1 / Submodule.map (Algebra.linearMap A (FractionRing A)) P))
    have hL : L = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hne
      obtain ⟨a, ha, ha0, s, hs, hdiv⟩ := hP M hM
      refine hs (hLM ?_)
      have ha0' : algebraMap A (FractionRing A) a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha0
      have hmem : algebraMap A (FractionRing A) s / algebraMap A (FractionRing A) a ∈
          1 / Submodule.map (Algebra.linearMap A (FractionRing A)) P := by
        rw [Submodule.mem_div_iff_forall_mul_mem]
        intro y hy
        obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
        obtain ⟨c, hc⟩ := hdiv p hp
        rw [Submodule.mem_one]
        refine ⟨c, ?_⟩
        rw [Algebra.linearMap_apply, div_mul_eq_mul_div, eq_div_iff ha0', ← map_mul, ← map_mul,
          hc, mul_comm]
      show Algebra.linearMap A (FractionRing A) s ∈
        Submodule.map (Algebra.linearMap A (FractionRing A)) P *
          (1 / Submodule.map (Algebra.linearMap A (FractionRing A)) P)
      rw [Algebra.linearMap_apply]
      have : algebraMap A (FractionRing A) s = algebraMap A (FractionRing A) a *
          (algebraMap A (FractionRing A) s / algebraMap A (FractionRing A) a) := by
        field_simp
      rw [this]
      exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) hmem
    intro z hz
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hz
    have : r ∈ L := hL ▸ Submodule.mem_top
    exact this
  let u := (IsUnit.of_mul_eq_one _ hIJ).unit
  have h1 : Module.Invertible A (u : Submodule A (FractionRing A)) := inferInstance
  have h2 : Module.Invertible A (Submodule.map (Algebra.linearMap A (FractionRing A)) P) := h1
  exact Module.Invertible.congr
    (Submodule.equivMapOfInjective (Algebra.linearMap A (FractionRing A)) hinj P).symm

/-- If `R_Q` is a UFD, a height-one prime `p` of `R` is principal near `Q`. -/
theorem exists_dvd_of_ufd_localization {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1) (Q : Ideal R) [Q.IsPrime]
    [IsDomain (Localization.AtPrime Q)] [UniqueFactorizationMonoid (Localization.AtPrime Q)] :
    ∃ a ∈ p, a ≠ 0 ∧ ∃ s ∉ Q, ∀ y ∈ p, a ∣ s * y := by
  by_cases hpQ : p ≤ Q
  swap
  · obtain ⟨t, htp, htQ⟩ := SetLike.not_le_iff_exists.mp hpQ
    exact ⟨t, htp, fun h => htQ (h ▸ Q.zero_mem), t, htQ, fun y _ => dvd_mul_right t y⟩
  have hd : Disjoint (Q.primeCompl : Set R) p :=
    Set.disjoint_left.mpr fun t ht htp => ht (hpQ htp)
  have hQp : (p.map (algebraMap R (Localization.AtPrime Q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl _ p ‹_› hd
  have hh : (p.map (algebraMap R (Localization.AtPrime Q))).height = 1 := by
    rw [← IsLocalization.height_under Q.primeCompl,
      IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl _ ‹p.IsPrime› hd, hp]
  obtain ⟨g, hg⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hh
  have hg0 : g ∈ p.map (algebraMap R (Localization.AtPrime Q)) :=
    hg ▸ Submodule.mem_span_singleton_self g
  obtain ⟨⟨a, t⟩, hat⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl _).mp hg0
  have hspan : p.map (algebraMap R (Localization.AtPrime Q)) =
      Ideal.span {algebraMap R (Localization.AtPrime Q) a} := by
    rw [hg, ← hat]
    exact (Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ t) g).symm
  have ha0 : (a : R) ≠ 0 := by
    intro h0
    refine Ideal.ne_bot_of_height_eq_one hh ?_
    rw [hspan, h0, map_zero, Ideal.span_singleton_eq_bot]
  have hloc : ∀ y ∈ p, ∃ t' ∈ Q.primeCompl, (a : R) ∣ t' * y := by
    intro y hy
    have hy' : algebraMap R (Localization.AtPrime Q) y ∈
        Ideal.span {algebraMap R (Localization.AtPrime Q) a} :=
      hspan ▸ Ideal.mem_map_of_mem _ hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hy'
    obtain ⟨⟨r, t'⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl c
    have he : algebraMap R (Localization.AtPrime Q) (r * a) =
        algebraMap R (Localization.AtPrime Q) (t' * y) := by
      rw [map_mul, map_mul, ← hc, ← mul_assoc, IsLocalization.mk'_spec']
    have := IsLocalization.injective (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors he
    exact ⟨t', t'.2, r, by rw [← this, mul_comm]⟩
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian p : p.FG)
  choose! t' ht' hdvd using hloc
  have hGp : ∀ g ∈ G, g ∈ p := fun g hg => hG ▸ Submodule.subset_span hg
  refine ⟨a, a.2, ha0, ∏ g ∈ G, t' g, ?_, fun y hy => ?_⟩
  · exact Q.primeCompl.prod_mem fun g hg => ht' g (hGp g hg)
  rw [← hG] at hy
  refine Submodule.span_induction (fun g hg => ?_) ?_ (fun u v _ _ hu hv => ?_)
    (fun c u _ hu => ?_) hy
  · obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem t' hg
    rw [hw, mul_comm (t' g) w, mul_assoc]
    exact Dvd.dvd.mul_left (hdvd g (hGp g hg)) w
  · simp
  · rw [mul_add]
    exact dvd_add hu hv
  · rw [smul_eq_mul, mul_left_comm]
    exact Dvd.dvd.mul_left hu c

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

/-- The ideal sheaf of the closure of a point (a prime divisor when `z` has codimension one). -/
noncomputable def primeI (z : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {z}, isClosed_closure⟩

end RamanujanPetersson.IntersectB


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

/-- A cycle on a quasi-compact scheme has finite support. -/
lemma support_finite_of_compact [CompactSpace X] (D : AlgebraicCycle X ℤ) :
    (Function.support D).Finite := by
  choose t ht hfin using fun x => D.supportLocallyFiniteWithinDomain' x (Set.mem_univ x)
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover t (fun x _ => ht x)
  refine (s.finite_toSet.biUnion fun x _ => hfin x).subset fun z hz => ?_
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  exact Set.mem_biUnion hx ⟨hzx, hz⟩

/-- In an irreducible space two proper closed supports do not cover. -/
lemma support_mul_ne_top [IrreducibleSpace X] {I J : X.IdealSheafData}
    (hI : I.support ≠ ⊤) (hJ : J.support ≠ ⊤) : (I * J).support ≠ ⊤ := by
  rw [Scheme.IdealSheafData.support_mul]
  intro h
  have hu : (I.support : Set X) ∪ J.support = Set.univ := by
    rw [← TopologicalSpace.Closeds.coe_sup, h, TopologicalSpace.Closeds.coe_top]
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp
      (IrreducibleSpace.isIrreducible_univ X).isPreirreducible
      _ _ I.support.isClosed J.support.isClosed hu.ge with h2 | h2
  · exact hI (SetLike.coe_injective ((Set.univ_subset_iff.mp h2).trans
      TopologicalSpace.Closeds.coe_top.symm))
  · exact hJ (SetLike.coe_injective ((Set.univ_subset_iff.mp h2).trans
      TopologicalSpace.Closeds.coe_top.symm))

end Top

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

lemma cons_support_ne_top {n : ℕ} {X : A.left.IdealSheafData} {E : Fin n → A.left.IdealSheafData}
    (hX : X.support ≠ ⊤) (hE : ∀ j, (E j).support ≠ ⊤) :
    ∀ i, ((Fin.cons X E : Fin (n + 1) → A.left.IdealSheafData) i).support ≠ ⊤ :=
  fun i => Fin.cases (by simpa using hX) (fun j => by simpa using hE j) i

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

lemma support_prod_subset {n : ℕ} (w : Fin n → α → ℤ) (G : (Fin n → α) → ℤ) :
    Function.support (fun z : Fin n → α => (∏ i, w i (z i)) * G z) ⊆
      Set.pi Set.univ fun i => Function.support (w i) := by
  intro z hz i _
  exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hz) i (Finset.mem_univ i)

lemma update_swap {n : ℕ} (P : Fin (n + 1) → β) (i : Fin (n + 1)) (Y : β) :
    (fun j => Function.update P i Y (Equiv.swap 0 i j)) =
      (Fin.cons Y fun j => P (Equiv.swap 0 i j.succ) : Fin (n + 1) → β) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · rw [Fin.cons_succ, Function.update_of_ne]
    rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    exact Fin.succ_ne_zero j

lemma prod_update_apply {n : ℕ} (D : Fin n → α → ℤ) (i : Fin n) (Y : α → ℤ) (z : Fin n → α) :
    ∏ j, Function.update D i Y j (z j) = Y (z i) * ∏ j ∈ Finset.univ.erase i, D j (z j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end Comb

section Eff

end Eff

section Iform

end Iform

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen3 =====
section

/-!
# S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function

* `ideal_res_span`: a principal component of an ideal sheaf stays principal on a smaller affine.
* `ideal_prod_pow`: components of finite products of powers of ideal sheaves.
* `exists_chart_gens`: finitely many codimension-one prime ideal sheaves are principal on one
  affine chart around any point (factorial local rings).
* `ord_chart_gen`: such a generator has order one along its own prime divisor and order zero at
  the other codimension-one points of the chart.
* `effGen`: near every point, `effI D` is generated by one section whose order at every
  codimension-one point of the chart is the positive part of `D`.
* `exists_bridge`: near every point, the zero and pole ideal sheaves `effI (div f)` and
  `effI (-div f)` are generated by sections `u`, `v` of one affine chart with `u = f * v` in the
  function field.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology Order IsLocalRing

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors

variable {X : Scheme.{u}}

/-- A principal component restricts to a principal component on a smaller affine open. -/
lemma ideal_res_span (I : X.IdealSheafData) {U V : X.affineOpens} (h : U ≤ V) {a : Γ(X, V)}
    (ha : I.ideal V = Ideal.span {a}) :
    I.ideal U = Ideal.span {X.presheaf.map (homOfLE h).op a} := by
  rw [← I.map_ideal h, ha, Ideal.map_span, Set.image_singleton]

lemma ideal_prod_pow (s : Finset X) (P : X → X.IdealSheafData) (n : X → ℕ) (W : X.affineOpens) :
    (∏ z ∈ s, P z ^ n z).ideal W = ∏ z ∈ s, (P z).ideal W ^ n z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top]
    rfl
  | insert z s hz ih =>
    rw [Finset.prod_insert hz, Finset.prod_insert hz, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, ih]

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

/-- The affine line over `X`. -/
noncomputable abbrev Ln (X : Scheme.{u}) : Scheme.{u} := 𝔸(PUnit.{u+1}; X)

lemma appLE_congr_hom {X Y : Scheme.{u}} {f f' : X ⟶ Y} (hf : f = f') (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = f'.appLE U V (hf ▸ e) := by
  subst hf; rfl

lemma comap_self_eq_bot {X : Scheme.{u}} (C : X.IdealSheafData) :
    C.comap C.subschemeι = ⊥ :=
  Scheme.Hom.ker_eq_bot_of_isIso (pullback.fst C.subschemeι C.subschemeι)

section Line

end Line

section Graph
variable {X S : Scheme.{u}} (C : X.IdealSheafData) (O : X.Opens)

/-- The open part `C ∩ O` of the closed subscheme `C`. -/
noncomputable abbrev COo : C.subscheme.Opens := C.subschemeι ⁻¹ᵁ O

end Graph

end RamanujanPetersson.IntersectB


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

lemma gff_res {U V : X.Opens} (h : V ≤ U) [Nonempty V] [Nonempty U] (a : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE h).op a) = X.germToFunctionField U a := by
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty V›
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hx,
    ← Scheme.algebraMap_germ_eq_germToFunctionField X (h hx), TopCat.Presheaf.germ_res_apply]

end Span

/-- Restriction commutes with the ring maps of a morphism. -/
lemma map_app_apply {X Y : Scheme.{u}} (g : X ⟶ Y) {U W : Y.Opens} (e : W ≤ U)
    (h : g ⁻¹ᵁ W ≤ g ⁻¹ᵁ U) (s : Γ(Y, U)) :
    X.presheaf.map (homOfLE h).op (g.app U s) = g.app W (Y.presheaf.map (homOfLE e).op s) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, g.naturality]
  rfl

section Pull

end Pull

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_IntersectB_Pen2 =====
section

/-!
# S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points

* `flat_of_poly`: a local algebra `B` over `R ≅ K[X]` is flat when `X - l` acts on `B` as a
  non-zero-divisor lying in the maximal ideal.
* `lineEquiv`: `Γ(𝔸¹_S) ≅ Γ(S)[X]` for affine `S`.
* `stalkMap_flat_of_stalk`: flatness of a stalk map from flatness over sections of an affine open.
* `flat_famL`: the pencil family is flat at the image of a point `x` of `C ∩ O` where the germ of
  `g - l` is a non-zero-divisor in the maximal ideal.
* `preimage_subset_range`, `isImmersion_gam`, `isProper_famL`: the remaining inputs of
  `finrank_eq_of_fibres`.
-/

set_option autoImplicit false

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace RamanujanPetersson.IntersectB

/-- Flatness over `K[X]` from a non-zero-divisor condition at one point. -/
theorem flat_of_poly {K R B : Type*} [Field K] [CommRing R] [CommRing B] [IsLocalRing B]
    [Algebra R B] (e : K[X] ≃+* R) (l : K)
    (hy : ∀ b : B, algebraMap R B (e (X - C l)) * b = 0 → b = 0)
    (hm : algebraMap R B (e (X - C l)) ∈ IsLocalRing.maximalIdeal B) : Module.Flat R B := by
  have : IsDomain R := MulEquiv.isDomain K[X] e.symm.toMulEquiv
  have : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro b hb
  rw [Submodule.mem_torsion_iff] at hb
  obtain ⟨⟨r, hr⟩, hrb⟩ := hb
  rw [Submodule.mem_bot]
  obtain ⟨p, rfl⟩ := e.surjective r
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr
    exact zero_notMem_nonZeroDivisors hr
  obtain ⟨s, hps, hs⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp l
  set y := algebraMap R B (e (X - C l)) with hy_def
  have hunit : IsUnit (algebraMap R B (e s)) := by
    have hs0 : s.eval l ≠ 0 := fun h => hs (Polynomial.dvd_iff_isRoot.mpr h)
    have h1 : IsUnit (algebraMap R B (e (C (s.eval l)))) :=
      ((Polynomial.isUnit_C.mpr (Ne.isUnit hs0)).map e).map (algebraMap R B)
    obtain ⟨t, ht⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := s) (a := l)
    have hst : s = C (s.eval l) + (X - C l) * t := by rw [← ht]; ring
    have h2 : algebraMap R B (e s) =
        algebraMap R B (e (C (s.eval l))) + y * algebraMap R B (e t) := by
      conv_lhs => rw [hst]
      rw [map_add, map_mul, map_add, map_mul]
    rw [h2]
    by_contra hnu
    have h3 : algebraMap R B (e (C (s.eval l))) + y * algebraMap R B (e t) ∈
        IsLocalRing.maximalIdeal B := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have h4 := sub_mem h3 (Ideal.mul_mem_right (algebraMap R B (e t)) _ hm)
    rw [add_sub_cancel_right] at h4
    exact (IsLocalRing.mem_maximalIdeal _).mp h4 h1
  rw [Submonoid.smul_def, Algebra.smul_def] at hrb
  have hrb2 : algebraMap R B (e p) * b = 0 := hrb
  have hrb' : y ^ (rootMultiplicity l p) * (algebraMap R B (e s) * b) = 0 := by
    rw [hps, map_mul, map_mul, map_pow, map_pow] at hrb2
    rw [← mul_assoc]
    exact hrb2
  have hpow : ∀ n : ℕ, ∀ c : B, y ^ n * c = 0 → c = 0 := by
    intro n
    induction n with
    | zero => intro c hc; simpa using hc
    | succ n ih =>
      intro c hc
      apply ih
      apply hy
      rw [← mul_assoc, ← pow_succ']
      exact hc
  exact (hunit.mul_right_eq_zero).mp (hpow _ _ hrb')

/-- A stalk map is flat when the stalk is flat over the sections of an affine open below. -/
theorem stalkMap_flat_of_stalk {X Y : Scheme.{u}} (p : X ⟶ Y) (U : Y.Opens) (hU : IsAffineOpen U)
    (x : X) (hx : p x ∈ U)
    (h : letI := ((p.stalkMap x).hom.comp (Y.presheaf.germ U (p x) hx).hom).toAlgebra
      Module.Flat Γ(Y, U) (X.presheaf.stalk x)) :
    (p.stalkMap x).hom.Flat := by
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨p x, hx⟩
  have hlt := hU.isLocalization_stalk ⟨p x, hx⟩
  letI : Algebra (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) := (p.stalkMap x).hom.toAlgebra
  letI : Algebra Γ(Y, U) (X.presheaf.stalk x) :=
    ((p.stalkMap x).hom.comp (Y.presheaf.germ U (p x) hx).hom).toAlgebra
  have : IsScalarTower Γ(Y, U) (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Module.Flat (Y.presheaf.stalk (p x)) (X.presheaf.stalk x)
  rw [Module.flat_iff_of_isLocalization (Y.presheaf.stalk (p x))
    (hU.primeIdealOf ⟨p x, hx⟩).asIdeal.primeCompl]
  exact h

/-- Points of `p` over a point of the base of a pullback square come from the square. -/
lemma preimage_subset_range {P Z S T : Scheme.{u}} {fst : P ⟶ Z} {snd : P ⟶ S} {p : Z ⟶ T}
    {c : S ⟶ T} (h : IsPullback fst snd p c) (s : S) : p ⁻¹' {c s} ⊆ Set.range fst := by
  intro z hz
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := c) z s hz
  refine ⟨h.isoPullback.inv w, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  exact hw1

section Graph

end Graph

end RamanujanPetersson.IntersectB


end


