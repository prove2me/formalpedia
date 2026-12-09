-- Prove2me | Definitions.hex_ff.hex_a3.Def_RPLib_FX_Lisse2D_022
-- name    : RPLib_FX_Lisse2D_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:58:25.942591+00:00
-- url     : https://prove2.me/theorems/ffa31faa-db52-5012-b6ec-ae04520f901d
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 022
-- statement:
--   File 022 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
--   * `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
--   * `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
--   * `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
--   * `S4.Def_RP_IsogDegA_Fib1`: S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
--   * `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
--   * `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
--   * `S4.Def_RP_JacLaw_Fam`: S4-JacLaw, file O6b: the Δ-ratio presentation in families
--   * `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
--   * `S4.Def_RP_JacLaw_MonPts`: S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
--   * `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
--   * `S4.Def_RP_ThetaCube_SmDed`: S4-ThetaCube, file SmDed (D-B0, part 1): a Dedekind domain of finite type over an algebraically closed field is smooth
--   * `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
--   * `S4.Def_RP_CoreB_Zeta`: Core B, O4: the zeta link
--   * `S4.Def_RP_EtLeray_RelSh`: S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)
--   * `S4.Def_RP_CdOne_KumGrp`: S4-PD (3)(iii)(K), part G: the decomposition group of a finite level
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
--   * `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
--   * `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
--   * `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
--   * `S4.Def_RP_Cone_KumAll`: S4-PD (4)/(5), E1 part K: the Kummer-closure property over every `E₀' ⊇ constFieldU`
--   * `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
--   * `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
--   * `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
--   * `S4.Def_RP_Cone_E4SRes`: S4-PD E4S, part 2: the residue map on the top term of the cone
--   * `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
--   * `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
--   * `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
--   * `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
--   * `S4.Def_RP_EtCompact_RelVb`: S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections
--   * `S4.Def_RP_GOS_B_Cot3`: S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
--   * `S4.Def_RP_PerfectCx_RedPC`: S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)
--   * `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
--   * `S4.Def_RP_GOS_C_HSR`: S4-GOS-C, part HSR: the sum of the character of a projective module
--   * `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
--   * `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
--   * `S4.Def_RP_Lisse2D_Wrap`: S4-Lisse2D, part 0: small-type wrappers for `Λ`-linear cohomology isomorphisms
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_0b.hex_71.Def_RPLib_FX_Lisse2D_020

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 022

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
* `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.Places_C`: 8. Functions without poles are constants
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
* `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
* `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
* `S4.Def_RP_IsogDegA_Fib1`: S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
* `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
* `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
* `S4.Def_RP_JacLaw_Fam`: S4-JacLaw, file O6b: the Δ-ratio presentation in families
* `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
* `S4.Def_RP_JacLaw_MonPts`: S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
* `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
* `S4.Def_RP_ThetaCube_SmDed`: S4-ThetaCube, file SmDed (D-B0, part 1): a Dedekind domain of finite type over an algebraically closed field is smooth
* `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
* `S4.Def_RP_CoreB_Zeta`: Core B, O4: the zeta link
* `S4.Def_RP_EtLeray_RelSh`: S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)
* `S4.Def_RP_CdOne_KumGrp`: S4-PD (3)(iii)(K), part G: the decomposition group of a finite level
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
* `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
* `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
* `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
* `S4.Def_RP_Cone_KumAll`: S4-PD (4)/(5), E1 part K: the Kummer-closure property over every `E₀' ⊇ constFieldU`
* `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
* `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
* `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
* `S4.Def_RP_Cone_E4SRes`: S4-PD E4S, part 2: the residue map on the top term of the cone
* `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
* `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
* `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
* `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
* `S4.Def_RP_EtCompact_RelVb`: S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections
* `S4.Def_RP_GOS_B_Cot3`: S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
* `S4.Def_RP_PerfectCx_RedPC`: S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)
* `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
* `S4.Def_RP_GOS_C_HSR`: S4-GOS-C, part HSR: the sum of the character of a projective module
* `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
* `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
* `S4.Def_RP_Lisse2D_Wrap`: S4-Lisse2D, part 0: small-type wrappers for `Λ`-linear cohomology isomorphisms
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

theorem cardHom_apply (I : Ideal S) : cardHom S I = Nat.card (S ⧸ I) :=
  Submodule.cardQuot_apply I

end CardQuot

section NormCard

variable {A : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Infinite A]
variable {S : Type*} [CommRing S] [IsDomain S] [Algebra A S] [Module.Free A S] [Module.Finite A S]

/-- For `S` free of finite rank over a PID `A`: `#(S ⧸ a) = #(A ⧸ N(a))`. -/
theorem card_quot_eq_card_quot_norm (a : S) (ha : a ≠ 0) :
    Nat.card (S ⧸ Ideal.span {a}) = Nat.card (A ⧸ Ideal.span {Algebra.norm A a}) := by
  classical
  set N : Submodule A S := (Ideal.span {a}).restrictScalars A with hN
  have hmem : ∀ x : S, a * x ∈ N := fun x =>
    Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self a)
  let e0 : S →ₗ[A] N :=
    { toFun := fun x => ⟨a * x, hmem x⟩
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun c x => by ext; simp }
  have e0bij : Function.Bijective e0 := by
    constructor
    · intro x y hxy
      have : a * x = a * y := congrArg Subtype.val hxy
      exact mul_left_cancel₀ ha this
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      exact ⟨x, by ext; simp [e0, mul_comm]⟩
  let e : S ≃ₗ[A] N := LinearEquiv.ofBijective e0 e0bij
  have hdet : LinearMap.det (N.subtype ∘ₗ (e : S →ₗ[A] N)) = Algebra.norm A a := by
    rw [Algebra.norm_apply]
    congr 1
  let b := Module.Free.chooseBasis A S
  have h : Module.finrank A N = Module.finrank A S := e.symm.finrank_eq
  let c := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let ab := Submodule.smithNormalFormBotBasis b h
  have ab_eq := Submodule.smithNormalFormBotBasis_def b h
  let e' : S ≃ₗ[A] N := b'.equiv ab (Equiv.refl _)
  let f : S →ₗ[A] S := N.subtype.comp (e' : S →ₗ[A] N)
  have hf : ∀ i, f (b' i) = c i • b' i := by
    intro i
    show ((b'.equiv ab (Equiv.refl _)) (b' i) : S) = _
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact ab_eq i
  have hdetf : LinearMap.det f = ∏ i, c i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, hf, map_smul, Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  have hassoc : Associated (Algebra.norm A a) (∏ i, c i) := by
    rw [← hdet, ← hdetf]
    exact LinearMap.associated_det_comp_equiv _ _ _
  calc Nat.card (S ⧸ Ideal.span {a}) = Nat.card (S ⧸ N) :=
        Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv A (Ideal.span {a})).toEquiv.symm
    _ = Nat.card (Π i, A ⧸ Ideal.span ({c i} : Set A)) :=
        Nat.card_congr (Submodule.quotientEquivPiSpan N b h).toEquiv
    _ = ∏ i, Nat.card (A ⧸ Ideal.span ({c i} : Set A)) := Nat.card_pi
    _ = ∏ i, cardHom A (Ideal.span ({c i} : Set A)) := by simp only [cardHom_apply]
    _ = cardHom A (Ideal.span ({∏ i, c i} : Set A)) := by
        rw [← Ideal.prod_span_singleton, map_prod]
    _ = Nat.card (A ⧸ Ideal.span {Algebra.norm A a}) := by
        rw [cardHom_apply, Ideal.span_singleton_eq_span_singleton.mpr hassoc.symm]

end NormCard

section PolyCard

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

end Generic

end RamanujanPetersson.Places

end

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G)
  {S : Type} (I : S → Subgroup G)

theorem bdryQuotToH1c_mk (b : bdryInv ρ Γ I) :
    bdryQuotToH1c ρ Γ I (Submodule.Quotient.mk b) = bdryToH1c ρ Γ I b := rfl

theorem bdryQuotToH1c_injective : Function.Injective (bdryQuotToH1c ρ Γ I) := by
  rw [← LinearMap.ker_eq_bot, bdryQuotToH1c, Submodule.ker_liftQ, ker_bdryToH1c, Submodule.mkQ_map_self]

/-! ## Constant coefficients -/

section Constant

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

theorem mem_maxUnram_of_pow {k : ℕ} (hk : 0 < k) {x : AlgebraicClosure K} (hx : x ^ (p ^ k) = x) :
    x ∈ maxUnram A K :=
  le_iSup (fun L : unramSet A K => (L : IntermediateField K (AlgebraicClosure K)))
    ⟨_, constLevel_mem_unramSet A hk⟩ (mem_constLevel hk hx)

/-- Every constant (`x ^ (q ^ n) = x`, `q = p ^ e`, `e, n > 0`) of `K̄` lies in `K_U`. -/
theorem mem_maxUnram_of_isConst {e : ℕ} (he : 0 < e) {x : AlgebraicClosure K} (hx : IsConst (p ^ e) x) :
    x ∈ maxUnram A K := by
  obtain ⟨n, hn, h⟩ := hx
  rw [← pow_mul] at h
  exact mem_maxUnram_of_pow A (Nat.mul_pos he hn) h

end Level

section Zeta

end Zeta

section Curve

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

theorem rI_split {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {H H' : Submodule R V}
    (K : Submodule R V) (h : H ≤ H') :
    rI H H' = rI (H ⊓ K) (H' ⊓ K) * rI (H ⊔ K) (H' ⊔ K) := by
  unfold rI
  rw [Submodule.sup_toAddSubgroup, Submodule.sup_toAddSubgroup, inf_toAddSubgroup',
    inf_toAddSubgroup']
  exact relIndex_split _ h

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

-- ===== S3.Places_C =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 8. Functions without poles are constants -/

section Valuation

end Valuation

section NoPoles

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- Integral over `Fq[x]` and over the valuation ring at `∞` implies integral over `Fq`. -/
theorem isIntegral_of_isIntegral_poly_Oinf {f : F} (h1 : IsIntegral Fq[X] f)
    (h2 : IsIntegral (Oinf Fq) f) : IsIntegral Fq f := by
  have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc Fq) h1
  have e2 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc Fq) h2
  have hl : minpoly (RatFunc Fq) f ∈ lifts (algebraMap Fq (RatFunc Fq)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have hc2 : (minpoly (RatFunc Fq) f).coeff n ∈ Oinf Fq := by
      rw [e2, coeff_map]
      exact SetLike.coe_mem _
    rw [e1, coeff_map] at hc2 ⊢
    exact mem_range_of_mem_Oinf Fq hc2
  obtain ⟨q, hq, -, hmon⟩ := lifts_and_degree_eq_and_monic hl (minpoly.monic h1.tower_top)
  refine ⟨q, hmon, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap (RatFunc Fq), hq, minpoly.aeval]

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

theorem relIndex_ballG_neg_one (P : HeightOneSpectrum S) :
    (ballG (K := K) P (-1)).relIndex (ballG P 0) = Nat.card (S ⧸ P.asIdeal) := by
  let f : S →+ K := (algebraMap S K).toAddMonoidHom
  have hinj : Function.Injective f := IsFractionRing.injective S K
  have hle : ballG (K := K) P (-1) ≤ ballG P 0 := fun x hx =>
    (mem_ballG.1 hx).trans (exp_le_exp.2 (by norm_num))
  have hR : f.range ≤ ballG (K := K) P 0 := by
    rintro _ ⟨a, rfl⟩; exact P.valuation_le_one a
  rw [relIndex_split f.range hle]
  have h1 : ballG (K := K) P 0 ⊓ f.range = (⊤ : AddSubgroup S).map f := by
    rw [inf_eq_right.2 hR, ← AddMonoidHom.range_eq_map]
  have h2 : ballG (K := K) P (-1) ⊓ f.range = P.asIdeal.toAddSubgroup.map f := by
    ext y; constructor
    · rintro ⟨hy, ⟨a, rfl⟩⟩
      exact ⟨a, (P.valuation_lt_one_iff_mem a).1 (le_exp_neg_one_iff.1 hy), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨le_exp_neg_one_iff.2 ((P.valuation_lt_one_iff_mem a).2 ha), a, rfl⟩
  have h3 : ballG (K := K) P 0 ≤ ballG P (-1) ⊔ f.range := by
    intro x hx
    obtain ⟨a, ha⟩ := P.exists_valuation_sub_lt_of_integer (mem_ballG.1 hx) 1
    have hmem : x - algebraMap S K a ∈ ballG (K := K) P (-1) := by
      rw [mem_ballG, le_exp_neg_one_iff, Valuation.map_sub_swap]; simpa using ha
    exact AddSubgroup.mem_sup.2 ⟨_, hmem, algebraMap S K a, ⟨a, rfl⟩, sub_add_cancel _ _⟩
  rw [h1, h2, sup_eq_left.2 hR, AddSubgroup.relIndex_eq_one.2 h3, mul_one,
    AddSubgroup.relIndex_map_map_of_injective _ _ hinj, AddSubgroup.relIndex_top_right]
  rfl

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

/-! ### (a) Vanishing -/

/-! ### (b) Growth -/

/-! ### (d) Sign forms -/

/-! ### (c) Multisets and integer multiplicities -/

/-- **(c)** Equal power sums for all `m ≥ 1` give equal multiplicities at every `λ ≠ 0`. -/
theorem count_eq_of_powerSum_eq (A B : Multiset ℂ)
    (h : ∀ m : ℕ, 1 ≤ m → (A.map (· ^ m)).sum = (B.map (· ^ m)).sum) :
    ∀ z : ℂ, z ≠ 0 → A.count z = B.count z := by
  intro z hz
  have := count_sub_eq_of_trace_identity A B 0 ∅ (fun _ => 0) (fun m hm => by simp [h m hm]) z hz
  simpa using this

/-- **(c)** Two multisets of nonzero complex numbers with equal power sums for all `m ≥ 1` are
equal. -/
theorem multiset_eq_of_powerSum_eq (A B : Multiset ℂ) (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B)
    (h : ∀ m : ℕ, 1 ≤ m → (A.map (· ^ m)).sum = (B.map (· ^ m)).sum) : A = B := by
  refine Multiset.ext.2 fun z => ?_
  by_cases hz : z = 0
  · subst hz
    rw [Multiset.count_eq_zero.2 hA, Multiset.count_eq_zero.2 hB]
  · exact count_eq_of_powerSum_eq A B h z hz

/-! ### Sanity checks -/

end RamanujanPetersson.ExpSum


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

/-- **Hilbert 90 (cyclic form).** -/
theorem hilbert90_cyclic (τ : E ≃ₐ[K] E) {k : ℕ} (hk : orderOf τ = k) (hk0 : 0 < k) {u : E}
    (hu : pnorm τ u k = 1) : ∃ g : E, g ≠ 0 ∧ u = τ g / g := by
  obtain ⟨b, hb, hub⟩ := hilbert90_aux τ hk hk0 hu
  have hτb : τ b ≠ 0 := (map_ne_zero τ).2 hb
  refine ⟨b⁻¹, inv_ne_zero hb, ?_⟩
  rw [map_inv₀, inv_div_inv, eq_div_iff hτb]
  exact hub

end Hilbert90

section FiniteNorm

end FiniteNorm

end RamanujanPetersson.PicDescent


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

/-- **Trace along a four-term exact sequence** `0 → H₀ → B → C → P → 0`. -/
theorem trace_les {H0 B C P : Type*} [AddCommGroup H0] [Module R H0] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup P] [Module R P]
    (i : H0 →ₗ[R] B) (d : B →ₗ[R] C) (π : C →ₗ[R] P) (hi : Function.Injective i)
    (hid : Function.Exact i d) (hdπ : Function.Exact d π) (hπ : Function.Surjective π)
    (hH0 : Module.Free R H0 ∧ Module.Finite R H0) (hBf : Module.Finite R B)
    (hQ : Module.Free R (B ⧸ LinearMap.range i)) (hP : Module.Free R P ∧ Module.Finite R P)
    (f0 : Module.End R H0) (fB : Module.End R B) (fC : Module.End R C) (fP : Module.End R P)
    (h0 : ∀ x, fB (i x) = i (f0 x)) (h1 : ∀ b, fC (d b) = d (fB b)) (h2 : ∀ c, π (fC c) = fP (π c)) :
    LinearMap.trace R C fC = LinearMap.trace R B fB - LinearMap.trace R H0 f0 + LinearMap.trace R P fP := by
  obtain ⟨_, _⟩ := hH0
  obtain ⟨_, _⟩ := hP
  have hle : LinearMap.range i ≤ (LinearMap.range i).comap fB := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f0 x, (h0 x).symm⟩
  have hker : LinearMap.ker d = LinearMap.range i := LinearMap.exact_iff.mp hid
  have hker' : LinearMap.ker π = LinearMap.range d := LinearMap.exact_iff.mp hdπ
  let fQ : Module.End R (B ⧸ LinearMap.range i) := (LinearMap.range i).mapQ (LinearMap.range i) fB hle
  let dq : (B ⧸ LinearMap.range i) →ₗ[R] C := (LinearMap.range i).liftQ d hker.ge
  have hB := trace_eq_add_of_exact i (LinearMap.range i).mkQ hi (Submodule.mkQ_surjective _)
    (Submodule.ker_mkQ _).symm fB f0 fQ h0 (fun _ => rfl)
  have hdq : Function.Injective dq := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot' _ _ hker.symm
  have hC := trace_eq_add_of_exact dq π hdq hπ (by rw [Submodule.range_liftQ, hker']) fC fQ fP
    (fun x => by
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
      exact h1 b) h2
  rw [hC, hB]
  ring

end Abstract

section Pair

end Pair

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

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section Orb

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) (P : X → Prop)

theorem orbSetoid_r {x y : {x // P x}} : (orbSetoid H P).r x y ↔ ∃ g ∈ H, y.1 = g • x.1 := Iff.rfl

end Orb

section Setoid

end Setoid

section Fin

end Fin

end

end RamanujanPetersson.CP4a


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

/-- Upper bound: the fibre injects into the roots of `f0` mod `χ`. -/
theorem card_fiber_le {χ : R →ₐ[k] k} (s : Set B) (hs : Submodule.span R s = ⊤) (β : B)
    (q : ℕ) [ExpChar k q]
    (hgen : ∀ b ∈ s, ∃ n : ℕ, ∃ c : R, ∃ h : R[X],
      χ c ≠ 0 ∧ algebraMap R B c * b ^ q ^ n = aeval β h)
    (f0 : R[X]) (hf0 : f0.Monic) (hβ0 : aeval β f0 = 0) :
    Finite (fiber k B χ) ∧ Nat.card (fiber k B χ) ≤ f0.natDegree := by
  classical
  set p : k[X] := f0.map (χ : R →+* k) with hpdef
  have hp : p ≠ 0 := (hf0.map _).ne_zero
  let F : fiber k B χ → p.roots.toFinset := fun ψ => ⟨ψ.1 β, by
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot, hpdef, eval_map, ← fiber_aeval, hβ0,
      map_zero]⟩
  have hF : Function.Injective F := fun ψ₁ ψ₂ h =>
    fiber_ext s hs β q hgen ψ₁ ψ₂ (congrArg Subtype.val h)
  refine ⟨Finite.of_injective F hF, ?_⟩
  calc Nat.card (fiber k B χ) ≤ Nat.card p.roots.toFinset := Nat.card_le_card_of_injective F hF
    _ = p.roots.toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ = f0.natDegree := hf0.natDegree_map _

end Fibre

end RamanujanPetersson.IsogDegA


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

end liftFam

section cons

end cons

section domain

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B]

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]

/-- `B ⊗[k] A` is a domain for every `k`-algebra domain `A` (`k` algebraically closed, `B` a f.g. domain). -/
theorem isDomain_tensor : IsDomain (B ⊗[k] A) := by
  set E := Algebra.TensorProduct.basis B (Module.Free.chooseBasis k A)
  obtain ⟨i₀⟩ := (Module.Free.chooseBasis k A).index_nonempty
  have : Nontrivial (B ⊗[k] A) := nontrivial_of_ne _ _ (E.ne_zero i₀)
  have : NoZeroDivisors (B ⊗[k] A) := by
    refine ⟨fun {f h} hfh => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hf, hh⟩ := hcon
    obtain ⟨i, hi⟩ : ∃ i, E.repr f i ≠ 0 := by
      by_contra H; push Not at H; exact hf (E.repr.injective (by ext i; simp [H]))
    obtain ⟨j, hj⟩ : ∃ j, E.repr h j ≠ 0 := by
      by_contra H; push Not at H; exact hh (E.repr.injective (by ext j; simp [H]))
    obtain ⟨x, hx⟩ : ∃ x : B →ₐ[k] k, x (E.repr f i * E.repr h j) ≠ 0 := by
      by_contra H; push Not at H; exact mul_ne_zero hi hj (eq_zero_of_forall_pt _ H)
    rw [map_mul] at hx
    have h1 : evPt x f ≠ 0 := fun h0 => left_ne_zero_of_mul hx (by rw [← repr_evPt, h0]; simp)
    have h2 : evPt x h ≠ 0 := fun h0 => right_ne_zero_of_mul hx (by rw [← repr_evPt, h0]; simp)
    exact mul_ne_zero h1 h2 (by rw [← map_mul, hfh, map_zero])
  exact NoZeroDivisors.to_isDomain _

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

variable {S : Type*} [CommRing S] [Algebra k S]

/-- Maps into `R` are determined by their compositions with the `k`-points of `R`. -/
theorem algHom_ext_pts [IsAlgClosed k] [IsReduced R] [Algebra.FiniteType k R] {φ ψ : S →ₐ[k] R}
    (h : ∀ x : R →ₐ[k] k, x.comp φ = x.comp ψ) : φ = ψ := by
  ext s
  apply evPts_injective (k := k)
  funext x
  exact AlgHom.congr_fun (h x) s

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
variable {e : Fin N → B} (he : ∀ i, e i ∈ L)

variable (w : B) (hw : ∀ i, w * e i ∈ L)

theorem map_famDet_eq (x : S →ₐ[k] k) [Module.Finite k (B ⧸ Ideal.span {secAt c h x})]
    (hP : presDet (secAt c h x) (secAt_mul_mem c h hhL x) α β he ≠ 0)
    (bC : Basis (Fin N) k (B ⧸ Ideal.span {secAt c h x}))
    (hbC : ∀ i, bC i = Ideal.Quotient.mkₐ k (Ideal.span {secAt c h x}) (e i)) :
    (famDet c h hhL α β he w hw).map x.toRingHom =
      C (x (famPres c h hhL α β he)) * LinearMap.charpoly (Algebra.lmul k (B ⧸ Ideal.span {secAt c h x})
        (Ideal.Quotient.mkₐ k (Ideal.span {secAt c h x}) w)) := by
  rw [map_famDet, map_famPres]
  exact det_pres_charpoly (secAt c h x) (secAt_mul_mem c h hhL x) α β he w hw hP bC hbC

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

/-- The `k`-point of `C` given by the eigenline `k v j`. -/
noncomputable def eigChar (j : ι) : C →ₐ[k] k :=
  AlgHom.ofLinearMap
    ((Finsupp.lapply j).comp (((eigBasis hlam hv hwv hcard).repr : C →ₗ[k] ι →₀ k).comp
      (LinearMap.mulRight k (v j))))
    (by
      change (eigBasis hlam hv hwv hcard).repr (1 * v j) j = 1
      rw [one_mul, repr_v, Finsupp.single_eq_same])
    (by
      intro c c'
      change (eigBasis hlam hv hwv hcard).repr (c * c' * v j) j =
        (eigBasis hlam hv hwv hcard).repr (c * v j) j * (eigBasis hlam hv hwv hcard).repr (c' * v j) j
      set a := (eigBasis hlam hv hwv hcard).repr (c' * v j) j
      have h : c' * v j = a • v j := mul_eigen_aux hlam hv hwv hcard c' j
      rw [mul_assoc, h, mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm])

theorem eigChar_apply (j : ι) (c : C) :
    eigChar hlam hv hwv hcard j c = (eigBasis hlam hv hwv hcard).repr (c * v j) j := rfl

theorem mul_eigen (c : C) (j : ι) : c * v j = eigChar hlam hv hwv hcard j c • v j :=
  mul_eigen_aux hlam hv hwv hcard c j

theorem eigChar_w (j : ι) : eigChar hlam hv hwv hcard j w = lam j := by
  have h := mul_eigen hlam hv hwv hcard w j
  rw [hwv j] at h
  exact (smul_left_injective k (hv j) h).symm

theorem eigChar_injective : Function.Injective (eigChar hlam hv hwv hcard) := by
  intro i j h
  apply hlam
  rw [← eigChar_w hlam hv hwv hcard i, ← eigChar_w hlam hv hwv hcard j, h]

theorem exists_eq_eigChar (φ : C →ₐ[k] k) : ∃ j, φ = eigChar hlam hv hwv hcard j := by
  set b := eigBasis hlam hv hwv hcard
  have h1 : ∑ i, b.repr 1 i * φ (v i) = 1 := by
    have h0 : φ 1 = ∑ i, b.repr 1 i * φ (v i) := by
      conv_lhs => rw [← b.sum_repr 1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, coe_eigBasis, smul_eq_mul]
    rw [← h0, map_one]
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ i, b.repr 1 i * φ (v i) ≠ 0)
  have hφj : φ (v j) ≠ 0 := right_ne_zero_of_mul hj
  refine ⟨j, AlgHom.ext fun c => ?_⟩
  have := congrArg φ (mul_eigen hlam hv hwv hcard c j)
  rw [map_mul, map_smul, smul_eq_mul] at this
  exact mul_right_cancel₀ hφj this

theorem toMatrix_lmul_eq (c : C) :
    LinearMap.toMatrix (eigBasis hlam hv hwv hcard) (eigBasis hlam hv hwv hcard) (Algebra.lmul k C c) =
      Matrix.diagonal fun j => eigChar hlam hv hwv hcard j c := by
  ext i j
  rw [LinearMap.toMatrix_apply, coe_eigBasis]
  change (eigBasis hlam hv hwv hcard).repr (c * v j) i = _
  rw [mul_eigen hlam hv hwv hcard c j, map_smul, repr_v, Finsupp.smul_apply, Matrix.diagonal_apply,
    Finsupp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem charpoly_lmul_eq (c : C) :
    LinearMap.charpoly (Algebra.lmul k C c) = ∏ j, (X - Polynomial.C (eigChar hlam hv hwv hcard j c)) := by
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul k C c) (eigBasis hlam hv hwv hcard), toMatrix_lmul_eq,
    Matrix.charpoly_diagonal]

end Diag

section Sep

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

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B]

/-- **Zero set of a section.** If `B/(s)` is finite-dimensional and some `w0` has separable characteristic
polynomial on it, the `k`-points of `B` killing `s` are `dim B/(s)` many and diagonalise every `w`. -/
theorem exists_zeroSet (s : B) [FiniteDimensional k (B ⧸ Ideal.span {s})] (w0 : B)
    (hsep : (LinearMap.charpoly (Algebra.lmul k (B ⧸ Ideal.span {s})
      (Ideal.Quotient.mkₐ k (Ideal.span {s}) w0))).Separable) :
    ∃ Z : Finset (B →ₐ[k] k), (∀ φ, φ ∈ Z ↔ φ s = 0) ∧ Z.card = finrank k (B ⧸ Ideal.span {s}) ∧
      ∀ w, LinearMap.charpoly (Algebra.lmul k (B ⧸ Ideal.span {s}) (Ideal.Quotient.mkₐ k (Ideal.span {s}) w)) =
        ∏ φ ∈ Z, (X - C (φ w)) := by
  classical
  set I := Ideal.span {s}
  obtain ⟨v, hv0, hv, hcard⟩ := exists_eigen_of_separable (Ideal.Quotient.mkₐ k I w0) hsep
  have hlam : Function.Injective (fun μ : (LinearMap.charpoly (Algebra.lmul k (B ⧸ I)
      (Ideal.Quotient.mkₐ k I w0))).roots.toFinset => (μ : k)) := Subtype.val_injective
  set ψ := eigChar hlam hv0 hv hcard
  have hinj : Function.Injective fun j => (ψ j).comp (Ideal.Quotient.mkₐ k I) := by
    intro i j hij
    exact eigChar_injective hlam hv0 hv hcard (Ideal.Quotient.algHom_ext k hij)
  refine ⟨Finset.univ.image fun j => (ψ j).comp (Ideal.Quotient.mkₐ k I), fun φ => ?_, ?_, fun w => ?_⟩
  · constructor
    · intro hφ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hφ
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self s), map_zero]
    · intro hφ
      have hI : ∀ a : B, a ∈ I → φ a = 0 := by
        intro a ha
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        rw [map_mul, hφ, mul_zero]
      obtain ⟨j, hj⟩ := exists_eq_eigChar hlam hv0 hv hcard (Ideal.Quotient.liftₐ I φ hI)
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      change (eigChar hlam hv0 hv hcard j).comp _ = φ
      rw [← hj, Ideal.Quotient.liftₐ_comp]
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  · rw [charpoly_lmul_eq hlam hv0 hv hcard, Finset.prod_image fun x _ y _ h => hinj h]
    rfl

end Zero

section Div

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

section Abs

/-! Abstract wrappers: over an abstract `B` the `Module.Free` instances on subspaces and quotients are found at once
(over `Places.Rfin K F` instance search fails or times out), so finiteness enters as an explicit argument. -/

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

variable {S : Type*} [CommRing S] [Algebra k S]
variable {n : ℕ} (c : Fin n → S) (h : Fin n → B)
variable {L L' : Submodule k B} (hhL : ∀ l, ∀ y ∈ L', h l * y ∈ L)
variable {a N : ℕ} (α : Basis (Fin a) k L') (β : Basis (Fin a ⊕ Fin N) k L)
variable {e : Fin N → B} (he : ∀ i, e i ∈ L) (w : B) (hw : ∀ i, w * e i ∈ L)

/-- `map_famDet_eq` with the basis of the quotient built from linear independence. -/
theorem map_famDet_eq_li (x : S →ₐ[k] k) (hfin : Module.Finite k (B ⧸ Ideal.span {secAt c h x}))
    (hP : x (famPres c h hhL α β he) ≠ 0)
    (hli : LinearIndependent k fun i => Ideal.Quotient.mkₐ k (Ideal.span {secAt c h x}) (e i))
    (hcard : finrank k (B ⧸ Ideal.span {secAt c h x}) = N) :
    (famDet c h hhL α β he w hw).map x.toRingHom =
      C (x (famPres c h hhL α β he)) * LinearMap.charpoly (Algebra.lmul k (B ⧸ Ideal.span {secAt c h x})
        (Ideal.Quotient.mkₐ k (Ideal.span {secAt c h x}) w)) := by
  rw [map_famPres] at hP
  exact map_famDet_eq c h hhL α β he w hw x hP
    (basisOfLinearIndependentOfCardEqFinrank' _ hli (by rw [Fintype.card_fin, hcard]))
    fun i => by rw [coe_basisOfLinearIndependentOfCardEqFinrank']

end Abs

section Good

namespace NuData

end NuData

end Good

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

variable [IsAlgClosed K] [IsDomain S] [Algebra.FiniteType K S]

theorem exists_pt_ne {f : S} (hf : f ≠ 0) : ∃ x : S →ₐ[K] K, x f ≠ 0 := by
  by_contra h
  refine hf (evPts_injective (k := K) (funext fun x => ?_))
  rw [evPts_apply, map_zero]
  exact not_not.1 fun hx => h ⟨x, hx⟩

end Pair

section Num

end Num

section Lift

end Lift

section Ext

end Ext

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

theorem crossVec_evMat_ne_zero {B : Type*} [CommRing B] [Algebra k B] {d : ℕ} {L : Submodule k B}
    (b : Basis (Fin (d + 1)) k L) (a : Fin d → (B →ₐ[k] k)) {s : B} (hsL : s ∈ L) (hs0 : s ≠ 0)
    (hrank : ∀ t ∈ L, (∀ i, a i t = 0) → ∃ c : k, t = c • s) :
    crossVec (evMat a (fun l => (b l : B))) ≠ 0 := by
  apply crossVec_ne_zero_of_finrank_ker
  have hv0 : b.equivFun ⟨s, hsL⟩ ≠ 0 := by
    intro h0
    apply hs0
    have h1 : (⟨s, hsL⟩ : L) = 0 := b.equivFun.injective (by rw [map_zero]; exact h0)
    exact congrArg Subtype.val h1
  have hle : LinearMap.ker (evMat a (fun l => (b l : B))).mulVecLin ≤ k ∙ b.equivFun ⟨s, hsL⟩ := by
    intro y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
    have ht : ((b.equivFun.symm y : L) : B) = ∑ l, y l • (b l : B) := by
      simp only [Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul]
    have hz : ∀ i, a i (b.equivFun.symm y : L) = 0 := by
      intro i
      have h1 := congr_fun hy i
      simp only [Matrix.mulVec, dotProduct, evMat, Matrix.of_apply, Pi.zero_apply] at h1
      rw [ht, map_sum]
      refine (Finset.sum_congr rfl fun l _ => ?_).trans h1
      rw [map_smul, smul_eq_mul, mul_comm]
    obtain ⟨c, hc⟩ := hrank _ (b.equivFun.symm y).2 hz
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    have h2 : b.equivFun.symm y = c • (⟨s, hsL⟩ : L) := Subtype.ext hc
    calc c • b.equivFun ⟨s, hsL⟩ = b.equivFun (c • (⟨s, hsL⟩ : L)) := (map_smul b.equivFun c _).symm
      _ = b.equivFun (b.equivFun.symm y) := by rw [h2]
      _ = y := b.equivFun.apply_symm_apply y
  calc finrank k (LinearMap.ker (evMat a (fun l => (b l : B))).mulVecLin) ≤
        finrank k (k ∙ b.equivFun ⟨s, hsL⟩) := Submodule.finrank_mono hle
    _ = 1 := finrank_span_singleton hv0

end AbsNu

section GenNu

namespace NuData

end NuData

end GenNu

end RamanujanPetersson.JacLaw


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

/-- `B` is formally smooth over `K`: the smooth locus is open and contains every closed point. -/
theorem formallySmooth_of_dedekind (hB : ¬ IsField B) : Algebra.FormallySmooth K B := by
  haveI : Algebra.FinitePresentation K B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  rw [← Algebra.smoothLocus_eq_univ_iff]
  refine Set.eq_univ_of_forall fun P => ?_
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
  have hMs : (⟨M, hM.isPrime⟩ : PrimeSpectrum B) ∈ Algebra.smoothLocus K B := isSmoothAt_of_isMaximal hB M
  exact ((PrimeSpectrum.le_iff_specializes P ⟨M, hM.isPrime⟩).mp hle).mem_open Algebra.isOpen_smoothLocus hMs

/-- **D-B0 (ring part).** A Dedekind domain of finite type over an algebraically closed field is smooth. -/
theorem smooth_of_dedekind (hB : ¬ IsField B) : Algebra.Smooth K B :=
  haveI : Algebra.FinitePresentation K B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  ⟨formallySmooth_of_dedekind hB, inferInstance⟩

end SmoothDedekind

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

end Graded

/-! ### Step 2: in `ℤ[Multiplicative ℝ]`, `∏ (1 - [y]) = (1 - [c])^n` forces `Y = {c, ..., c}` -/

section Real

theorem rep_coeff_of_lt {c : (Multiplicative ℝ)} (hc : 0 < Multiplicative.toAdd c) (n : ℕ) (t : (Multiplicative ℝ))
    (ht : Multiplicative.toAdd t < Multiplicative.toAdd c) :
    (onePoly (Multiset.replicate n c)).coeff t = if t = 1 then 1 else 0 :=
  (onePoly_coeff_of_lt _ toAdd_hom hc _
    (fun y hy => by rw [Multiset.eq_of_mem_replicate hy])).1 t ht

theorem rep_coeff_self {c : (Multiplicative ℝ)} (hc : 0 < Multiplicative.toAdd c) (n : ℕ) :
    (onePoly (Multiset.replicate n c)).coeff c = -(n : ℤ) := by
  rw [(onePoly_coeff_of_lt _ toAdd_hom hc _
    (fun y hy => by rw [Multiset.eq_of_mem_replicate hy])).2 c rfl, Multiset.count_replicate_self]

theorem eq_replicate_of_onePoly_eq {c : (Multiplicative ℝ)} (hc : 0 < Multiplicative.toAdd c) :
    ∀ (k : ℕ) (Y : Multiset (Multiplicative ℝ)) (n : ℕ), Multiset.card Y = k →
      onePoly Y = onePoly (Multiset.replicate n c) → Y = Multiset.replicate n c := by
  have hc1 : c ≠ 1 := ne_one_of_toAdd_ne hc.ne'
  intro k
  induction k with
  | zero =>
    intro Y n hk h
    rw [Multiset.card_eq_zero] at hk
    subst hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · exfalso
      have e := rep_coeff_self hc n
      rw [← h, onePoly_zero, coeff_one_apply, if_neg hc1] at e
      omega
  | succ k ih =>
    intro Y n hk h
    have hY0 : ∀ y ∈ Y, Multiplicative.toAdd y ≠ 0 := by
      intro y hy hy0
      have hy1 : y = 1 := by rw [← ofAdd_toAdd y, hy0, ofAdd_zero]
      have h0 : onePoly Y = 0 := by
        unfold onePoly
        apply Multiset.prod_eq_zero
        rw [Multiset.mem_map]
        refine ⟨y, hy, ?_⟩
        show (1 : MonoidAlgebra ℤ (Multiplicative ℝ)) - MonoidAlgebra.single y 1 = 0
        rw [hy1, ← MonoidAlgebra.one_def, sub_self]
      have e := rep_coeff_of_lt hc n 1 (by simpa using hc)
      rw [← h, h0, if_pos rfl] at e
      simp at e
    have hpos : ∀ y ∈ Y, 0 < Multiplicative.toAdd y := by
      obtain ⟨σ, hσ, h0, ⟨t₀, ht₀, hcoef⟩, -⟩ := onePoly_coeff_inf _ toAdd_hom Y hY0
      rcases hσ.lt_or_eq with hlt | heq
      · exfalso
        have ht1 : t₀ ≠ 1 := ne_one_of_toAdd_ne (by rw [ht₀]; exact hlt.ne)
        have e := rep_coeff_of_lt hc n t₀ (by rw [ht₀]; linarith)
        rw [← h, if_neg ht1] at e
        exact hcoef e
      · exact h0 heq
    have hYne : Y ≠ 0 := by
      intro h0
      rw [h0] at hk
      simp at hk
    obtain ⟨y₀, hy₀, hmin⟩ := Finset.exists_min_image Y.toFinset Multiplicative.toAdd
      (Multiset.toFinset_nonempty.2 hYne)
    rw [Multiset.mem_toFinset] at hy₀
    have hμ := hpos y₀ hy₀
    obtain ⟨hY1, hY2⟩ := onePoly_coeff_of_lt _ toAdd_hom hμ Y
      (fun y hy => hmin y (Multiset.mem_toFinset.2 hy))
    have hy₀c : (onePoly Y).coeff y₀ ≠ 0 := by
      rw [hY2 y₀ rfl, neg_ne_zero, Nat.cast_ne_zero]
      exact Multiset.count_ne_zero.2 hy₀
    have hy₀1 : y₀ ≠ 1 := ne_one_of_toAdd_ne hμ.ne'
    rcases lt_trichotomy (Multiplicative.toAdd y₀) (Multiplicative.toAdd c) with hlt | heq | hgt
    · exfalso
      apply hy₀c
      rw [h, rep_coeff_of_lt hc n y₀ hlt, if_neg hy₀1]
    · have hyc : y₀ = c := Multiplicative.toAdd.injective heq
      subst hyc
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
        rcases n with _ | n'
        · exfalso
          apply hy₀c
          rw [h, rep_coeff_self hc 0]
          simp
        · exact ⟨n', rfl⟩
      have hYe := Multiset.cons_erase hy₀
      rw [← hYe, onePoly_cons, Multiset.replicate_succ, onePoly_cons] at h
      have h' := mul_left_cancel₀ (one_sub_single_ne_zero _ hc1) h
      have hcard : Multiset.card (Y.erase y₀) = k := by
        rw [Multiset.card_erase_of_mem hy₀, hk]
        rfl
      rw [← hYe, ih _ _ hcard h', Multiset.replicate_succ]
    · exfalso
      have h1 := hY1 c hgt
      rw [h, rep_coeff_self hc n, if_neg hc1, neg_eq_zero, Nat.cast_eq_zero] at h1
      subst h1
      apply hy₀c
      rw [h, Multiset.replicate_zero, onePoly_zero, coeff_one_apply, if_neg hy₀1]

end Real

/-! ### Steps 1 and 3: from `ℂ` to the group rings and back -/

section Complex

end Complex

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_CoreB_Zeta =====
section

/-!
# Core B, O4: the zeta link

* `multiset_eq_of_powerSum_le`: `#c ≤ #ω`, `0 ∉ ω` and equal power sums force `c = ω`.
* `coe_piBar0_pow`, `card_ker_one_sub_X_pow_piBar0`: `ker (1 - π^m) = Pic⁰(X̄)^(π^m)`.
* `piBar0_injective`: the Frobenius is injective on `Pic⁰(X̄)`.
* `zeta_link D`: for degree data `D` on `ℤ[π]`, `gD = g` and `χ_D = P0` with `P0 ∈ ℤ[X]` the zeta polynomial
  `Π (X - ω_i)` (for any `c` with `#c ≤ 2g` and the point-count formula).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places

lemma multiset_eq_of_powerSum_le {c ω : Multiset ℂ} (hc : Multiset.card c ≤ Multiset.card ω) (h0 : (0 : ℂ) ∉ ω)
    (h : ∀ m : ℕ, 1 ≤ m → (c.map (· ^ m)).sum = (ω.map (· ^ m)).sum) : c = ω := by
  have hz : ∀ m : ℕ, 1 ≤ m → ((c.filter fun a => ¬ a ≠ 0).map (· ^ m)).sum = 0 := fun m hm => by
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    rw [not_not.1 (Multiset.mem_filter.1 hy).2]
    exact zero_pow (by omega)
  have hf : c.filter (· ≠ 0) = ω := by
    refine ExpSum.multiset_eq_of_powerSum_eq _ _ (fun h => (Multiset.mem_filter.1 h).2 rfl) h0 fun m hm => ?_
    rw [← h m hm]
    conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) c]
    rw [Multiset.map_add, Multiset.sum_add, hz m hm, add_zero]
  have hfc : c.filter (· ≠ 0) = c :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ c) (by rw [hf]; exact hc)
  exact hfc.symm.trans hf

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_EtLeray_RelSh =====
section

/-!
# S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)

For `X := X0 ×_S Y`, `f : X ⟶ Y` the base change of `f0 : X0 ⟶ S` (computed by `c0.baseChange g`) and
`g ∘ f : X ⟶ S` (computed by `c0.prod d`), with `R^q f_! F = 0` for `q ≠ i`:
* **`relLerayIso`**: `R^(m+i)(g ∘ f)_! F ≅ R^m g_!(R^i f_! F)` (a named sheaf isomorphism);
* **`isZero_rshriek_prod_lt`**: `R^n(g ∘ f)_! F = 0` for `n < i`;
* **`hc_eq_zero_of_lt`**: `H^n_c(X, F) = 0` for `n < i`;
* the `A^(n+1) ⟶ A^n ⟶ Spec K` instances `anRelIso`, `isZero_rshriek_an_lt`, `hc_an_eq_zero_of_lt`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section D2

variable {Λ : Type u} [CommRing Λ]
variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
variable {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
  (F : EtSh Λ (pullback f0 g)) (i : ℕ)
  (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj F))

include gZ hP hF in
/-- **Vanishing below the row**: `H^n_c(X0 ×_S Y, F) = 0` for `n < i`. -/
theorem hc_eq_zero_of_lt (n : ℕ) (hn : n < i) (x : (c0.prod d).Hc Λ Set.univ F n) : x = 0 :=
  haveI : PreservesFiniteLimits (push (prodPr c0 d) Λ) :=
    haveI := (pullAdj (prodPr c0 d) Λ).rightAdjoint_preservesLimits; inferInstance
  (AddEquiv.map_eq_zero_iff ((hcUnivExtEquiv (c0.prod d) F n).trans
    (extIsoLeft (EtMV.pullUnit Λ (prodPr c0 d)) _ n).symm)).1
    (ext_eq_zero_of_lt (pullAdj (prodPr c0 d) Λ) (unitSh Λ d.P) i _ (isZero_rderPr c0 d gZ hP F i hF) n hn _)

end D2

section An

end An

end RamanujanPetersson.EtLeray

end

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

variable (E₀ : IntermediateField K (maxUnram A K)) (E : IntermediateField E₀ (maxUnram A K))
  {ML : IntermediateField K (AlgebraicClosure K)} (hLU : ML ≤ maxUnram A K) [Normal K ML]

/-- The image of `Gal(K_U/E)` in `Gal(ML/K)`. -/
def Hgrp : Subgroup (ML ≃ₐ[K] ML) := (E.fixingSubgroup.map (toPi1 A E₀)).map (resML A hLU)

end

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
lemma classSum_apply (a : G → R) (c : ConjClasses G) :
    classSum a c = ∑ g : G, if ConjClasses.mk g = c then a g else 0 := rfl

end ClassSum

section Higman

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {T : Type*} [AddCommGroup T] [Module R T]

variable {ρ : Representation R G P}

variable [Module.Free R P] [Module.Finite R P] [Module.Free R Q] [Module.Finite R Q]

open Classical in
/-- The Hattori–Stallings trace (class-sum coordinates), `0` if `ρ` is not projective. -/
noncomputable def hs (ρ : Representation R G P) (φ : P →ₗ[R] P) : ConjClasses G → R :=
  if h : IsProj ρ then classSum (hsFun ρ h.choose φ) else 0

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

theorem repPi_apply {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (σ : ∀ i, Representation k Gf (V i)) (g : Gf) (f : ∀ i, V i) (i : ι) :
    repPi σ g f i = σ i g (f i) := rfl

theorem isProj_pi [Fintype Gf] {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {σ : ∀ i, Representation k Gf (V i)} (h : ∀ i, IsProj (σ i)) : IsProj (repPi σ) := by
  have h' : ∀ i, ∃ E : V i →ₗ[k] V i, IsHigman (σ i) E := h
  choose E hE using h'
  refine ⟨LinearMap.piMap E, LinearMap.ext fun f => funext fun i => ?_⟩
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact (hE i).apply (f i)

section Prod

end Prod

section Pi

end Pi

end Gen

section Right

variable (k : Type) [CommRing k] (Gf : Type) [Group Gf]

variable {k Gf}

theorem rRep_apply (h : Gf) (a : MonoidAlgebra k Gf) : rRep k Gf h a = a * single h⁻¹ 1 := rfl

/-- The free rank-one module `k[Gf]` is projective. -/
theorem isProj_rRep [Fintype Gf] : IsProj (rRep k Gf) := by
  classical
  refine ⟨e1, LinearMap.ext fun a => ?_⟩
  rw [LinearMap.sum_apply]
  ext y
  have hterm : ∀ h : Gf, (rRep k Gf h (e1 (rRep k Gf h⁻¹ a))).coeff y =
      if h⁻¹ = y then a.coeff h⁻¹ else 0 := fun h => by
    simp only [rRep_apply, e1_apply, inv_inv, coeff_mul_single_apply, one_mul, mul_one, single_mul_single,
      coeff_single, Finsupp.single_apply]
  have h0 : ∀ h ∈ (Finset.univ : Finset Gf), h ≠ y⁻¹ → (rRep k Gf h (e1 (rRep k Gf h⁻¹ a))).coeff y = 0 :=
    fun h _ hh => by rw [hterm, if_neg fun h' => hh (by rw [← h', inv_inv])]
  simp only [LinearMap.comp_apply, LinearMap.id_apply, coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single y⁻¹ h0 (fun hh => absurd (Finset.mem_univ _) hh), hterm, inv_inv, if_pos rfl]

variable {M : Type} [AddCommGroup M] [Module k M] (τ : Representation k Gf M)

/-- Balancedness: `⟦(b a) ⊗ m⟧ = ⟦b ⊗ (a · m)⟧` in `(k[Gf] ⊗ M)_{Gf}`. -/
theorem mk_mul_tmul (b a : MonoidAlgebra k Gf) (m : M) :
    Coinvariants.mk ((rRep k Gf).tprod τ) ((b * a) ⊗ₜ m) =
      Coinvariants.mk ((rRep k Gf).tprod τ) (b ⊗ₜ τ.asAlgebraHom a m) := by
  induction a using MonoidAlgebra.induction_on with
  | of x =>
    rw [Representation.asAlgebraHom_of, of_apply]
    have hb : b * single x 1 = rRep k Gf x⁻¹ b := by rw [rRep_apply, inv_inv]
    rw [hb, Coinvariants.mk_inv_tmul]
  | add a a' ha ha' => simp only [mul_add, add_tmul, map_add, ha, ha', LinearMap.add_apply, tmul_add]
  | smul r a ha => simp only [mul_smul_comm, ← smul_tmul', map_smul, ha, LinearMap.smul_apply, tmul_smul]

theorem lift_rRep_inv (h : Gf) :
    TensorProduct.lift τ.asAlgebraHom.toLinearMap ∘ₗ ((rRep k Gf).tprod τ) h =
      TensorProduct.lift τ.asAlgebraHom.toLinearMap := by
  refine TensorProduct.ext' fun a m => ?_
  have hinv : τ h⁻¹ (τ h m) = m := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
    TensorProduct.lift.tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, rRep_apply, map_mul,
    Module.End.mul_apply, Representation.asAlgebraHom_single_one, hinv]

end Right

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

end Generic

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

variable (Λ S) in
/-- `Gf` on `P¹ = E_Γ × A^S` (right multiplication by `h⁻¹`). -/
def rho1 : Representation Λ Gf (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) :=
  (eRep π Γ).prod (repPi fun _ : S => rRep Λ Gf)

variable (Λ) in
/-- `Gf` on `P² = Π_s E_s`, `E_s = Z¹(Γ ⊓ I s; A)`. -/
def rho2 : Representation Λ Gf ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) :=
  repPi fun s => eRep π (Γ ⊓ I s)

end Model

end

end PerfectCx
end RamanujanPetersson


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

end TraceRel

section Coinv

end Coinv

section Twisted

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}
variable {M : Type*} [AddCommGroup M] [Module R M] {τ : Representation R G M}

lemma sum_tw_eq_id {E : P →ₗ[R] P} (hE : IsHigman ρ E) :
    ∑ h : G, Representation.tprod ρ τ h⁻¹ ∘ₗ TensorProduct.map E LinearMap.id ∘ₗ
      Representation.tprod ρ τ h = LinearMap.id := by
  refine TensorProduct.ext' fun p m => ?_
  simp only [LinearMap.sum_apply, comp_apply, Representation.tprod_apply, map_tmul, id_apply,
    rep_inv_apply_apply]
  rw [← TensorProduct.sum_tmul, hE.apply_inv]

end Twisted

section BaseChange

end BaseChange

section Conj

end Conj

end RamanujanPetersson.HattoriStallings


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

end Conj

section Frob

end Frob

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)
  (ψ : G) (t : S → S) (h : S → Γ)

theorem frob1_equiv : RamanujanPetersson.HattoriStallings.IsEquivariant (rho1 Λ π Γ S) (rho1 Λ π Γ S) (frob1 (regRep Λ π) Γ ψ t h) := fun x =>
  frob1_natural (ρ := regRep Λ π) (σ := regRep Λ π) Γ ψ t h (LinearMap.mulRight Λ (single x⁻¹ 1)) (mulRight_regRep π _)

theorem frob2_equiv (hI : BdryCompat Γ I ψ t h) :
    RamanujanPetersson.HattoriStallings.IsEquivariant (rho2 Λ π Γ I) (rho2 Λ π Γ I) (frob2 (regRep Λ π) Γ I ψ t h hI) := fun x =>
  frob2_natural (ρ := regRep Λ π) (σ := regRep Λ π) Γ I ψ t h hI (LinearMap.mulRight Λ (single x⁻¹ 1)) (mulRight_regRep π _)

end Model

section TriMap

end TriMap

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_KumAll =====
section

/-!
# S4-PD (4)/(5), E1 part K: the Kummer-closure property over every `E₀' ⊇ constFieldU`

* `constLevel_le_map_of_le`: the constant levels `K(𝔽_{p^m})` lie in every `E` over `E₀' ⊇ constFieldU`;
* `kumClosure_of_picDiv_of_le`: `PicDivU A K p l` gives `KumClosure l E₀' K_U` for every intermediate field
  `E₀' ⊇ constFieldU` of `K_U / K` (e.g. the fixed field of a closed subgroup of `π₁^geo`, such as a boundary inertia
  group). The proof of `kumClosure_of_picDiv` never used finiteness of `E` over the base, only `E ⊇ constFieldU`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField IsDedekindDomain RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
  {p : ℕ} [Fact p.Prime] [CharP K p]

/-- `𝔽_{p^m} ⊆ constFieldU ⊆ E₀'`, so the constant level `K(𝔽_{p^m})` lies in every `E ⊇ E₀'`. -/
theorem constLevel_le_map_of_le {e m : ℕ} (hm : 0 < m) {E₀ : IntermediateField K (maxUnram A K)}
    (hE₀ : constFieldU A K (p ^ e) ≤ E₀) (E : IntermediateField E₀ (maxUnram A K)) :
    constLevel K p m ≤ (E.restrictScalars K).map (maxUnram A K).val := by
  have hCU : constLevel K p m ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup (constLevel_mem_unramSet A (p := p) hm)
  rw [constLevel, IntermediateField.adjoin_le_iff]
  intro x hx
  have hxC : x ∈ constLevel K p m := IntermediateField.subset_adjoin K _ hx
  have hxx : x ^ (p ^ m) = x := by
    rw [Polynomial.mem_rootSet] at hx
    have h2 := hx.2
    simp only [map_sub, map_pow, Polynomial.aeval_X] at h2
    exact sub_eq_zero.1 h2
  have hy : IsConst (p ^ e) (⟨x, hCU hxC⟩ : maxUnram A K) := ⟨m, hm, by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, show (p ^ e) ^ m = (p ^ m) ^ e by rw [← pow_mul, ← pow_mul, mul_comm]]
    exact pow_pow_eq_self hxx e⟩
  have hyE₀ : (⟨x, hCU hxC⟩ : maxUnram A K) ∈ E₀ := hE₀ (IntermediateField.subset_adjoin K _ hy)
  have hyE : (⟨x, hCU hxC⟩ : maxUnram A K) ∈ E := E.algebraMap_mem (⟨_, hyE₀⟩ : E₀)
  rw [IntermediateField.coe_map]
  exact ⟨_, hyE, rfl⟩

end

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

end Free

section Coinv

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- (F2) `N_P U = 0`, `P = π(Γ)`, puts `U` in the kernel of `Λ[Gf] → Λ[Gf]_Γ`. -/
theorem mem_ker_of_nrmS_mul [Fintype (Γ.map π)] (U : MonoidAlgebra Λ Gf) (hU : nrmS Λ (Γ.map π) * U = 0) :
    U ∈ Coinvariants.ker ((regRep Λ π).comp Γ.subtype) := by
  classical
  have h := sub_mapDomain_mem_ker π Γ U
  rwa [mapDomain_rcRep_eq, hU, coeff_zero, Finsupp.filter_zero, ofCoeff_zero, sub_zero] at h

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

end Sec

section LC

end LC

section Ind

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Δ : Subgroup G) (K : Subgroup G)
  (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1)

variable [Fintype (Δ.map π)]

theorem indFun_mul (χ : K → Λ) (hχ : ∀ a b, χ (a * b) = χ a + χ b) (g h : Δ) :
    indFun π Δ K hK χ (g * h) = indFun π Δ K hK χ g + regRep Λ π (g : G) (indFun π Δ K hK χ h) := by
  have e1 : regRep Λ π (g : G) (indFun π Δ K hK χ h) =
      ∑ p : Δ.map π, single (p : Gf) (χ (indK π Δ K hK ((gP π Δ g)⁻¹ * p) h)) := by
    rw [regRep_apply]
    unfold indFun
    rw [Finset.mul_sum]
    simp only [single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft (gP π Δ g)) _ _ (fun p => by
      rw [Equiv.coe_mulLeft, inv_mul_cancel_left]
      rfl)
  rw [e1]
  unfold indFun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← single_add, ← hχ, ← indK_mul]

end Ind

section Norm

end Norm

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

/-- Right multiplication by `h⁻¹` commutes with the left `Γ`-action. -/
def rInt (h : Gf) : IntertwiningMap ((regRep Λ π).comp Γ.subtype) ((regRep Λ π).comp Γ.subtype) :=
  ⟨rRep Λ Gf h, fun g => LinearMap.ext fun a => by
    show single (π (g : G)) 1 * a * single h⁻¹ 1 = single (π (g : G)) 1 * (a * single h⁻¹ 1)
    rw [mul_assoc]⟩

/-- `Gf` acting on `A_Γ` by right multiplication by `h⁻¹`. -/
def rRepΓ : Representation Λ Gf (AΓ (Λ := Λ) π Γ) where
  toFun h := Coinvariants.map _ _ (rInt π Γ h)
  map_one' := Coinvariants.hom_ext (LinearMap.ext fun a => by
    show Coinvariants.mk _ (a * single 1⁻¹ 1) = Coinvariants.mk _ a
    rw [inv_one, ← one_def, mul_one])
  map_mul' x y := Coinvariants.hom_ext (LinearMap.ext fun a => by
    show Coinvariants.mk _ (a * single (x * y)⁻¹ 1) = Coinvariants.mk _ (a * single y⁻¹ 1 * single x⁻¹ 1)
    rw [mul_assoc, single_mul_single, mul_inv_rev, one_mul])

theorem rRepΓ_mk (h : Gf) (a : MonoidAlgebra Λ Gf) :
    rRepΓ π Γ h (Coinvariants.mk _ a) = Coinvariants.mk _ (a * single h⁻¹ 1) := rfl

end CoinvG

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SRes =====
section

/-!
# S4-PD E4S, part 2: the residue map on the top term of the cone

`ResHyp` collects the base-level input (normalised inertia generators `σ s ∈ Γ ⊓ I s` with `π (σ s) = 1`,
`N_s · N_{D_s} = N_P`, the local statements `Ldet`, `Linv`, `Lex`, the residue theorem `GR` and the
existence statements `GE1`, `GE2`).
* `resL H e = Σ_s N_s · e_s(σ_s)`; `resL_d1`: it kills the image of `d¹`.
* `exists_cocycle_of_family`: a family `(N_{D_s} u_s)_s` with `Σ_s u_s` in the coinvariant kernel is realised by
  a global cocycle at the `σ_s`.
* `mem_range_of_resL_eq_zero`: `resL H e = 0` puts `e` in the image of `d¹`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} [Fintype S] [DecidableEq S]
  (I : S → Subgroup G) [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]

variable {π Γ I}

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

/-- `σ s` in `Γ ⊓ I s`. -/
def sg (s : S) : ↥(Γ ⊓ I s) := ⟨H.σ s, H.hσ s⟩

/-- `σ s` in `Γ`. -/
def sG (s : S) : Γ := ⟨H.σ s, (Subgroup.mem_inf.1 (H.hσ s)).1⟩

omit [IsTopologicalGroup G] in
theorem Ldet' (s : S) (e : Z1 (regRep Λ π) (Γ ⊓ I s)) (h : (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) = 0)
    (j : ↥(Γ ⊓ I s)) (hj : π j = 1) : (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) j = 0 :=
  H.Ldet s e h j hj

omit [IsTopologicalGroup G] in
theorem Linv' (s : S) (e : Z1 (regRep Λ π) (Γ ⊓ I s)) (g : ↥(Γ ⊓ I s)) :
    (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (g * H.sg s * g⁻¹) = (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) :=
  H.Linv s e g

omit [IsTopologicalGroup G] in
theorem Lex' (s : S) : ∃ ε : Z1 (regRep Λ π) (Γ ⊓ I s),
    (ε : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) = nrmS Λ ((Γ ⊓ I s).map π) :=
  H.Lex s

omit [IsTopologicalGroup G] in
theorem GR' (c : Z1 (regRep Λ π) Γ) : ∑ s, H.Ns s * (c : Γ → MonoidAlgebra Λ Gf) (H.sG s) = 0 :=
  H.GR c

omit [IsTopologicalGroup G] in
theorem GE1' (s : S) : ∃ c : Z1 (regRep Λ π) Γ, ∀ s', (c : Γ → MonoidAlgebra Λ Gf) (H.sG s') =
    (if s' = s then nrmS Λ ((Γ ⊓ I s).map π) else 0) - (if s' = H.s0 then nrmS Λ ((Γ ⊓ I H.s0).map π) else 0) :=
  H.GE1 s

omit [IsTopologicalGroup G] in
theorem GE2' (γ : Γ) : ∃ c : Z1 (regRep Λ π) Γ, ∀ s', (c : Γ → MonoidAlgebra Λ Gf) (H.sG s') =
    if s' = H.s0 then nrmS Λ ((Γ ⊓ I H.s0).map π) * (single (π γ) 1 - 1) else 0 :=
  H.GE2 γ

/-- The values `e(σ_s)` of a cocycle of `Γ ⊓ I s` are `D_s`-invariant. -/
theorem inv_sg (s : S) (e : Z1 (regRep Λ π) (Γ ⊓ I s)) (d : Gf) (hd : d ∈ (Γ ⊓ I s).map π) :
    single d (1 : Λ) * (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) = (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) := by
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hd
  have h := cocycle_conj π e ⟨g, hg⟩ (H.sg s) (H.hσπ s)
  calc single (π g) (1 : Λ) * (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s)
      = regRep Λ π ((⟨g, hg⟩ : ↥(Γ ⊓ I s)) : G) ((e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s)) := rfl
    _ = (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (⟨g, hg⟩ * H.sg s * ⟨g, hg⟩⁻¹) := h.symm
    _ = (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) := H.Linv' s e ⟨g, hg⟩

/-- `R e = Σ_s N_s · e_s(σ_s)`. -/
def resL : ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) →ₗ[Λ] MonoidAlgebra Λ Gf where
  toFun e := ∑ s, H.Ns s * (e s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s)
  map_add' e f := by
    simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
  map_smul' r e := by
    simp only [Pi.smul_apply, Submodule.coe_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

omit [IsTopologicalGroup G] in
theorem resL_apply (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) :
    H.resL e = ∑ s, H.Ns s * (e s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) := rfl

/-- Elements of the coinvariant kernel are realised at `σ_{s0}` by global cocycles (from `GE2`). -/
theorem exists_cocycle_of_ker {U : MonoidAlgebra Λ Gf} (hU : U ∈ Coinvariants.ker ((regRep Λ π).comp Γ.subtype)) :
    ∃ c : Z1 (regRep Λ π) Γ, ∀ s', (c : Γ → MonoidAlgebra Λ Gf) (H.sG s') =
      if s' = H.s0 then nrmS Λ ((Γ ⊓ I H.s0).map π) * U else 0 := by
  have hU' : U ∈ Submodule.span Λ (Set.range fun (gv : Γ × MonoidAlgebra Λ Gf) =>
      ((regRep Λ π).comp Γ.subtype) gv.1 gv.2 - gv.2) := hU
  clear hU
  induction hU' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨γ, y⟩, rfl⟩ := hx
    obtain ⟨c, hc⟩ := H.GE2' γ
    refine ⟨eMul π Γ y c, fun s' => ?_⟩
    have hρ : ((regRep Λ π).comp Γ.subtype) γ y = single (π (γ : G)) (1 : Λ) * y := rfl
    simp only [hρ]
    rw [eMul_apply, hc s']
    split_ifs <;> simp [mul_sub, sub_mul, mul_assoc]
  | zero => exact ⟨0, fun s' => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, fun s' => ?_⟩
    rw [Submodule.coe_add, Pi.add_apply, hc, hd]
    split_ifs <;> simp [mul_add]
  | smul r x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨r • c, fun s' => ?_⟩
    rw [Submodule.coe_smul, Pi.smul_apply, hc]
    split_ifs <;> simp

end ResHyp

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SEq =====
section

/-!
# S4-PD E4S, part 3: the top term of the cone is `A_Γ`

From `ResHyp` (E4SRes): `R̄ : C = coker d¹ → A` is injective, `Ψ : A_Γ → C`, `[w] ↦ [ε_{s0} · w]` at `s0`, satisfies
`R̄ (Ψ [w]) = N_P · w`, and is a `Gf`-equivariant bijection.
* `cokResEquiv H hπ : C ≃ₗ[Λ] A_Γ`, `cokResEquiv_equiv`: it intertwines `cokRep (d1I ..)` and `rRepΓ π Γ`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} {S : Type} [Fintype S] [DecidableEq S] {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

/-- `w ↦ ε_{s0} · w`. -/
def epsL : MonoidAlgebra Λ Gf →ₗ[Λ] Z1 (regRep Λ π) (Γ ⊓ I H.s0) where
  toFun w := eMul π (Γ ⊓ I H.s0) w (H.Lex' H.s0).choose
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' r a := Subtype.ext (funext fun _ => mul_smul_comm r _ a)

omit [Fintype Gf] in
theorem epsL_apply (w : MonoidAlgebra Λ Gf) (g : ↥(Γ ⊓ I H.s0)) :
    (H.epsL w : ↥(Γ ⊓ I H.s0) → MonoidAlgebra Λ Gf) g =
      ((H.Lex' H.s0).choose : ↥(Γ ⊓ I H.s0) → MonoidAlgebra Λ Gf) g * w := rfl

end ResHyp

end

end PerfectCx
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

end Abhy

section Gen

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
  {G : Type*} [Group G] [MulSemiringAction G B] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : B), σ • algebraMap B L s = algebraMap B L (σ • s))

include hc in
/-- **T7 (level form).** An inertia element fixing `F` fixes the unique small root of the split trinomial. -/
theorem fix_small_root (P : HeightOneSpectrum B) {p : ℕ} (hp : 0 < p) {F : L} (hF : 1 < P.valuation L F)
    (hs : (trin p F).Splits) {σ : G} (hσ : σ ∈ P.asIdeal.inertia G) (hσF : σ • F = F) {w : L}
    (hw : (trin p F).IsRoot w) (hwv : P.valuation L w < 1) : σ • w = w := by
  obtain ⟨w₀, -, huniq⟩ := trin_existsUnique_small (P.valuation L) hp hF hs
  have hr : (trin p F).IsRoot (σ • w) := by
    have h := congrArg (fun t => σ • t) ((trin_isRoot_iff p F w).1 hw)
    simp only [smul_add, smul_sub, smul_mul', smul_pow', smul_one, smul_zero, hσF] at h
    exact (trin_isRoot_iff p F _).2 h
  exact (huniq (σ • w) ⟨hr, valuation_smul_lt_one hc P hσ hwv⟩).trans (huniq w ⟨hw, hwv⟩).symm

end Gen

section Level

end Level

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SDat =====
section

/-!
# S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data

`ResDat` collects data in the shape the arithmetic side produces: normalised generators `σ s` with `LocGen`,
cover points `t : T` over `sh t : S` with conjugators `x t ∈ Γ` and `y t = x t σ (sh t) (x t)⁻¹ ∈ Γ_H = Γ ∩ ker π`,
the coset condition `hrep`, the residue theorem `hR` and the existence statement `hE` (both `ℤ/N`-valued).
`ResDat.toResHyp` builds the `ResHyp` of part 2 over any `Λ` with `N = 0` in `Λ`
(`GR` via `conj_x`, `GE1`/`GE2` via the global induction cocycle `exists_glob` and `conj_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra TameInertia

section Dat

variable {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (π : G →* Gf) (Γ : Subgroup G) {S : Type} [Fintype S] [DecidableEq S] (I : S → Subgroup G)
  (N : ℕ) (T : Type) [Fintype T]

variable {π Γ I N T}

namespace ResDat

variable (D : ResDat π Γ I N T) {Λ : Type} [CommRing Λ] [Fintype (Γ.map π)]
  [∀ s, Fintype ((Γ ⊓ I s).map π)]

theorem cfun_lc {M : Type*} (χ : D.ΓH → M) (hχc : IsLocallyConstant χ) (t : T) (s : S) :
    IsLocallyConstant (D.cfun χ t s) :=
  hχc.comp_continuous (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)

theorem cfun_add {M : Type*} [AddCommGroup M] (χ : D.ΓH → M) (hχ : ∀ a b, χ (a * b) = χ a + χ b) (t : T)
    (s : S) (a b : D.J s) : D.cfun χ t s (a * b) = D.cfun χ t s a + D.cfun χ t s b := by
  simp only [cfun]
  rw [← hχ]
  congr 1
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  group

theorem tOf_unique (s : S) (q : Γ.map π) (t : T) (ht : D.sh t = s)
    (htq : (π (D.x t))⁻¹ * (q : Gf) ∈ (Γ ⊓ I s).map π) : D.tOf s q = t :=
  (D.hrep s q q.2).unique (D.tOf_spec s q) ⟨ht, htq⟩

theorem tOf_eq_iff (s' s : S) (p q : Γ.map π) :
    D.tOf s' p = D.tOf s q ↔ s' = s ∧ (q : Gf)⁻¹ * p ∈ (Γ ⊓ I s).map π := by
  constructor
  · intro h
    have h1 := D.tOf_spec s' p
    have h2 := D.tOf_spec s q
    rw [h] at h1
    have hs : s' = s := h1.1.symm.trans h2.1
    refine ⟨hs, ?_⟩
    rw [hs] at h1
    have := Subgroup.mul_mem _ (Subgroup.inv_mem _ h2.2) h1.2
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  · rintro ⟨rfl, h⟩
    refine D.tOf_unique s' p _ (D.tOf_spec s' q).1 ?_
    have := Subgroup.mul_mem _ (D.tOf_spec s' q).2 h
    rwa [mul_assoc, mul_inv_cancel_left] at this

theorem tOf_inv_eq_iff (s' s : S) (p q : Γ.map π) :
    D.tOf s' p⁻¹ = D.tOf s q ↔ s' = s ∧ (p : Gf) * q ∈ (Γ ⊓ I s).map π := by
  rw [D.tOf_eq_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h' : (q : Gf)⁻¹ * (p : Gf)⁻¹ ∈ (Γ ⊓ I s).map π := h
    have := Subgroup.inv_mem _ h'
    rwa [mul_inv_rev, inv_inv, inv_inv] at this
  · show (q : Gf)⁻¹ * (p : Gf)⁻¹ ∈ (Γ ⊓ I s).map π
    have := Subgroup.inv_mem _ h
    rwa [mul_inv_rev] at this

variable [DecidableEq T]

theorem sum_glob (s' s : S) (q : Γ.map π) :
    ∑ p : Γ.map π, single (p : Gf) (if D.tOf s' p⁻¹ = D.tOf s q then (1 : Λ) else 0) =
      if s' = s then nrmS Λ ((Γ ⊓ I s).map π) * single (q : Gf)⁻¹ 1 else 0 := by
  split_ifs with hs
  · rw [← sum_single_ind (Γ.map π) ((Γ ⊓ I s).map π) (Subgroup.map_mono inf_le_left) q q.2]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    classical
    exact if_congr ((D.tOf_inv_eq_iff s' s p q).trans (and_iff_right hs)) rfl rfl
  · exact Finset.sum_eq_zero fun (p : Γ.map π) _ => by
      rw [if_neg fun h => hs ((D.tOf_inv_eq_iff s' s p q).1 h).1, single_zero]

end ResDat

end Dat

end

end PerfectCx
end RamanujanPetersson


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

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ] (G : EtSh Λ U)

/-- The morphism of short exact sequences `bdSC ⟶ injPres` (identity on `X₁`). -/
def bdHom : bdSC j G ⟶ injPres (bdSC j G).X₁ where
  τ₁ := 𝟙 _
  τ₂ := rr j G
  τ₃ := rbar j G
  comm₁₂ := by rw [Category.id_comp]; exact (rr_spec j G).symm
  comm₂₃ := (rbar_spec j G).symm

theorem g_bdStk_apply (x : X) (hx : x ∉ Set.range j) (y : stalk Λ (bdQ j G) x) :
    (((geomPtAt x).stalkF Λ).map (bdSC j G).g).hom ((bdStkIso j G x hx).hom.hom y) = y := by
  have hinv : ((geomPtAt x).stalkF Λ).map (bdSC j G).g = (bdStkIso j G x hx).inv :=
    (Iso.comp_hom_eq_id _).1 (g_bdStk j G x hx)
  rw [hinv]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ y) (bdStkIso j G x hx).hom_inv_id

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] in
theorem gs_res_zero (q : unitSh Λ (P1 k) ⟶ bdQ j G) (v : stalk Λ ((res j Λ).obj (unitSh Λ (P1 k))) (genPt A)) :
    gs A ((res j Λ).map (q ≫ rbar j G)) v = 0 := by
  rw [Functor.map_comp, (isZero_res_bdQ j G).eq_of_src ((res j Λ).map (rbar j G)) 0, comp_zero]
  exact gs_zero_apply A v

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelVb =====
section

/-!
# S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections

* `bdStk_g_apply`, `sp_unit`, **`sp_glob`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
/-- `bdStkIso` inverts `g_s̄`. -/
theorem bdStk_g_apply (x : P1 k) (hx : x ∉ Set.range j) (w : stalk Λ ((push j Λ).obj G) x) :
    (bdStkIso j G x hx).hom.hom ((((geomPtAt x).stalkF Λ).map (bdSC j G).g).hom w) = w := by
  have hinv : ((geomPtAt x).stalkF Λ).map (bdSC j G).g = (bdStkIso j G x hx).inv :=
    (Iso.comp_hom_eq_id _).1 (g_bdStk j G x hx)
  rw [hinv]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ w) (bdStkIso j G x hx).inv_hom_id

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_GOS_B_Cot3 =====
section

/-!
# S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula

* `degD_con`: if `Σ_{Q | P} e_Q deg Q = n deg P` for every `P`, then `deg (con D) = n deg D`;
* **`riemannHurwitz_data`**: `2 g_L - 2 ℓ_L(0) = n (2 g_K - 2 ℓ_K(0)) + deg d`.
-/

set_option autoImplicit false

noncomputable section

open WithZero RamanujanPetersson.RR

namespace RamanujanPetersson.GOS

variable {Fq K L ιK ιL : Type*} [Field Fq] [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
  [Algebra K L]

namespace Cotrace

variable {dK : Data Fq K ιK} {dL : Data Fq L ιL} (c : Cotrace dK dL)

/-- `deg (con D) = n deg D` when `Σ_{Q | P} e_Q deg Q = n deg P` for every `P`. -/
theorem degD_con {n : ℤ}
    (hdeg : ∀ P, ∑ Q ∈ (c.fib_finite P).toFinset, (c.e Q : ℤ) * dL.deg Q = n * dK.deg P)
    (D : ιK →₀ ℤ) : dL.degD (c.con D) = n * dK.degD D := by
  induction D using Finsupp.induction_linear with
  | zero => rw [con_zero, dL.degD_zero, dK.degD_zero, mul_zero]
  | add D E hD hE => rw [con_add, dL.degD_add, dK.degD_add, hD, hE, mul_add]
  | single P m =>
    rw [con_single, degD_finset_sum, dK.degD_single]
    simp only [dL.degD_single]
    calc ∑ Q ∈ (c.fib_finite P).toFinset, (c.e Q : ℤ) * m * dL.deg Q
        = m * ∑ Q ∈ (c.fib_finite P).toFinset, (c.e Q : ℤ) * dL.deg Q := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Q _ => by ring
      _ = n * (m * dK.deg P) := by rw [hdeg]; ring

end Cotrace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Lefschetz_ChartE2 =====
section

/-!
# S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover

`E ⊆ K_U` a finite subextension of `K̄`, `k' = Kc 𝔽_q E`. Value lemmas for `jE`, `theta`, `pi1CongrEquiv`
(proved generically, never through `equivOfEq` composites), then:
* `thetaE_val`, `uE_smul`: `uE (σ y) = thetaE σ (uE y)`;
* `isIntegral_chartE_iff`: `IsIntegral R_∞(k', E) y ↔ IsIntegral O_∞(𝔽_q) (y : Ē)`; `isIntegral_iotaE_iff`;
* `chartE : proChart(E) ≃+* proChart(K)` (charts over `∞`), `chartE_smul`, `chartE_symm_smul`;
* boundary primes and inertia correspond: `chartQ`/`chartP`, `isBdryPrime_chartQ/P`, `mem_inertia_chartQ_iff`
  (generic forms `isBdryPrime_comap`, `mem_inertia_comap_iff` for any isomorphism of pro-charts).
Concrete `Ideal.inertia` statements on these charts need `(α := proChart ..)` explicitly (else `α` stays a
metavariable: the chart's `Subalgebra.toSemiring` does not unify with `Ring.toSemiring ?_`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ValGen

end ValGen

section EqVal

end EqVal

section CongrVal

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra B K]

theorem equivOfEq_symm_val (h : maxUnram A K = maxUnram B K) (x : maxUnram B K) :
    (((IntermediateField.equivOfEq h).symm x : maxUnram A K) : AlgebraicClosure K) = (x : AlgebraicClosure K) :=
  equivOfEq_symm_coe h x

end CongrVal

section ChartGen

end ChartGen

section ChartE2

/-! ### The chart of `E` over `∞` -/

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_H2Tot =====
section

/-!
# S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius

Given a `ResHyp` `H` (E4S), `H.cokResEquiv : H²K(PC) = coker d¹ ≃ A_Γ = Λ[Gf]_Γ` carries
* the block projection `h2PB ω` to `eBΓ ω` (`eB ω` on `A_Γ`): `cok_h2PB` (via `h2PB_Psi`, checked on `resQ`);
* the twisted Frobenius `h2Op γ ψ^m` to `rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m`: `cokE_h2R`, `h2Op_eq`, `frobH2K_pow`,
  `cokE_frob_pow` (under the hypotheses of `cokResEquiv_frob`; `cokE` = `cokResEquiv` on `H2K`);
* headline `trace_h2_tot`: `Tr(h2PB ω ∘ h2Op γ ψ^m | H²K(PC)) = Tr(eBΓ ω ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section Tot

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S] {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)] (H : ResHyp Λ π Γ I)

theorem eBΓ_mk (ω : Blk (Γ.map π)) (a : MonoidAlgebra Λ Gf) :
    eBΓ Λ π Γ ω (Coinvariants.mk _ a) = Coinvariants.mk _ (eB (Γ.map π) ω a) :=
  rfl

section Op

end Op

end Tot

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_RedPC =====
section

/-!
# S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)

Termwise reductions `redA`, `red1`, `red2` of `PC Λ → PC Λ'` are onto with kernel `t • PC` (`H2All`), commute with
the `Gf`-actions, the Frobenius and the differentials, so `Λ' ⊗ PC Λ i ≃ PC Λ' i` (`pcRed0`, `pcRed1`, `pcRed2`,
compatibilities via `redEquiv_comm`) and the Lefschetz numbers of the Frobenius reduce (`lefschetz_frob_red`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings TensorProduct

noncomputable section

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {Gf : Type} [Group Gf] {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

theorem red1_rho1 (x : Gf) (p : Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) :
    red1 Λ Λ' π Γ (rho1 Λ π Γ S x p) = rho1 Λ' π Γ S x (red1 Λ Λ' π Γ p) :=
  Prod.ext (redZ1_eRep π Γ x p.1) (funext fun s => redA_rRep x (p.2 s))

section Frob

end Frob

section Red

end Red

end

end PerfectCx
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

theorem sum_card_conj_eq [Finite G] {X : Type} (S : Finset X) (f : X → G) (γ : G) :
    ∑ u ∈ S, Nat.card {b : G // b⁻¹ * f u * b = γ} = Nat.card {z : G // z⁻¹ * γ * z = γ} * ptCount S f γ := by
  classical
  unfold ptCount
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_filter_of_ne fun u _ h => ?_).symm.trans (Finset.sum_congr rfl fun u hu => ?_)
  · by_contra hc
    exact h (card_conj_fiber_zero (f u) γ hc)
  · exact card_conj_fiber (f u) γ (Finset.mem_filter.1 hu).2

end Count

section Main

end Main

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_C_HSR =====
section

/-!
# S4-GOS-C, part HSR: the sum of the character of a projective module

For a projective (Higman) representation `ρ` of a finite group on a free finite module over a local ring,
the coinvariants are free finite (`coinv_free_finite_of_proj`, a retract via `[x] ↦ ∑_h E (ρ h x)`) and
**`sum_trace_eq_card_mul_finrank`**: `∑_g Tr(ρ g) = |G| · rank X_G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings Representation

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] [Fintype G]
  {X : Type*} [AddCommGroup X] [Module Λ X]

theorem mk_coinvSecE {ρ : Representation Λ G X} {E : X →ₗ[Λ] X} (hE : IsHigman ρ E) (y : Coinvariants ρ) :
    Coinvariants.mk ρ (coinvSecE ρ E y) = y := by
  induction y using Coinvariants.induction_on with
  | h x =>
    rw [coinvSecE_mk, map_sum]
    conv_rhs => rw [← hE.apply_inv x]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Coinvariants.mk_self_apply]

theorem coinv_free_finite_of_proj [IsLocalRing Λ] [Module.Free Λ X] [Module.Finite Λ X]
    {ρ : Representation Λ G X} (hρ : IsProj ρ) :
    Module.Free Λ (Coinvariants ρ) ∧ Module.Finite Λ (Coinvariants ρ) := by
  obtain ⟨E, hE⟩ := hρ
  exact free_finite_of_retract (i := coinvSecE ρ E) (r := Coinvariants.mk ρ)
    (LinearMap.ext fun y => mk_coinvSecE hE y)

theorem norm_coinvSecE_mk {ρ : Representation Λ G X} {E : X →ₗ[Λ] X} (hE : IsHigman ρ E) (x : X) :
    ∑ g : G, ρ g (coinvSecE ρ E (Coinvariants.mk ρ x)) = ∑ g : G, ρ g x := by
  rw [coinvSecE_mk]
  simp only [map_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ h : G, ∑ g : G, ρ g (E (ρ h x)) = ∑ g : G, ρ g (ρ h⁻¹ (E (ρ h x))) := fun h =>
    Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => by
      simp [map_mul, Module.End.mul_apply, rep_apply_inv_apply])
  rw [Fintype.sum_congr _ _ h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [← map_sum, hE.apply_inv]

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtOrth_FovLine =====
section

/-!
# S4-EtOrth, part 10: FOV-LINE

On `A^1_T × A^1_s` (`pullback (A1.toSpecK K) (A1.toSpecK K)`, first factor `T`, second `s`), for `P l ∈ K[T]` and
`M` lisse on `A^1_T` with free closed stalks of positive finite rank,
`lineSh P l M := swap^* (L_psi(P(T) + s·l(T)) ⊗ pr_T^* M)` (the FOV-REL sheaf `fovSh` over `S = A^1_T`, transported by
the swap of the product compactification). Given `LpsiLin` (COUNT, `N = 1`):
* `isZero_rshriek_zero_line`: `R^0 pr_s! lineSh = 0` (fibrewise S4-EtPD2-A `H^0_c` of a lisse sheaf on `A^1`);
* `subsingleton_hc_line`: `H^n_c(A^1 × A^1, lineSh) = 0` for `n < 2` (FOV-REL + swap);
* **`fovLine`**: `H^0_c(A^1_s, R^1 pr_s! lineSh) = 0` (LOW1).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtLeray Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]

/-- The FOV-LINE sheaf `L_psi(P(T) + s·l(T)) ⊗ pr_T^* M` on `A^1_T × A^1_s` (first factor `T`). -/
abbrev lineSh (P l' : Γ(A1 K, ⊤)) (M : EtSh Λ (A1 K)) :
    EtSh Λ (pullback (A1.toSpecK K) (A1.toSpecK K)) :=
  (pull (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom Λ).obj (fovSh Fq K Λ ψ (A1.toSpecK K) P l' M)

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

variable (K : Type) [Field K] [IsAlgClosed K] {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]
  (hg : g ≫ gS = A1.toSpecK K)

theorem lineMap_fst_swap : lineMap K gS g hg ≫ pullback.fst (A1.toSpecK K) gS =
    (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) := by
  rw [lineMap_fst, pullbackSymmetry_hom_comp_snd]

theorem lineMap_toSpecK : lineMap K gS g hg ≫ pullback.snd (A1.toSpecK K) gS ≫ gS =
    (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) ≫
      A1.toSpecK K := by
  rw [lineMap_snd_assoc, hg, pullbackSymmetry_hom_comp_snd_assoc, pullback.condition]

theorem lineMap_liftT (Q : K[X]) : (lineMap K gS g hg).appTop.hom (liftT K gS Q) =
    (pullback.fst (A1.toSpecK K) (A1.toSpecK K)).appTop.hom (γA K[X] Q) := by
  rw [liftT, ← appTop_comp_apply, lineMap_fst]

theorem lineMap_liftP (z : Γ(S, ⊤)) : (lineMap K gS g hg).appTop.hom (liftP K gS z) =
    (pullback.snd (A1.toSpecK K) (A1.toSpecK K)).appTop.hom (g.appTop.hom z) := by
  rw [liftP, ← appTop_comp_apply, lineMap_snd, appTop_comp_apply]

end Coord

section Swap

end Swap

section Fam

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (Λ : Type) [CommRing Λ] {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)] (hg : g ≫ gS = A1.toSpecK K)

theorem lineMap_ι : (lineMap K gS g hg).appTop.hom.comp (ιP Fq K gS) =
    (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom.appTop.hom.comp (ιP Fq K (A1.toSpecK K)) := by
  rw [ιOf_comp, ιOf_comp]
  congr 1
  simpa only [Category.assoc] using lineMap_toSpecK K gS g hg

theorem lineMap_famFn (P₀ Q₁ Q₂ : K[X]) (z₁ z₂ : Γ(S, ⊤)) (a₁ b₁ a₂ b₂ : K)
    (h₁ : g.appTop.hom z₁ = γA K[X] (C a₁ + X * C b₁)) (h₂ : g.appTop.hom z₂ = γA K[X] (C a₂ + X * C b₂)) :
    (lineMap K gS g hg).appTop.hom (famFn K gS P₀ Q₁ Q₂ z₁ z₂) =
      (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom.appTop.hom (linP K (A1.toSpecK K)
        (γA K[X] (P₀ + C a₁ * Q₁ + C a₂ * Q₂)) (γA K[X] (C b₁ * Q₁ + C b₂ * Q₂))) := by
  simp only [famFn, linP, map_add, map_mul, lineMap_liftT, lineMap_liftP, h₁, h₂, swap_liftP, swap_tP]
  simp only [← fst_const_eq_snd]
  ring

end Fam

section Line

end Line

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_Lisse2D_Wrap =====
section

/-!
# S4-Lisse2D, part 0: small-type wrappers for `Λ`-linear cohomology isomorphisms

Kernel cost (measured 12-01): every declaration that applies a generic combinator (`LinearEquiv.trans`,
`AddEquiv.toLinearEquiv`, `Basis.map`, ...) at `H^n` / `H^n_c` types with the synthesized `Ext` instances pays
about 7-10 s of kernel type checking (the instance terms carry the whole étale-sheaf abelian structure).
Named instances keep those terms out of later statements:
* scoped instances `hAddG`, `hMod`: `AddCommGroup (H Λ F n)`, `Module Λ (H Λ F n)` (definitionally the
  synthesized ones);
* `HisoW`, `pbcW`: `HisoL` and `pbcEquivL` restated with these instances;
* `hcMapU_smul`: `hcMapU (r • 𝟙)` is multiplication by `r`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLin RamanujanPetersson.EtArithA

universe u

/-- `H^n(X, F)` as a `Λ`-module (named). -/
scoped instance (priority := 10000) hMod {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (F : EtSh Λ X) (n : ℕ) :
    Module Λ (H Λ F n) := inferInstance

end RamanujanPetersson.Lisse2D

end

end


