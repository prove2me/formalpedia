-- Prove2me | Definitions.hex_2a.hex_f7.Def_RPLib_FX_AuxSheaf_025
-- name    : RPLib_FX_AuxSheaf_025
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:27:31.334314+00:00
-- url     : https://prove2.me/theorems/2af7544f-f5b7-55e9-8463-e65fd26449a4
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 025
-- statement:
--   File 025 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_TwKx`: S4-AuxSheaf L2j-a: `H¹_c(π₁(A¹_k), ρ ⊗ L_ψ(f₀))` is free of rank `r(N-1)` for an arithmetic model `ρ`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_6d.hex_eb.Def_RPLib_FX_AuxSheaf_024

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 025

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AuxSheaf_TwKx`: S4-AuxSheaf L2j-a: `H¹_c(π₁(A¹_k), ρ ⊗ L_ψ(f₀))` is free of rank `r(N-1)` for an arithmetic model `ρ`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AuxSheaf_TwKx =====
section

/-!
# S4-AuxSheaf L2j-a: `H¹_c(π₁(A¹_k), ρ ⊗ L_ψ(f₀))` is free of rank `r(N-1)` for an arithmetic model `ρ`

For a finite field `𝔽_q`, `f₀ ∈ 𝔽_q[X]` of degree `N ≥ 1` with `p ∤ N`, and a representation `ρ_W` of `π₁(k[X])` on a
free `Λ`-module `W` of rank `r` that comes from a finite Galois cover `M₁` of `𝔽_q(T)` unramified over `R_fin`
(`ρ_W = ρ ∘ resPt ∘ φ`) whose `∞`-upper-numbering group from `N` on acts trivially: **`basis_h1c_twist_kX`**,
`H¹_c(π₁(k[X]), ρ_W ⊗ L_ψ(f₀))` is free of rank `r(N-1)` (`basis_h1c_twist` through `h1cA1`, with the AS cover of
`f₀` as `M₂` and `asChi` as `χ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.AuxSheaf

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a EtOrth
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert

section Kx

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end Kx

section Model

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end Model

section KLevel

variable (Fq K FK : Type) [Field Fq] [Fintype Fq] [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] [Field FK] [Algebra K[X] FK] [IsFractionRing K[X] FK] [Algebra Fq FK]
  [IsScalarTower Fq K[X] FK]

/-- **L2j-b**: `H¹_c(π₁(K[X]), twistL ρ_W (lpsiChar f))` is free of rank `r(N-1)` for `f ∈ K[X]` of degree `N`,
`p ∤ N`, when `ρ_W` has an arithmetic model (`ModelRep`) over every finite `k' ⊇ 𝔽_q` in `K` (used for
`k' = 𝔽_q(coefficients of f)`, through `lpsi_trace`). -/
theorem basis_h1c_twist_K (p : ℕ) [Fact p.Prime] [CharP Fq p] (f : K[X]) {N : ℕ} (hdeg : f.natDegree = N)
    (h1N : 1 ≤ N) (hpN : ¬ p ∣ N) (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) {Λ W : Type} [CommRing Λ]
    [IsLocalRing Λ] [Finite Λ] (n : ℕ) (hΛ : ((l ^ n : ℕ) : Λ) = 0) (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1))
    (lam : Λ) (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam}) [AddCommGroup W] [Module Λ W]
    (ρW : Representation Λ (Pi1 K[X] FK) W)
    (hmod : ∀ (k' : Type) [Field k'] [Fintype k'] [CharP k' p] [DecidableEq (RatFunc k')] [Algebra Fq k']
      [Algebra k' K] [IsScalarTower Fq k' K] [Algebra.IsAlgebraic k' K], ModelRep p k' K FK ρW N)
    {ι : Type} [Fintype ι] (b : Module.Basis ι Λ W) :
    Nonempty (Module.Basis (Fin (Fintype.card ι * (N - 1))) Λ (H1c (twistL ρW (lpsiChar Fq K[X] FK ψ f))
      (⊤ : Subgroup (Pi1 K[X] FK)) (fun b : EtCompact.RelDat.Bd (chartA1 K) => inertP1 FK (chartA1 K) b.1))) := by
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap Fq K).injective _
  let F := IntermediateField.adjoin Fq (f.coeffs : Set K)
  haveI : FiniteDimensional Fq F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : Finite F := Module.finite_of_finite Fq
  letI : Fintype F := Fintype.ofFinite F
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap Fq F).injective _
  haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := Fq) F
  letI : Algebra F FK := ((algebraMap K[X] FK).comp (algebraMap F K[X])).toAlgebra
  haveI : IsScalarTower F K[X] FK := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Fq F FK := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply Fq K[X] FK]
    show _ = algebraMap K[X] FK (algebraMap F K[X] (algebraMap Fq F x))
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, IsScalarTower.algebraMap_apply Fq F K x]
  have hlq : ¬ l ∣ Fintype.card F := by
    obtain ⟨m, hp, hq⟩ := FiniteField.card F p
    rw [hq]
    intro hd
    have hlp := (Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp).1 ((Fact.out : l.Prime).dvd_of_dvd_pow hd)
    apply hl
    rw [hlp]
    exact CharP.cast_eq_zero K _
  obtain ⟨f0, hf0⟩ : ∃ f0 : F[X], f0.map (algebraMap F K) = f := by
    refine (Polynomial.mem_lifts f).1 ((Polynomial.lifts_iff_coeff_lifts f).2 fun i => ?_)
    by_cases hi : f.coeff i = 0
    · exact ⟨0, by rw [map_zero, hi]⟩
    · exact ⟨⟨f.coeff i, IntermediateField.subset_adjoin Fq _ (Polynomial.coeff_mem_coeffs hi)⟩, rfl⟩
  have hdeg0 : f0.natDegree = N := by
    rw [← hdeg, ← hf0, Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective f0]
  obtain ⟨a, ha⟩ := hψ
  obtain ⟨a', ha'⟩ := Algebra.trace_surjective Fq F a
  obtain ⟨M1, _, _, hM1, h1, ρ, hρ, hfib⟩ := hmod F
  have key := basis_h1c_twist_kX p F K FK f0 hdeg0 h1N hpN l hlq n hΛ (traceChar Fq F ψ)
    ⟨a', by rw [traceChar_apply, ha']; exact ha⟩ lam hlam hM1 h1 ρ hρ ρW hfib b
  rw [hf0] at key
  have hchar : lpsiChar F K[X] FK (traceChar Fq F ψ) f = lpsiChar Fq K[X] FK ψ f := by
    ext σ
    have hl2 := congrArg (fun R : Representation Λ (Pi1 K[X] FK) Λ => R σ 1) (lpsi_trace Fq F K[X] FK ψ f)
    change lpsiChar Fq K[X] FK ψ f σ * 1 = lpsiChar F K[X] FK (traceChar Fq F ψ) f σ * 1 at hl2
    rw [mul_one, mul_one] at hl2
    exact hl2.symm
  rwa [hchar] at key

end KLevel

end RamanujanPetersson.AuxSheaf

end

end


