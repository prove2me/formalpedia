-- Prove2me | Definitions.hex_6d.hex_eb.Def_RPLib_FX_AuxSheaf_024
-- name    : RPLib_FX_AuxSheaf_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:22:42.213123+00:00
-- url     : https://prove2.me/theorems/6debbd32-2c99-5a36-a13c-a9561174a661
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 024
-- statement:
--   File 024 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_TwKx`: S4-AuxSheaf L2j-a: `H¹_c(π₁(A¹_k), ρ ⊗ L_ψ(f₀))` is free of rank `r(N-1)` for an arithmetic model `ρ`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_58.hex_13.Def_RPLib_FX_AuxSheaf_023

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 024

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

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

include p in
/-- **L2j-a**: `H¹_c(π₁(k[X]), twistL ρ_W (lpsiChar f₀))` is free of rank `r(N-1)` for an arithmetic model of `ρ_W`
over `𝔽_q` with trivial `∞`-upper-numbering action from `N` on. -/
theorem basis_h1c_twist_kX (f0 : Fq[X]) {N : ℕ} (hdeg : f0.natDegree = N) (h1N : 1 ≤ N) (hpN : ¬ p ∣ N)
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ]
    (n : ℕ) (hΛ : ((l ^ n : ℕ) : Λ) = 0) (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1)) (lam : Λ)
    (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam}) [AddCommGroup W] [Module Λ W]
    {M1 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M1]
    [IsGalois (RatFunc Fq) M1] (hM1 : M1 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) W)
    (hρ : ∀ P : HeightOneSpectrum (infChart Fq M1), ∀ σ ∈ ((covM Fq hM1).infRamFn Fq M1 P).upper N, ρ σ.1 = 1)
    (ρW : Representation Λ (Pi1 k[X] FK) W)
    (hfib : ∀ σ, ρW σ = ρ (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1 (phiG p Fq k FK σ)))
    {ι : Type} [Fintype ι] (b : Module.Basis ι Λ W) :
    Nonempty (Module.Basis (Fin (Fintype.card ι * (N - 1))) Λ
      (H1c (twistL ρW (lpsiChar Fq k[X] FK ψ (f0.map (algebraMap Fq k)))) (⊤ : Subgroup (Pi1 k[X] FK))
        (fun b : EtCompact.RelDat.Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1))) := by
  classical
  obtain ⟨e, -, hq⟩ := FiniteField.card Fq p
  haveI : CharP (RatFunc Fq) p := charP_RF Fq p
  haveI hfin := finite_bdryS (Fq := Fq) (F := RatFunc Fq) hq e.pos
  letI := @Fintype.ofFinite _ hfin
  have hf : algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (algebraMap Fq[X] (Rfin Fq (RatFunc Fq)) f0) =
      algebraMap Fq[X] (RatFunc Fq) f0 :=
    (IsScalarTower.algebraMap_apply Fq[X] (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f0).symm
  have hdeg' : (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
      (algebraMap Fq[X] (Rfin Fq (RatFunc Fq)) f0)).intDegree = N := by
    rw [hf, RatFunc.intDegree_polynomial, hdeg]
  have hc : Nat.Coprime N (Fintype.card Fq) := by
    rw [hq]
    exact Nat.Coprime.pow_right _ (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hpN).symm
  set fR := algebraMap Fq[X] (Rfin Fq (RatFunc Fq)) f0 with hfR
  have h := isASGen Fq fR hdeg' h1N hc
  obtain ⟨B⟩ := basis_h1c_twist Fq hq e.pos hM1 (asMf_mem Fq fR) (sup_mem_unramSet _ _ hM1 (asMf_mem Fq fR)) h1
    (asMf_le Fq fR) (sup_le h1 (asMf_le Fq fR)) l hlq n hΛ lam hlam ρ (asChi Fq fR h ψ)
    (exists_asChi_ne_one Fq fR h ψ hψ) (asChi_unit Fq fR h ψ l n hΛ hlq) h hρ b
  have heq : twistL ρW (lpsiChar Fq k[X] FK ψ (f0.map (algebraMap Fq k))) =
      (twR Fq h1 (asMf_le Fq fR) ρ (asChi Fq fR h ψ)).comp (phiG p Fq k FK) := by
    ext σ v
    have hc1 : lpsiChar Fq k[X] FK ψ (f0.map (algebraMap Fq k)) σ =
        asChi Fq fR h ψ (asPi Fq fR (phiG p Fq k FK σ)) := by
      have hl := congrArg (fun R : Representation Λ (Pi1 k[X] FK) Λ => R σ 1) (lpsi_phiG p Fq k FK f0 fR hf ψ)
      rw [lpsi_eq_asRepL Fq fR h ψ] at hl
      change lpsiChar Fq k[X] FK ψ (f0.map (algebraMap Fq k)) σ * 1 =
        asChi Fq fR h ψ (asPi Fq fR (phiG p Fq k FK σ)) * 1 at hl
      rwa [mul_one, mul_one] at hl
    rw [twistL_apply, hfib σ, hc1]
    rfl
  rw [heq]
  exact ⟨B.map (h1cA1 p Fq k FK _).symm⟩

end Kx

section Model

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end Model

section KLevel

end KLevel

end RamanujanPetersson.AuxSheaf

end

end


