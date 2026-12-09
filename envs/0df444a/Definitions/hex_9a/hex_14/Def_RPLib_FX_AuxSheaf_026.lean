-- Prove2me | Definitions.hex_9a.hex_14.Def_RPLib_FX_AuxSheaf_026
-- name    : RPLib_FX_AuxSheaf_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:29:23.361662+00:00
-- url     : https://prove2.me/theorems/9a14a6bf-83e5-5b6a-91b2-a25e025e5da1
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 026
-- statement:
--   File 026 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_K4M`: S4-AuxSheaf L2 (K4C discharge): the fibrewise count for `F` with an arithmetic model
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_2a.hex_f7.Def_RPLib_FX_AuxSheaf_025

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 026

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AuxSheaf_K4M`: S4-AuxSheaf L2 (K4C discharge): the fibrewise count for `F` with an arithmetic model
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AuxSheaf_K4M =====
section

/-!
# S4-AuxSheaf L2 (K4C discharge): the fibrewise count for `F` with an arithmetic model

**`k4c_of_model`**: for `F` lisse on `A¹_K` with generic stalk free of rank `r` whose fibre representation has an
arithmetic model with `∞`-breaks `< N` over every finite `k' ⊇ 𝔽_q` in `K` (`ModelRep`), `K4C` holds with rank
`r(N-1)`: `H¹_c(A¹_K, F ⊗ L_ψ(T^N + aT + bT^e))` is free of rank `r(N-1)` for all `a, b ∈ K`
(`h1cEquivL`, the stalk twist `isEquivariant_tensLpsi`, and `basis_h1c_twist_K`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.AuxSheaf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtLpsi RamanujanPetersson.ArtinSchreier RamanujanPetersson.Lisse2D

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- **K4C from an arithmetic model**: `H¹_c(A¹_K, F ⊗ L_ψ(T^N + aT + bT^e))` is free of rank `r(N-1)`. -/
theorem k4c_of_model (p : ℕ) [Fact p.Prime] [CharP Fq p] [IsLocalRing Λ] (F : EtSh Λ (A1 K)) (hF : IsLisse Λ F)
    (N e : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ p ∣ N) (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (n : ℕ)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) (hψ : ∃ a, IsUnit (ψ a - 1)) (lam : Λ)
    (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam}) (r : ℕ)
    (hFη : Nonempty (Module.Basis (Fin r) Λ (stalk Λ F (GenBr.genPt K[X]))))
    (hmod : ∀ (k' : Type) [Field k'] [Fintype k'] [CharP k' p] [DecidableEq (RatFunc k')] [Algebra Fq k']
      [Algebra k' K] [IsScalarTower Fq k' K] [Algebra.IsAlgebraic k' K],
      ModelRep p k' K (FractionRing K[X]) (EssSurj.fibRep K[X] (FractionRing K[X]) F hF) N) :
    K4C Fq K Λ ψ F N e (r * (N - 1)) := by
  intro a b
  obtain ⟨bW⟩ := hFη
  obtain ⟨B⟩ := basis_h1c_twist_K Fq K (FractionRing K[X]) p (X ^ N + C a * X + C b * X ^ e)
    (natDegree_g2 K N e a b hN he) (by omega) hpN l hl n hΛ ψ hψ lam hlam _ hmod bW
  have hFL := hF.tens (isLisse_Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (X ^ N + C a * X + C b * X ^ e)))
  have hS : ∀ y, y ∈ ({P1.infPt K} : Finset (P1 K)) ↔ y ∉ Set.range (chartA1 K) := fun y => by
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact P1.infPt_not_mem_range K
    · intro h
      by_contra h'
      exact h ((P1.mem_range_chartA1_iff K y).2 h')
  exact ⟨(B.reindex (finCongr (by simp))).map
    ((RelDat.h1cEquivL (chartA1 K) (FractionRing K[X]) hFL {P1.infPt K} hS (P1.genPt_mem_range K)).trans
      (mapH1cEquiv _ _ (isEquivariant_tensLpsi Fq K[X] (FractionRing K[X]) Λ ψ _ F hF hFL))).symm⟩

end RamanujanPetersson.AuxSheaf

end

end


