-- Prove2me | Definitions.hex_71.hex_1f.Def_RPLib_FX_AuxSheaf_027
-- name    : RPLib_FX_AuxSheaf_027
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:30:54.845278+00:00
-- url     : https://prove2.me/theorems/711fcb7a-05c8-5d86-8f49-0a9dc86568ba
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 027
-- statement:
--   File 027 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_K6M`: S4-AuxSheaf L2 headline: K6 for `F` with an arithmetic model
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_3a.hex_c5.Def_RPLib_FX_AuxSheaf_016
import Definitions.hex_9a.hex_14.Def_RPLib_FX_AuxSheaf_026

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 027

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AuxSheaf_K6M`: S4-AuxSheaf L2 headline: K6 for `F` with an arithmetic model
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AuxSheaf_K6M =====
section

/-!
# S4-AuxSheaf L2 headline: K6 for `F` with an arithmetic model

**`k6_of_model`**: for `F` lisse on `A¹_K` with free closed stalks, generic stalk free of rank `r`, all `∞`-breaks
`< N` (`UpperTriv K F N`) and an arithmetic model with `∞`-breaks `< N` over every finite `k' ⊇ 𝔽_q` in `K`
(`ModelRep`), Katz's auxiliary sheaf `G_1 = R¹pr_!(pr_T^* F ⊗ L_ψ(T^N + z₀T + z₁T^e))` on `A²_K` is lisse with
closed stalks free of rank `r(N-1)`, and `G_0 = G_2 = 0`, `G_q = 0` for `q ≥ 3`
(`k6_of_count` with `K4C` from `k4c_of_model`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.AuxSheaf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Lisse2D RamanujanPetersson.EtH2W RamanujanPetersson.ArtinSchreier

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- **K6 from an arithmetic model**: `G_1` is lisse with closed stalks free of rank `r(N-1)`; the other
`G_q` vanish. -/
theorem k6_of_model (p : ℕ) [Fact p.Prime] [CharP Fq p] [ExpChar K p] [PerfectRing K p] [IsLocalRing Λ]
    (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N e : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ p ∣ N) (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (n : ℕ)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) (hψ : ∃ a, IsUnit (ψ a - 1)) (lam : Λ)
    (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam}) (r : ℕ)
    (hFη : Nonempty (Module.Basis (Fin r) Λ (stalk Λ F (GenBr.genPt K[X]))))
    (hFb : UpperTriv K F (N : ℚ))
    (hmod : ∀ (k' : Type) [Field k'] [Fintype k'] [CharP k' p] [DecidableEq (RatFunc k')] [Algebra Fq k']
      [Algebra k' K] [IsScalarTower Fq k' K] [Algebra.IsAlgebraic k' K],
      ModelRep p k' K (FractionRing K[X]) (EssSurj.fibRep K[X] (FractionRing K[X]) F hFl) N) :
    IsLisse Λ (auxR Fq K Λ ψ F N e 1) ∧
      (∀ y : AnP K 2, IsClosed ({y} : Set (AnP K 2)) →
        Nonempty (Module.Basis (Fin (r * (N - 1))) Λ
          (((geomPtAt y).stalkF Λ).obj (auxR Fq K Λ ψ F N e 1)))) ∧
      IsZero (auxR Fq K Λ ψ F N e 0) ∧ IsZero (auxR Fq K Λ ψ F N e 2) ∧
      ∀ q : ℕ, 3 ≤ q → IsZero (auxR Fq K Λ ψ F N e q) :=
  k6_of_count Fq K Λ ψ p l hl n hΛ F hFl hF N e (r * (N - 1)) hN he (by rwa [ringChar.eq Fq p]) hψ hFb
    (k4c_of_model Fq K Λ ψ p F hFl N e hN he hpN l hl n hΛ hψ lam hlam r hFη hmod)

end RamanujanPetersson.AuxSheaf

end

end


