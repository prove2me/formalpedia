-- Prove2me | Definitions.hex_51.hex_fb.Def_RPLib_FX_Lisse2D_179
-- name    : RPLib_FX_Lisse2D_179
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:34:51.759199+00:00
-- url     : https://prove2.me/theorems/51fb3da9-9e48-5df5-bad1-430663a8e746
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 179
-- statement:
--   File 179 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtOrth_LineInst`: S4-EtOrth, part 28: the named FOV-LINE instances (a)-(d)
--   * `S4.Def_RP_EtOrth_FreeE`: S4-EtOrth, part 25: **COUNT** `H⁰_c(A¹_K, L_ψ(f)) = 0` and `H¹_c(A¹_K, L_ψ(f))` free of rank `N - 1`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_1b.hex_1f.Def_RPLib_FX_Lisse2D_178

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 179

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtOrth_LineInst`: S4-EtOrth, part 28: the named FOV-LINE instances (a)-(d)
* `S4.Def_RP_EtOrth_FreeE`: S4-EtOrth, part 25: **COUNT** `H⁰_c(A¹_K, L_ψ(f)) = 0` and `H¹_c(A¹_K, L_ψ(f))` free of rank `N - 1`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtOrth_LineInst =====
section

/-!
# S4-EtOrth, part 28: the named FOV-LINE instances (a)-(d)

Over `K` algebraically closed and algebraic over `F_q`, `Λ` finite with `l^m Λ = 0`, `(l : K) ≠ 0`
(LPSI-LIN `lpsiLin` discharges the `LpsiLin` hypothesis):
* **`fovLine_G2`** (a): `H⁰_c(A¹_s, g^* R¹ pr_! L_ψ(T^N + z₁·T + z₂·T^e)) = 0` on `A¹_T × S`, for every line
  `g : A¹_s ⟶ S` over `K` with `g^* z_i = a_i + s·b_i` (`e = 2`, or `3` in characteristic 2);
* **`fovLine_K6`** (b): the same with `L_ψ(...) ⊗ pr_T^* F`, `F` lisse on `A¹` with free closed stalks;
* **`fovLine_K7`** (c): `H⁰_c(A¹_s, R¹ pr_s! (L_ψ(s·T^N) ⊗ pr_T^* F)) = 0`;
* **`fovLine_NFT`** (d): `H⁰_c(A¹_y, R¹ pr_y! (L_ψ(x·y) ⊗ pr_x^* G)) = 0` (`H⁰_c(A¹, NFT G) = 0`);
* `unitSh_closed_basis`: stalks of `Λ_{A¹}` are free of rank one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtLpsi

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Fam

variable {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]
  (hg : g ≫ gS = A1.toSpecK K)

include p hl hΛ hg in
/-- **FOV-LINE (a), G2 lines**: on `A¹_T × S`, `H⁰_c(A¹_s, g^* R¹ pr_! L_ψ(T^N + z₁·T + z₂·T^e)) = 0` for every
line `g : A¹_s ⟶ S` over `K` with `g^* z_i = a_i + s·b_i`. -/
theorem fovLine_G2 (N e : ℕ) (z₁ z₂ : Γ(S, ⊤)) (a₁ b₁ a₂ b₂ : K)
    (h₁ : g.appTop.hom z₁ = γA K[X] (C a₁ + X * C b₁)) (h₂ : g.appTop.hom z₂ = γA K[X] (C a₂ + X * C b₂)) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ ((pull g Λ).obj ((((A1.cpt K).baseChange gS).Rshriek Λ 1).obj
      (famSh Fq K Λ ψ gS (famFn K gS (X ^ N) X (X ^ e) z₁ z₂) (unitSh Λ (A1 K))))) 0) :=
  fovLine_famFn Fq K Λ ψ p l hl m hΛ gS g hg (lpsiLin Fq K Λ ψ l hl m hΛ) _ isLisse_unitSh
    (fun x _ => unitSh_closed_basis K Λ x) _ _ _ z₁ z₂ a₁ b₁ a₂ b₂ h₁ h₂

end Fam

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_FreeE =====
section

/-!
# S4-EtOrth, part 25: **COUNT** `H⁰_c(A¹_K, L_ψ(f)) = 0` and `H¹_c(A¹_K, L_ψ(f))` free of rank `N - 1`

For `K` algebraically closed and algebraic over `𝔽_q`, `f ∈ K[T]` of degree `N ≥ 1` with `p ∤ N`, and `Λ` a finite
local ring with principal maximal ideal, killed by `l^n` (`l ≠ p`), with `ψ a - 1` a unit for some `a`:
**`lpsiCount`**. `H⁰_c` is S4-EtPD2-A; `H¹_c` goes through `h1cLpsiEquiv` (étale ↔ `π₁`), `lpsi_trace` to the finite
field `F = 𝔽_q(coefficients of f)` (**`basis_lpsi_K`**), `lpsi_phiG`/`h1cA1` (`k[X]` ↔ `R_fin`) and the `π₁`-model
freeness `basis_h1c_asRepW` (**`basis_h1c_kX`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPD2A

section AS

end AS

section One

end One

section Field

end Field

section Main

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- **COUNT** (`M = Λ`): for `f ∈ K[T]` of degree `N ≥ 1` with `p ∤ N`, `H⁰_c(A¹_K, L_ψ(f)) = 0` and
`H¹_c(A¹_K, L_ψ(f))` is free of rank `N - 1` over a finite local `Λ` with principal maximal ideal. -/
theorem lpsiCount [IsLocalRing Λ] (f : K[X]) (h1 : 1 ≤ f.natDegree) (hpN : ¬ ringChar Fq ∣ f.natDegree)
    (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (n : ℕ) (hΛ : ((l ^ n : ℕ) : Λ) = 0)
    (hψ : ∃ a, IsUnit (ψ a - 1)) (lam : Λ) (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam}) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f)) 0) ∧
      Nonempty (Module.Basis (Fin (f.natDegree - 1)) Λ
        ((A1.cpt K).Hc Λ Set.univ (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f)) 1)) := by
  haveI : Nonempty (EtCompact.RelDat.Bd (chartA1 K)) := ⟨⟨P1.infPt K, P1.infPt_not_mem_range K⟩⟩
  have hS : ∀ y, y ∈ ({P1.infPt K} : Finset (P1 K)) ↔ y ∉ Set.range (chartA1 K) := fun y => by
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact P1.infPt_not_mem_range K
    · intro h
      by_contra h'
      exact h ((P1.mem_range_chartA1_iff K y).2 h')
  refine ⟨P1.subsingleton_hc_zero_lisse (chartA1 K) (isLisse_Lpsi Fq Λ ψ _ _ _), ?_⟩
  obtain ⟨B⟩ := basis_lpsi_K Fq K (FractionRing K[X]) f h1 hpN l hl n hΛ ψ hψ lam hlam
  exact ⟨B.map (h1cLpsiEquiv (chartA1 K) (FractionRing K[X]) Fq Λ ψ f {P1.infPt K} hS
    (P1.genPt_mem_range K)).symm⟩

end Main

end RamanujanPetersson.EtOrth

end

end


