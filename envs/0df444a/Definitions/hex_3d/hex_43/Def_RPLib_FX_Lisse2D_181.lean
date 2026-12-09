-- Prove2me | Definitions.hex_3d.hex_43.Def_RPLib_FX_Lisse2D_181
-- name    : RPLib_FX_Lisse2D_181
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:38:48.959332+00:00
-- url     : https://prove2.me/theorems/3d43b9fc-652a-57b5-a3d0-a62d53f0740b
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 181
-- statement:
--   File 181 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lisse2D_G2`: S4-Lisse2D, part 3: the G2 SUB-GATE (decision R27)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_42.hex_c5.Def_RPLib_FX_Lisse2D_180

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 181

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lisse2D_G2`: S4-Lisse2D, part 3: the G2 SUB-GATE (decision R27)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lisse2D_G2 =====
section

/-!
# S4-Lisse2D, part 3: the G2 SUB-GATE (decision R27)

On `A^2_K = Spec K[z₀, z₁]` (`K` algebraically closed, algebraic over `F_q`), with `pr : A^1_T × A^2 ⟶ A^2` and
`G_q := R^q pr_! L_ψ(T^N + z₀·T + z₁·T^e)` (`e < N`, `p ∤ N`; the G2 family is `e = 2`, or `e = 3` in
characteristic 2):
* **`g2_stalk_basis`**: at every `K`-rational geometric point the stalk of `G_1` is free of rank `N - 1`
  (`rshriekStalkA1L`, `fibFamIso`, S4-EtOrth COUNT `lpsiCount`);
* **`g2_isLisse`**: `G_1` is lisse (S4-EtFinite LISSE-SURF `isLisse_of_lines`, line hypothesis S4-EtOrth FOV-LINE (a)
  `fovLine_G2`);
* **`g2_subgate`**: `G_1` lisse with free closed stalks of rank `N - 1`, `G_0 = 0`, `G_q = 0` for `q ≥ 3`.
  (`G_2 = 0` is clause G2b, owner S4-EtH2-W.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite

section Coord

end Coord

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)

include p hl in
/-- **G2 SUB-GATE (decision R27).** `R^1 pr_! L_ψ(T^N + z₀·T + z₁·T^e)` on `A^2_K` is lisse with free closed stalks of
rank `N - 1`, `R^0 = 0` and `R^q = 0` for `q ≥ 3` (`R^2 = 0` is clause G2b, owner S4-EtH2-W). -/
theorem g2_subgate [IsLocalRing Λ] (N e : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ ringChar Fq ∣ N)
    (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (hψ : ∃ a, IsUnit (ψ a - 1)) (lam : Λ)
    (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam}) :
    IsLisse Λ (g2R Fq K Λ ψ N e 1) ∧
      (∀ y : AnP K 2, IsClosed ({y} : Set (AnP K 2)) →
        Nonempty (Module.Basis (Fin (N - 1)) Λ (((geomPtAt y).stalkF Λ).obj (g2R Fq K Λ ψ N e 1)))) ∧
      IsZero (g2R Fq K Λ ψ N e 0) ∧ ∀ q : ℕ, 3 ≤ q → IsZero (g2R Fq K Λ ψ N e q) := by
  have hΛ := smul_eq_zero_of_cast hΛ'
  refine ⟨g2_isLisse Fq K Λ ψ p l hl m N e hN he hpN hΛ' hψ lam hlam, fun y hy => ?_,
    isZero_rshriek_zero_fam Fq K Λ ψ p l hl m hΛ (AnP.toSpecK K 2) _ _ isLisse_unitSh, fun q hq => ?_⟩
  · have := isIso_geomPtAt (AnP.toSpecK K 2) y hy
    exact g2_stalk_basis Fq K Λ ψ p l hl m N e hN he hpN hΛ' hψ lam hlam (geomPtAt y)
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
    exact isZero_rshriek_fam_add_three Fq K Λ ψ p l hl m hΛ (AnP.toSpecK K 2) _ _ q'

end RamanujanPetersson.Lisse2D

end

end


