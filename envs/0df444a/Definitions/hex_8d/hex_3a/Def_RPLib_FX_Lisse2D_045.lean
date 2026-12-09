-- Prove2me | Definitions.hex_8d.hex_3a.Def_RPLib_FX_Lisse2D_045
-- name    : RPLib_FX_Lisse2D_045
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:09:47.136591+00:00
-- url     : https://prove2.me/theorems/8d3a2b28-8ebf-5fb4-9f66-e2dae05e4e8b
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 045
-- statement:
--   File 045 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_35.hex_88.Def_RPLib_FX_Lisse2D_034

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 045

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_B_ProjB =====
section

/-!
# S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`

* `addBiprodIso F A B : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B` for an additive functor `F`;
* `hcBiprod`: `H^q_c(G ⊞ G') ≃+ H^q_c(G) × H^q_c(G')`;
* `unitPow Λ Y r = Λ ⊞ (Λ ⊞ ... )` (`r + 1` copies), `hcTensUnitPow`: `H^q_c(G ⊗ f'^* Λ^{r+1}) ≃+ H^q_c(G)^{r+1}`;
* `fibTensIsoGen`: `ι_X^*(F ⊗ f^* K) ≅ ι_X^* F ⊗ f_s^* K'` for `s^* K ≅ K'`;
* **`proj_stalk`**: for `s^* K ≅ Λ^{r+1}`: `(R^q f_!(F ⊗ f^* K))_s ≃+ ((R^q f_! F)_s)^{r+1}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u

section Gen

end Gen

section HcAdd

variable (Λ : Type u) [CommRing Λ] {Y B' : Scheme.{u}} {f' : Y ⟶ B'} (c' : Cpt f')

/-- `H^q_c(G ⊗ f'^* Λ^{r+1}) ≃+ H^q_c(G)^{r+1}`. -/
def hcTensUnitPow (G : EtSh Λ Y) (q : ℕ) : (r : ℕ) →
    (c'.Hc Λ Set.univ (G ⊗ (pull f' Λ).obj (unitPow Λ B' r)) q ≃+ (Fin (r + 1) → c'.Hc Λ Set.univ G q))
  | 0 => (hcTensUnit Λ c' G q).trans (AddEquiv.funUnique (Fin 1) _).symm
  | r + 1 =>
    (hcIso Λ c' (whiskerLeftIso G (addBiprodIso (pull f' Λ) (unitSh Λ B') (unitPow Λ B' r)) ≪≫
      tensBiprodIso G _ _) q).trans ((hcBiprod Λ c' _ _ q).trans
        ((AddEquiv.prodCongr (hcTensUnit Λ c' G q) (hcTensUnitPow G q r)).trans
          (finConsAddEquiv _ r)))

end HcAdd

section Proj

end Proj

end RamanujanPetersson.EtPBC

end

end


