-- Prove2me | Definitions.hex_12.hex_e0.Def_RPLib_FX_Lisse2D_155
-- name    : RPLib_FX_Lisse2D_155
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:14:00.249568+00:00
-- url     : https://prove2.me/theorems/12e0fd67-a88b-5886-8ee4-bd343cfbb966
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 155
-- statement:
--   File 155 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaCube`: Unit S4-ThetaCube (Theta B, lemmas L40-L42 of `S4_COREB_ROUTE.md` section 3): umbrella
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_fb.hex_47.Def_RPLib_FX_Lisse2D_154

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 155

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaCube`: Unit S4-ThetaCube (Theta B, lemmas L40-L42 of `S4_COREB_ROUTE.md` section 3): umbrella
-/

set_option autoImplicit false

-- ===== S4.Def_RP_ThetaCube =====
section

/-!
# Unit S4-ThetaCube (Theta B, lemmas L40-L42 of `S4_COREB_ROUTE.md` section 3): umbrella

For an algebraically closed `K` and a function field `F/K` of genus `g > 0`, with `J = Jac K F`:
* **`exists_cubePrincipal`**: for an infinite place `P0` and a generic `x0 ∉ W`, a positive multiple of the cube divisor
  `cubeZ P0 x0` on `J^3` is principal (`CubePrincipal`, the theorem of the cube for `Θ`). The proof pulls back along
  `Φ3 : X1^{3g} ⟶ J^3` (D-B4, `cube_PP`), descends the seven determinants through their Gram matrices (D-C1,
  `cubePrincipal_gram`), and picks the auxiliary data generically (D-C3: `exists_m_x0`, `exists_fR_HS`);
* **`degPoly_D`**: the inputs of S4-DegPoly for `c G := (polyEnd π G)^* D'`, `D' = τ_{x0}^* Θ + (τ_{x0} ∘ [-1])^* Θ`,
  `I := formTh K F g hdim`: `(D'^g) > 0` (`hD`), `hproj`, the quadratic relation `hquad` (from the cube relation via
  `DegPoly.quad_of_cube`), and `hzero`, unconditionally.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Main

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **The theorem of the cube for `Θ`** (L41): some `x0 ∉ W` has `CubePrincipal P0 x0`. -/
theorem exists_cubePrincipal (hg : 0 < genusFK K F) :
    ∃ (P0 : Place K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F), pt (Jac K F) x0 ∉ W P0 ∧ CubePrincipal P0 x0 := by
  obtain ⟨v⟩ := PlacesK.nonempty_infPlace K F
  obtain ⟨W0, hW⟩ := exists_isCanonicalFK (K := K) (F := F)
  obtain ⟨cK, hcK⟩ := exists_cK (Sum.inr v) hW
  obtain ⟨c2, hc2⟩ := exists_c2 (K := K) (F := F) (Sum.inr v)
  obtain ⟨m, x0, hm0, hmm, hx0, hx0g⟩ := exists_m_x0 (Sum.inr v) cK c2 hg hW hc2
  obtain ⟨q0, hq0⟩ := exists_kPl_eq hg (Sum.inr v) (Sum.inr v)
  have hβ : ∀ b : Fin 3, (blk (3 * genusFK K F) (b3 (genusFK K F)) {b}).card = genusFK K F :=
    card_blk3 (genusFK K F)
  have := isDominant_Phi3 (Sum.inr v) hg (3 * genusFK K F) (b3 (genusFK K F)) hβ
  have hn : 0 < 3 * genusFK K F := by omega
  have hfR := fun S => exists_fR_HS (Sum.inr v) (fun P => Sum.inl_ne_inr) (3 * genusFK K F) (b3 (genusFK K F)) S
    (le_refl (genusFK K F)) hg
  choose fR hfH hli using hfR
  have hd : ((Multiplicative.toAdd (jacPicEquiv K F c2⁻¹) : Pic0K K F) : PicK K F) =
      thetaK K F - (genusFK K F : ℤ) • clsK K F (Finsupp.single (Sum.inr v) 1) := by
    rw [map_inv, toAdd_inv, AddSubgroup.coe_neg, hc2, neg_sub]
  refine ⟨Sum.inr v, x0, hx0g.1.1, cubePrincipal_gram (Sum.inr v) hg (3 * genusFK K F) (b3 (genusFK K F))
    (surjective_Phi3 (Sum.inr v) hg _ _ hβ) hβ x0 c2⁻¹ hd m fR
    (fun S i l => ord_nonneg_of_mem_LFK (hfH S l) (HS_apply_ne _ _ _ S _ (hm0 i)))
    (fun S => detPP_ne_zero (Sum.inr v) hg hW _ hn _ x0 cK c2 m q0 hq0 hm0 hmm hcK hc2 hx0 hx0g _ hfH hli S)
    (cube_PP (Sum.inr v) hg hW _ _ x0 cK c2 m q0 hq0 hm0 hmm hcK hc2 hx0 hx0g _ hfH hli)⟩

end Main

end RamanujanPetersson.ThetaCube


end


