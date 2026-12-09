-- Prove2me | Definitions.hex_21.hex_3b.Def_RPLib_FX_Lisse2D_016
-- name    : RPLib_FX_Lisse2D_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:45:21.473208+00:00
-- url     : https://prove2.me/theorems/213bae19-472c-574f-b3c0-132c03b22535
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 016
-- statement:
--   File 016 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_B_TensAdd`: S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_7a.hex_d1.Def_RPLib_FX_EtArithA_002
import Definitions.hex_30.hex_e2.Def_RPLib_FX_Lisse2D_012

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 016

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_B_TensAdd`: S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_B_TensAdd =====
section

/-!
# S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct

* `stalk_whiskerLeft` / `stalk_whiskerRight`: stalks of whiskerings (the stalk functor is monoidal);
* **instance `MonoidalPreadditive (EtSh Λ X)`** (checked on stalks, `hom_ext_stalk`);
* `tensBiprodIso G A B : G ⊗ (A ⊞ B) ≅ (G ⊗ A) ⊞ (G ⊗ B)`;
* `Hmap_Hmap`, `Hmap_id'`, `Hmap_add'`, `Hmap_zero'`, **`Hbiprod A B n : H^n(A ⊞ B) ≃+ H^n(A) × H^n(B)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Tens

end Tens

section Gen

end Gen

section Tens2

end Tens2

section HAdd

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

/-- **`H^n` of a binary biproduct.** -/
def Hbiprod (A B : EtSh Λ X) (n : ℕ) : H Λ (A ⊞ B) n ≃+ H Λ A n × H Λ B n where
  toFun x := (Hmap Λ biprod.fst n x, Hmap Λ biprod.snd n x)
  invFun y := Hmap Λ biprod.inl n y.1 + Hmap Λ biprod.inr n y.2
  left_inv x := by
    simp only
    rw [Hmap_Hmap, Hmap_Hmap, ← Hmap_add', biprod.total, Hmap_id']
  right_inv y := by
    simp only
    rw [map_add, map_add, Hmap_Hmap, Hmap_Hmap, Hmap_Hmap, Hmap_Hmap, biprod.inl_fst, biprod.inr_fst,
      biprod.inl_snd, biprod.inr_snd, Hmap_id', Hmap_id', Hmap_zero', Hmap_zero', add_zero, zero_add]
  map_add' x y := by
    simp only [map_add, Prod.mk_add_mk]

end HAdd

end RamanujanPetersson.EtPBC

end

end


