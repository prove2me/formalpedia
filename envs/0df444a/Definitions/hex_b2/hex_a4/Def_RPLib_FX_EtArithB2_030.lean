-- Prove2me | Definitions.hex_b2.hex_a4.Def_RPLib_FX_EtArithB2_030
-- name    : RPLib_FX_EtArithB2_030
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:45:11.946403+00:00
-- url     : https://prove2.me/theorems/b2a44aa5-236e-541c-abb3-4218a40f89ac
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 030
-- statement:
--   File 030 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResPH2`: S4-EtArith-B2 (9) R5-B B1: `pullH_res` (coercion form, for `ResTrE`)
--   * `S4.Def_RP_EtArith_B2_ResTrE`: S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`
--   * `S4.Def_RP_EtArith_B2_ResFibC`: S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_99.hex_f2.Def_RPLib_FX_EtArithB2_026
import Definitions.hex_46.hex_46.Def_RPLib_FX_EtArithB2_027

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 030

Declarations of the formalization of restriction of scalars resSc along a ring map Λ' → Λ for étale
sheaves (compatibility with pull, push, j_!, i_* j_!, tensor products and Weil structures; the induced map
resH on Ext), the level map lvl : (R^q f_! K')_s → (R^q f_! K)_s along a reduction map K' → resSc K at a
geometric point (via proper base change), its surjectivity (lvl_surjective_of_stalk), its bijectivity after
Λ ⊗_Λ' - (lvl_tens_bijective) and its compatibility with the arithmetic Frobenius (lvl_arith), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B2_ResPH2`: S4-EtArith-B2 (9) R5-B B1: `pullH_res` (coercion form, for `ResTrE`)
* `S4.Def_RP_EtArith_B2_ResTrE`: S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`
* `S4.Def_RP_EtArith_B2_ResFibC`: S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResPH2 =====
section

/-!
# S4-EtArith-B2 (9) R5-B B1: `pullH_res` (coercion form, for `ResTrE`)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

/-- **`pullH` commutes with `resH`** (`e` an isomorphism): `e^*(res x) = (pullResApp)⁻¹ (res (e^* x))`. -/
theorem pullH_res {X₀ Y₀ : Scheme.{u}} (e : X₀ ⟶ Y₀) [IsIso e] (F : EtSh Λ Y₀) (n : ℕ) (x : H Λ F n) :
    EtArithP.Ewa (EtArithP.pullH e ((resSc φ Y₀).obj F) n) (resH φ Y₀ F n x) =
      Hiso Λ' (pullResApp φ e F).symm n (resH φ X₀ ((pull e Λ).obj F) n (EtArithP.Ewa (EtArithP.pullH e F n) x)) :=
  pullH_resE φ e F n x

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResTrE =====
section

/-!
# S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`

`fibResIsoG_hom`, `extResApp_hom`, `extTrApp_hom` (unfolding lemmas), `key_gen` (generic), **`trEG_res`**:
`trEG d (res G) (res x) = res (trEG d G x)` up to the comparison isos `extResApp` and `fibResIsoG`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

section TrG

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- **`trEG` commutes with `resH`.** -/
theorem trEG_res (G : EtSh Λ X₁) (n : ℕ) (x : H Λ ((c₁.ext Λ).obj G) n) :
    Ewa (trEG d ((resSc φ X₁).obj G) n) (Hiso Λ' (extResApp φ c₁ G).symm n (resH φ c₁.P _ n x)) =
      Hiso Λ' (fibResIsoG φ c₂ d.eX.hom G).symm n (resH φ c₂.P _ n (Ewa (trEG d G n) x)) := by
  have hkey : (extTrApp d Λ' ((resSc φ X₁).obj G)).hom ≫ (fibResIsoG φ c₂ d.eX.hom G).hom =
      (pull d.eP.hom Λ').map (extResApp φ c₁ G).hom ≫ (pullResApp φ d.eP.hom ((c₁.ext Λ).obj G)).hom ≫
        (resSc φ c₂.P).map (extTrApp d Λ G).hom := by
    rw [fibResIsoG_hom, extResApp_hom, extTrApp_hom, extTrApp_hom]
    exact extTr_res φ d G
  rw [trEG, trEG]
  erw [transH_apply, transH_apply]
  rw [Hiso_eq_Hmap (extResApp φ c₁ G).symm, pullH_natural, pullH_res]
  rw [Ewa_Hiso (extTrApp d Λ' ((resSc φ X₁).obj G)) n, Ewa_Hiso (extTrApp d Λ G) n, resH_Hmap]
  simp only [Hiso_eq_Hmap, Hmap_comp']
  rw [key_gen (pull d.eP.hom Λ') (extResApp φ c₁ G) (pullResApp φ d.eP.hom ((c₁.ext Λ).obj G))
    (extTrApp d Λ' ((resSc φ X₁).obj G)).hom (fibResIsoG φ c₂ d.eX.hom G)
    ((resSc φ c₂.P).map (extTrApp d Λ G).hom) hkey]

end TrG

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibC =====
section

/-!
# S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars

Generic forms `fibCoefG`, `fibTG` (all cells free variables, so the kernel never meets a concrete cell),
`fibCoefG_res`, **`fibTG_res`** (abstract category lemmas `coef_gen`, `tg_gen`), and the two-ring application
wrapper `Ewr` (statements written with `Ewa`/`Ewr` avoid re-checking the `→+`/`≃+` coercion instances on `Ext`
groups in the kernel, about 3-6 s per declaration). The concrete forms are in `ResFibCT`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

section Gen

variable {X₂ B₂ X₁ B₁ Y : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- **`fibTG` commutes with `resH`.** -/
theorem fibTG_res (D : CptIso c₂ c₁) (g₁ : X₁ ⟶ Y) (g₂ : X₂ ⟶ Y) (σ : Y ≅ Y)
    (h : g₂ ≫ σ.hom = D.eX.hom ≫ g₁) (W : WeilSh Λ σ) (q : ℕ) (x : H Λ ((c₁.ext Λ).obj ((pull g₁ Λ).obj W.G)) q) :
    Ewa (fibTG Λ' D g₁ g₂ σ h (resW φ W) q) (Hiso Λ' (fibResIsoG φ c₁ g₁ W.G).symm q (resH φ c₁.P _ q x)) =
      Hiso Λ' (fibResIsoG φ c₂ g₂ W.G).symm q (resH φ c₂.P _ q (Ewa (fibTG Λ D g₁ g₂ σ h W q) x)) := by
  have hc := fibCoefG_res φ D.eX.hom g₁ g₂ σ h W
  rw [fibTG_apply D g₁ g₂ σ h W q x]
  erw [fibTG_apply D g₁ g₂ σ h (resW φ W) q (Hiso Λ' (fibResIsoG φ c₁ g₁ W.G).symm q (resH φ c₁.P _ q x))]
  rw [fibResIsoG_symm_Hiso]
  erw [trEG_natural D (pullResApp φ g₁ W.G).inv q]
  rw [trEG_res φ D ((pull g₁ Λ).obj W.G) q x]
  generalize Ewa (trEG D ((pull g₁ Λ).obj W.G) q) x = y
  rw [resH_Hmap, Hiso_eq_Hmap, Hiso_eq_Hmap, Hmap_comp', Hmap_comp']
  erw [Hmap_comp']
  have key := (Category.assoc _ _ _).trans (tg_gen (c₂.ext Λ') (pullResApp φ D.eX.hom ((pull g₁ Λ).obj W.G))
    (pullResApp φ g₂ W.G) ((pull D.eX.hom Λ').map (pullResApp φ g₁ W.G).inv)
    ((pull D.eX.hom Λ').map (pullResApp φ g₁ W.G).hom)
    (by rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id])
    (fibCoefG Λ' D.eX.hom g₁ g₂ σ h (resW φ W)) ((resSc φ X₂).map (fibCoefG Λ D.eX.hom g₁ g₂ σ h W).hom) hc
    (extResApp φ c₂ _) (extResApp φ c₂ _) _
    (nat_comp_gen (resSc φ X₂) (c₂.ext Λ') (c₂.ext Λ) (resSc φ c₂.P) (extResIso φ c₂).hom
      (fibCoefG Λ D.eX.hom g₁ g₂ σ h W).hom))
  exact congrArg (fun m => Hmap Λ' m q (resH φ c₂.P _ q y)) key

end Gen

end RamanujanPetersson.EtArithB2

end

end


