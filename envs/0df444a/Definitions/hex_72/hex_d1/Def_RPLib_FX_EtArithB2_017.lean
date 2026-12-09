-- Prove2me | Definitions.hex_72.hex_d1.Def_RPLib_FX_EtArithB2_017
-- name    : RPLib_FX_EtArithB2_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:32:05.769981+00:00
-- url     : https://prove2.me/theorems/72d1b8d6-b8d7-59a0-ac8e-9f4780aae077
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 017
-- statement:
--   File 017 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
--   * `S4.Def_RP_EtArith_B2_ResTrI`: S4-EtArith-B2 (9) R5-B B2a: the base change cell `bcCell` (hence `trI`) commutes with `resSc`
--   * `S4.Def_RP_EtArith_B2_ResH`: S4-EtArith-B2 (9) R2c: change of rings on etale cohomology
--   * `S4.Def_RP_EtArith_B2_ResFibAr`: S4-EtArith-B2 (11) R5-B B4c: the orbit transport and the fibre Frobenius commute with `resH`
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_f2.hex_51.Def_RPLib_FX_EtArithB2_010
import Definitions.hex_30.hex_61.Def_RPLib_FX_EtArithB2_013

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 017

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

* `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
* `S4.Def_RP_EtArith_B2_ResTrI`: S4-EtArith-B2 (9) R5-B B2a: the base change cell `bcCell` (hence `trI`) commutes with `resSc`
* `S4.Def_RP_EtArith_B2_ResH`: S4-EtArith-B2 (9) R2c: change of rings on etale cohomology
* `S4.Def_RP_EtArith_B2_ResFibAr`: S4-EtArith-B2 (11) R5-B B4c: the orbit transport and the fibre Frobenius commute with `resH`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResLshU =====
section

/-!
# S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

section Lsh

end Lsh

section PullRes

end PullRes

section LshPull

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- **`lshResIso` in unit form for `lshPullAdj`** (`j_! ⊣ j^*`). -/
theorem lshResIso_pullUnit (N : EtSh Λ U) :
    (lshPullAdj j Λ').unit.app ((resSc φ U).obj N) ≫ (pull j Λ').map ((lshResIso φ j).hom.app N) ≫
        (pullResApp φ j ((lsh j Λ).obj N)).hom = (resSc φ U).map ((lshPullAdj j Λ).unit.app N) := by
  rw [lshPullAdj_unit_eq, lshPullAdj_unit_eq, Functor.map_comp, Category.assoc,
    ← NatTrans.naturality_assoc (pullIsoRes j Λ').inv, ← Category.assoc, lshResIso_unit,
    Category.assoc]
  congr 1
  rw [resJResIso, Iso.refl_hom, NatTrans.id_app]
  erw [Category.id_comp, pullIsoRes_res_inv]
  rw [resGResIso, Iso.refl_inv, NatTrans.id_app]
  erw [Category.id_comp]

end LshPull

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResTrI =====
section

/-!
# S4-EtArith-B2 (9) R5-B B2a: the base change cell `bcCell` (hence `trI`) commutes with `resSc`
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

section Cpt

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- **`trI` commutes with `resSc`.** -/
theorem trI_res (H : EtSh Λ c₁.Z) :
    (trI Λ' d).hom.app ((resSc φ c₁.Z).obj H) ≫ (push c₂.i Λ').map (pullResApp φ d.eZ.hom H).hom =
      (pullResApp φ d.eP.hom ((push c₁.i Λ).obj H)).hom ≫ (resSc φ c₂.P).map ((trI Λ d).hom.app H) := by
  exact bcCell_res φ d.eZ.hom d.eP.hom c₁.i c₂.i d.hi H _ (trI_hom_app (Λ := Λ') d _) _ (trI_hom_app d H)

end Cpt

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResH =====
section

/-!
# S4-EtArith-B2 (9) R2c: change of rings on etale cohomology

`resH φ F n : H^n(X, F) →+ H^n(X, resSc F)`: apply the exact functor `resSc` to `Ext^n(Λ_X, F)` and precompose
with `unitSc : Λ'_X ⟶ resSc (Λ_X)` (one instance of the generic `extMapU`; unfold with
`rw [resH, extMapU_apply]`). Natural in `F` (`resH_Hmap`), injective in degree 1 (`resH_one_injective`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) (X : Scheme.{u})

/-- **`resH` is natural in the sheaf.** -/
theorem resH_Hmap {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) (e : H Λ F n) :
    resH φ X G n (Hmap Λ a n e) = Hmap Λ' ((resSc φ X).map a) n (resH φ X F n e) :=
  extMapU_comp_mk₀ (resSc φ X) (unitSc φ X) a n e

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibAr =====
section

/-!
# S4-EtArith-B2 (11) R5-B B4c: the orbit transport and the fibre Frobenius commute with `resH`

**`fibOrb_res`** (induction on the orbit length, from `fibT_res`), `fibEqH_res` and **`fibArith_res`**, in
`Ewa`/`Ewr` form (kernel-cheap).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

section P4

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)
variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
  (d : CptIso c c)

/-- `fibEqH` commutes with `resH`. -/
theorem fibEqH_res (W : WeilSh Λ d.eX) (q : ℕ) {s t : Spec (CommRingCat.of K) ⟶ B} (h : s = t)
    (x : H Λ (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) q) :
    Ewa (fibEqH d (resW φ W) q h)
        (Ewa (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G).symm q) (Ewr (resH φ _ _ q) x)) =
      Ewa (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt t)) (cptιX c (kPt t)) W.G).symm q)
        (Ewr (resH φ _ _ q) (Ewa (fibEqH d W q h) x)) := by
  subst h
  rfl

end P4

end RamanujanPetersson.EtArithB2

end

end


