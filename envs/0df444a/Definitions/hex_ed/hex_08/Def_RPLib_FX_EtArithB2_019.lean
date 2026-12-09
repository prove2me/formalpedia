-- Prove2me | Definitions.hex_ed.hex_08.Def_RPLib_FX_EtArithB2_019
-- name    : RPLib_FX_EtArithB2_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:34:40.802546+00:00
-- url     : https://prove2.me/theorems/ed0820d7-e8f4-54e8-8dcc-c4e1938003d3
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 019
-- statement:
--   File 019 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C1_PbcCN`: S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`
--   * `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
--   * `S4.Def_RP_EtArith_P_P4Gen`: S4-EtArith-P, part Pa7b (row P4-ARITH): the pair-form chase on `H`
--   * `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
--   * `S4.Def_RP_EtArith_B2_ResFibC`: S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_72.hex_d1.Def_RPLib_FX_EtArithB2_017

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 019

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

* `S4.Def_RP_EtPBC_C1_PbcCN`: S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`
* `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
* `S4.Def_RP_EtArith_P_P4Gen`: S4-EtArith-P, part Pa7b (row P4-ARITH): the pair-form chase on `H`
* `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
* `S4.Def_RP_EtArith_B2_ResFibC`: S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C1_PbcCN =====
section

/-!
# S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`

* **`pbcEquivC_natural`**: `pbcEquivC (stalk of R^q f_!(φ) y) = H^q(ext_s (φ|X_s)) (pbcEquivC y)`;
* **`pbcEquivHc c s hg F q : (R^q f_! F)_s ≃+ H^q_c(X_s, F|X_s)`**, the named form of `rshriek_stalk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

set_option backward.isDefEq.respectTransparency false

section Shriek

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- **Naturality in `F` of `pbcEquivC`** (every degree). -/
theorem pbcEquivC_natural (hg : PBCGood Λ c.fbar s) {F F' : EtSh Λ X} (φ : F ⟶ F') (q : ℕ)
    (y : (s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) :
    pbcEquivC c s hg F' q (((s.stalkF Λ).map ((c.Rshriek Λ q).map φ)).hom y) =
      Hmap Λ (((fibCpt c s).ext Λ).map ((pull (cptιX c s) Λ).map φ)) q (pbcEquivC c s hg F q y) := by
  show Hiso Λ (extFib c s F') q (pbcEquiv c.fbar s hg ((c.ext Λ).obj F') q
    (((s.stalkF Λ).map (((push c.fbar Λ).rightDerived q).map ((c.ext Λ).map φ))).hom y)) = _
  rw [pbcEquiv_natural]
  exact hiso_hmap _ _ _ _ (extFib_natural c s φ) q _

end Shriek

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLshC =====
section

/-!
# S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`

`pullCompIso_res[_inv]`, `pullCongr_res`, `pullResApp_nat`, `sqQ_res`, **`lshCell_res`**, **`trJ_res`**,
`extResIso_hom_app`, `pushRes_map`, **`extTr_res`**. Kernel note: naturality squares of concrete cells go through
the generic `nat_comp_gen` (a kernel defeq `(F ⋙ G).map g = G.map (F.map g)` at a concrete cell `g` times out).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

section SqQ

end SqQ

section Cell

variable {U Z U' Z' : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j] (b : Z' ⟶ Z) (a : U' ⟶ U) (j' : U' ⟶ Z')
  [IsOpenImmersion j'] (w : a ≫ j = j' ≫ b)

/-- **`lshCell` commutes with `resSc`.** -/
theorem lshCell_res (F : EtSh Λ U) :
    (lsh j' Λ').map (pullResApp φ a F).hom ≫ (lshResIso φ j').hom.app ((pull a Λ).obj F) ≫
        (resSc φ Z').map ((lshCell Λ j b a j' w).app F) =
      (lshCell Λ' j b a j' w).app ((resSc φ U).obj F) ≫ (pull b Λ').map ((lshResIso φ j).hom.app F) ≫
        (pullResApp φ b ((lsh j Λ).obj F)).hom := by
  apply ((lshPullAdj j' Λ').homEquiv _ _).injective
  apply (Iso.cancel_iso_hom_right _ _ (pullResApp φ j' ((pull b Λ).obj ((lsh j Λ).obj F)))).mp
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  rw [pullResApp_nat φ j' (K := (lsh j' Λ).obj ((pull a Λ).obj F)) (K' := (pull b Λ).obj ((lsh j Λ).obj F))
    ((lshCell Λ j b a j' w).app F)]
  rw [(lshPullAdj j' Λ').unit_naturality_assoc, reassoc_of% (lshResIso_pullUnit φ j' ((pull a Λ).obj F))]
  rw [← reassoc_of% (unit_lshCell j b a j' w ((resSc φ U).obj F))]
  rw [← reassoc_of% (nat_comp_gen (pull j Λ') (pull a Λ') (pull b Λ') (pull j' Λ')
    (Mate.sqQ (Λ := Λ') j' j b a w).hom (X := (lsh j Λ').obj ((resSc φ U).obj F))
    (Y := (resSc φ Z).obj ((lsh j Λ).obj F)) ((lshResIso φ j).hom.app F))]
  rw [sqQ_res φ j' j b a w ((lsh j Λ).obj F)]
  have K := congrArg (pull a Λ').map (lshResIso_pullUnit φ j F)
  simp only [Functor.map_comp] at K
  rw [reassoc_of% K, pullResApp_nat_assoc φ a (K' := (pull j Λ).obj ((lsh j Λ).obj F))
    ((lshPullAdj j Λ).unit.app F)]
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp, unit_lshCell j b a j' w F]

end Cell

section Tr

open RamanujanPetersson.EtCompact

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- **`trJ` commutes with `resSc`.** -/
theorem trJ_res (F : EtSh Λ X₁) :
    (trJ Λ' d).hom.app ((resSc φ X₁).obj F) ≫ (lsh c₂.j Λ').map (pullResApp φ d.eX.hom F).hom ≫
        (lshResIso φ c₂.j).hom.app ((pull d.eX.hom Λ).obj F) =
      (pull d.eZ.hom Λ').map ((lshResIso φ c₁.j).hom.app F) ≫
        (pullResApp φ d.eZ.hom ((lsh c₁.j Λ).obj F)).hom ≫ (resSc φ c₂.Z).map ((trJ Λ d).hom.app F) := by
  have h := lshCell_res φ c₁.j d.eZ.hom d.eX.hom c₂.j d.hj.symm F
  rw [← trJ_inv_eq (Λ := Λ) d, ← trJ_inv_eq (Λ := Λ') d] at h
  calc (trJ Λ' d).hom.app ((resSc φ X₁).obj F) ≫ (lsh c₂.j Λ').map (pullResApp φ d.eX.hom F).hom ≫
        (lshResIso φ c₂.j).hom.app ((pull d.eX.hom Λ).obj F)
      = (trJ Λ' d).hom.app ((resSc φ X₁).obj F) ≫ ((lsh c₂.j Λ').map (pullResApp φ d.eX.hom F).hom ≫
          (lshResIso φ c₂.j).hom.app ((pull d.eX.hom Λ).obj F) ≫
            (resSc φ c₂.Z).map ((trJ Λ d).inv.app F)) ≫ (resSc φ c₂.Z).map ((trJ Λ d).hom.app F) := by
        rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
    _ = _ := by rw [h]; simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

/-- **`extTr` commutes with `resSc`.** -/
theorem extTr_res (F : EtSh Λ X₁) :
    (extTr d Λ').hom.app ((resSc φ X₁).obj F) ≫ (c₂.ext Λ').map (pullResApp φ d.eX.hom F).hom ≫
        (extResIso φ c₂).hom.app ((pull d.eX.hom Λ).obj F) =
      (pull d.eP.hom Λ').map ((extResIso φ c₁).hom.app F) ≫
        (pullResApp φ d.eP.hom ((c₁.ext Λ).obj F)).hom ≫ (resSc φ c₂.P).map ((extTr d Λ).hom.app F) := by
  rw [extTr_hom_app, extTr_hom_app, extResIso_hom_app, extResIso_hom_app]
  have e1 : (c₂.ext Λ').map (pullResApp φ d.eX.hom F).hom =
      (push c₂.i Λ').map ((lsh c₂.j Λ').map (pullResApp φ d.eX.hom F).hom) := Functor.comp_map _ _ _
  rw [e1]
  have hJ := congrArg (push c₂.i Λ').map (trJ_res φ d F)
  simp only [Functor.map_comp] at hJ
  have hn := nat_comp_gen (push c₁.i Λ') (pull d.eP.hom Λ') (pull d.eZ.hom Λ') (push c₂.i Λ') (trI Λ' d).hom
    (X := (lsh c₁.j Λ').obj ((resSc φ X₁).obj F)) (Y := (resSc φ c₁.Z).obj ((lsh c₁.j Λ).obj F))
    ((lshResIso φ c₁.j).hom.app F)
  exact ext_chain_gen _ _ _ _ _ _ _ _ _ _ _ _ hJ hn.symm (trI_res φ d ((lsh c₁.j Λ).obj F))
    (by rw [Functor.map_comp, pushRes_map]; rfl)

end Tr

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_P_P4Gen =====
section

/-!
# S4-EtArith-P, part Pa7b (row P4-ARITH): the pair-form chase on `H`

* `pullH_apply` (`rfl`);
* `chaseG`: the `Ext` chase (`ext_chase`) with every `Ext` map abstracted as a function with an apply-hypothesis;
* **`chaseH`** (generic in the schemes): `Hiso e' ∘ Hmap b ∘ fibHGen` equals `(pullH ≫ Hiso t ≫ Hiso v) ∘ Hiso e₁`
  given the sheaf identity `κ ≫ b ≫ e' = eP^*(e₁) ≫ t ≫ v` (`chaseG` with concrete apply-lemmas: the kernel never
  compares wrapper forms with `Ext.comp` terms).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ]

/-- `pullH` applied (`rfl`). -/
theorem pullH_apply {X₀ Y₀ : Scheme.{u}} (e : X₀ ⟶ Y₀) [IsIso e] (F : EtSh Λ Y₀) (n : ℕ) (y : H Λ F n) :
    Ewa (pullH e F n) y = (Ext.mk₀ (pullUnit Λ e).hom).comp (y.mapExactFunctor (pull e Λ)) (zero_add n) :=
  rfl

section ChaseG

universe w

end ChaseG

section ChaseH

end ChaseH

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_P4Tr =====
section

/-!
# S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity

For a compactification `c` of `f : X ⟶ B` with a self-`CptIso` `d` (the `F_q`-structure), a Weil sheaf `W` on
`(X, d.eX)` and a `K`-point `s` of `B` with its `σ`-move `s' = movePt s`:

* `trEG d' G n : HEqv (c₁.ext G) (c₂.ext (eX^* G)) n` (`pullH` then `extTrApp`) along any `d' : CptIso c₂ c₁` (S4-EtArith-A `trE`
  for a general `d'`);
* `fibCoef` (`eX'^* (G|X_s) ≅ G|X_{s'}` through `φ`) and **`fibT τ d W s q`**: the fibre transport
  `H^q(P_s, ext_s (G|X_s)) ≃+ H^q(P_{s'}, ext_{s'} (G|X_{s'}))` along the fibre `CptIso` (`itCptIso`);
* `fibSheafId`: S4-EtArith-A `extCube` at the fibre square (first `pullCompIso'` face cancelled).
* `pbcEquivC_eq` (`pbcEquivC` as `Hiso (extFib)` after `pbcEquiv`, `rfl`) and `lhsF` (the left side of P4 as a
  function).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ]

section TrG

end TrG

section PbcC

end PbcC

section PbcC

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- `pbcEquivC` as `Hiso (extFib)` after `pbcEquiv` (`rfl`; wrapper form). -/
theorem pbcEquivC_eq (s : GeomPt B) (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ)
    (y : (s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) :
    Ewia (pbcEquivC c s hg F q) y =
      Ewa (Hiso Λ (extFib c s F) q) (Ewia (pbcEquiv c.fbar s hg ((c.ext Λ).obj F) q) y) :=
  rfl

end PbcC

section P4

end P4

end RamanujanPetersson.EtArithP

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

/-- **`fibCoefG` commutes with `resSc`.** -/
theorem fibCoefG_res (e : X₂ ⟶ X₁) (g₁ : X₁ ⟶ Y) (g₂ : X₂ ⟶ Y) (σ : Y ≅ Y) (h : g₂ ≫ σ.hom = e ≫ g₁)
    (W : WeilSh Λ σ) :
    (fibCoefG Λ' e g₁ g₂ σ h (resW φ W)).hom ≫ (pullResApp φ g₂ W.G).hom =
      (pull e Λ').map (pullResApp φ g₁ W.G).hom ≫ (pullResApp φ e ((pull g₁ Λ).obj W.G)).hom ≫
        (resSc φ X₂).map (fibCoefG Λ e g₁ g₂ σ h W).hom :=
  coef_gen (pull g₂ Λ') (resSc φ X₂) (pull g₂ Λ) (resSc φ Y)
    ((pullCompIso' Λ' e g₁ (g₂ ≫ σ.hom) h).app ((resSc φ Y).obj W.G))
    ((pullCompIso' Λ' g₂ σ.hom (g₂ ≫ σ.hom) rfl).app ((resSc φ Y).obj W.G)) (pullResApp φ σ.hom W.G) W.φ
    (pullResApp φ g₂ W.G) (pullResApp φ g₂ ((pull σ.hom Λ).obj W.G)) (pullResApp φ (g₂ ≫ σ.hom) W.G)
    ((pullCompIso' Λ e g₁ (g₂ ≫ σ.hom) h).app W.G) ((pullCompIso' Λ g₂ σ.hom (g₂ ≫ σ.hom) rfl).app W.G)
    ((pull e Λ').map (pullResApp φ g₁ W.G).hom) (pullResApp φ e ((pull g₁ Λ).obj W.G))
    (pullCompIso'_res_inv φ e g₁ _ h W.G) (pullCompIso'_res φ g₂ σ.hom _ rfl W.G) (pullResApp_nat φ g₂ W.φ.hom)

end Gen

end RamanujanPetersson.EtArithB2

end

end


