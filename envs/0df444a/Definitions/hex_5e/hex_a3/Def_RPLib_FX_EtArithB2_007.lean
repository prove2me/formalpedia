-- Prove2me | Definitions.hex_5e.hex_a3.Def_RPLib_FX_EtArithB2_007
-- name    : RPLib_FX_EtArithB2_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:53:12.662944+00:00
-- url     : https://prove2.me/theorems/5ea361bd-1c01-5ea3-890f-46e86be18151
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 007
-- statement:
--   File 007 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_CubeI`: S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube
--   * `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
--   * `S4.Def_RP_EtArith_B2_Res`: S4-EtArith-B2 (9) R0: restriction and extension of scalars on etale sheaves
--   * `S4.Def_RP_EtArith_B2_ResPull`: S4-EtArith-B2 (9) R1a: `resSc` commutes with `push`, `pull`, `lsh` and constant sheaves
--   * `S4.Def_RP_EtArith_B2_ResLvlG`: S4-EtArith-B2 (9) R4c: generic algebra for the level map
--   * `S4.Def_RP_EtArith_B2_ResPU`: S4-EtArith-B2 (9) R5-B K1: `pullResIso` in unit form; on pulled-back sections it is the identity
--   * `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
--   * `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
--   * `S4.Def_RP_EtArith_B2_ResSec`: S4-EtArith-B2 (9) R2a: the unit map `Λ'_X ⟶ resSc (Λ_X)`
--   * `S4.Def_RP_EtArith_P_P4Gen`: S4-EtArith-P, part Pa7b (row P4-ARITH): the pair-form chase on `H`
--   * `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
--   * `S4.Def_RP_EtArith_B2_ResTrE`: S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`
--   * `S4.Def_RP_EtArith_B2_ResLin`: S4-EtArith-B2 (9) R4a: semilinearity, generic part
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_bb.hex_2c.Def_RPLib_FX_EtArithB2_003
import Definitions.hex_ee.hex_c1.Def_RPLib_FX_EtArithB2_004

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 007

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

* `S4.Def_RP_EtArith_A_CubeI`: S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube
* `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
* `S4.Def_RP_EtArith_B2_Res`: S4-EtArith-B2 (9) R0: restriction and extension of scalars on etale sheaves
* `S4.Def_RP_EtArith_B2_ResPull`: S4-EtArith-B2 (9) R1a: `resSc` commutes with `push`, `pull`, `lsh` and constant sheaves
* `S4.Def_RP_EtArith_B2_ResLvlG`: S4-EtArith-B2 (9) R4c: generic algebra for the level map
* `S4.Def_RP_EtArith_B2_ResPU`: S4-EtArith-B2 (9) R5-B K1: `pullResIso` in unit form; on pulled-back sections it is the identity
* `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
* `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
* `S4.Def_RP_EtArith_B2_ResSec`: S4-EtArith-B2 (9) R2a: the unit map `Λ'_X ⟶ resSc (Λ_X)`
* `S4.Def_RP_EtArith_P_P4Gen`: S4-EtArith-P, part Pa7b (row P4-ARITH): the pair-form chase on `H`
* `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
* `S4.Def_RP_EtArith_B2_ResTrE`: S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`
* `S4.Def_RP_EtArith_B2_ResLin`: S4-EtArith-B2 (9) R4a: semilinearity, generic part
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_CubeI =====
section

/-!
# S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube

For `d : CptIso c₂ c₁`, `eB' : B₂' ≅ B₁'` with `g₂ ≫ σ_B = eB' ≫ g₁` and `d' = itCptIso d eB' hg`
(S4-EtArith-A ItSig): the closed base change `itClosedNat` (S4-EtPBC-C1) commutes with the closed halves
`trI` of the transports `extTr d`, `extTr d'`, up to the `pullCompIso'` faces of the cube:
**`cubeI`**, by `trI_hom_app` (both halves are base change cells) and C1's `paste_nested` (twice).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

variable {X₂ B₂ X₁ B₁ B₂' B₁' : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  {g₂ : B₂' ⟶ B₂} {g₁ : B₁' ⟶ B₁} (d : CptIso c₂ c₁) (eB' : B₂' ≅ B₁')
  (hg : g₂ ≫ d.eB.hom = eB'.hom ≫ g₁)

section Gen

end Gen

/-- **The closed face of the cube**: `itClosedNat` commutes with the closed halves of `extTr d`, `extTr d'`. -/
theorem cubeI (H : EtSh Λ c₁.Z) :
    (pullCompIso' Λ (itCptIso d eB' hg).eP.hom (itgP c₁ g₁) (itgP c₂ g₂ ≫ d.eP.hom)
        (itgP_itPIso d eB' hg)).hom.app ((push c₁.i Λ).obj H) ≫
      (pull (itCptIso d eB' hg).eP.hom Λ).map ((itClosedNat Λ c₁ g₁).hom.app H) ≫
      (trI Λ (itCptIso d eB' hg)).hom.app ((pull (X := (itCpt c₁ g₁).Z) (itgZ c₁ g₁) Λ).obj H) ≫
      (push (itCpt c₂ g₂).i Λ).map
        ((pullCompIso' Λ (itCptIso d eB' hg).eZ.hom (itgZ c₁ g₁) (itgZ c₂ g₂ ≫ d.eZ.hom)
          (itgZ_itZIso d eB' hg)).inv.app H ≫
        (pullCompIso' Λ (A := (itCpt c₂ g₂).Z) (itgZ c₂ g₂) d.eZ.hom (itgZ c₂ g₂ ≫ d.eZ.hom) rfl).hom.app H) =
    (pullCompIso' Λ (A := (itCpt c₂ g₂).P) (itgP c₂ g₂) d.eP.hom (itgP c₂ g₂ ≫ d.eP.hom) rfl).hom.app
        ((push c₁.i Λ).obj H) ≫
      (pull (X := (itCpt c₂ g₂).P) (itgP c₂ g₂) Λ).map ((trI Λ d).hom.app H) ≫
      (itClosedNat Λ c₂ g₂).hom.app ((pull d.eZ.hom Λ).obj H) := by
  rw [trI_hom_app, trI_hom_app, itClosedNat_hom, itClosedNat_hom]
  exact cube_closed_gen (Λ := Λ) (X := c₁.Z) (Y := c₁.P) (X₁ := (itCpt c₁ g₁).Z) (Y₁ := (itCpt c₁ g₁).P)
    (X₂ := c₂.Z) (Y₂ := c₂.P) (X'' := (itCpt c₂ g₂).Z) (Y'' := (itCpt c₂ g₂).P)
    (h := c₁.i) (h₁ := (itCpt c₁ g₁).i) (h₂ := c₂.i) (h'' := (itCpt c₂ g₂).i)
    (ιX₁ := itgZ c₁ g₁) (ιY₁ := itgP c₁ g₁) (ιX₂ := (itCptIso d eB' hg).eZ.hom) (ιY₂ := (itCptIso d eB' hg).eP.hom)
    (κX₁ := d.eZ.hom) (κY₁ := d.eP.hom) (κX₂ := itgZ c₂ g₂) (κY₂ := itgP c₂ g₂)
    (ιX := itgZ c₂ g₂ ≫ d.eZ.hom) (ιY := itgP c₂ g₂ ≫ d.eP.hom)
    pullback.condition.symm (itCptIso d eB' hg).hi d.hi pullback.condition.symm
    (itgZ_itZIso d eB' hg) (itgP_itPIso d eB' hg) rfl rfl (itSq_w d) H

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_P_P4W =====
section

/-!
# S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`

* `ext_chase` (the `Ext` chase of the pair form, `HasExt` instances implicit), `p4_chase` (the sheaf chase),
  `chain4`, `chain0`, `chainS` (pastings of function identities);
* `acgH`: a pre-checked high-priority `AddCommGroup (H Λ F n)` instance (the kernel checks the raw
  `Ext.instAddCommGroup` term once, here, instead of once per scheme variable in every declaration);
* `hiso_apply`; `Ewa e x = e x` (`H ≃+ H`), `Ewha` (`H →+ H`), `Ewia` (`M ≃+ H`) as plain functions;
* `HEqv F G n` (the type `H^n(F) ≃+ H^n(G)`), `transH` (composition), `transH_apply`, `reflH`, `reflH_apply`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Chase

universe w

end Chase

section Cat

end Cat

universe v₁ v₂ v₃ v₄ v₅ v₆

variable {Λ : Type u} [CommRing Λ]

/-- `transH` applied (`rfl`; `HEqv` binders). -/
theorem transH_apply {X Y Z : Scheme.{u}} {F : EtSh Λ X} {G : EtSh Λ Y} {K : EtSh Λ Z} {n : ℕ}
    (e₁ : HEqv F G n) (e₂ : HEqv G K n) (x : H Λ F n) :
    Ewa (transH e₁ e₂) x = Ewa e₂ (Ewa e₁ x) :=
  rfl

theorem reflH_apply {X : Scheme.{u}} (F : EtSh Λ X) (n : ℕ) (x : H Λ F n) : Ewa (reflH F n) x = x :=
  rfl

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B2_Res =====
section

/-!
# S4-EtArith-B2 (9) R0: restriction and extension of scalars on etale sheaves

For a ring map `φ : Λ' →+* Λ`, `resSc φ X : EtSh Λ X ⥤ EtSh Λ' X` composes a sheaf with
`ModuleCat.restrictScalars φ`; `extSc φ X` (sheafified extension of scalars, `- ⊗_Λ' Λ`) is its left
adjoint. `resSc` commutes with stalks (`resScStalk`) and is exact.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) (X : Scheme.{u})

/-- `extSc φ X ⊣ resSc φ X`. -/
def scAdj : extSc φ X ⊣ resSc φ X :=
  Sheaf.adjunction X.smallEtaleTopology (ModuleCat.extendRestrictScalarsAdj φ)

instance : (resSc φ X).IsRightAdjoint := (scAdj φ X).isRightAdjoint

instance : (resSc φ X ⋙ sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ')).Additive :=
  inferInstanceAs ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙
    (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{u} φ)).Additive)

/-- **`resSc` commutes with stalks.** -/
def resScStalk (s : GeomPt X) :
    resSc φ X ⋙ s.stalkF Λ' ≅ s.stalkF Λ ⋙ ModuleCat.restrictScalars.{u} φ :=
  s.point.sheafFiberCompIso (ModuleCat.restrictScalars.{u} φ)

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResPull =====
section

/-!
# S4-EtArith-B2 (9) R1a: `resSc` commutes with `push`, `pull`, `lsh` and constant sheaves

`coextSc` (coextension of scalars) is right adjoint to `resSc`; `push`/`res j` commute with `resSc`
and `coextSc` on the nose, so the left adjoints `pull f` and `lsh j` commute with `resSc`
(`conjugateIsoEquiv`). Constant sheaves: `constantCommuteCompose`. Hence `resSc` preserves `IsLisse`
for surjective `φ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

section Push

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **`pull` commutes with `resSc`.** -/
def pullResIso : resSc φ Y ⋙ pull f Λ' ≅ pull f Λ ⋙ resSc φ X :=
  (conjugateIsoEquiv ((pullAdj f Λ).comp (resCoextAdj φ X))
    ((resCoextAdj φ Y).comp (pullAdj f Λ'))).symm (pushCoextIso φ f).symm

end Push

section Lsh

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- **`lsh j` commutes with `resSc`.** -/
def lshResIso : resSc φ U ⋙ lsh j Λ' ≅ lsh j Λ ⋙ resSc φ X :=
  (conjugateIsoEquiv ((lshAdj j Λ).comp (resCoextAdj φ X))
    ((resCoextAdj φ U).comp (lshAdj j Λ'))).symm (resJCoextIso φ j).symm

end Lsh

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLvlG =====
section

/-!
# S4-EtArith-B2 (9) R4c: generic algebra for the level map

`compLvl e₁ a e₂ r hr e₄ = e₄⁻¹ ∘ r⁻¹ ∘ e₂ ∘ a ∘ e₁` (`r` bijective) and its semilinearity `compLvl_smul`;
`mod_toExt_smul2`: `EtLin.mod_toExt_smul` with the composite functors written out (no `⋙` in the instance).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtLin

universe w w'

section Alg

variable {S' E₁ E₂ E₃ E₄ S : Type*} [AddCommGroup S'] [AddCommGroup E₁] [AddCommGroup E₂]
  [AddCommGroup E₃] [AddCommGroup E₄] [AddCommGroup S]

theorem compLvl_apply (e₁ : S' ≃+ E₁) (a : E₁ →+ E₂) (e₂ : E₂ ≃+ E₃) (r : E₄ →+ E₃)
    (hr : Function.Bijective r) (e₄ : S ≃+ E₄) (y : S') :
    compLvl e₁ a e₂ r hr e₄ y = e₄.symm ((AddEquiv.ofBijective r hr).symm (e₂ (a (e₁ y)))) :=
  rfl

end Alg

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResPU =====
section

/-!
# S4-EtArith-B2 (9) R5-B K1: `pullResIso` in unit form; on pulled-back sections it is the identity
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- The unit of `resSc ⊣ coextSc` at `f_* M` is `f_*` of the unit at `M`. -/
theorem resCoext_unit_push {X Y : Scheme.{u}} (f : X ⟶ Y) (M : EtSh Λ X) :
    (resCoextAdj φ Y).unit.app ((push f Λ).obj M) =
      (push f Λ).map ((resCoextAdj φ X).unit.app M) ≫ (pushCoextIso φ f).inv.app ((resSc φ X).obj M) := by
  rfl

end RamanujanPetersson.EtArithB2

end

end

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

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- `res j` commutes with `resSc` (on the nose). -/
def resJResIso : res j Λ ⋙ resSc φ U ≅ resSc φ X ⋙ res j Λ' := Iso.refl _

end Lsh

section PullRes

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

/-- `res g` commutes with `resSc` (on the nose; `g` etale). -/
def resGResIso : res g Λ ⋙ resSc φ U ≅ resSc φ X ⋙ res g Λ' := Iso.refl _

end PullRes

section LshPull

end LshPull

end RamanujanPetersson.EtArithB2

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

end Cell

section Tr

open RamanujanPetersson.EtCompact

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

theorem pushRes_map {X Y : Scheme.{u}} (f : X ⟶ Y) {G G' : EtSh Λ X} (g : G ⟶ G') :
    (resSc φ Y).map ((push f Λ).map g) = (push f Λ').map ((resSc φ X).map g) :=
  rfl

end Tr

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResSec =====
section

/-!
# S4-EtArith-B2 (9) R2a: the unit map `Λ'_X ⟶ resSc (Λ_X)`

Global sections of maps out of the constant sheaf `R_X` (`secOf`, `ofSecU`, `unit_hom_ext`), the unit map
`unitSc φ X : Λ'_X ⟶ resSc (Λ_X)` (`1 ↦ 1`), and the unique lift `liftSc` of maps `Λ'_X ⟶ resSc G` to
`Λ_X ⟶ G` (`unitSc_liftSc`, `unitSc_comp_injective`). No `Ext` here.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) (X : Scheme.{u})

section Sec

end Sec

/-- **The unit map** `Λ'_X ⟶ resSc (Λ_X)` (`1 ↦ 1`). -/
def unitSc : unitSh Λ' X ⟶ (resSc φ X).obj (unitSh Λ X) :=
  ofSecU (R := Λ') (F := (resSc φ X).obj (unitSh Λ X)) (oneSec Λ X)

theorem secOf_unitSc :
    secOf (R := Λ') (unitSc φ X) =
      (oneSec Λ X : ((resSc φ X).obj (unitSh Λ X)).obj.obj (Opposite.op (etId X))) :=
  secOf_ofSecU _

theorem secOf_unitSc_comp {G : EtSh Λ X} (v : unitSh Λ X ⟶ G) :
    secOf (R := Λ') (unitSc φ X ≫ (resSc φ X).map v) =
      (secOf (R := Λ) v : ((resSc φ X).obj G).obj.obj (Opposite.op (etId X))) := by
  rw [secOf_comp, secOf_unitSc, oneSec]
  conv_rhs => rw [← Category.id_comp v, secOf_comp]
  rfl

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

section ChaseG

universe w

variable {C : Type*} [Category C] [Abelian C] {C' : Type*} [Category C'] [Abelian C']
  (L : C ⥤ C') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- **The pair-form chase with the `Ext` maps abstracted as functions** (`ext_chase` + apply-hypotheses). -/
theorem chaseG {hC : HasExt.{w} C} {hC' : HasExt.{w} C'} {A M M₁ : C} {A' Y₁ Y₂ Y₃ N : C'} {q : ℕ}
    (u : A' ⟶ L.obj A) (x : Ext.{w} A M q) (κ : L.obj M ⟶ Y₁) (b : Y₁ ⟶ Y₂) (e' : Y₂ ⟶ Y₃)
    (e₁ : M ⟶ M₁) (t : L.obj M₁ ⟶ N) (v : N ⟶ Y₃) (h : κ ≫ b ≫ e' = L.map e₁ ≫ t ≫ v)
    {fE' : Ext.{w} A' Y₂ q → Ext.{w} A' Y₃ q} {fB : Ext.{w} A' Y₁ q → Ext.{w} A' Y₂ q}
    {fP : Ext.{w} A M₁ q → Ext.{w} A' (L.obj M₁) q} {fT : Ext.{w} A' (L.obj M₁) q → Ext.{w} A' N q}
    {fV : Ext.{w} A' N q → Ext.{w} A' Y₃ q} {fE₁ : Ext.{w} A M q → Ext.{w} A M₁ q}
    {fR : Ext.{w} A M₁ q → Ext.{w} A' Y₃ q}
    (hE' : ∀ y, fE' y = y.comp (Ext.mk₀ e') (add_zero q)) (hB : ∀ y, fB y = y.comp (Ext.mk₀ b) (add_zero q))
    (hP : ∀ y, fP y = (Ext.mk₀ u).comp (y.mapExactFunctor L) (zero_add q))
    (hT : ∀ y, fT y = y.comp (Ext.mk₀ t) (add_zero q)) (hV : ∀ y, fV y = y.comp (Ext.mk₀ v) (add_zero q))
    (hE₁ : ∀ y, fE₁ y = y.comp (Ext.mk₀ e₁) (add_zero q)) (hR : ∀ y, fR y = fV (fT (fP y))) :
    fE' (fB (fibHGen L u κ q x)) = fR (fE₁ x) := by
  rw [hE', hB, hR, hV, hT, hP, hE₁]
  exact ext_chase L u x κ b e' e₁ t v h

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

end PbcC

section P4

variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
  (d : CptIso c c) (W : WeilSh Λ d.eX)

/-- The first `pullCompIso'` face of `κApp` in S4-EtArith-A `extCube` form (iso-level `rfl`). -/
theorem pciA_eq (s : Spec (CommRingCat.of K) ⟶ B) :
    pullCompIso' Λ (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).fibMap (fibι c.fbar (kPt s)) (fibι c.fbar (kPt (movePt (sigK τ) d.eB s)) ≫ (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).eP) (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).fibMap_ι.symm =
    pullCompIso' Λ (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eP.hom (itgP c s) (itgP c (movePt (sigK τ) d.eB s) ≫ d.eP.hom) (itgP_itPIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)) :=
  rfl

end P4

end RamanujanPetersson.EtArithP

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

omit [CommRing Λ'] [CommRing Λ] in
theorem Ewa_Hiso {R : Type u} [CommRing R] {X : Scheme.{u}} {F G : EtSh R X} (e : F ≅ G) (n : ℕ) (x : H R F n) :
    Ewa (Hiso R e n) x = Hmap R e.hom n x :=
  Hiso_eq_Hmap e n x

section TrG

end TrG

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLin =====
section

/-!
# S4-EtArith-B2 (9) R4a: semilinearity, generic part

* `extMapU_smul` (generic): if `F (ψ c • 𝟙 Y) = c • 𝟙 (F Y)` then `extMapU (ψ c • x) = c • extMapU x`;
* `resSc_map_smul`: `resSc φ` maps `φ c • g` to `c • resSc g` (`resSc_map_smul_id`).
(`resH_smul` is in `Def_RP_EtArith_B2_ResLinH`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

section Gen

universe w w' v v' u u'

variable {R R' : Type*} [CommRing R] [CommRing R'] (ψ : R' →+* R)
  {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [Linear R' D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **`extMapU` is semilinear** along `ψ` when `F` is. -/
theorem extMapU_smul {hC : HasExt.{w} C} {hD : HasExt.{w'} D} {A : C} {A' : D} (u : A' ⟶ F.obj A) (Y : C)
    (n : ℕ) (c : R') (hF : F.map (ψ c • 𝟙 Y) = c • 𝟙 (F.obj Y)) (x : Ext A Y n) :
    extMapU (hC := hC) (hD := hD) F u Y n (ψ c • x) =
      c • extMapU (hC := hC) (hD := hD) F u Y n x := by
  rw [Ext.smul_eq_comp_mk₀, extMapU_comp_mk₀, hF, ← Ext.smul_eq_comp_mk₀]

end Gen

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) (X : Scheme.{u})

/-- `resSc φ` maps `φ c • g` to `c • resSc g`. -/
theorem resSc_map_smul {F G : EtSh Λ X} (c : Λ') (g : F ⟶ G) :
    (resSc φ X).map (φ c • g) = c • (resSc φ X).map g := by
  ext U x
  rfl

end RamanujanPetersson.EtArithB2

end

end


