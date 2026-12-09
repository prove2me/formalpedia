-- Prove2me | Definitions.hex_9a.hex_85.Def_RPLib_FX_EtArithB2_009
-- name    : RPLib_FX_EtArithB2_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:58:45.363648+00:00
-- url     : https://prove2.me/theorems/9a854242-6400-5e29-be8e-43e42e51005b
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 009
-- statement:
--   File 009 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_ExtCube`: S4-EtArith-A, part (A2-FROB, ext cube): the extension base change commutes with the transports
--   * `S4.Def_RP_EtArith_B2_Res`: S4-EtArith-B2 (9) R0: restriction and extension of scalars on etale sheaves
--   * `S4.Def_RP_EtArith_B2_ResLvlG`: S4-EtArith-B2 (9) R4c: generic algebra for the level map
--   * `S4.Def_RP_EtArith_B2_ResExt`: S4-EtArith-B2 (9) R1b: restriction of scalars and the extension to a compactification
--   * `S4.Def_RP_EtArith_B2_ResFibIso`: S4-EtArith-B2 (9) R4d: object-level coefficient isos on fibres; `pbcEquivC` is linear
--   * `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
--   * `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
--   * `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
--   * `S4.Def_RP_EtArith_B2_ResW`: S4-EtArith-B2 (9) R5c: restriction of scalars of Weil sheaves; Frobenius along `compLvl`
--   * `S4.Def_RP_EtArith_B2_ResLvlSur`: S4-EtArith-B2 (9) R6b: the level map is surjective
--   * `S4.Def_RP_EtArith_B2_ResLin`: S4-EtArith-B2 (9) R4a: semilinearity, generic part
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_5e.hex_a3.Def_RPLib_FX_EtArithB2_007
import Definitions.hex_f1.hex_ee.Def_RPLib_FX_EtArithB2_008

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 009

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

* `S4.Def_RP_EtArith_A_ExtCube`: S4-EtArith-A, part (A2-FROB, ext cube): the extension base change commutes with the transports
* `S4.Def_RP_EtArith_B2_Res`: S4-EtArith-B2 (9) R0: restriction and extension of scalars on etale sheaves
* `S4.Def_RP_EtArith_B2_ResLvlG`: S4-EtArith-B2 (9) R4c: generic algebra for the level map
* `S4.Def_RP_EtArith_B2_ResExt`: S4-EtArith-B2 (9) R1b: restriction of scalars and the extension to a compactification
* `S4.Def_RP_EtArith_B2_ResFibIso`: S4-EtArith-B2 (9) R4d: object-level coefficient isos on fibres; `pbcEquivC` is linear
* `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
* `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
* `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
* `S4.Def_RP_EtArith_B2_ResW`: S4-EtArith-B2 (9) R5c: restriction of scalars of Weil sheaves; Frobenius along `compLvl`
* `S4.Def_RP_EtArith_B2_ResLvlSur`: S4-EtArith-B2 (9) R6b: the level map is surjective
* `S4.Def_RP_EtArith_B2_ResLin`: S4-EtArith-B2 (9) R4a: semilinearity, generic part
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_ExtCube =====
section

/-!
# S4-EtArith-A, part (A2-FROB, ext cube): the extension base change commutes with the transports

For `d : CptIso c₂ c₁`, `eB' : B₂' ≅ B₁'` with `g₂ ≫ σ_B = eB' ≫ g₁` and `d' = itCptIso d eB' hg`
(S4-EtArith-A ItSig): the base change `itExtNat` of `c.ext = j_! ⋙ i_*` (S4-EtPBC-C1) commutes with the
transports `extTr d`, `extTr d'` (S4-EtPBC-C1 CptTr), up to the `pullCompIso'` faces of the cube:
**`extCube`**. It is the closed face `cubeI` plus the open face `cubeJ`, joined by the naturality of
`trI d'` and of `itClosedNat c₂ g₂`; the chase is the pure-category lemma `extCube_chase`.

Kernel note: the fourteen big isos are abstracted by `obtain ⟨T, hT⟩ : ∃ T, T = _ := ⟨_, rfl⟩` and
`rw [← hT]`, so the kernel checks the chase with free variables (`generalize` would not do: its redex
`?m e` is beta-reduced by `instantiateMVars`, which puts the concrete isos back).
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

section Chase

end Chase

variable {Λ : Type u} [CommRing Λ]

variable {X₂ B₂ X₁ B₁ B₂' B₁' : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  {g₂ : B₂' ⟶ B₂} {g₁ : B₁' ⟶ B₁} (d : CptIso c₂ c₁) (eB' : B₂' ≅ B₁')
  (hg : g₂ ≫ d.eB.hom = eB'.hom ≫ g₁)

/-- **The ext cube**: the base change `itExtNat` of the extension commutes with the transports `extTr d`,
`extTr d'` (`d' = itCptIso d eB' hg`), up to the `pullCompIso'` faces. -/
theorem extCube (F : EtSh Λ X₁) :
    (pullCompIso' Λ (itCptIso d eB' hg).eP.hom (itgP c₁ g₁) (itgP c₂ g₂ ≫ d.eP.hom)
        (itgP_itPIso d eB' hg)).hom.app ((c₁.ext Λ).obj F) ≫
      (pull (itCptIso d eB' hg).eP.hom Λ).map ((itExtNat Λ c₁ g₁).hom.app F) ≫
      (extTr (itCptIso d eB' hg) Λ).hom.app ((pull (itgX c₁ g₁) Λ).obj F) ≫
      ((itCpt c₂ g₂).ext Λ).map
        ((pullCompIso' Λ (itCptIso d eB' hg).eX.hom (itgX c₁ g₁) (itgX c₂ g₂ ≫ d.eX.hom)
          (itgX_itXIso d eB' hg)).inv.app F ≫
        (pullCompIso' Λ (itgX c₂ g₂) d.eX.hom (itgX c₂ g₂ ≫ d.eX.hom) rfl).hom.app F) =
    (pullCompIso' Λ (A := (itCpt c₂ g₂).P) (itgP c₂ g₂) d.eP.hom (itgP c₂ g₂ ≫ d.eP.hom) rfl).hom.app
        ((c₁.ext Λ).obj F) ≫
      (pull (X := (itCpt c₂ g₂).P) (itgP c₂ g₂) Λ).map ((extTr d Λ).hom.app F) ≫
      (itExtNat Λ c₂ g₂).hom.app ((pull d.eX.hom Λ).obj F) := by
  rw [itExtNat_hom_ec c₁ g₁ F, (pull (itCptIso d eB' hg).eP.hom Λ).map_comp,
    extTr_hom_app (itCptIso d eB' hg), ext_map_ec, extTr_hom_app d,
    (pull (X := (itCpt c₂ g₂).P) (itgP c₂ g₂) Λ).map_comp, itExtNat_hom_ec c₂ g₂]
  have hI := cubeI d eB' hg ((lsh c₁.j Λ).obj F)
  have hJ := cubeJ d eB' hg F
  rw [pci_itZ_eq c₂ g₂ d.eZ.hom] at hJ
  have hN1 := nat_nested (push (itCpt c₁ g₁).i Λ) (pull (itCptIso d eB' hg).eP.hom Λ)
    (pull (itCptIso d eB' hg).eZ.hom Λ) (push (itCpt c₂ g₂).i Λ) (trI Λ (itCptIso d eB' hg)).hom
    ((lshPullBC Λ c₁.j (itgZ c₁ g₁)).hom.app F)
  have hN2 := nat_nested (push c₂.i Λ) (pull (itgP c₂ g₂) Λ) (pull (itgZ c₂ g₂) Λ)
    (push (itCpt c₂ g₂).i Λ) (itClosedNat Λ c₂ g₂).hom ((trJ Λ d).hom.app F)
  obtain ⟨T1, hT1⟩ : ∃ T, T = trI Λ (itCptIso d eB' hg) := ⟨_, rfl⟩
  rw [← hT1] at hN1 hI ⊢
  obtain ⟨J1, hJ1⟩ : ∃ T, T = trJ Λ (itCptIso d eB' hg) := ⟨_, rfl⟩
  rw [← hJ1] at hJ ⊢
  obtain ⟨T2, hT2⟩ : ∃ T, T = trI Λ d := ⟨_, rfl⟩
  rw [← hT2] at hI ⊢
  obtain ⟨J2, hJ2⟩ : ∃ T, T = trJ Λ d := ⟨_, rfl⟩
  rw [← hJ2] at hJ hN2 ⊢
  obtain ⟨C1, hC1⟩ : ∃ T, T = itClosedNat Λ c₁ g₁ := ⟨_, rfl⟩
  rw [← hC1] at hI ⊢
  obtain ⟨C2, hC2⟩ : ∃ T, T = itClosedNat Λ c₂ g₂ := ⟨_, rfl⟩
  rw [← hC2] at hI hN2 ⊢
  obtain ⟨L1, hL1⟩ : ∃ T, T = lshPullBC Λ c₁.j (itgZ c₁ g₁) := ⟨_, rfl⟩
  rw [← hL1] at hJ hN1 ⊢
  obtain ⟨L2, hL2⟩ : ∃ T, T = lshPullBC Λ c₂.j (itgZ c₂ g₂) := ⟨_, rfl⟩
  rw [← hL2] at hJ ⊢
  obtain ⟨P1, hP1⟩ : ∃ T, T = pullCompIso' Λ (itCptIso d eB' hg).eP.hom (itgP c₁ g₁) (itgP c₂ g₂ ≫ d.eP.hom)
      (itgP_itPIso d eB' hg) := ⟨_, rfl⟩
  rw [← hP1] at hI ⊢
  obtain ⟨P2, hP2⟩ : ∃ T, T = pullCompIso' Λ (A := (itCpt c₂ g₂).P) (itgP c₂ g₂) d.eP.hom
      (itgP c₂ g₂ ≫ d.eP.hom) rfl := ⟨_, rfl⟩
  rw [← hP2] at hI ⊢
  obtain ⟨X1, hX1⟩ : ∃ T, T = pullCompIso' Λ (itCptIso d eB' hg).eX.hom (itgX c₁ g₁) (itgX c₂ g₂ ≫ d.eX.hom)
      (itgX_itXIso d eB' hg) := ⟨_, rfl⟩
  rw [← hX1] at hJ ⊢
  obtain ⟨X2, hX2⟩ : ∃ T, T = pullCompIso' Λ (itgX c₂ g₂) d.eX.hom (itgX c₂ g₂ ≫ d.eX.hom) rfl := ⟨_, rfl⟩
  rw [← hX2] at hJ ⊢
  obtain ⟨Z1, hZ1⟩ : ∃ T, T = pullCompIso' Λ (itCptIso d eB' hg).eZ.hom (itgZ c₁ g₁) (itgZ c₂ g₂ ≫ d.eZ.hom)
      (itgZ_itZIso d eB' hg) := ⟨_, rfl⟩
  rw [← hZ1] at hI hJ
  obtain ⟨Z2, hZ2⟩ : ∃ T, T = pullCompIso' Λ (A := (itCpt c₂ g₂).Z) (itgZ c₂ g₂) d.eZ.hom
      (itgZ c₂ g₂ ≫ d.eZ.hom) rfl := ⟨_, rfl⟩
  rw [← hZ2] at hI hJ
  exact extCube_chase (push (itCpt c₂ g₂).i Λ) hN1 hI hJ (Iso.inv_hom_id_app Z1 _) hN2.symm

end RamanujanPetersson.EtArithA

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

instance : (extSc φ X).IsLeftAdjoint := (scAdj φ X).isLeftAdjoint

instance : PreservesFiniteLimits (resSc φ X) := inferInstance

instance : (resSc φ X).Additive :=
  Functor.additive_of_comp_faithful _ (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ'))

/-- **`resSc` is exact.** -/
theorem resSc_exact {S : ShortComplex (EtSh Λ X)} (hS : S.Exact) : (S.map (resSc φ X)).Exact := by
  rw [exact_iff_stalk]
  intro x
  have h' := ((exact_iff_stalk Λ S).1 hS x).map (ModuleCat.restrictScalars.{u} φ)
  exact (ShortComplex.exact_iff_of_iso (S.mapNatIso (resScStalk φ X (geomPtAt x)))).2 h'

instance : PreservesFiniteColimits (resSc φ X) := by
  have h : PreservesFiniteLimits (resSc φ X) ∧ PreservesFiniteColimits (resSc φ X) :=
    ((Functor.exact_tfae (resSc φ X)).out 1 3).1 (fun _ hS => resSc_exact φ X hS)
  exact h.2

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

/-- `compLvl` is semilinear along `ψ` when its pieces are. -/
theorem compLvl_smul {R' R : Type*} [Semiring R'] [Semiring R] (ψ : R' →+* R) [Module R' S'] [Module R' E₁]
    [Module R' E₂] [Module R' E₃] [Module R E₄] [Module R S] (e₁ : S' ≃+ E₁) (a : E₁ →+ E₂)
    (e₂ : E₂ ≃+ E₃) (r : E₄ →+ E₃) (hr : Function.Bijective r) (e₄ : S ≃+ E₄)
    (h₁ : ∀ (c : R') (y : S'), e₁ (c • y) = c • e₁ y) (ha : ∀ (c : R') (z : E₁), a (c • z) = c • a z)
    (h₂ : ∀ (c : R') (z : E₂), e₂ (c • z) = c • e₂ z) (hr' : ∀ (c : R') (z : E₄), r (ψ c • z) = c • r z)
    (h₄ : ∀ (c : R) (y : S), e₄ (c • y) = c • e₄ y) (c : R') (y : S') :
    compLvl e₁ a e₂ r hr e₄ (c • y) = ψ c • compLvl e₁ a e₂ r hr e₄ y := by
  have h3 : ∀ z, (AddEquiv.ofBijective r hr).symm (c • z) = ψ c • (AddEquiv.ofBijective r hr).symm z := by
    intro z
    apply (AddEquiv.ofBijective r hr).injective
    rw [AddEquiv.apply_symm_apply, AddEquiv.ofBijective_apply, hr', ← AddEquiv.ofBijective_apply r hr,
      AddEquiv.apply_symm_apply]
  have h4 : ∀ z, e₄.symm (ψ c • z) = ψ c • e₄.symm z := by
    intro z
    apply e₄.injective
    rw [h₄, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rw [compLvl_apply, compLvl_apply, h₁, ha, h₂, h3, h4]

end Alg

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResExt =====
section

/-!
# S4-EtArith-B2 (9) R1b: restriction of scalars and the extension to a compactification

**`extResIso φ c : resSc ⋙ c.ext Λ' ≅ c.ext Λ ⋙ resSc`** (`c.ext = j_! ⋙ i_*`: `lshResIso` and the strict
`pushResIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) {X B : Scheme.{u}} {f : X ⟶ B}

/-- **`resSc` commutes with the extension by zero to a compactification.** -/
def extResIso (c : Cpt f) : resSc φ X ⋙ c.ext Λ' ≅ c.ext Λ ⋙ resSc φ c.P :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (lshResIso φ c.j) (push c.i Λ') ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (lsh c.j Λ) (pushResIso φ c.i).symm ≪≫
    (Functor.associator _ _ _).symm

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibIso =====
section

/-!
# S4-EtArith-B2 (9) R4d: object-level coefficient isos on fibres; `pbcEquivC` is linear

`pullResApp`, `extResApp` (the functor isos at an object, composites written out), `fibResIsoG c ι K :
c.ext (ι^* (resSc K)) ≅ resSc (c.ext (ι^* K))`; **`pbcEquivC_smul`**; the fibre sheaf `fibSh c s R F`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLin

universe u

section Iso

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- `pullResIso` at an object, with the composites written out. -/
def pullResApp {X Y : Scheme.{u}} (f : X ⟶ Y) (K : EtSh Λ Y) :
    (pull f Λ').obj ((resSc φ Y).obj K) ≅ (resSc φ X).obj ((pull f Λ).obj K) :=
  (pullResIso φ f).app K

end Iso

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

end Lsh

section PullRes

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

theorem resAdj_unit_res (N : EtSh Λ X) :
    (resSc φ X).map ((resAdj g Λ).unit.app N) =
      (resAdj g Λ').unit.app ((resSc φ X).obj N) ≫ (push g Λ').map ((resGResIso φ g).inv.app N) := by
  rfl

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

/-- Naturality of `pullResApp` in the sheaf. -/
@[reassoc]
theorem pullResApp_nat {X Y : Scheme.{u}} (f : X ⟶ Y) {K K' : EtSh Λ Y} (g : K ⟶ K') :
    (pull f Λ').map ((resSc φ Y).map g) ≫ (pullResApp φ f K').hom =
      (pullResApp φ f K).hom ≫ (resSc φ X).map ((pull f Λ).map g) :=
  (pullResIso φ f).hom.naturality g

section SqQ

end SqQ

section Cell

end Cell

section Tr

open RamanujanPetersson.EtCompact

end Tr

end RamanujanPetersson.EtArithB2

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

/-- `κApp` of the `σ`-square with its two `pullCompIso'` faces written out (`rfl` at the regular heads `κApp`,
`nestComp`, `pullCompIso'`): the faces are then syntactically the left sides of `pciA_eq`, `pciB_eq` (the body of
`κApp` carries an auxiliary proof term, so rewriting `pciA_eq` straight after unfolding `κApp` is kernel-expensive). -/
theorem κApp_eq (s : Spec (CommRingCat.of K) ⟶ B) (F : EtSh Λ c.P) :
    (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).κApp F = nestComp (pullCompIso' Λ (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).fibMap (fibι c.fbar (kPt s)) (fibι c.fbar (kPt (movePt (sigK τ) d.eB s)) ≫ (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).eP) (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).fibMap_ι.symm) (pullCompIso' Λ (fibι c.fbar (kPt (movePt (sigK τ) d.eB s))) (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).eP (fibι c.fbar (kPt (movePt (sigK τ) d.eB s)) ≫ (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).eP) rfl) F :=
  rfl

end P4

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B2_ResW =====
section

/-!
# S4-EtArith-B2 (9) R5c: restriction of scalars of Weil sheaves; Frobenius along `compLvl`

* **`resW φ W`**: a Weil sheaf over `Λ` restricted to `Λ'` (`G = resSc W.G`, `φ = pullResApp ≪≫ resSc φ_W`);
  `resWMap`: restriction of a Weil map.
* `compLvl_comm` (algebra): the level composite `e₄⁻¹ ∘ r⁻¹ ∘ e₂ ∘ a ∘ e₁` intertwines endomorphisms when its
  pieces do (the shape of the Frobenius compatibility of `lvl`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

section Alg

variable {S' E₁ E₂ E₃ E₄ S : Type*} [AddCommGroup S'] [AddCommGroup E₁] [AddCommGroup E₂]
  [AddCommGroup E₃] [AddCommGroup E₄] [AddCommGroup S]

/-- `compLvl` intertwines endomorphisms that its pieces intertwine. -/
theorem compLvl_comm (e₁ : S' ≃+ E₁) (a : E₁ →+ E₂) (e₂ : E₂ ≃+ E₃) (r : E₄ →+ E₃)
    (hr : Function.Bijective r) (e₄ : S ≃+ E₄) (F' : S' → S') (F₁ : E₁ → E₁) (F₂ : E₂ → E₂) (F₃ : E₃ → E₃)
    (F₄ : E₄ → E₄) (F : S → S) (h₁ : ∀ y, e₁ (F' y) = F₁ (e₁ y)) (ha : ∀ z, a (F₁ z) = F₂ (a z))
    (h₂ : ∀ z, e₂ (F₂ z) = F₃ (e₂ z)) (hr' : ∀ z, r (F₄ z) = F₃ (r z)) (h₄ : ∀ y, e₄ (F y) = F₄ (e₄ y))
    (y : S') : compLvl e₁ a e₂ r hr e₄ (F' y) = F (compLvl e₁ a e₂ r hr e₄ y) := by
  have h3 : ∀ z, (AddEquiv.ofBijective r hr).symm (F₃ z) = F₄ ((AddEquiv.ofBijective r hr).symm z) := by
    intro z
    apply (AddEquiv.ofBijective r hr).injective
    rw [AddEquiv.apply_symm_apply, AddEquiv.ofBijective_apply, hr', ← AddEquiv.ofBijective_apply r hr,
      AddEquiv.apply_symm_apply]
  have h4 : ∀ z, e₄.symm (F₄ z) = F (e₄.symm z) := by
    intro z
    apply e₄.injective
    rw [h₄, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rw [compLvl_apply, compLvl_apply, h₁, ha, h₂, h3, h4]

end Alg

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLvlSur =====
section

/-!
# S4-EtArith-B2 (9) R6b: the level map is surjective

For `red : K' ⟶ resSc K` an epimorphism, `lvl` is surjective in degree `q` when `H^(q+1)` of the fibre of
`kernel red` vanishes (**`lvl_surjective`**; the Ext long exact sequence on the fibre, `hmap_surjective` and
`fibSC_shortExact`), or when `(R^(q+1) f_! (kernel red))_s = 0` (**`lvl_surjective_of_stalk`**).
`compLvl_surjective` is the algebra.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

section Alg

variable {S' E₁ E₂ E₃ E₄ S : Type*} [AddCommGroup S'] [AddCommGroup E₁] [AddCommGroup E₂]
  [AddCommGroup E₃] [AddCommGroup E₄] [AddCommGroup S]

/-- `compLvl` is surjective when its middle map is. -/
theorem compLvl_surjective (e₁ : S' ≃+ E₁) (a : E₁ →+ E₂) (e₂ : E₂ ≃+ E₃) (r : E₄ →+ E₃)
    (hr : Function.Bijective r) (e₄ : S ≃+ E₄) (ha : Function.Surjective a) :
    Function.Surjective (compLvl e₁ a e₂ r hr e₄) := by
  intro y
  obtain ⟨z, hz⟩ := ha (e₂.symm (AddEquiv.ofBijective r hr (e₄ y)))
  refine ⟨e₁.symm z, ?_⟩
  rw [compLvl_apply, AddEquiv.apply_symm_apply, hz, AddEquiv.apply_symm_apply,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end Alg

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

universe u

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

end Gen

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) (X : Scheme.{u})

/-- `resSc φ` maps `φ c • 𝟙` to `c • 𝟙`. -/
theorem resSc_map_smul_id (F : EtSh Λ X) (c : Λ') :
    (resSc φ X).map (φ c • 𝟙 F) = c • 𝟙 ((resSc φ X).obj F) :=
  (resSc_map_smul φ X c (𝟙 F)).trans (by rw [CategoryTheory.Functor.map_id])

end RamanujanPetersson.EtArithB2

end

end


