-- Prove2me | Definitions.hex_ee.hex_c1.Def_RPLib_FX_EtArithB2_004
-- name    : RPLib_FX_EtArithB2_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:52:12.245781+00:00
-- url     : https://prove2.me/theorems/eec171f9-ef8e-5672-93be-b6e6840d4c1d
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 004
-- statement:
--   File 004 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_ItSig`: S4-EtArith-A, part 8 (row A2-FROB, data): `σ` on S4-EtPBC-C1's base-changed compactification `itCpt c g`
--   * `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
--   * `S4.Def_RP_EtArith_A_CubeJ`: S4-EtArith-A, part (A2-FROB, cube j): the open face of the `bcMor`/`σ` cube
--   * `S4.Def_RP_EtArith_A_ExtCube`: S4-EtArith-A, part (A2-FROB, ext cube): the extension base change commutes with the transports
--   * `S4.Def_RP_EtArith_B2_ResPull`: S4-EtArith-B2 (9) R1a: `resSc` commutes with `push`, `pull`, `lsh` and constant sheaves
--   * `S4.Def_RP_EtArith_B2_ResPHU`: S4-EtArith-B2 (9) R5-B B1, part 1: unit coherence `pullUnit_res` (global sections)
--   * `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
--   * `S4.Def_RP_EtArith_P_P4Orb`: S4-EtArith-P, part Pa8a (row P4-ARITH, iterate form): fibre transports along a `σ`-orbit
--   * `S4.Def_RP_EtArith_P_P4Le`: S4-EtArith-P, part Pa7d (row P4-ARITH): the stalk side of P4
--   * `S4.Def_RP_EtArith_B2_ResTens`: S4-EtArith-B2 (9) R6a: the level map after `⊗ Λ` (generic algebra)
--   * `S4.Def_RP_EtArith_B2_ResLvlSur`: S4-EtArith-B2 (9) R6b: the level map is surjective
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_4c.hex_91.Def_RPLib_FX_EtArithA_006
import Definitions.hex_9c.hex_47.Def_RPLib_FX_EtArithB2_001
import Definitions.hex_64.hex_6a.Def_RPLib_FX_EtArithB2_002

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 004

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

* `S4.Def_RP_EtArith_A_ItSig`: S4-EtArith-A, part 8 (row A2-FROB, data): `σ` on S4-EtPBC-C1's base-changed compactification `itCpt c g`
* `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
* `S4.Def_RP_EtArith_A_CubeJ`: S4-EtArith-A, part (A2-FROB, cube j): the open face of the `bcMor`/`σ` cube
* `S4.Def_RP_EtArith_A_ExtCube`: S4-EtArith-A, part (A2-FROB, ext cube): the extension base change commutes with the transports
* `S4.Def_RP_EtArith_B2_ResPull`: S4-EtArith-B2 (9) R1a: `resSc` commutes with `push`, `pull`, `lsh` and constant sheaves
* `S4.Def_RP_EtArith_B2_ResPHU`: S4-EtArith-B2 (9) R5-B B1, part 1: unit coherence `pullUnit_res` (global sections)
* `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
* `S4.Def_RP_EtArith_P_P4Orb`: S4-EtArith-P, part Pa8a (row P4-ARITH, iterate form): fibre transports along a `σ`-orbit
* `S4.Def_RP_EtArith_P_P4Le`: S4-EtArith-P, part Pa7d (row P4-ARITH): the stalk side of P4
* `S4.Def_RP_EtArith_B2_ResTens`: S4-EtArith-B2 (9) R6a: the level map after `⊗ Λ` (generic algebra)
* `S4.Def_RP_EtArith_B2_ResLvlSur`: S4-EtArith-B2 (9) R6b: the level map is surjective
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_ItSig =====
section

/-!
# S4-EtArith-A, part 8 (row A2-FROB, data): `σ` on S4-EtPBC-C1's base-changed compactification `itCpt c g`

For `d : CptIso c₂ c₁` and an isomorphism `eB'` of the new bases with `g₂ ≫ σ_B = eB' ≫ g₁`:
* `itPIso`, `itZIso`, `itXIso` (the isomorphisms of `P' = P ×_B B'`, `Z' = Z ×_P P'`, `X' = X ×_Z Z'`);
* **`itCptIso d eB' hg : CptIso (itCpt c₂ g₂) (itCpt c₁ g₁)`**, with `itgX_itXIso`
  (`gX ≫ σ_X = σ_{X'} ≫ gX`, the equivariance of the map along which `bcMor` pulls back).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1

universe u

variable {X₂ B₂ X₁ B₁ B₂' B₁' : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  {g₂ : B₂' ⟶ B₂} {g₁ : B₁' ⟶ B₁} (d : CptIso c₂ c₁) (eB' : B₂' ≅ B₁')
  (hg : g₂ ≫ d.eB.hom = eB'.hom ≫ g₁)

/-- `Z' = Z ×_P P'` along `d`. -/
def itZIso : itZ c₂ g₂ ≅ itZ c₁ g₁ := pbIso d.eZ (itPIso d eB' hg) d.eP d.hi (itgP_itPIso d eB' hg)

set_option backward.isDefEq.respectTransparency false in
theorem itgZ_itZIso : itgZ c₂ g₂ ≫ d.eZ.hom = (itZIso d eB' hg).hom ≫ itgZ c₁ g₁ := by
  simp [itZIso, pbIso_hom]

/-- `X' = X ×_Z Z'` along `d`. -/
def itXIso : itX c₂ g₂ ≅ itX c₁ g₁ := pbIso d.eX (itZIso d eB' hg) d.eZ d.hj (itgZ_itZIso d eB' hg)

set_option backward.isDefEq.respectTransparency false in
/-- **`gX` is equivariant**: `gX ≫ σ_X = σ_{X'} ≫ gX`. -/
theorem itgX_itXIso : itgX c₂ g₂ ≫ d.eX.hom = (itXIso d eB' hg).hom ≫ itgX c₁ g₁ := by
  simp [itXIso, pbIso_hom]

set_option backward.isDefEq.respectTransparency false in
/-- **`σ` on the base-changed compactification `itCpt c g`.** -/
def itCptIso : CptIso (itCpt c₂ g₂) (itCpt c₁ g₁) where
  eX := itXIso d eB' hg
  eB := eB'
  eZ := itZIso d eB' hg
  eP := itPIso d eB' hg
  hj := by simp [itXIso, itZIso, pbIso_hom]
  hi := by simp [itZIso, itPIso, pbIso_hom]
  hf := by simp [itPIso, pbIso_hom]

theorem itCptIso_eX : (itCptIso d eB' hg).eX = itXIso d eB' hg := rfl

theorem itCptIso_eB : (itCptIso d eB' hg).eB = eB' := rfl

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtPBC_C1_RcEx =====
section

/-!
# S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)

For a short exact `0 ⟶ F' ⟶ F ⟶ F'' ⟶ 0` of etale sheaves on `X` and `c : Cpt f`, `f : X ⟶ B`:

* **`rshriek_stalk_exact`**: at a geometric point `s` with `PBCGood Λ c.fbar s`, the stalk sequence
  `(R^q f_! F')_s ⟶ (R^q f_! F)_s ⟶ (R^q f_! F'')_s` is exact (from `pbcEquivC_natural` and the
  covariant `Ext` sequence of the fibre);
* **`exact_of_closed`, `mono_of_closed`, `epi_of_closed`**: on a scheme locally of finite type over a field,
  exactness, monos and epis of etale sheaves are detected at closed points (from `isZero_of_closed`);
* **`rshriek_exact`**: if `f` is `PBCGood` at the closed points of `B` (`B` locally of finite type over `K`),
  `R^q f_! F' ⟶ R^q f_! F ⟶ R^q f_! F''` is exact; **`rshriek_mono`**: its left map is a mono when
  `R^p f_! F'' = 0` (`q = p + 1`), and always for `q = 0` (**`rshriek_mono_zero`**); **`rshriek_epi`**: its right map
  is an epi when `R^(q+1) f_! F' = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

section Transport

end Transport

section ExtGen

open Abelian

/- Kernel cost (laptop): each declaration whose statement mentions `H Λ F n`/`Hmap` costs ~2.5 s (the H/Ext
crossing of kb/lean_kernel_syntactic_hypothesis_match.md); so `hmap_exact₂` is inlined in `rshriek_stalk_exact`. -/

end ExtGen

section HGen

end HGen

section Closed

open ZeroObject

end Closed

section RC

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- The fibre of a short exact sequence, `ext_s ((-)|X_s)`, is short exact. -/
theorem fibSC_shortExact {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) :
    (ShortComplex.mk (((fibCpt c s).ext Λ).map ((pull (cptιX c s) Λ).map S.f))
      (((fibCpt c s).ext Λ).map ((pull (cptιX c s) Λ).map S.g))
      (by rw [← Functor.map_comp, ← Functor.map_comp, S.zero, Functor.map_zero,
        Functor.map_zero])).ShortExact :=
  (hS.map_of_exact (pull (cptιX c s) Λ)).map_of_exact ((fibCpt c s).ext Λ)

end RC

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtArith_A_CubeJ =====
section

/-!
# S4-EtArith-A, part (A2-FROB, cube j): the open face of the `bcMor`/`σ` cube

For `d : CptIso c₂ c₁`, `eB' : B₂' ≅ B₁'` with `g₂ ≫ σ_B = eB' ≫ g₁` and `d' = itCptIso d eB' hg`:
the extension-by-zero base change `lshPullBC` commutes with the lsh halves `trJ` of the transports
`extTr d`, `extTr d'`, up to the `pullCompIso'` faces of the cube: **`cubeJ`**. The inverses of all four
isomorphisms are `lshCell`s (`lshPullBC_inv_eq`, `trJ_inv_eq`), so this is `cubeJ_gen` inverted.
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

section Gen

variable {U Z U₁ Z₁ U₂ Z₂ U'' Z'' : Scheme.{u}} (j : U ⟶ Z) (j₁ : U₁ ⟶ Z₁) (j₂ : U₂ ⟶ Z₂) (j'' : U'' ⟶ Z'')
  [Etale j] [Etale j₁] [Etale j₂] [Etale j'']
  (a1 : U₁ ⟶ U) (b1 : Z₁ ⟶ Z) (w1 : a1 ≫ j = j₁ ≫ b1)
  (a2 : U'' ⟶ U₁) (b2 : Z'' ⟶ Z₁) (w2 : a2 ≫ j₁ = j'' ≫ b2)
  (κa1 : U₂ ⟶ U) (κb1 : Z₂ ⟶ Z) (v1 : κa1 ≫ j = j₂ ≫ κb1)
  (κa2 : U'' ⟶ U₂) (κb2 : Z'' ⟶ Z₂) (v2 : κa2 ≫ j₂ = j'' ≫ κb2)
  (ha : κa2 ≫ κa1 = a2 ≫ a1) (hb : κb2 ≫ κb1 = b2 ≫ b1)

/-- **Generic lsh face of the cube, isomorphism form**: four isomorphisms whose inverses are the
`lshCell`s of the four faces (given by equations, so instances keep their own syntactic form). -/
theorem cubeJ_hom_gen (S1 : lsh j Λ ⋙ pull b1 Λ ≅ pull a1 Λ ⋙ lsh j₁ Λ) (hS1 : S1.inv = lshCell Λ j b1 a1 j₁ w1)
    (Sd' : lsh j₁ Λ ⋙ pull b2 Λ ≅ pull a2 Λ ⋙ lsh j'' Λ) (hSd' : Sd'.inv = lshCell Λ j₁ b2 a2 j'' w2)
    (Sd : lsh j Λ ⋙ pull κb1 Λ ≅ pull κa1 Λ ⋙ lsh j₂ Λ) (hSd : Sd.inv = lshCell Λ j κb1 κa1 j₂ v1)
    (S2 : lsh j₂ Λ ⋙ pull κb2 Λ ≅ pull κa2 Λ ⋙ lsh j'' Λ) (hS2 : S2.inv = lshCell Λ j₂ κb2 κa2 j'' v2)
    (F : EtSh Λ U) :
    (pullCompIso' Λ b2 b1 (κb2 ≫ κb1) hb).hom.app ((lsh j Λ).obj F) ≫ (pull b2 Λ).map (S1.hom.app F) ≫
      Sd'.hom.app ((pull a1 Λ).obj F) ≫
      (lsh j'' Λ).map ((pullCompIso' Λ a2 a1 (κa2 ≫ κa1) ha).inv.app F ≫
        (pullCompIso' Λ κa2 κa1 (κa2 ≫ κa1) rfl).hom.app F) =
    (pullCompIso' Λ κb2 κb1 (κb2 ≫ κb1) rfl).hom.app ((lsh j Λ).obj F) ≫ (pull κb2 Λ).map (Sd.hom.app F) ≫
      S2.hom.app ((pull κa1 Λ).obj F) := by
  refine hom_eq_of_inv_eq ((pullCompIso' Λ b2 b1 (κb2 ≫ κb1) hb).app ((lsh j Λ).obj F))
    ((pull b2 Λ).mapIso (S1.app F)) (Sd'.app ((pull a1 Λ).obj F))
    ((lsh j'' Λ).mapIso (((pullCompIso' Λ a2 a1 (κa2 ≫ κa1) ha).app F).symm ≪≫
      (pullCompIso' Λ κa2 κa1 (κa2 ≫ κa1) rfl).app F))
    ((pullCompIso' Λ κb2 κb1 (κb2 ≫ κb1) rfl).app ((lsh j Λ).obj F)) ((pull κb2 Λ).mapIso (Sd.app F))
    (S2.app ((pull κa1 Λ).obj F)) ?_
  simp only [Iso.app_inv, Functor.mapIso_inv, Iso.trans_inv, Iso.symm_inv, Iso.app_hom, hS1, hSd', hSd, hS2]
  exact cubeJ_gen j j₁ j₂ j'' a1 b1 w1 a2 b2 w2 κa1 κb1 v1 κa2 κb2 v2 ha hb F

end Gen

end RamanujanPetersson.EtArithA

end

end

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

/-- `itExtNat` at an object: the closed base change, then `i'_*` of the open one. -/
theorem itExtNat_hom_ec {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) (F : EtSh Λ X) :
    (itExtNat Λ c g).hom.app F =
      (itClosedNat Λ c g).hom.app ((lsh c.j Λ).obj F) ≫
        (push (itCpt c g).i Λ).map ((lshPullBC Λ c.j (itgZ c g)).hom.app F) := by
  rw [itExtNat_eq_ec, ec_assocPaste_hom_app]

end RamanujanPetersson.EtArithA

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

/-- `resSc φ X ⊣ coextSc φ X`. -/
def resCoextAdj (X : Scheme.{u}) : resSc φ X ⊣ coextSc φ X :=
  Adjunction.restrictFullyFaithful ((ModuleCat.restrictCoextendScalarsAdj φ).whiskerRight _)
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _) (Iso.refl _) (Iso.refl _)

section Push

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- `push` commutes with `resSc` (on the nose). -/
def pushResIso : push f Λ ⋙ resSc φ Y ≅ resSc φ X ⋙ push f Λ' := Iso.refl _

/-- `push` commutes with `coextSc` (on the nose). -/
def pushCoextIso : push f Λ' ⋙ coextSc φ Y ≅ coextSc φ X ⋙ push f Λ := Iso.refl _

end Push

section Lsh

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- `res j` commutes with `coextSc` (on the nose). -/
def resJCoextIso : res j Λ' ⋙ coextSc φ U ≅ coextSc φ X ⋙ res j Λ := Iso.refl _

end Lsh

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResPHU =====
section

/-!
# S4-EtArith-B2 (9) R5-B B1, part 1: unit coherence `pullUnit_res` (global sections)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

theorem secOf_eq_app {R : Type u} [CommRing R] {X : Scheme.{u}} {F : EtSh R X} (c : unitSh R X ⟶ F) :
    secOf c = (c.hom.app (op (etId X))).hom (RamanujanPetersson.EtPBC.EtMV.oneSec R X) := by
  rw [← Category.id_comp c, secOf_comp]
  rfl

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

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

variable {K : Type u} [Field K] [IsSepClosed K]

/-- `extFib` at the `K`-point `kPt s` as `itExtNat` at `s` (iso-level `rfl` at regular heads, kernel-cheap). -/
theorem extFib_kPt (s : Spec (CommRingCat.of K) ⟶ B) (F : EtSh Λ X) :
    extFib c (kPt s) F = (itExtNat Λ c s).app F :=
  rfl

end PbcC

section PbcC

end PbcC

section P4

variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
  (d : CptIso c c) (W : WeilSh Λ d.eX)

/-- The second `pullCompIso'` face of `κApp` in `extCube` form (iso-level `rfl`). -/
theorem pciB_eq (s : Spec (CommRingCat.of K) ⟶ B) :
    pullCompIso' Λ (fibι c.fbar (kPt (movePt (sigK τ) d.eB s))) (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).eP (fibι c.fbar (kPt (movePt (sigK τ) d.eB s)) ≫ (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).eP) rfl =
    pullCompIso' Λ (A := (itCpt c (movePt (sigK τ) d.eB s)).P) (itgP c (movePt (sigK τ) d.eB s)) d.eP.hom (itgP c (movePt (sigK τ) d.eB s) ≫ d.eP.hom) rfl :=
  rfl

end P4

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_P4Orb =====
section

/-!
# S4-EtArith-P, part Pa8a (row P4-ARITH, iterate form): fibre transports along a `σ`-orbit

For a compactification `c` of `f : X ⟶ B` with a self-`CptIso` `d` and a Weil sheaf `W` on `(X, d.eX)`:

* `fibOrb τ d W q i s : HEqv`: the fibre transport `fibT` composed (`transH`) along the orbit `s, movePt s, …`
  (`H^q(P_s, ext_s (G|X_s)) ≃+ H^q` at `orbitPt s i`), `fibOrb_zero_apply`, `fibOrb_succ_apply`;
* `fibEqH` (transport along `s = t`) and `pbcEquivC_stkEq` (`pbcEquivC` commutes with it);
* `fibArith τ d W q r s h`: `fibOrb` for `r` steps, then back to `s`, at a point over `F_(q^r)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}}
  {f : X ⟶ B} {c : Cpt f} (d : CptIso c c) (W : WeilSh Λ d.eX)

/-- **The fibre transport along `s = t`**. -/
def fibEqH (q : ℕ) {s t : Spec (CommRingCat.of K) ⟶ B} (h : s = t) :
    HEqv (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G))
      (((fibCpt c (kPt t)).ext Λ).obj ((pull (cptιX c (kPt t)) Λ).obj W.G)) q := by
  subst h
  exact reflH _ q

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_P4Le =====
section

/-!
# S4-EtArith-P, part Pa7d (row P4-ARITH): the stalk side of P4

`stkT` of `R^q f_! W` unfolded: `stkT_ext`, `stkT_ext_apply`.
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

section P4

variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
  (d : CptIso c c) (W : WeilSh Λ d.eX)

/-- `stkT` of `R^q f_! W` unfolded: the stalk transport, `bcMorSq`, then `R^q fbar_*` of `φ` of `extW`. -/
theorem stkT_ext (s : Spec (CommRingCat.of K) ⟶ B) (q : ℕ) :
    stkT τ d.eB (rshriekW d q W) s =
      (((sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).stalkTr (((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj W.G)) ≫ ((kPt (movePt (sigK τ) d.eB s)).stalkF Λ).map (bcMorSq Λ (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).eP (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).eS c.fbar c.fbar (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).wE q ((c.ext Λ).obj W.G)) ≫
        ((kPt (movePt (sigK τ) d.eB s)).stalkF Λ).map (((push c.fbar Λ).rightDerived q).map ((extTr d Λ).hom.app W.G ≫ (c.ext Λ).map W.φ.hom))) :
        ((kPt s).stalkF Λ).obj (((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj W.G)) ⟶ ((kPt (movePt (sigK τ) d.eB s)).stalkF Λ).obj (((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj W.G))) := by
  simp only [stkT, rshriekW_φ, Iso.trans_hom, Iso.app_hom, cptTr, asIso_hom, cptNatTr_app,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rfl

end P4

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B2_ResTens =====
section

/-!
# S4-EtArith-B2 (9) R6a: the level map after `⊗ Λ` (generic algebra)

For `Λ'`-linear `f : M' → M` into a `Λ`-module (`Algebra Λ' Λ`, `IsScalarTower Λ' Λ M`), the `Λ`-linear
`f.liftBaseChange Λ : Λ ⊗[Λ'] M' → M` (`1 ⊗ x ↦ f x`) is surjective when `f` is (`liftBaseChange_surjective`)
and **bijective when moreover `M' ≅ Λ'^r` and `M ≅ Λ^r` with `Λ` finite** (`liftBaseChange_bijective`).
`semilinearToLinear`: a `φ`-semilinear additive map is `Λ'`-linear for `Module.compHom M φ`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtArithB2

variable {Λ' Λ : Type*} [CommRing Λ'] [CommRing Λ] [Algebra Λ' Λ] {M' M : Type*} [AddCommGroup M']
  [Module Λ' M'] [AddCommGroup M] [Module Λ M] [Module Λ' M] [IsScalarTower Λ' Λ M]

/-- **`Λ ⊗[Λ'] M' ≅ M`** for a surjective `f` between free modules of the same rank (`Λ` finite). -/
theorem liftBaseChange_bijective [Finite Λ] (f : M' →ₗ[Λ'] M) (hf : Function.Surjective f) (r : ℕ)
    (eM' : M' ≃ₗ[Λ'] (Fin r → Λ')) (eM : M ≃ₗ[Λ] (Fin r → Λ)) :
    Function.Bijective (f.liftBaseChange Λ) := by
  let e₁ : Λ ⊗[Λ'] M' ≃ₗ[Λ] (Fin r → Λ) :=
    (LinearEquiv.baseChange Λ' Λ M' (Fin r → Λ') eM').trans (piScalarRight Λ' Λ Λ (Fin r))
  have : Finite (Λ ⊗[Λ'] M') := Finite.of_equiv _ e₁.toEquiv.symm
  refine (liftBaseChange_surjective f hf).bijective_of_nat_card_le ?_
  rw [Nat.card_congr eM.toEquiv, Nat.card_congr e₁.toEquiv]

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

end Alg

/-- The kernel sequence of an epimorphism is short exact. -/
theorem shortExact_kernel {C : Type*} [Category C] [Abelian C] {A B : C} (g : A ⟶ B) [Epi g] :
    (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g))
    inferInstance inferInstance

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

universe u

end RamanujanPetersson.EtArithB2

end

end


