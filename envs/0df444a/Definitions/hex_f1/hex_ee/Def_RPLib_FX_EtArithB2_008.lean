-- Prove2me | Definitions.hex_f1.hex_ee.Def_RPLib_FX_EtArithB2_008
-- name    : RPLib_FX_EtArithB2_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:54:49.185702+00:00
-- url     : https://prove2.me/theorems/f1ee60a6-edd6-50a7-a645-15ea935a852e
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 008
-- statement:
--   File 008 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_CubeJ`: S4-EtArith-A, part (A2-FROB, cube j): the open face of the `bcMor`/`σ` cube
--   * `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
--   * `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
--   * `S4.Def_RP_EtArith_B2_ResFibNat`: S4-EtArith-B2 (9) R5a: the fibre transport is natural in Weil maps
--   * `S4.Def_RP_EtArith_B2_ResFibCT`: S4-EtArith-B2 (10b) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
--   * `S4.Def_RP_EtArith_B2_ResFibT`: S4-EtArith-B2 (9) R5a': the fibre transport `fibT` is natural in Weil maps
--   * `S4.Def_RP_EtArith_B2_ResFibArN2`: S4-EtArith-B2 (9b) R5b: the fibre Frobenius `fibArith` is natural in Weil maps
--   * `S4.Def_RP_EtArith_B2_ResLvlAr`: S4-EtArith-B2 (12) R5-B B5: the level map commutes with the arithmetic Frobenius
--   * `S4.Def_RP_EtArith_B2_ResTensL`: S4-EtArith-B2 (9) R6c: semilinear level maps after `⊗ Λ` (generic algebra)
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_bb.hex_2c.Def_RPLib_FX_EtArithB2_003
import Definitions.hex_ee.hex_c1.Def_RPLib_FX_EtArithB2_004
import Definitions.hex_fa.hex_69.Def_RPLib_FX_EtArithB2_005

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 008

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

* `S4.Def_RP_EtArith_A_CubeJ`: S4-EtArith-A, part (A2-FROB, cube j): the open face of the `bcMor`/`σ` cube
* `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
* `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
* `S4.Def_RP_EtArith_B2_ResFibNat`: S4-EtArith-B2 (9) R5a: the fibre transport is natural in Weil maps
* `S4.Def_RP_EtArith_B2_ResFibCT`: S4-EtArith-B2 (10b) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
* `S4.Def_RP_EtArith_B2_ResFibT`: S4-EtArith-B2 (9) R5a': the fibre transport `fibT` is natural in Weil maps
* `S4.Def_RP_EtArith_B2_ResFibArN2`: S4-EtArith-B2 (9b) R5b: the fibre Frobenius `fibArith` is natural in Weil maps
* `S4.Def_RP_EtArith_B2_ResLvlAr`: S4-EtArith-B2 (12) R5-B B5: the level map commutes with the arithmetic Frobenius
* `S4.Def_RP_EtArith_B2_ResTensL`: S4-EtArith-B2 (9) R6c: semilinear level maps after `⊗ Λ` (generic algebra)
-/

set_option autoImplicit false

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

end Gen

variable {X₂ B₂ X₁ B₁ B₂' B₁' : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  {g₂ : B₂' ⟶ B₂} {g₁ : B₁' ⟶ B₁} (d : CptIso c₂ c₁) (eB' : B₂' ≅ B₁')
  (hg : g₂ ≫ d.eB.hom = eB'.hom ≫ g₁)

/-- **The open face of the cube**: `lshPullBC` commutes with the lsh halves of `extTr d`, `extTr d'`. -/
theorem cubeJ (F : EtSh Λ X₁) :
    (pullCompIso' Λ (itCptIso d eB' hg).eZ.hom (itgZ c₁ g₁) (itgZ c₂ g₂ ≫ d.eZ.hom)
        (itgZ_itZIso d eB' hg)).hom.app ((lsh c₁.j Λ).obj F) ≫
      (pull (itCptIso d eB' hg).eZ.hom Λ).map ((lshPullBC Λ c₁.j (itgZ c₁ g₁)).hom.app F) ≫
      (trJ Λ (itCptIso d eB' hg)).hom.app ((pull (itgX c₁ g₁) Λ).obj F) ≫
      (lsh (itCpt c₂ g₂).j Λ).map
        ((pullCompIso' Λ (itCptIso d eB' hg).eX.hom (itgX c₁ g₁) (itgX c₂ g₂ ≫ d.eX.hom)
          (itgX_itXIso d eB' hg)).inv.app F ≫
        (pullCompIso' Λ (itgX c₂ g₂) d.eX.hom (itgX c₂ g₂ ≫ d.eX.hom) rfl).hom.app F) =
    (pullCompIso' Λ (itgZ c₂ g₂) d.eZ.hom (itgZ c₂ g₂ ≫ d.eZ.hom) rfl).hom.app ((lsh c₁.j Λ).obj F) ≫
      (pull (itgZ c₂ g₂) Λ).map ((trJ Λ d).hom.app F) ≫
      (lshPullBC Λ c₂.j (itgZ c₂ g₂)).hom.app ((pull d.eX.hom Λ).obj F) :=
  cubeJ_hom_gen (Λ := Λ) (U := X₁) (Z := c₁.Z) (U₁ := itX c₁ g₁) (Z₁ := (itCpt c₁ g₁).Z) (U₂ := X₂)
    (Z₂ := c₂.Z) (U'' := itX c₂ g₂) (Z'' := (itCpt c₂ g₂).Z)
    c₁.j (itCpt c₁ g₁).j c₂.j (itCpt c₂ g₂).j
    (itgX c₁ g₁) (itgZ c₁ g₁) pullback.condition
    (itCptIso d eB' hg).eX.hom (itCptIso d eB' hg).eZ.hom (itCptIso d eB' hg).hj.symm
    d.eX.hom d.eZ.hom d.hj.symm
    (itgX c₂ g₂) (itgZ c₂ g₂) pullback.condition
    (itgX_itXIso d eB' hg) (itgZ_itZIso d eB' hg)
    (lshPullBC Λ c₁.j (itgZ c₁ g₁)) (lshPullBC_inv_it c₁ g₁)
    (trJ Λ (itCptIso d eB' hg)) (trJ_inv_eq (itCptIso d eB' hg))
    (trJ Λ d) (trJ_inv_eq d)
    (lshPullBC Λ c₂.j (itgZ c₂ g₂)) (lshPullBC_inv_it c₂ g₂) F

end RamanujanPetersson.EtArithA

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

theorem resCoext_unit_resJ (M : EtSh Λ X) :
    (resCoextAdj φ U).unit.app ((res j Λ).obj M) =
      (res j Λ).map ((resCoextAdj φ X).unit.app M) ≫ (resJCoextIso φ j).inv.app ((resSc φ X).obj M) := by
  rfl

end Lsh

section PullRes

end PullRes

section LshPull

end LshPull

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

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- **Transport along `d : CptIso c₂ c₁`** on `H^n(P, c.ext G)`: `H^n(P₁, c₁.ext G) ≃+ H^n(P₂, c₂.ext (eX^* G))`
(S4-EtArith-A `trE` for a general `d`): `pullH` along `eP`, then `extTrApp`. -/
def trEG (G : EtSh Λ X₁) (n : ℕ) : HEqv ((c₁.ext Λ).obj G) ((c₂.ext Λ).obj ((pull d.eX.hom Λ).obj G)) n :=
  transH (pullH d.eP.hom ((c₁.ext Λ).obj G) n) (Hiso Λ (extTrApp d Λ G) n)

end TrG

section PbcC

end PbcC

section PbcC

end PbcC

section P4

variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
  (d : CptIso c c) (W : WeilSh Λ d.eX)

/-- **The fibre coefficient iso** `eX'^* (G|X_s) ≅ G|X_{s'}` (`pullCompIso'` faces, then `φ`; an `Iso` composite, so
the big isos stay syntactic subterms). -/
def fibCoef (s : Spec (CommRingCat.of K) ⟶ B) :
    (pull (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eX.hom Λ).obj ((pull (itgX c s) Λ).obj W.G) ≅ (pull (itgX c (movePt (sigK τ) d.eB s)) Λ).obj W.G :=
  ((pullCompIso' Λ (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eX.hom (itgX c s) (itgX c (movePt (sigK τ) d.eB s) ≫ d.eX.hom) (itgX_itXIso d (sigK τ) (movePt_sq (sigK τ) d.eB s))).app W.G).symm ≪≫
    (pullCompIso' Λ (itgX c (movePt (sigK τ) d.eB s)) d.eX.hom (itgX c (movePt (sigK τ) d.eB s) ≫ d.eX.hom) rfl).app W.G ≪≫
    (pull (itgX c (movePt (sigK τ) d.eB s)) Λ).mapIso W.φ

/-- `fibCoef` written out (`rfl` at regular heads; the faces are then syntactically those of `extCube`). -/
theorem fibCoef_eq (s : Spec (CommRingCat.of K) ⟶ B) :
    fibCoef τ d W s = ((pullCompIso' Λ (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eX.hom (itgX c s) (itgX c (movePt (sigK τ) d.eB s) ≫ d.eX.hom) (itgX_itXIso d (sigK τ) (movePt_sq (sigK τ) d.eB s))).app W.G).symm ≪≫
      (pullCompIso' Λ (itgX c (movePt (sigK τ) d.eB s)) d.eX.hom (itgX c (movePt (sigK τ) d.eB s) ≫ d.eX.hom) rfl).app W.G ≪≫ (pull (itgX c (movePt (sigK τ) d.eB s)) Λ).mapIso W.φ :=
  rfl

/-- **The fibre transport** `H^q(P_s, ext_s (G|X_s)) ≃+ H^q(P_{s'}, ext_{s'} (G|X_{s'}))`, `s' = movePt s`
(fibre `Cpt`s in `fibCpt` form, as in `pbcEquivC`): `trEG` along the fibre `CptIso` (S4-EtArith-A `itCptIso` over
`σ_K(τ)`), then `fibCoef`. -/
def fibT (s : Spec (CommRingCat.of K) ⟶ B) (q : ℕ) : HEqv (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) (((fibCpt c (kPt (movePt (sigK τ) d.eB s))).ext Λ).obj ((pull (cptιX c (kPt (movePt (sigK τ) d.eB s))) Λ).obj W.G)) q :=
  transH (trEG (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)) ((pull (itgX c s) Λ).obj W.G) q) (Hiso Λ (((itCpt c (movePt (sigK τ) d.eB s)).ext Λ).mapIso (fibCoef τ d W s)) q)

/-- **The left side of P4 as a function** of `x ∈ H^q` of the fibre at `s`. -/
def lhsF (s : Spec (CommRingCat.of K) ⟶ B) (q : ℕ) (x : H Λ ((pull (fibι c.fbar (kPt s)) Λ).obj ((c.ext Λ).obj W.G)) q) : H Λ (((fibCpt c (kPt (movePt (sigK τ) d.eB s))).ext Λ).obj ((pull (cptιX c (kPt (movePt (sigK τ) d.eB s))) Λ).obj W.G)) q :=
  Ewa (Hiso Λ (extFib c (kPt (movePt (sigK τ) d.eB s)) W.G) q) (Ewha (Hmap Λ ((pull (fibι c.fbar (kPt (movePt (sigK τ) d.eB s))) Λ).map ((extTr d Λ).hom.app W.G ≫ (c.ext Λ).map W.φ.hom)) q) ((sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).fibH ((c.ext Λ).obj W.G) q x))

end P4

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibNat =====
section

/-!
# S4-EtArith-B2 (9) R5a: the fibre transport is natural in Weil maps

For a map of Weil sheaves `a : W ⟶ W'` on `(X, d.eX)`:
* `pullH_natural`, `trEG_natural`: `pullH` and the transport `trEG` along a `CptIso` are natural in the sheaf;
* `coefNat` (generic) and `fibCoef_natural`: the fibre coefficient iso `fibCoef` commutes with `a`;
(`fibT_natural` is in `ResFibT`.)
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ : Type u} [CommRing Λ]

section TrG

end TrG

section P4

variable {K : Type u} [Field K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
  (d : CptIso c c)

/-- `fibCoef` commutes with a Weil map. -/
theorem fibCoef_natural [IsSepClosed K] {W W' : WeilSh Λ d.eX} (a : WeilHom Λ W W')
    (s : Spec (CommRingCat.of K) ⟶ B) :
    (pull (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eX.hom Λ).map ((pull (itgX c s) Λ).map a.a) ≫
        (fibCoef τ d W' s).hom =
      (fibCoef τ d W s).hom ≫ (pull (itgX c (movePt (sigK τ) d.eB s)) Λ).map a.a := by
  rw [fibCoef_eq, fibCoef_eq]
  exact coefNat _ _ _ _ _ _ _ _ _ _ a.comm

end P4

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibCT =====
section

/-!
# S4-EtArith-B2 (10b) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars

The concrete `fibCoef`, `fibT` are `rfl`-instances of `fibCoefG`, `fibTG` (`fibCoef_eq_gen`, `fibT_eq_gen`), giving
**`fibCoef_res`** and **`fibT_res`** (the latter in `Ewa`/`Ewr` form).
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

omit [CommRing Λ'] [IsSepClosed K] in
theorem fibCoef_eq_gen (W : WeilSh Λ d.eX) (s : Spec (CommRingCat.of K) ⟶ B) :
    fibCoef τ d W s = fibCoefG Λ (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eX.hom (itgX c s)
      (itgX c (movePt (sigK τ) d.eB s)) d.eX (itgX_itXIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)) W :=
  rfl

end P4

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibT =====
section

/-!
# S4-EtArith-B2 (9) R5a': the fibre transport `fibT` is natural in Weil maps

**`fibT_natural`**: for a map of Weil sheaves `a : W ⟶ W'`, the fibre transport `fibT` of S4-EtArith-P commutes
with `Hmap` of `ext_s ((pull ι_s).map a)` (`trEG_natural`, then `Hiso_Hmap` with `fibCoef_natural_ext`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B}
  {c : Cpt f} (d : CptIso c c)

/-- `fibCoef_natural` under `ext` of the moved fibre. -/
theorem fibCoef_natural_ext [IsSepClosed K] {W W' : WeilSh Λ d.eX} (a : WeilHom Λ W W')
    (s : Spec (CommRingCat.of K) ⟶ B) :
    ((itCpt c (movePt (sigK τ) d.eB s)).ext Λ).map
        ((pull (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eX.hom Λ).map ((pull (itgX c s) Λ).map a.a)) ≫
        ((itCpt c (movePt (sigK τ) d.eB s)).ext Λ).map (fibCoef τ d W' s).hom =
      ((itCpt c (movePt (sigK τ) d.eB s)).ext Λ).map (fibCoef τ d W s).hom ≫
        ((itCpt c (movePt (sigK τ) d.eB s)).ext Λ).map ((pull (itgX c (movePt (sigK τ) d.eB s)) Λ).map a.a) := by
  rw [← Functor.map_comp, ← Functor.map_comp, fibCoef_natural]

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibArN2 =====
section

/-!
# S4-EtArith-B2 (9b) R5b: the fibre Frobenius `fibArith` is natural in Weil maps

`fibEqH_natural` and **`fibArith_natural`**: for a map of Weil sheaves `a : W ⟶ W'`, `fibArith W'` and `fibArith W`
(S4-EtArith-P) commute with `Hmap` of `ext_s ((pull ι_s).map a)` (`fibOrb_natural` is in `ResFibArN`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}}
  {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- `fibEqH` is natural in Weil maps. -/
theorem fibEqH_natural {W W' : WeilSh Λ d.eX} (a : WeilHom Λ W W') (q : ℕ) {s t : Spec (CommRingCat.of K) ⟶ B}
    (h : s = t) (x : H Λ (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) q) :
    Ewa (fibEqH d W' q h) (Hmap Λ (((fibCpt c (kPt s)).ext Λ).map ((pull (cptιX c (kPt s)) Λ).map a.a)) q x) =
      Hmap Λ (((fibCpt c (kPt t)).ext Λ).map ((pull (cptιX c (kPt t)) Λ).map a.a)) q
        (Ewa (fibEqH d W q h) x) := by
  subst h
  rfl

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLvlAr =====
section

/-!
# S4-EtArith-B2 (12) R5-B B5: the level map commutes with the arithmetic Frobenius

**`lvl_arith`**: for a map of Weil sheaves `red : W' ⟶ resW φ W` and a `K`-point `s` over `F_(q^r)`, the level map
`lvl` (R4) commutes with `arithPt` of `rshriekW` on both sides (`compLvl_comm` with `pbcEquivC_arithPt` over both
rings, `fibArith_natural` and `fibArith_res`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

theorem Hiso_symm_eq {R : Type u} [CommRing R] {X : Scheme.{u}} {F G : EtSh R X} (e : F ≅ G) (n : ℕ)
    (y : H R G n) : (Hiso R e n).symm y = Hiso R e.symm n y := by
  apply (Hiso R e n).injective
  rw [AddEquiv.apply_symm_apply, Hiso_eq_Hmap, Hiso_eq_Hmap, Hmap_comp', Iso.symm_hom, Iso.inv_hom_id, Hmap_id']

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResTensL =====
section

/-!
# S4-EtArith-B2 (9) R6c: semilinear level maps after `⊗ Λ` (generic algebra)

For a ring map `φ : Λ' →+* Λ` and a `φ`-semilinear additive `g : M' →+ M` (`g (r • y) = φ r • g y`):
* **`tensLvl`**: the `Λ`-linear `Λ ⊗[Λ'] M' →ₗ[Λ] M`, `a ⊗ y ↦ a • g y` (for `φ.toAlgebra`), and
  **`tensLvl_bijective`**: bijective when `g` is surjective, `M' ≅ Λ'^r`, `M ≅ Λ^r`, `Λ` finite;
* **`basisOfSemilinear`**: if moreover `b'` is a `Λ'`-basis of `M'` and `M` has a `Λ`-basis with the same
  index type, then `i ↦ g (b' i)` is a `Λ`-basis of `M` (`basisOfSemilinear_apply`).
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtArithB2

variable {Λ' Λ : Type*} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) {M' M : Type*} [AddCommGroup M']
  [Module Λ' M'] [AddCommGroup M] [Module Λ M]

/-- **`Λ ⊗[Λ'] M' ≅ M`** along a surjective semilinear `g` between free modules of the same rank. -/
theorem tensLvl_bijective [Finite Λ] (g : M' →+ M) (hg : ∀ (r : Λ') (y : M'), g (r • y) = φ r • g y)
    (hs : Function.Surjective g) (r : ℕ) (eM' : M' ≃ₗ[Λ'] (Fin r → Λ')) (eM : M ≃ₗ[Λ] (Fin r → Λ)) :
    letI := φ.toAlgebra; Function.Bijective (tensLvl φ g hg) := by
  let := φ.toAlgebra
  let := Module.compHom M φ
  let := compHom_isScalarTower φ (M := M)
  exact liftBaseChange_bijective (semiLin φ g hg) hs r eM' eM

end RamanujanPetersson.EtArithB2

end

end


