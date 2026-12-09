-- Prove2me | Definitions.hex_9c.hex_47.Def_RPLib_FX_EtArithB2_001
-- name    : RPLib_FX_EtArithB2_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:47:38.282809+00:00
-- url     : https://prove2.me/theorems/9c4745de-93d3-5f9a-8156-e178237f2b05
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 001
-- statement:
--   File 001 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_Weil`: S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`
--   * `S4.Def_RP_EtArith_A_ArithH`: S4-EtArith-A, part 11c (row P15-FROB): `Hiso` as `Hmap` (generic)
--   * `S4.Def_RP_EtArith_A_ItSig`: S4-EtArith-A, part 8 (row A2-FROB, data): `σ` on S4-EtPBC-C1's base-changed compactification `itCpt c g`
--   * `S4.Def_RP_EtArith_A_CubeI`: S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube
--   * `S4.Def_RP_EtArith_A_PbcSig`: S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points
--   * `S4.Def_RP_EtPBC_C1_PbcC`: S4-EtPBC-C1, part 20b: the named equivalence `pbcEquivC` for `R^q f_!`
--   * `S4.Def_RP_EtArith_A_CubeJ`: S4-EtArith-A, part (A2-FROB, cube j): the open face of the `bcMor`/`σ` cube
--   * `S4.Def_RP_EtArith_A_ExtCube`: S4-EtArith-A, part (A2-FROB, ext cube): the extension base change commutes with the transports
--   * `S4.Def_RP_EtArith_B2_Res`: S4-EtArith-B2 (9) R0: restriction and extension of scalars on etale sheaves
--   * `S4.Def_RP_EtArith_B2_ResPull`: S4-EtArith-B2 (9) R1a: `resSc` commutes with `push`, `pull`, `lsh` and constant sheaves
--   * `S4.Def_RP_EtArith_B2_ResLvlG`: S4-EtArith-B2 (9) R4c: generic algebra for the level map
--   * `S4.Def_RP_EtArith_B2_ResFibIso`: S4-EtArith-B2 (9) R4d: object-level coefficient isos on fibres; `pbcEquivC` is linear
--   * `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_58.hex_29.Def_RPLib_FX_EtArithP_001
import Definitions.hex_42.hex_bc.Def_RPLib_FX_EtPBCC2_006

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 001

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

* `S4.Def_RP_EtArith_A_Weil`: S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`
* `S4.Def_RP_EtArith_A_ArithH`: S4-EtArith-A, part 11c (row P15-FROB): `Hiso` as `Hmap` (generic)
* `S4.Def_RP_EtArith_A_ItSig`: S4-EtArith-A, part 8 (row A2-FROB, data): `σ` on S4-EtPBC-C1's base-changed compactification `itCpt c g`
* `S4.Def_RP_EtArith_A_CubeI`: S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube
* `S4.Def_RP_EtArith_A_PbcSig`: S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points
* `S4.Def_RP_EtPBC_C1_PbcC`: S4-EtPBC-C1, part 20b: the named equivalence `pbcEquivC` for `R^q f_!`
* `S4.Def_RP_EtArith_A_CubeJ`: S4-EtArith-A, part (A2-FROB, cube j): the open face of the `bcMor`/`σ` cube
* `S4.Def_RP_EtArith_A_ExtCube`: S4-EtArith-A, part (A2-FROB, ext cube): the extension base change commutes with the transports
* `S4.Def_RP_EtArith_B2_Res`: S4-EtArith-B2 (9) R0: restriction and extension of scalars on etale sheaves
* `S4.Def_RP_EtArith_B2_ResPull`: S4-EtArith-B2 (9) R1a: `resSc` commutes with `push`, `pull`, `lsh` and constant sheaves
* `S4.Def_RP_EtArith_B2_ResLvlG`: S4-EtArith-B2 (9) R4c: generic algebra for the level map
* `S4.Def_RP_EtArith_B2_ResFibIso`: S4-EtArith-B2 (9) R4d: object-level coefficient isos on fibres; `pbcEquivC` is linear
* `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_Weil =====
section

/-!
# S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`

For a scheme `X` with an automorphism `σ : X ≅ X` (an `F_q`-structure: `σ` covers `Spec (Frob_K)`):
* **`WeilSh Λ σ`**: an étale sheaf `G` with `φ : σ^* G ≅ G`; `WeilHom` (maps commuting with `φ`);
* operations: `pullW f hf` (pullback along `f` with `f ≫ σ_Y = σ_X ≫ f`, twisting iso `pullSq f hf`),
  `constW M` / `unitW`
  (canonical `φ` on constant sheaves), `tensW` (`⊗`), `rshriekW d q` (`R^q f_!` along a
  `d : CptIso c c`, with `φ` from S4-EtPBC-C1's `cptTr`);
* **`arithHc d W n`**: `H^n_c(X, G) ≃+ H^n_c(X, G)` (C2 `hcTr d` then `hcIso c φ`) and the geometric Frobenius
  **`frobHc d W n := (arithHc d W n).symm`** (convention of Def_RP_Kummer_Frob / review R4: `F = φ⁻¹`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2

universe u

variable (Λ : Type u) [CommRing Λ]

/-- A map of Weil sheaves: a sheaf map commuting with the Frobenius structures. -/
structure WeilHom {X : Scheme.{u}} {σ : X ≅ X} (W W' : WeilSh Λ σ) where
  /-- the underlying sheaf map -/
  a : W.G ⟶ W'.G
  comm : (pull σ.hom Λ).map a ≫ W'.φ.hom = W.φ.hom ≫ a

section Pull

end Pull

section Const

end Const

section Rshriek

end Rshriek

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArithH =====
section

/-!
# S4-EtArith-A, part 11c (row P15-FROB): `Hiso` as `Hmap` (generic)

* `Hiso_eq_Hmap`: `Hiso e = Hmap e.hom`; `Hiso_Hmap`: `Hiso` along isos commuting with a square of maps.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

section Gen

/-- `Hiso` along isos commuting with a square of maps. -/
theorem Hiso_Hmap {Y : Scheme.{u}} {F F' G G' : EtSh Λ Y} (e : F ≅ G) (e' : F' ≅ G') (p : F ⟶ F')
    (a : G ⟶ G') (h : p ≫ e'.hom = e.hom ≫ a) (n : ℕ) (x : H Λ F n) :
    Hiso Λ e' n (Hmap Λ p n x) = Hmap Λ a n (Hiso Λ e n x) := by
  simp only [Hiso, extIsoRight_apply, Hmap_apply, ext_comp_mk₀_comp_mk₀, h]

end Gen

end RamanujanPetersson.EtArithA

end

end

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

/-- `P' = P ×_B B'` along `d`. -/
def itPIso : itP c₂ g₂ ≅ itP c₁ g₁ := pbIso d.eP eB' d.eB d.hf hg

set_option backward.isDefEq.respectTransparency false in
theorem itgP_itPIso : itgP c₂ g₂ ≫ d.eP.hom = (itPIso d eB' hg).hom ≫ itgP c₁ g₁ := by
  simp [itPIso, pbIso_hom]

end RamanujanPetersson.EtArithA

end

end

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

/-- The diagonal square of the closed face. -/
theorem itSq_w : (itCpt c₂ g₂).i ≫ (itgP c₂ g₂ ≫ d.eP.hom) = (itgZ c₂ g₂ ≫ d.eZ.hom) ≫ c₁.i := by
  simp only [Category.assoc]
  rw [← d.hi, pullback.condition_assoc]

/-- `itClosedNat` is the base change cell of its pullback square, at the level of natural transformations
(an equation of `.app H` forms with different cells would make the kernel evaluate the cells). -/
theorem itClosedNat_hom {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) :
    (itClosedNat Λ c g).hom = bcCell Λ (Xs := (itCpt c g).Z) (Ys := (itCpt c g).P) (itgZ c g) (itgP c g) c.i
      (itCpt c g).i pullback.condition.symm := by
  rw [itClosedNat_eq, asIso_hom]

section Gen

end Gen

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PbcSig =====
section

/-!
# S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points

For `f : P ⟶ Y`, σ-structures `σP`, `σY` with `f ≫ σY = σP ≫ f`, and two independent `K`-points `s, s'` of `Y`
with `s' ≫ σY = σ_K(τ) ≫ s` (`τ : K ≃+* K` arbitrary; no `s' = s`):

* `kPt s : GeomPt Y` (a `K`-point as a geometric point, `K` separably closed);
* **`sigSqMor`**: the morphism of `(f, s)`-squares `(f, s') ⟶ (f, s)` (`eP = σP`, `eS = σY`, `σ = σ_K(τ)`);
* **`pbcEquiv_sig`**: `pbcEquiv` at `s'` of the transported stalk element = `fibH` of `pbcEquiv` at `s`
  (S4-EtPBC-C1 `pbcEquiv_sqTr`);
* **`pbcEquiv_frob`**: for a Weil sheaf `W` on `(P, σP)`, the Frobenius form: after `R^q f_*(φ)`,
  `pbcEquiv` at `s'` = `(ι_{s'}^* φ)_* ∘ fibH ∘ pbcEquiv` at `s`.
The fibre `CptIso` for the compact form is `cptIsoBC` (Def_RP_EtArith_A_CptSig).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

section KPt

end KPt

section Sig

variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {P Y : Scheme.{u}} {f : P ⟶ Y}
  (σP : P ≅ P) (σY : Y ≅ Y) (hf : f ≫ σY.hom = σP.hom ≫ f)
  (s s' : Spec (CommRingCat.of K) ⟶ Y) (hs : s' ≫ σY.hom = (sigK τ).hom ≫ s)

/-- **`pbcEquiv` under the σ-moved pair of `K`-points** (instance of `pbcEquiv_sqTr`). -/
theorem pbcEquiv_sig [UniversallyClosed f] (hg : PBCGood Λ f (kPt s)) (hg' : PBCGood Λ f (kPt s'))
    (F : EtSh Λ P) (q : ℕ) (y : ((kPt s).stalkF Λ).obj (((push f Λ).rightDerived q).obj F)) :
    pbcEquiv f (kPt s') hg' ((pull (sigSqMor τ σP σY hf s s' hs).eP Λ).obj F) q
        ((((kPt s').stalkF Λ).map (bcMorSq Λ (sigSqMor τ σP σY hf s s' hs).eP (sigSqMor τ σP σY hf s s' hs).eS
          f f (sigSqMor τ σP σY hf s s' hs).wE q F)).hom
          (((sigSqMor τ σP σY hf s s' hs).stalkTr (((push f Λ).rightDerived q).obj F)).hom y)) =
      (sigSqMor τ σP σY hf s s' hs).fibH F q (pbcEquiv f (kPt s) hg F q y) :=
  (sigSqMor τ σP σY hf s s' hs).pbcEquiv_sqTr hg hg' F q y

end Sig

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtPBC_C1_PbcC =====
section

/-!
# S4-EtPBC-C1, part 20b: the named equivalence `pbcEquivC` for `R^q f_!`

* `hiso_hmap`: `H^n(Z, -)` on a commutative square whose sides are isomorphisms;
* `extFib c s F : ι^* (ext F) ≅ ext_s (F|X_s)` (`itExtNat` at `g = s.pt`) and `extFib_natural`;
* **`pbcEquivC c s hg F q : (R^q f_! F)_s ≃+ H^q(P_s, ext_s (F|X_s))`** (`pbcEquiv` for `c.fbar` on `c.ext F`, then
  `extFib`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

set_option backward.isDefEq.respectTransparency false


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

/-- A chain of isomorphism components is determined by the chain of inverses (generic). -/
theorem hom_eq_of_inv_eq {C : Type*} [Category C] {A B D E G H K : C} (p : A ≅ B) (q : B ≅ D) (r : D ≅ E)
    (s : E ≅ G) (p' : A ≅ H) (q' : H ≅ K) (r' : K ≅ G)
    (h : s.inv ≫ r.inv ≫ q.inv ≫ p.inv = r'.inv ≫ q'.inv ≫ p'.inv) :
    p.hom ≫ q.hom ≫ r.hom ≫ s.hom = p'.hom ≫ q'.hom ≫ r'.hom := by
  have h2 := (Iso.inv_eq_inv (p ≪≫ q ≪≫ r ≪≫ s) (p' ≪≫ q' ≪≫ r')).mp
    (by simp only [Iso.trans_inv, Category.assoc]; exact h)
  simpa only [Iso.trans_hom, Category.assoc] using h2

variable {Λ : Type u} [CommRing Λ]

section Gen

end Gen

variable {X₂ B₂ X₁ B₁ B₂' B₁' : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  {g₂ : B₂' ⟶ B₂} {g₁ : B₁' ⟶ B₁} (d : CptIso c₂ c₁) (eB' : B₂' ≅ B₁')
  (hg : g₂ ≫ d.eB.hom = eB'.hom ≫ g₁)

/-- `lshPullBC` of the iterated compactification is the `lshCell` of its square, written with the names
`itgX`, `(itCpt c g).j` (an equation of natural transformations: cheap for the kernel). -/
theorem lshPullBC_inv_it {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) :
    (lshPullBC Λ c.j (itgZ c g)).inv =
      lshCell Λ c.j (itgZ c g) (itgX c g) (itCpt c g).j pullback.condition :=
  lshPullBC_inv_eq c.j (itgZ c g)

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

variable {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]

/-- Naturality of `α : F ⋙ G ⟶ H ⋙ K` with the composite functors written out (all functors variables). -/
theorem nat_nested (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₄) (H : C₁ ⥤ C₃) (K : C₃ ⥤ C₄) (α : F ⋙ G ⟶ H ⋙ K)
    {X Y : C₁} (f : X ⟶ Y) : G.map (F.map f) ≫ α.app Y = α.app X ≫ K.map (H.map f) :=
  α.naturality f

/-- **The chase of the ext cube** (pure category theory): the closed face `hI` and the open face `hJ`
(precomposed with the inverse `z₁` of `zh`), joined by the naturality squares `hN1`, `hN2`. -/
theorem extCube_chase (G : C₃ ⥤ C₄) {O0 O1 O2 O3 Q1 Q2 Q3 : C₄} {A Y1 Y2 Y3 Z1 Z2 Z3 : C₃}
    {k1 : O0 ⟶ O1} {n1 : O1 ⟶ O2} {m1 : O2 ⟶ O3} {t1 : O3 ⟶ G.obj Y1} {s1 : Y1 ⟶ Y2} {r1 : Y2 ⟶ Y3}
    {k2 : O0 ⟶ Q1} {p2 : Q1 ⟶ Q2} {q2 : Q2 ⟶ Q3} {u2 : Q3 ⟶ G.obj Z3} {v2 : Z3 ⟶ Y3}
    {t0 : O2 ⟶ G.obj A} {e1 : A ⟶ Y1} {z1 : A ⟶ Z1} {zh : Z1 ⟶ A} {z2 : Z1 ⟶ Z2} {u0 : Q2 ⟶ G.obj Z2}
    {g2 : Z2 ⟶ Z3}
    (hN1 : m1 ≫ t1 = t0 ≫ G.map e1)
    (hI : k1 ≫ n1 ≫ t0 ≫ G.map (z1 ≫ z2) = k2 ≫ p2 ≫ u0)
    (hJ : zh ≫ e1 ≫ s1 ≫ r1 = z2 ≫ g2 ≫ v2) (hz : z1 ≫ zh = 𝟙 A)
    (hN2 : u0 ≫ G.map g2 = q2 ≫ u2) :
    k1 ≫ (n1 ≫ m1) ≫ (t1 ≫ G.map s1) ≫ G.map r1 = k2 ≫ (p2 ≫ q2) ≫ u2 ≫ G.map v2 := by
  have hJ' : e1 ≫ s1 ≫ r1 = z1 ≫ z2 ≫ g2 ≫ v2 := by
    rw [← hJ, ← Category.assoc z1 zh, hz, Category.id_comp]
  have hJm : G.map e1 ≫ G.map s1 ≫ G.map r1 = G.map z1 ≫ G.map z2 ≫ G.map g2 ≫ G.map v2 := by
    simpa only [Functor.map_comp] using congrArg G.map hJ'
  have hI' : k1 ≫ n1 ≫ t0 ≫ G.map z1 ≫ G.map z2 = k2 ≫ p2 ≫ u0 := by
    simpa only [Functor.map_comp] using hI
  simp only [Category.assoc]
  rw [reassoc_of% hN1, hJm, reassoc_of% hI', reassoc_of% hN2]

/-- `assoc ≪≫ whiskerLeft α ≪≫ assoc⁻¹ ≪≫ whiskerRight β ≪≫ assoc` at an object (all functors variables). -/
theorem ec_assocPaste_hom_app {C₅ C₆ : Type*} [Category C₅] [Category C₆]
    (A : C₁ ⥤ C₂) (B : C₂ ⥤ C₃) (H : C₃ ⥤ C₄) (K : C₂ ⥤ C₅) (M : C₅ ⥤ C₄) (N : C₁ ⥤ C₆)
    (Q : C₆ ⥤ C₅) (α : B ⋙ H ≅ K ⋙ M) (β : A ⋙ K ≅ N ⋙ Q) (x : C₁) :
    (Functor.associator A B H ≪≫ Functor.isoWhiskerLeft A α ≪≫ (Functor.associator A K M).symm ≪≫
      Functor.isoWhiskerRight β M ≪≫ Functor.associator N Q M).hom.app x =
      α.hom.app (A.obj x) ≫ M.map (β.hom.app x) := by
  simp

end Chase

variable {Λ : Type u} [CommRing Λ]

/-- `itExtNat` unfolded (`rfl` with the definition's own text: kernel-cheap). -/
theorem itExtNat_eq_ec {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) :
    itExtNat Λ c g = (Functor.associator (lsh c.j Λ) (push c.i Λ) (pull (itgP c g) Λ) ≪≫
      Functor.isoWhiskerLeft (lsh c.j Λ) (itClosedNat Λ c g) ≪≫
      (Functor.associator (lsh c.j Λ) (pull (itgZ c g) Λ) (push (itCpt c g).i Λ)).symm ≪≫
      Functor.isoWhiskerRight (lshPullBC Λ c.j (itgZ c g)) (push (itCpt c g).i Λ) ≪≫
      Functor.associator (pull (pullback.fst c.j (itgZ c g)) Λ) (lsh (pullback.snd c.j (itgZ c g)) Λ)
        (push (itCpt c g).i Λ)) := rfl

/-- `c.ext = j_! ⋙ i_*` on morphisms. -/
theorem ext_map_ec {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) {F G : EtSh Λ X} (m : F ⟶ G) :
    (c.ext Λ).map m = (push c.i Λ).map ((lsh c.j Λ).map m) := rfl

/-- `pullCompIso'` along `itgZ c g` with the source written `(itCpt c g).Z` (iso-level `rfl`). -/
theorem pci_itZ_eq {X B B' C : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) (e : c.Z ⟶ C) :
    pullCompIso' Λ (itgZ c g) e (itgZ c g ≫ e) rfl =
      pullCompIso' Λ (A := (itCpt c g).Z) (itgZ c g) e (itgZ c g ≫ e) rfl := rfl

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

/-- **Restriction of scalars** `EtSh Λ X ⥤ EtSh Λ' X` along `φ : Λ' →+* Λ`. -/
def resSc : EtSh Λ X ⥤ EtSh Λ' X :=
  sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{u} φ)

/-- **Extension of scalars** `EtSh Λ' X ⥤ EtSh Λ X` (sheafified `- ⊗_Λ' Λ`). -/
def extSc : EtSh Λ' X ⥤ EtSh Λ X :=
  Sheaf.composeAndSheafify X.smallEtaleTopology (ModuleCat.extendScalars.{u} φ)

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

/-- **Coextension of scalars** `EtSh Λ' X ⥤ EtSh Λ X`. -/
def coextSc (X : Scheme.{u}) : EtSh Λ' X ⥤ EtSh Λ X :=
  sheafCompose X.smallEtaleTopology (ModuleCat.coextendScalars.{u} φ)

section Push

end Push

section Lsh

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

/-- `e₄⁻¹ ∘ r⁻¹ ∘ e₂ ∘ a ∘ e₁` for a bijective `r` (the shape of `lvl`). -/
def compLvl (e₁ : S' ≃+ E₁) (a : E₁ →+ E₂) (e₂ : E₂ ≃+ E₃) (r : E₄ →+ E₃) (hr : Function.Bijective r)
    (e₄ : S ≃+ E₄) : S' →+ S :=
  (e₄.symm.toAddMonoidHom.comp (AddEquiv.ofBijective r hr).symm.toAddMonoidHom).comp
    (e₂.toAddMonoidHom.comp (a.comp e₁.toAddMonoidHom))

end Alg

/-- `EtLin.mod_toExt_smul` for composite functors, written out (`S₂ ∘ S₁`, `T₂ ∘ T₁`). -/
theorem mod_toExt_smul2 {R : Type*} [CommRing R] {C C₁ C' C₁' : Type*} [Category C] [Category C₁]
    [Category C'] [Category C₁'] [Abelian C] [Abelian C₁] [Abelian C'] [Abelian C₁'] [Linear R C] [Linear R C₁]
    [Linear R C'] [Linear R C₁'] {hC' : HasExt.{w} C'} (S₁ : C ⥤ C₁) (S₂ : C₁ ⥤ ModuleCat.{w'} R)
    [S₁.Linear R] [S₂.Linear R] (T₁ : C ⥤ C₁') (T₂ : C₁' ⥤ C') [T₁.Linear R] [T₂.Linear R] {A' : C'} {m : ℕ}
    (φ : ∀ N : C, S₂.obj (S₁.obj N) →+ Ext A' (T₂.obj (T₁.obj N)) m)
    (hφ : ∀ {N N' : C} (f : N ⟶ N') (v : S₂.obj (S₁.obj N)),
      φ N' ((S₂.map (S₁.map f)).hom v) = (φ N v).comp (Ext.mk₀ (T₂.map (T₁.map f))) (add_zero m))
    (r : R) (N : C) (v : S₂.obj (S₁.obj N)) : φ N (r • v) = r • φ N v :=
  mod_toExt_smul (S₁ ⋙ S₂) (T₁ ⋙ T₂) φ hφ r N v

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

end Iso

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- The fibre sheaf `ext_s (F|X_s)` of `pbcEquivC`. -/
abbrev fibSh (R : Type u) [CommRing R] (F : EtSh R X) : EtSh R (fibCpt c s).P :=
  ((fibCpt c s).ext R).obj ((pull (cptιX c s) R).obj F)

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

end PullRes

section LshPull

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

theorem lshPullAdj_unit_eq {R : Type u} [CommRing R] (N : EtSh R U) :
    (lshPullAdj j R).unit.app N = (lshAdj j R).unit.app N ≫ (pullIsoRes j R).inv.app ((lsh j R).obj N) := by
  rfl

end LshPull

end RamanujanPetersson.EtArithB2

end

end


