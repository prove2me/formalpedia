-- Prove2me | Definitions.hex_5d.hex_76.Def_RPLib_FX_EtArithB2_023
-- name    : RPLib_FX_EtArithB2_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:38:11.282846+00:00
-- url     : https://prove2.me/theorems/5d76429b-e2eb-51bb-ba38-94b62d1386b0
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 023
-- statement:
--   File 023 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResFibIso`: S4-EtArith-B2 (9) R4d: object-level coefficient isos on fibres; `pbcEquivC` is linear
--   * `S4.Def_RP_EtArith_P_P4Pt`: S4-EtArith-P, part Pa7e (row P4-ARITH): proper base change at a `K`-point and its `σ`-move (pair form)
--   * `S4.Def_RP_EtArith_B2_ResLvlSur`: S4-EtArith-B2 (9) R6b: the level map is surjective
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_5f.hex_da.Def_RPLib_FX_EtArithB2_015
import Definitions.hex_3b.hex_0b.Def_RPLib_FX_EtArithB2_016
import Definitions.hex_ed.hex_08.Def_RPLib_FX_EtArithB2_019

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 023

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

* `S4.Def_RP_EtArith_B2_ResFibIso`: S4-EtArith-B2 (9) R4d: object-level coefficient isos on fibres; `pbcEquivC` is linear
* `S4.Def_RP_EtArith_P_P4Pt`: S4-EtArith-P, part Pa7e (row P4-ARITH): proper base change at a `K`-point and its `σ`-move (pair form)
* `S4.Def_RP_EtArith_B2_ResLvlSur`: S4-EtArith-B2 (9) R6b: the level map is surjective
-/

set_option autoImplicit false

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

/-- **`pbcEquivC` is linear.** -/
theorem pbcEquivC_smul {R : Type u} [CommRing R] (hg : PBCGood R c.fbar s) (F : EtSh R X) (q : ℕ) (r : R)
    (y : (s.stalkF R).obj ((c.Rshriek R q).obj F)) :
    pbcEquivC c s hg F q (r • y) = r • pbcEquivC c s hg F q y :=
  mod_toExt_smul2 (c.Rshriek R q) (s.stalkF R) (pull (cptιX c s) R) ((fibCpt c s).ext R)
    (fun N => (pbcEquivC c s hg N q).toAddMonoidHom)
    (fun g v => (pbcEquivC_natural c s hg g q v).trans (Hmap_apply _ _ _ _)) r F y

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_P_P4Pt =====
section

/-!
# S4-EtArith-P, part Pa7e (row P4-ARITH): proper base change at a `K`-point and its `σ`-move (pair form)

**`pbcEquivC_stkT`** (P4, pair form, wrapper form): `pbcEquivC` at `s' = movePt s` of the Weil stalk transport
`stkT` of `R^q f_! W` is the fibre transport `fibT` of `pbcEquivC` at `s`. (`Ewia e y = e y`, `Ewa e x = e x` by
`rfl`; the wrappers keep the kernel off the raw `HasExt` instance of `H`.)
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

/-- The left side of P4 (pair form) as `lhsF` of `pbcEquiv` at `s`. -/
theorem pbcEquivC_stkTL (s : Spec (CommRingCat.of K) ⟶ B) (q : ℕ) (hg : PBCGood Λ c.fbar (kPt s))
    (hg' : PBCGood Λ c.fbar (kPt (movePt (sigK τ) d.eB s))) (y : ((kPt s).stalkF Λ).obj (((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj W.G))) :
    Ewia (pbcEquivC c (kPt (movePt (sigK τ) d.eB s)) hg' W.G q) ((stkT τ d.eB (rshriekW d q W) s).hom y) =
      lhsF τ d W s q (Ewia (pbcEquiv c.fbar (kPt s) hg ((c.ext Λ).obj W.G) q) y) :=
  (pbcEquivC_eq c (kPt (movePt (sigK τ) d.eB s)) hg' W.G q _).trans
    (congrArg (Ewa (Hiso Λ (extFib c (kPt (movePt (sigK τ) d.eB s)) W.G) q)) (frobW τ d W s q hg hg' y))

end P4

end RamanujanPetersson.EtArithP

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

universe u

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- **The level map is surjective** when `red` is epi and `H^(q+1)` of the fibre of `kernel red` vanishes. -/
theorem lvl_surjective (hg' : PBCGood Λ' c.fbar s) (hg : PBCGood Λ c.fbar s) {K' : EtSh Λ' X}
    {K : EtSh Λ X} (red : K' ⟶ (resSc φ X).obj K) [Epi red] (q : ℕ)
    (hb : Function.Bijective (resH φ _ (fibSh c s Λ K) q))
    (h2 : ∀ z : H Λ' (fibSh c s Λ' (kernel red)) (q + 1), z = 0) :
    Function.Surjective (lvl c s φ hg' hg red q hb) :=
  compLvl_surjective _ _ _ _ hb _
    (hmap_surjective _ _ _ (fibSC_shortExact c s (shortExact_kernel red)) q h2)

end RamanujanPetersson.EtArithB2

end

end


