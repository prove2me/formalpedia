-- Prove2me | Definitions.hex_f2.hex_51.Def_RPLib_FX_EtArithB2_010
-- name    : RPLib_FX_EtArithB2_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:59:18.091399+00:00
-- url     : https://prove2.me/theorems/f25193f9-1e74-51eb-abd4-4fbc964fe3cf
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 010
-- statement:
--   File 010 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
--   * `S4.Def_RP_EtArith_P_P4Orb`: S4-EtArith-P, part Pa8a (row P4-ARITH, iterate form): fibre transports along a `σ`-orbit
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_5e.hex_a3.Def_RPLib_FX_EtArithB2_007
import Definitions.hex_f1.hex_ee.Def_RPLib_FX_EtArithB2_008

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 010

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
* `S4.Def_RP_EtArith_P_P4Orb`: S4-EtArith-P, part Pa8a (row P4-ARITH, iterate form): fibre transports along a `σ`-orbit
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

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- **`lshResIso` in unit form** (`lshAdj`). -/
theorem lshResIso_unit (N : EtSh Λ U) :
    (lshAdj j Λ').unit.app ((resSc φ U).obj N) ≫ (res j Λ').map ((lshResIso φ j).hom.app N) =
      (resSc φ U).map ((lshAdj j Λ).unit.app N) ≫ (resJResIso φ j).hom.app ((lsh j Λ).obj N) := by
  apply ((resCoextAdj φ U).homEquiv _ _).injective
  have h := unit_conjugateEquiv_symm ((lshAdj j Λ).comp (resCoextAdj φ X))
    ((resCoextAdj φ U).comp (lshAdj j Λ')) (resJCoextIso φ j).symm.hom N
  simp only [Adjunction.comp_unit_app] at h
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have h2 : (resCoextAdj φ U).unit.app N ≫ (coextSc φ U).map ((resSc φ U).map ((lshAdj j Λ).unit.app N) ≫
      (resJResIso φ j).hom.app ((lsh j Λ).obj N)) = ((lshAdj j Λ).unit.app N ≫ (res j Λ).map
      ((resCoextAdj φ X).unit.app ((lsh j Λ).obj N))) ≫
      (resJCoextIso φ j).symm.hom.app ((lsh j Λ ⋙ resSc φ X).obj N) := by
    have n := (resCoextAdj φ U).unit.naturality ((lshAdj j Λ).unit.app N)
    simp only [Functor.id_map, Functor.comp_map] at n
    rw [resJResIso, Iso.refl_hom, NatTrans.id_app]
    erw [Category.comp_id]
    refine n.symm.trans ?_
    erw [resCoext_unit_resJ]
    rw [Category.assoc]
    rfl
  rw [h2, h, Category.assoc, Functor.map_comp]
  rfl

end Lsh

section PullRes

end PullRes

section LshPull

end LshPull

end RamanujanPetersson.EtArithB2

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

/-- **The fibre transport along the orbit**: `fibT` at `s`, then at `movePt s`, … (`i` steps; `Nat.rec`, so
`fibOrb q 0 s` and `fibOrb q (i + 1) s` reduce by one iota step). -/
def fibOrb (q i : ℕ) : (s : Spec (CommRingCat.of K) ⟶ B) →
    HEqv (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G))
      (((fibCpt c (kPt (orbitPt (sigK τ) d.eB s i))).ext Λ).obj
        ((pull (cptιX c (kPt (orbitPt (sigK τ) d.eB s i))) Λ).obj W.G)) q :=
  Nat.rec (motive := fun i => (s : Spec (CommRingCat.of K) ⟶ B) →
      HEqv (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G))
        (((fibCpt c (kPt (orbitPt (sigK τ) d.eB s i))).ext Λ).obj
          ((pull (cptιX c (kPt (orbitPt (sigK τ) d.eB s i))) Λ).obj W.G)) q)
    (fun s => reflH _ q) (fun _ ih s => transH (fibT τ d W s q) (ih (movePt (sigK τ) d.eB s))) i

theorem fibOrb_zero_apply (q : ℕ) (s : Spec (CommRingCat.of K) ⟶ B)
    (x : H Λ (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) q) :
    Ewa (fibOrb τ d W q 0 s) x = x :=
  reflH_apply _ q x

theorem fibOrb_succ_apply (q i : ℕ) (s : Spec (CommRingCat.of K) ⟶ B)
    (x : H Λ (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) q) :
    Ewa (fibOrb τ d W q (i + 1) s) x =
      Ewa (fibOrb τ d W q i (movePt (sigK τ) d.eB s)) (Ewa (fibT τ d W s q) x) :=
  transH_apply (fibT τ d W s q) (fibOrb τ d W q i (movePt (sigK τ) d.eB s)) x

/-- **The fibre arithmetic transport** at a point over `F_(q^r)`: `fibOrb` for `r` steps, then back along
`orbitPt s r = s`. -/
def fibArith (q r : ℕ) (s : Spec (CommRingCat.of K) ⟶ B) (h : IsPtOver (sigK τ) d.eB r s) :
    HEqv (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G))
      (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) q :=
  transH (fibOrb τ d W q r s) (fibEqH d W q (show orbitPt (sigK τ) d.eB s r = s from h))

end RamanujanPetersson.EtArithP

end

end


