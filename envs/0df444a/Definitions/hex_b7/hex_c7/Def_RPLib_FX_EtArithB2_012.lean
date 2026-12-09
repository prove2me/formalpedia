-- Prove2me | Definitions.hex_b7.hex_c7.Def_RPLib_FX_EtArithB2_012
-- name    : RPLib_FX_EtArithB2_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:01:33.984044+00:00
-- url     : https://prove2.me/theorems/b7c7f50a-4bdf-5ad6-903e-a23003c8fbc8
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 012
-- statement:
--   File 012 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
--   * `S4.Def_RP_EtArith_P_P4Orb`: S4-EtArith-P, part Pa8a (row P4-ARITH, iterate form): fibre transports along a `σ`-orbit
--   * `S4.Def_RP_EtArith_P_P4Le`: S4-EtArith-P, part Pa7d (row P4-ARITH): the stalk side of P4
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_9a.hex_85.Def_RPLib_FX_EtArithB2_009

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 012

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

* `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
* `S4.Def_RP_EtArith_P_P4Orb`: S4-EtArith-P, part Pa8a (row P4-ARITH, iterate form): fibre transports along a `σ`-orbit
* `S4.Def_RP_EtArith_P_P4Le`: S4-EtArith-P, part Pa7d (row P4-ARITH): the stalk side of P4
-/

set_option autoImplicit false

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

/-- **The fibre sheaf identity** (S4-EtArith-A `extCube` + naturality of the base change at `s'`). Every big iso is
made a syntactic subterm by `rw` with equation lemmas or iso-level `rfl` lemmas, then abstracted (kernel-cheap). -/
theorem fibSheafId (s : Spec (CommRingCat.of K) ⟶ B) :
    (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).κApp ((c.ext Λ).obj W.G) ≫ (pull (fibι c.fbar (kPt (movePt (sigK τ) d.eB s))) Λ).map ((extTr d Λ).hom.app W.G ≫ (c.ext Λ).map W.φ.hom) ≫ (extFib c (kPt (movePt (sigK τ) d.eB s)) W.G).hom =
      (pull (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eP.hom Λ).map (extFib c (kPt s) W.G).hom ≫
        (extTrApp (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)) Λ ((pull (itgX c s) Λ).obj W.G)).hom ≫
        (((itCpt c (movePt (sigK τ) d.eB s)).ext Λ).mapIso (fibCoef τ d W s)).hom := by
  have h := extCube (Λ := Λ) d (sigK τ) (movePt_sq (sigK τ) d.eB s) W.G
  have hN := (itExtNat Λ c (movePt (sigK τ) d.eB s)).hom.naturality W.φ.hom
  rw [κApp_eq, nestComp, pciA_eq, pciB_eq, extFib_kPt c s, extFib_kPt c (movePt (sigK τ) d.eB s), extTrApp,
    Functor.mapIso_hom, fibCoef_eq]
  obtain ⟨PA, hPA⟩ : ∃ T, T = pullCompIso' Λ (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eP.hom (itgP c s) (itgP c (movePt (sigK τ) d.eB s) ≫ d.eP.hom)
      (itgP_itPIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)) := ⟨_, rfl⟩
  rw [← hPA] at h ⊢
  obtain ⟨PB, hPB⟩ : ∃ T, T = pullCompIso' Λ (A := (itCpt c (movePt (sigK τ) d.eB s)).P) (itgP c (movePt (sigK τ) d.eB s)) d.eP.hom
      (itgP c (movePt (sigK τ) d.eB s) ≫ d.eP.hom) rfl := ⟨_, rfl⟩
  rw [← hPB] at h ⊢
  obtain ⟨X1, hX1⟩ : ∃ T, T = pullCompIso' Λ (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eX.hom (itgX c s) (itgX c (movePt (sigK τ) d.eB s) ≫ d.eX.hom)
      (itgX_itXIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)) := ⟨_, rfl⟩
  rw [← hX1] at h ⊢
  obtain ⟨X2, hX2⟩ : ∃ T, T = pullCompIso' Λ (itgX c (movePt (sigK τ) d.eB s)) d.eX.hom (itgX c (movePt (sigK τ) d.eB s) ≫ d.eX.hom) rfl := ⟨_, rfl⟩
  rw [← hX2] at h ⊢
  obtain ⟨E1, hE1⟩ : ∃ T, T = extTr (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)) Λ := ⟨_, rfl⟩
  rw [← hE1] at h ⊢
  obtain ⟨E2, hE2⟩ : ∃ T, T = extTr d Λ := ⟨_, rfl⟩
  rw [← hE2] at h ⊢
  obtain ⟨I1, hI1⟩ : ∃ T, T = itExtNat Λ c s := ⟨_, rfl⟩
  rw [← hI1] at h ⊢
  obtain ⟨I2, hI2⟩ : ∃ T, T = itExtNat Λ c (movePt (sigK τ) d.eB s) := ⟨_, rfl⟩
  rw [← hI2] at h hN ⊢
  simp only [Functor.map_comp] at h
  simp only [Functor.comp_map] at hN
  simp only [Iso.app_hom, Iso.app_inv, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  exact p4_chase ((itCpt c (movePt (sigK τ) d.eB s)).ext Λ) h hN (Iso.inv_hom_id_app PA _)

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

/-- `pbcEquivC` commutes with the transports along `s = t`. -/
theorem pbcEquivC_stkEq (hG : ∀ t : Spec (CommRingCat.of K) ⟶ B, PBCGood Λ c.fbar (kPt t)) (q : ℕ)
    {s t : Spec (CommRingCat.of K) ⟶ B} (h : s = t)
    (y : ((kPt s).stalkF Λ).obj (((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj W.G))) :
    Ewia (pbcEquivC c (kPt t) (hG t) W.G q) ((stkEq d.eB (rshriekW d q W) h).hom y) =
      Ewa (fibEqH d W q h) (Ewia (pbcEquivC c (kPt s) (hG s) W.G q) y) := by
  subst h
  exact chain0 (P := Ewia (pbcEquivC c (kPt s) (hG s) W.G q)) (F := Ewa (fibEqH d W q rfl)) (fun _ => by rfl)
    (fun _ => by rfl) y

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

theorem stkT_ext_apply (s : Spec (CommRingCat.of K) ⟶ B) (q : ℕ)
    (y : ((kPt s).stalkF Λ).obj (((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj W.G))) :
    (stkT τ d.eB (rshriekW d q W) s).hom y =
      (((kPt (movePt (sigK τ) d.eB s)).stalkF Λ).map (((push c.fbar Λ).rightDerived q).map ((extTr d Λ).hom.app W.G ≫ (c.ext Λ).map W.φ.hom))).hom
        ((((kPt (movePt (sigK τ) d.eB s)).stalkF Λ).map (bcMorSq Λ (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).eP (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).eS c.fbar c.fbar (sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).wE q ((c.ext Λ).obj W.G))).hom
          (((sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).stalkTr (((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj W.G))).hom y)) := by
  rw [stkT_ext]
  rfl

end P4

end RamanujanPetersson.EtArithP

end

end


