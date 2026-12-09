-- Prove2me | Definitions.hex_20.hex_97.Def_RPLib_FX_EtArithB2_035
-- name    : RPLib_FX_EtArithB2_035
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:07:52.958854+00:00
-- url     : https://prove2.me/theorems/20973c36-9632-5142-84c8-97940273dc52
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 035
-- statement:
--   File 035 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResLvlAr`: S4-EtArith-B2 (12) R5-B B5: the level map commutes with the arithmetic Frobenius
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_06.hex_e1.Def_RPLib_FX_EtArithB2_034

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 035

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

* `S4.Def_RP_EtArith_B2_ResLvlAr`: S4-EtArith-B2 (12) R5-B B5: the level map commutes with the arithmetic Frobenius
-/

set_option autoImplicit false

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

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)
variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
  (d : CptIso c c)

/-- **The level map commutes with the arithmetic Frobenius** at a `K`-point over `F_(q^r)`. -/
theorem lvl_arith (hG' : ∀ t : Spec (CommRingCat.of K) ⟶ B, PBCGood Λ' c.fbar (kPt t))
    (hG : ∀ t : Spec (CommRingCat.of K) ⟶ B, PBCGood Λ c.fbar (kPt t)) {W' : WeilSh Λ' d.eX}
    {W : WeilSh Λ d.eX} (red : WeilHom Λ' W' (resW φ W)) (q r : ℕ) (s : Spec (CommRingCat.of K) ⟶ B)
    (h : IsPtOver (sigK τ) d.eB r s) (hb : Function.Bijective (resH φ _ (fibSh c (kPt s) Λ W.G) q))
    (y : ToType (((kPt s).stalkF Λ').obj ((c.Rshriek Λ' q).obj W'.G))) :
    lvl c (kPt s) φ (hG' s) (hG s) (K := W.G) red.a q hb ((arithPt τ d.eB (rshriekW d q W') r s h).hom y) =
      (arithPt τ d.eB (rshriekW d q W) r s h).hom (lvl c (kPt s) φ (hG' s) (hG s) (K := W.G) red.a q hb y) := by
  have hr' : ∀ z : H Λ (fibSh c (kPt s) Λ W.G) q,
      resH φ _ (fibSh c (kPt s) Λ W.G) q (Ewa (fibArith τ d W q r s h) z) =
        Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G) q
          (Ewa (fibArith τ d (resW φ W) q r s h)
            ((Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G) q).symm
              (resH φ _ (fibSh c (kPt s) Λ W.G) q z))) := by
    intro z
    rw [Hiso_symm_eq]
    refine ((Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G) q).apply_symm_apply _).symm.trans
      (congrArg (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G) q) ?_)
    rw [Hiso_symm_eq]
    exact (fibArith_res φ τ d W q r s h z).symm
  unfold lvl
  exact compLvl_comm _ _ (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G) q) _ hb _
    (arithPt τ d.eB (rshriekW d q W') r s h).hom (Ewa (fibArith τ d W' q r s h))
    (Ewa (fibArith τ d (resW φ W) q r s h))
    (fun z => Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G) q
      (Ewa (fibArith τ d (resW φ W) q r s h)
        ((Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G) q).symm z)))
    (Ewa (fibArith τ d W q r s h)) (arithPt τ d.eB (rshriekW d q W) r s h).hom
    (fun y => pbcEquivC_arithPt τ d W' hG' q r s h y)
    (fun z => (fibArith_natural τ d red q r s h z).symm)
    (fun z => congrArg (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G) q)
      (congrArg (Ewa (fibArith τ d (resW φ W) q r s h))
        ((Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G) q).symm_apply_apply z).symm))
    hr' (fun y => pbcEquivC_arithPt τ d W hG q r s h y) y

end RamanujanPetersson.EtArithB2

end

end


