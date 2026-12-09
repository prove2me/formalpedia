-- Prove2me | Definitions.hex_28.hex_17.Def_RPLib_FX_EtArithB2_006
-- name    : RPLib_FX_EtArithB2_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:52:14.995047+00:00
-- url     : https://prove2.me/theorems/2817a3bc-8794-5597-b9c5-9d3e509a5aa7
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 006
-- statement:
--   File 006 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_PbcSig`: S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_9c.hex_47.Def_RPLib_FX_EtArithB2_001

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 006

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

* `S4.Def_RP_EtArith_A_PbcSig`: S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points
-/

set_option autoImplicit false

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

/-- **`pbcEquiv` commutes with the Frobenius of a Weil sheaf** `W` on `(P, σP)` (ORCH NOTE (c) form):
`pbcEquiv_{s'} (R^q f_*(φ) (bcMorSq (σ-transport y))) = (ι_{s'}^* φ)_* (fibH (pbcEquiv_s y))`. -/
theorem pbcEquiv_frob [UniversallyClosed f] (hg : PBCGood Λ f (kPt s)) (hg' : PBCGood Λ f (kPt s'))
    (W : WeilSh Λ σP) (q : ℕ) (y : ((kPt s).stalkF Λ).obj (((push f Λ).rightDerived q).obj W.G)) :
    pbcEquiv f (kPt s') hg' W.G q
        ((((kPt s').stalkF Λ).map (((push f Λ).rightDerived q).map W.φ.hom)).hom
          ((((kPt s').stalkF Λ).map (bcMorSq Λ (sigSqMor τ σP σY hf s s' hs).eP (sigSqMor τ σP σY hf s s' hs).eS
            f f (sigSqMor τ σP σY hf s s' hs).wE q W.G)).hom
            (((sigSqMor τ σP σY hf s s' hs).stalkTr (((push f Λ).rightDerived q).obj W.G)).hom y))) =
      Hmap Λ ((pull (fibι f (kPt s')) Λ).map W.φ.hom) q
        ((sigSqMor τ σP σY hf s s' hs).fibH W.G q (pbcEquiv f (kPt s) hg W.G q y)) := by
  rw [pbcEquiv_natural f (kPt s') hg' W.φ.hom q]
  exact congrArg (Hmap Λ ((pull (fibι f (kPt s')) Λ).map W.φ.hom) q)
    (pbcEquiv_sig τ σP σY hf s s' hs hg hg' W.G q y)

end Sig

end RamanujanPetersson.EtArithA

end

end


