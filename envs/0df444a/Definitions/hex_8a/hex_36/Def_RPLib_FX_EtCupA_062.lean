-- Prove2me | Definitions.hex_8a.hex_36.Def_RPLib_FX_EtCupA_062
-- name    : RPLib_FX_EtCupA_062
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T09:48:44.581699+00:00
-- url     : https://prove2.me/theorems/8a36e898-7dc9-5147-b5d3-8eb9faf648a1
-- title:
--   The relative cup pairing of an open curve over a base, library file 062
-- statement:
--   File 062 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_K5d`: S4-EtCup-A, STALK (K5): **`kunIso` commutes with base change**
--   * `S4.Def_RP_EtCupA_K6b`: S4-EtCup-A, STALK (K6): **the Künneth isomorphism commutes with base change** (degrees one, one)
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_a4.hex_da.Def_RPLib_FX_EtCupA_057
import Definitions.hex_61.hex_3c.Def_RPLib_FX_EtCupA_061

/-!
# The relative cup pairing of an open curve over a base, library file 062

Declarations of the formalization of the cup product pairing
R^1 f_! F tensor R^1 f_! (F^dual) -> Lambda(-1) for f : U -> S, U open in A^1 x S (cupRel: Kuenneth
isomorphism, restriction to the diagonal, evaluation, trace), of its adjoint map (a4map), of the absolute
pairing on the affine line (cupAbs) and of the compatibility of all the pieces with base change to a
rational point of S (cupRel_stalk_lisse),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth and Frobenius structure libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_Degen_* and
RPLib_FX_FourB_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupA_K5d`: S4-EtCup-A, STALK (K5): **`kunIso` commutes with base change**
* `S4.Def_RP_EtCupA_K6b`: S4-EtCup-A, STALK (K6): **the Künneth isomorphism commutes with base change** (degrees one, one)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_K5d =====
section

/-!
# S4-EtCup-A, STALK (K5): **`kunIso` commutes with base change**

* `KunHyp`: the hypotheses of the Künneth row in degree one;
* `prodGX_fst`, `prodGX_snd`: the projections of `(q1.prod q2).gX`;
* **`kunIso_bc`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

section Geo

end Geo

variable (Λ : Type) [CommRing Λ] (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (gS' : S' ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS']
  {X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} [IsNoetherian X2] [LocallyOfFiniteType (f2 ≫ gS)]
  {X1' X2' : Scheme.{0}} {f1' : X1' ⟶ S'} {f2' : X2' ⟶ S'} [IsNoetherian X2'] [LocallyOfFiniteType (f2' ≫ gS')]
  {c1 : Cpt f1} {c1' : Cpt f1'} {c2 : Cpt f2} {c2' : Cpt f2'} {g : S' ⟶ S} (q1 : CptSq c1' c1 g)
  (q2 : CptSq c2' c2 g)

include hl hΛ in
/-- **`kunIso` commutes with base change** (degree one in the first factor). -/
theorem kunIso_bc (hc1 : C2.IsTower K gS c1.fbar) (hc1' : C2.IsTower K gS' c1'.fbar)
    (hc2 : C2.IsTower K gS c2.fbar) (hc2' : C2.IsTower K gS' c2'.fbar) (K1 : EtSh Λ X1) (K2 : EtSh Λ X2)
    (H : KunHyp Λ c1 K1 K2) (H' : KunHyp Λ c1' ((pull q1.gX Λ).obj K1) ((pull q2.gX Λ).obj K2))
    (hg : FreeClosedStalks Λ ((pull g Λ).obj ((c1.Rshriek Λ 1).obj K1))) (n : ℕ) :
    (pull g Λ).map (kunIso Λ K p l hl m hΛ gS c1 hc1 c2 hc2 K1 K2 1 H.van H.free H.freeR (n + 1)).hom ≫
        pullTensMap Λ g ((c2.Rshriek Λ (n + 1)).obj K2) ((c1.Rshriek Λ 1).obj K1) ≫
          ((q2.bcS Λ (n + 1)).app K2 ⊗ₘ (q1.bcS Λ 1).app K1) =
      (((q1.prod q2).bcS Λ (n + 1 + 1)).app (boxT Λ K1 K2) ≫
          ((c1'.prod c2').Rshriek Λ (n + 1 + 1)).map (boxP q1 q2 Λ K1 K2)) ≫
        (kunIso Λ K p l hl m hΛ gS' c1' hc1' c2' hc2' ((pull q1.gX Λ).obj K1) ((pull q2.gX Λ).obj K2) 1 H'.van H'.free
          H'.freeR (n + 1)).hom := by
  have : IsProper c2.fbar := hc2.isProper
  have := tensorRight_preservesHomology gS (flatClosedStalks_of_free H.free)
  have := tensorRight_preservesHomology (c2.fbar ≫ gS)
    (flatClosedStalks_pull Λ gS c2.fbar (flatClosedStalks_of_free H.free))
  have := tensorRight_preservesMono (c2.fbar ≫ gS)
    (flatClosedStalks_pull Λ gS c2.fbar (flatClosedStalks_of_free H.free))
  have : IsProper c2'.fbar := hc2'.isProper
  have := tensorRight_preservesHomology gS' (flatClosedStalks_of_free H'.free)
  have := tensorRight_preservesHomology (c2'.fbar ≫ gS')
    (flatClosedStalks_pull Λ gS' c2'.fbar (flatClosedStalks_of_free H'.free))
  have := tensorRight_preservesMono (c2'.fbar ≫ gS')
    (flatClosedStalks_pull Λ gS' c2'.fbar (flatClosedStalks_of_free H'.free))
  exact kunIso_alg (pull g Λ) (pull q2.gX Λ) (c2.Rshriek Λ (n + 1)) (c2'.Rshriek Λ (n + 1)) (q2.bcS Λ (n + 1))
    _ _ _ _ _ _ _ (midBc q1 q2 (boxT Λ K1 K2) (boxP q1 q2 Λ K1 K2) 1)
    (kunW Λ q2.gX q2.hX.symm K2 ((c1.Rshriek Λ 1).obj K1) ((q1.bcS Λ 1).app K1)) _
    (relLerayIso_bc q1 q2 (c2.i ≫ c2.fbar ≫ gS) (c2'.i ≫ c2'.fbar ≫ gS')
      (fun x hx _ => kunGood Λ K p l hl m hΛ gS c1 hc1 c2 hc2 x hx)
      (fun x hx _ => kunGood Λ K p l hl m hΛ gS' c1' hc1' c2' hc2' x hx) (boxT Λ K1 K2) (boxP q1 q2 Λ K1 K2)
      (fun q hq => isZero_kunRel Λ K p l hl m hΛ gS c1 hc1 K1 K2 H.freeR q (H.van q hq))
      (fun q hq => isZero_kunRel Λ K p l hl m hΛ gS' c1' hc1' _ _ H'.freeR q (H'.van q hq)) n)
    (kunRow_bc Λ K p l hl m hΛ gS gS' q1 q2.gX hc1 hc1' q2.hX K1 K2 H.freeR H'.freeR 1 (γ := (q1.prod q2).gX)
      (sqKP_hk q1 q2) (prodGX_fst q1 q2) (prodGX_snd q1 q2))
    (projInv_bc Λ K p l hl m hΛ gS gS' q2 hc2 hc2' _ H.free hg H'.free ((q1.bcS Λ 1).app K1) (n + 1) K2)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K6b =====
section

/-!
# S4-EtCup-A, STALK (K6): **the Künneth isomorphism commutes with base change** (degrees one, one)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

variable (Λ : Type) [CommRing Λ] (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (gS' : S' ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS']
  {X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} [IsNoetherian X2] [LocallyOfFiniteType (f2 ≫ gS)]
  {X1' X2' : Scheme.{0}} {f1' : X1' ⟶ S'} {f2' : X2' ⟶ S'} [IsNoetherian X2'] [LocallyOfFiniteType (f2' ≫ gS')]
  {c1 : Cpt f1} {c1' : Cpt f1'} {c2 : Cpt f2} {c2' : Cpt f2'} {g : S' ⟶ S} (q1 : CptSq c1' c1 g)
  (q2 : CptSq c2' c2 g)

include hl hΛ in
/-- **The Künneth isomorphism commutes with base change** (degrees one and one). -/
theorem kunnethIso_bc (hc1 : C2.IsTower K gS c1.fbar) (hc1' : C2.IsTower K gS' c1'.fbar)
    (hc2 : C2.IsTower K gS c2.fbar) (hc2' : C2.IsTower K gS' c2'.fbar) (K1 : EtSh Λ X1) (K2 : EtSh Λ X2)
    (H : KunHyp Λ c1 K1 K2) (H' : KunHyp Λ c1' ((pull q1.gX Λ).obj K1) ((pull q2.gX Λ).obj K2))
    (hg : FreeClosedStalks Λ ((pull g Λ).obj ((c1.Rshriek Λ 1).obj K1))) :
    (pull g Λ).map (kunnethIso Λ K p l hl m hΛ gS c1 hc1 c2 hc2 K1 K2 1 H.van H.free H.freeR 1).hom ≫
        pullTensMap Λ g ((c1.Rshriek Λ 1).obj K1) ((c2.Rshriek Λ 1).obj K2) ≫
          ((q1.bcS Λ 1).app K1 ⊗ₘ (q2.bcS Λ 1).app K2) =
      (((q1.prod q2).bcS Λ (1 + 1)).app (boxT Λ K1 K2) ≫
          ((c1'.prod c2').Rshriek Λ (1 + 1)).map (boxP q1 q2 Λ K1 K2)) ≫
        (kunnethIso Λ K p l hl m hΛ gS' c1' hc1' c2' hc2' ((pull q1.gX Λ).obj K1) ((pull q2.gX Λ).obj K2) 1 H'.van
          H'.free H'.freeR 1).hom :=
  kunn_alg (pull g Λ) _ _ _ (kunnethIso_hom_eq Λ K p l hl m hΛ gS hc1 hc2 K1 K2 H) _ _ _ _
    (kunnethIso_hom_eq Λ K p l hl m hΛ gS' hc1' hc2' _ _ H') _ _
    (kunIso_bc Λ K p l hl m hΛ gS gS' q1 q2 hc1 hc1' hc2 hc2' K1 K2 H H' hg 0) _ _
    (tensSwap_pull Λ g ((c2.Rshriek Λ 1).obj K2) ((c1.Rshriek Λ 1).obj K1)) _ (tensSwap_nat Λ _ _)

end RamanujanPetersson.EtCupA

end

end


