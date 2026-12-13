-- Prove2me | Definitions.hex_5a.hex_b8.Def_RPLib_FX_EtCupA_041
-- name    : RPLib_FX_EtCupA_041
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:49:20.744825+00:00
-- url     : https://prove2.me/theorems/5ab80eec-69b7-5cd0-b871-f27af137c52f
-- title:
--   The relative cup pairing of an open curve over a base, library file 041
-- statement:
--   File 041 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_BcIsoS`: S4-EtCup-A, STALK (K2, L4): `bcIsoBC` is the `bcS` of the base change square
--   * `S4.Def_RP_EtCupA_K5c`: S4-EtCup-A, STALK (K5): the projection formula term of the Künneth row under base change
--   * `S4.Def_RP_EtCupA_MEo`: S4-EtCup-A, STALK (K3, sheaf instance): the open part of `keyIso` as a base change morphism
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_63.hex_b6.Def_RPLib_FX_EtArithA_008
import Definitions.hex_ea.hex_33.Def_RPLib_FX_EtCupA_018
import Definitions.hex_7d.hex_7f.Def_RPLib_FX_EtCupA_028
import Definitions.hex_b8.hex_34.Def_RPLib_FX_EtCupA_029
import Definitions.hex_27.hex_d6.Def_RPLib_FX_EtCupA_030
import Definitions.hex_42.hex_ea.Def_RPLib_FX_EtCupA_031

/-!
# The relative cup pairing of an open curve over a base, library file 041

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

* `S4.Def_RP_EtCupA_BcIsoS`: S4-EtCup-A, STALK (K2, L4): `bcIsoBC` is the `bcS` of the base change square
* `S4.Def_RP_EtCupA_K5c`: S4-EtCup-A, STALK (K5): the projection formula term of the Künneth row under base change
* `S4.Def_RP_EtCupA_MEo`: S4-EtCup-A, STALK (K3, sheaf instance): the open part of `keyIso` as a base change morphism
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_BcIsoS =====
section

/-!
# S4-EtCup-A, STALK (K2, L4): `bcIsoBC` is the `bcS` of the base change square

* `CptSq.bcS_compId`: the generic comparison, with all squares, maps and isomorphisms ABSTRACT (`HEq` to `bcS`);
* `bcIsoBC_hom_eq : (bcIsoBC .. c hc n F).hom = ((CptSq.ofBC c g).bcS Λ n).app F`, its instance for `ofIt c g`,
  `ofIso (bcItIso c g)`, `ofBC c g`.

KERNEL RULE s14: prove the statement for variables (`q.gX = a` removed by `subst`, concrete morphisms as variables
with an `HEq` hypothesis) and only instantiate at the end; the unfolding of the concrete iso is one `rfl` at the
`Iso` level (`Iso.trans` is a regular definition: arguments first). 50 s of kernel time became 5 s.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC

section

end

namespace CptSq

end CptSq

theorem CptSq.ofIso_bcS_nat {Λ : Type} [CommRing Λ] {X₂ B₂ X₁ B₁ : Scheme.{0}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁}
    {c₂ : Cpt f₂} {c₁ : Cpt f₁} (d : CptIso c₂ c₁) (n : ℕ) : cptNatTr d Λ n = (CptSq.ofIso d).bcS Λ n :=
  NatTrans.ext (funext fun F => (CptSq.ofIso_bcS d n F).symm)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K5c =====
section

/-!
# S4-EtCup-A, STALK (K5): the projection formula term of the Künneth row under base change

* **`projInv_bc`**: `projIso⁻¹` commutes with base change, with a coefficient map `φ : g^*L ⟶ L'`.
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
  {X2 : Scheme.{0}} {f2 : X2 ⟶ S} {X2' : Scheme.{0}} {f2' : X2' ⟶ S'}
  {c2 : Cpt f2} {c2' : Cpt f2'} {g : S' ⟶ S} (q2 : CptSq c2' c2 g)

include hl hΛ in
/-- **`projIso⁻¹` commutes with base change**, with a coefficient map `φ : g^*L ⟶ L'`. -/
theorem projInv_bc (hc : C2.IsTower K gS c2.fbar) (hc' : C2.IsTower K gS' c2'.fbar) (L : EtSh Λ S)
    (hL : FreeClosedStalks Λ L) (hg : FreeClosedStalks Λ ((pull g Λ).obj L)) {L' : EtSh Λ S'} (hL' : FreeClosedStalks Λ L') (φ : (pull g Λ).obj L ⟶ L')
    (n : ℕ) (F : EtSh Λ X2)
    [(tensorRight L).PreservesHomology] [(tensorRight ((pull c2.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c2.fbar Λ).obj L)).PreservesMonomorphisms]
    [(tensorRight L').PreservesHomology] [(tensorRight ((pull c2'.fbar Λ).obj L')).PreservesHomology]
    [(tensorRight ((pull c2'.fbar Λ).obj L')).PreservesMonomorphisms] :
    (pull g Λ).map (projIso K Λ p l hl m hΛ gS c2 hc L hL n F).inv ≫
        pullTensMap Λ g ((c2.Rshriek Λ n).obj F) L ≫ ((q2.bcS Λ n).app F ⊗ₘ φ) =
      (q2.bcS Λ n).app (F ⊗ (pull f2 Λ).obj L) ≫
        (c2'.Rshriek Λ n).map (kunW Λ q2.gX q2.hX.symm F L φ) ≫
          (projIso K Λ p l hl m hΛ gS' c2' hc' L' hL' n ((pull q2.gX Λ).obj F)).inv := by
  have : IsProper c2'.fbar := hc'.isProper
  have := tensorRight_preservesHomology gS' (flatClosedStalks_of_free hg)
  have := tensorRight_preservesHomology (c2'.fbar ≫ gS') (flatClosedStalks_pull Λ gS' c2'.fbar (flatClosedStalks_of_free hg))
  have := tensorRight_preservesMono (c2'.fbar ≫ gS') (flatClosedStalks_pull Λ gS' c2'.fbar (flatClosedStalks_of_free hg))
  refine projInv_alg _ _ ((q2.bcS Λ n).app F ▷ (pull g Λ).obj L) ((c2'.Rshriek Λ n).obj ((pull q2.gX Λ).obj F) ◁ φ) _
    ((c2'.Rshriek Λ n).map (CptSq.bcTensS Λ q2 F L)) _
    (CptSq.projIso_bcS_inv K Λ p l hl m hΛ gS gS' q2 hc hc' L hL hg n F)
    ((c2'.Rshriek Λ n).map ((pull q2.gX Λ).obj F ◁ (pull f2' Λ).map φ)) _
    (projInv_nat_L Λ K p l hl m hΛ gS' hc' hg hL' φ n _) _ ?_ _ (MonoidalCategory.tensorHom_def _ _)
  rw [← Functor.map_comp, CptSq.bcTensS_eq, CptSq.bcTensIsoS_eq q2 q2.hX.symm, kunW_eq, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MEo =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): the open part of `keyIso` as a base change morphism
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

section Chi

variable {Λ : Type} [CommRing Λ] {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **The open part of `keyIso` is the base change morphism of `sqKY`.** -/
theorem openKey_chi (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    (openKeyIso c0 d q F).hom =
      ((sqKY c0 d).bcS Λ q).app F ≫
        ((c0.baseChange g).Rshriek Λ q).map ((idE Λ (sqKY c0 d).gX (sqKY_gX c0 d)).hom.app F) := by
  exact eq_of_heq ((heq_of_eq ((openKeyIso_hom_eq c0 d q F).trans (cmR_of _ _
    (extU_open (Λ := Λ) (mapJ d (c0.i ≫ c0.fbar)) (mapJ d c0.fbar) (prodJ c0 d) (iP c0 d)
    (bcJ c0 (g := g)) (bcI c0 (g := g)) (lsqX c0 d) (lsqZ c0 d) F)))).trans
    (bcU_bcS (Λ := Λ) (sqKY c0 d) (sqKY_gX c0 d) q F).symm)

end Chi

end RamanujanPetersson.EtCupA

end

end


