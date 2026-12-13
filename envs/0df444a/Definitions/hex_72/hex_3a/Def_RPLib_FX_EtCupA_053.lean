-- Prove2me | Definitions.hex_72.hex_3a.Def_RPLib_FX_EtCupA_053
-- name    : RPLib_FX_EtCupA_053
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:55:02.293368+00:00
-- url     : https://prove2.me/theorems/723aca72-4eef-5d64-9498-c5cc53edc95e
-- title:
--   The relative cup pairing of an open curve over a base, library file 053
-- statement:
--   File 053 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_KRelB`: S4-EtCup-A, STALK (K2): `kunRelIso` commutes with base change
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_0b.hex_17.Def_RPLib_FX_EtCupA_046
import Definitions.hex_75.hex_47.Def_RPLib_FX_EtCupA_050

/-!
# The relative cup pairing of an open curve over a base, library file 053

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

* `S4.Def_RP_EtCupA_KRelB`: S4-EtCup-A, STALK (K2): `kunRelIso` commutes with base change
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_KRelB =====
section

/-!
# S4-EtCup-A, STALK (K2): `kunRelIso` commutes with base change

* `boxSq`: `γ^*(K1 ⊠ K2) ⟶ g1^*K1 ⊠ g2^*K2` for a map `γ` of fibre products over `(g1, g2)`;
* **`kunRelIso_bc`**: `kunRelIso` commutes with the `bcS` of `q1.bc h2`.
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

section Box

end Box

variable (Λ : Type) [CommRing Λ] (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (gS' : S' ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS']
  {X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} [IsNoetherian X2] [LocallyOfFiniteType (f2 ≫ gS)]
  {X1' X2' : Scheme.{0}} {f1' : X1' ⟶ S'} {f2' : X2' ⟶ S'} [IsNoetherian X2'] [LocallyOfFiniteType (f2' ≫ gS')]
  {c1 : Cpt f1} {c1' : Cpt f1'} {g : S' ⟶ S} (q1 : CptSq c1' c1 g) (h2 : X2' ⟶ X2)

include hl hΛ in
/-- **`kunRelIso` commutes with base change** (along `h2 : X2' ⟶ X2` over `g : S' ⟶ S`). -/
theorem kunRelIso_bc (hc1 : C2.IsTower K gS c1.fbar) (hc1' : C2.IsTower K gS' c1'.fbar)
    (hY : f2' ≫ g = h2 ≫ f2) (K1 : EtSh Λ X1) (K2 : EtSh Λ X2) (hK2 : FreeClosedStalks Λ K2)
    (hK2' : FreeClosedStalks Λ ((pull h2 Λ).obj K2)) (n : ℕ)
    (h1 : (q1.bc h2 hY).gX ≫ pullback.fst f1 f2 = pullback.fst f1' f2' ≫ q1.gX)
    (h2' : (q1.bc h2 hY).gX ≫ pullback.snd f1 f2 = pullback.snd f1' f2' ≫ h2) :
    (pull h2 Λ).map (kunRelIso Λ K p l hl m hΛ gS c1 hc1 K1 K2 hK2 n).hom ≫
        pullTensMap Λ h2 ((pull f2 Λ).obj ((c1.Rshriek Λ n).obj K1)) K2 ≫
      (((Mate.sqQ (Λ := Λ) f2' f2 g h2 hY.symm).hom.app ((c1.Rshriek Λ n).obj K1) ≫
        (pull f2' Λ).map ((q1.bcS Λ n).app K1)) ▷ (pull h2 Λ).obj K2) =
    ((q1.bc h2 hY).bcS Λ n).app (boxT Λ K1 K2) ≫
      ((c1'.baseChange f2').Rshriek Λ n).map (boxSq Λ q1.gX h2 (q1.bc h2 hY).gX h1 h2' K1 K2) ≫
        (kunRelIso Λ K p l hl m hΛ gS' c1' hc1' ((pull q1.gX Λ).obj K1) ((pull h2 Λ).obj K2) hK2' n).hom := by
  have : IsProper (c1.baseChange f2).fbar := (C2.isTower_baseChange K c1 hc1 f2).isProper
  have := tensorRight_preservesHomology (f2 ≫ gS) (flatClosedStalks_of_free hK2)
  have := tensorRight_preservesHomology ((c1.baseChange f2).fbar ≫ f2 ≫ gS)
    (flatClosedStalks_pull Λ (f2 ≫ gS) (c1.baseChange f2).fbar (flatClosedStalks_of_free hK2))
  have := tensorRight_preservesMono ((c1.baseChange f2).fbar ≫ f2 ≫ gS)
    (flatClosedStalks_pull Λ (f2 ≫ gS) (c1.baseChange f2).fbar (flatClosedStalks_of_free hK2))
  have : IsProper (c1'.baseChange f2').fbar := (C2.isTower_baseChange K c1' hc1' f2').isProper
  have := tensorRight_preservesHomology (f2' ≫ gS') (flatClosedStalks_of_free hK2')
  have := tensorRight_preservesHomology ((c1'.baseChange f2').fbar ≫ f2' ≫ gS')
    (flatClosedStalks_pull Λ (f2' ≫ gS') (c1'.baseChange f2').fbar (flatClosedStalks_of_free hK2'))
  have := tensorRight_preservesMono ((c1'.baseChange f2').fbar ≫ f2' ≫ gS')
    (flatClosedStalks_pull Λ (f2' ≫ gS') (c1'.baseChange f2').fbar (flatClosedStalks_of_free hK2'))
  rw [← boxSq_eq Λ q1 h2 hY K1 K2 h1 h2']
  exact CptSq.kunRel_gen (Λ := Λ) (CptSq.ofBC c1 f2) (q1.bc h2 hY) q1 (CptSq.ofBC c1' f2') hY.symm
    (pbMap_fst _ _ _ _ _ _ g q1.hZ hY) (pbMap_fst _ _ _ _ _ _ g q1.hf hY) n K1 K2
    (aa := pullback.fst f1 f2) (ad := pullback.fst f1' f2') rfl rfl h1
    (C3.bcIsoBC K Λ p l hl m hΛ gS f2 c1 hc1 n K1) (heq_of_eq (bcIsoBC_hom_eq K Λ p l hl m hΛ gS f2 c1 hc1 n K1))
    (C3.bcIsoBC K Λ p l hl m hΛ gS' f2' c1' hc1' n ((pull q1.gX Λ).obj K1))
    (heq_of_eq (bcIsoBC_hom_eq K Λ p l hl m hΛ gS' f2' c1' hc1' n ((pull q1.gX Λ).obj K1)))
    (projIso K Λ p l hl m hΛ (f2 ≫ gS) (c1.baseChange f2) (C2.isTower_baseChange K c1 hc1 f2) K2 hK2 n
      ((pull (pullback.fst f1 f2) Λ).obj K1))
    (projIso K Λ p l hl m hΛ (f2' ≫ gS') (c1'.baseChange f2') (C2.isTower_baseChange K c1' hc1' f2')
      ((pull h2 Λ).obj K2) hK2' n ((pull (q1.bc h2 hY).gX Λ).obj ((pull (pullback.fst f1 f2) Λ).obj K1)))
    (projIso K Λ p l hl m hΛ (f2' ≫ gS') (c1'.baseChange f2') (C2.isTower_baseChange K c1' hc1' f2')
      ((pull h2 Λ).obj K2) hK2' n ((pull (pullback.fst f1' f2') Λ).obj ((pull q1.gX Λ).obj K1)))
    (CptSq.projIso_bcS_inv K Λ p l hl m hΛ (f2 ≫ gS) (f2' ≫ gS') (q1.bc h2 hY)
      (C2.isTower_baseChange K c1 hc1 f2) (C2.isTower_baseChange K c1' hc1' f2') K2 hK2 hK2' n
      ((pull (pullback.fst f1 f2) Λ).obj K1))
    (fun φ => by
      rw [projIso_hom, projIso_hom]
      exact projMor_natural (c1'.baseChange f2') _ _ n φ)
    (kunRelIso Λ K p l hl m hΛ gS c1 hc1 K1 K2 hK2 n) rfl
    (kunRelIso Λ K p l hl m hΛ gS' c1' hc1' ((pull q1.gX Λ).obj K1) ((pull h2 Λ).obj K2) hK2' n) rfl

end RamanujanPetersson.EtCupA

end

end


