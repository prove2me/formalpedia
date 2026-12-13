-- Prove2me | Definitions.hex_36.hex_db.Def_RPLib_FX_EtCupA_039
-- name    : RPLib_FX_EtCupA_039
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:41:51.181646+00:00
-- url     : https://prove2.me/theorems/36dbac66-3fed-5960-a626-3e2db542fb30
-- title:
--   The relative cup pairing of an open curve over a base, library file 039
-- statement:
--   File 039 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_BcIsoS`: S4-EtCup-A, STALK (K2, L4): `bcIsoBC` is the `bcS` of the base change square
--   * `S4.Def_RP_EtCupA_DRes`: S4-EtCup-A, STALK (D): base change of the restriction to the diagonal `diagRes`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_9c.hex_ed.Def_RPLib_FX_EtCupA_020
import Definitions.hex_2c.hex_13.Def_RPLib_FX_EtCupA_025
import Definitions.hex_2f.hex_e8.Def_RPLib_FX_EtCupA_034

/-!
# The relative cup pairing of an open curve over a base, library file 039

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
* `S4.Def_RP_EtCupA_DRes`: S4-EtCup-A, STALK (D): base change of the restriction to the diagonal `diagRes`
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

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S' ⟶ S) [LocallyOfFiniteType (g ≫ gS)]

theorem bcMorIso_heq {X : Scheme.{0}} {f : X ⟶ S} (c : Cpt f) (hc : IsTower K gS c.fbar) (n : ℕ)
    (F : EtSh Λ X) :
    HEq (bcMorIso K Λ p l hl m hΛ gS g c hc n F).hom (((CptSq.ofIt c g).bcS Λ n).app F) :=
  HEq.trans (heq_of_eq (bcMorIso_hom K Λ p l hl m hΛ gS g c hc n F)) (heq_of_eq (CptSq.ofIt_bcS c g n F).symm)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DRes =====
section

/-!
# S4-EtCup-A, STALK (D): base change of the restriction to the diagonal `diagRes`

* `diagRes_bc_R`: `qq.bcS n E ≫ diagRes c' n (qq.gX^*E)` equals `bcMorSq ≫ R^n cc'.fbar_*(diagC-right side) ≫ ambCore'`;
* **`diagRes_bc`**: for `q : CptSq c' c gB` and `qq := q.prod q`,
  `gB^*(diagRes c n E) ≫ q.bcS n (Δ^*E) ≫ R^n c'_!(diagPull) = qq.bcS n E ≫ diagRes c' n (qq.gX^*E)`
  (`diagRes_bc_L`, `diagC`, `diagRes_bc_R`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

variable {Λ : Type} [CommRing Λ] {X B X' B' : Scheme.{0}} {f : X ⟶ B} {f' : X' ⟶ B'} {c : Cpt f}
  {c' : Cpt f'} {gB : B' ⟶ B} (q : CptSq c' c gB)

variable (Λ) in
/-- **D, right side**. -/
theorem diagRes_bc_R (n : ℕ) (E : EtSh Λ (pullback f f)) :
    ((q.prod q).bcS Λ n).app E ≫ diagRes Λ c' n ((pull (q.prod q).gX Λ).obj E) =
    bcMorSq Λ (q.prod q).gP gB (c.prod c).fbar (c'.prod c').fbar (q.prod q).hf n (((c.prod c).ext Λ).obj E) ≫
      ((push (c'.prod c').fbar Λ).rightDerived n).map
        (((q.prod q).extS Λ).hom.app E ≫ diagP Λ c' ((pull (q.prod q).gX Λ).obj E) ≫
          (c'.extPushAlongIso (dP c') (c'.prod c').fbar (dP_fbar c')
            ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E))).hom) ≫
      (ambCore Λ (dP c') (c'.prod c').fbar c'.fbar (dP_fbar c') n
        ((c'.ext Λ).obj ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E)))).hom := by
  rw [CptSq.bcS_app, diagRes_eq]
  generalize bcMorSq Λ (q.prod q).gP gB (c.prod c).fbar (c'.prod c').fbar (q.prod q).hf n
      (((c.prod c).ext Λ).obj E) = l11,
    ((q.prod q).extS Λ).hom.app E = l12,
    diagP Λ c' ((pull (q.prod q).gX Λ).obj E) = l13,
    (c'.extPushAlongIso (dP c') (c'.prod c').fbar (dP_fbar c')
      ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E))).hom = l14,
    (ambCore Λ (dP c') (c'.prod c').fbar c'.fbar (dP_fbar c') n
      ((c'.ext Λ).obj ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E)))).hom = l10
  exact dAlgR _

end RamanujanPetersson.EtCupA

end

end


