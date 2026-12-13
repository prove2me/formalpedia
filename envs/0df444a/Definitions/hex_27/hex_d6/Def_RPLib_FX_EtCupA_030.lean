-- Prove2me | Definitions.hex_27.hex_d6.Def_RPLib_FX_EtCupA_030
-- name    : RPLib_FX_EtCupA_030
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:39:41.95951+00:00
-- url     : https://prove2.me/theorems/27d62d1d-828e-5f74-b60f-a974d79d6ff5
-- title:
--   The relative cup pairing of an open curve over a base, library file 030
-- statement:
--   File 030 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MEa`: S4-EtCup-A, STALK (K3, sheaf instance): `bcS` in unbundled variables
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_09.hex_1f.Def_RPLib_FX_EtCupA_014

/-!
# The relative cup pairing of an open curve over a base, library file 030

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

* `S4.Def_RP_EtCupA_MEa`: S4-EtCup-A, STALK (K3, sheaf instance): `bcS` in unbundled variables
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MEa =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): `bcS` in unbundled variables

`extU gX hgX gZ gP ...` (for `gX = 𝟙`) is `extS` followed by `gX^* F ≅ F`, and `cmR R a e = a ≫ R.map e`, both as
REGULAR definitions whose arguments are only functors, schemes, morphisms and proofs. Two instances with
definitionally equal scheme data are then compared argument by argument by the kernel (KERNEL RULE s16).

* `bcU_bcS`: `bcS.app F ≫ R^n_!(gX^* F ≅ F)` is `cmR (bcMorSq ..) (extU ..)` at the fields of the `CptSq`;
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

variable {Λ : Type} [CommRing Λ]

section Def

end Def

/-- **`bcS` in unbundled variables.** -/
theorem bcU_bcS {X B' B : Scheme.{0}} {f' : X ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
    (q : CptSq c' c gB) (hgX : q.gX = 𝟙 X) (n : ℕ) (F : EtSh Λ X) :
    HEq ((q.bcS Λ n).app F ≫ (c'.Rshriek Λ n).map ((idE Λ q.gX hgX).hom.app F))
      (cmR ((push c'.fbar Λ).rightDerived n)
        (bcMorSq Λ q.gP gB c.fbar c'.fbar q.hf n ((push c.i Λ).obj ((lsh c.j Λ).obj F)))
        (extU q.gX hgX q.gZ q.gP c.j c.i c'.j c'.i q.pbj q.pbi F)) :=
  cmR_heq ((push c'.fbar Λ).rightDerived n) (push c'.i Λ) ((q.bcS Λ n).app F)
    ((c'.Rshriek Λ n).map ((idE Λ q.gX hgX).hom.app F)) _ _
    (bcMorSq Λ q.gP gB c.fbar c'.fbar q.hf n ((push c.i Λ).obj ((lsh c.j Λ).obj F))) ((q.extS Λ).hom.app F)
    (pullPushSq q.pbi ((lsh c.j Λ).obj F)).hom (pullLshSq q.pbj F).hom
    ((lsh c'.j Λ).map (Y := F) ((idE Λ q.gX hgX).hom.app F)) _
    rfl rfl rfl rfl rfl rfl rfl rfl (heq_of_eq (q.bcS_app n F)) HEq.rfl HEq.rfl (heq_of_eq (q.extS_hom_app F))
    HEq.rfl (extU_def q.gX hgX q.gZ q.gP c.j c.i c'.j c'.i q.pbj q.pbi F)

end RamanujanPetersson.EtCupA

end

end


