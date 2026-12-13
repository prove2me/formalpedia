-- Prove2me | Definitions.hex_8e.hex_d5.Def_RPLib_FX_EtCupA_032
-- name    : RPLib_FX_EtCupA_032
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:36:27.270008+00:00
-- url     : https://prove2.me/theorems/8ed5cb73-8bbf-551e-b272-83aeba317734
-- title:
--   The relative cup pairing of an open curve over a base, library file 032
-- statement:
--   File 032 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MHe`: S4-EtCup-A, STALK (K3): `bcS` in terms of `bcF`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_b5.hex_8c.Def_RPLib_FX_EtCupA_007
import Definitions.hex_09.hex_1f.Def_RPLib_FX_EtCupA_014

/-!
# The relative cup pairing of an open curve over a base, library file 032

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

* `S4.Def_RP_EtCupA_MHe`: S4-EtCup-A, STALK (K3): `bcS` in terms of `bcF`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MHe =====
section

/-!
# S4-EtCup-A, STALK (K3): `bcS` in terms of `bcF`

* `Rsh_obj`: the object equation of `Rshriek`;
* **`bcS_tail`**: `bcS` followed by a map of coefficients is the class-calculus morphism `bcF` (HEq: each side in its own
  spelling of the objects, so that later uses need no object comparison).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ]

variable {X' B' X B : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB)

section ExtW

end ExtW

/-- **`bcS` followed by a map of the coefficients.** -/
theorem bcS_tail (n : ℕ) (F : EtSh Λ X) {F' : EtSh Λ X'} (v : (pull q.gX Λ).obj F ⟶ F') :
    HEq ((q.bcS Λ n).app F ≫ (c'.Rshriek Λ n).map v)
      (bcF (push c.fbar Λ) (push c'.fbar Λ) (pull q.gP Λ) (pull gB Λ) (bcCell Λ q.gP gB c.fbar c'.fbar q.hf) n
        (extT q F v)) :=
  tail_heq ((push c'.fbar Λ).rightDerived n) ((q.bcS Λ n).app F) ((c'.Rshriek Λ n).map v)
    (bcMorSq Λ q.gP gB c.fbar c'.fbar q.hf n ((c.ext Λ).obj F)) _
    (bcMorGen (push c.fbar Λ) (push c'.fbar Λ) (pull q.gP Λ) (pull gB Λ) (bcCell Λ q.gP gB c.fbar c'.fbar q.hf) n
      ((c.ext Λ).obj F)) ((q.extS Λ).hom.app F) ((q.extS Λ).hom.app F) ((c'.ext Λ).map v) rfl rfl rfl rfl rfl rfl
    rfl rfl (heq_of_eq (q.bcS_app n F))
    (heq_of_eq (bcMorSq_eqV (Λ := Λ) q.gP gB c.fbar c'.fbar q.hf n ((c.ext Λ).obj F) _ rfl)) HEq.rfl HEq.rfl HEq.rfl

end RamanujanPetersson.EtCupA

end

end


