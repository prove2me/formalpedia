-- Prove2me | Definitions.hex_d9.hex_0f.Def_RPLib_FX_EtCupA_045
-- name    : RPLib_FX_EtCupA_045
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:47:24.516506+00:00
-- url     : https://prove2.me/theorems/d90f0759-59ed-5a90-9ecb-6e0d71cd29c3
-- title:
--   The relative cup pairing of an open curve over a base, library file 045
-- statement:
--   File 045 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_DRes`: S4-EtCup-A, STALK (D): base change of the restriction to the diagonal `diagRes`
--   * `S4.Def_RP_EtCupA_K6c`: S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_8a.hex_7d.Def_RPLib_FX_EtCupA_038
import Definitions.hex_36.hex_db.Def_RPLib_FX_EtCupA_039
import Definitions.hex_75.hex_08.Def_RPLib_FX_EtCupA_040

/-!
# The relative cup pairing of an open curve over a base, library file 045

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

* `S4.Def_RP_EtCupA_DRes`: S4-EtCup-A, STALK (D): base change of the restriction to the diagonal `diagRes`
* `S4.Def_RP_EtCupA_K6c`: S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**
-/

set_option autoImplicit false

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
/-- **D**: the base change of the restriction to the diagonal. -/
theorem diagRes_bc (n : ℕ) (E : EtSh Λ (pullback f f)) :
    (pull gB Λ).map (diagRes Λ c n E) ≫ (q.bcS Λ n).app ((pull (dg f) Λ).obj E) ≫
      (c'.Rshriek Λ n).map (diagPull Λ q.gX (q.prod q).gX (hdg q) E) =
    ((q.prod q).bcS Λ n).app E ≫ diagRes Λ c' n ((pull (q.prod q).gX Λ).obj E) := by
  rw [diagRes_bc_L, diagRes_bc_R, diagC]

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K6c =====
section

/-!
# S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**

* `diagBox_bc`: the restriction to the diagonal of an external product under base change;
* **`cupGen_bc`**: `cupGen` commutes with base change along a cartesian morphism of compactifications.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.EtMV

section Diag

variable {Λ : Type} [CommRing Λ] {S S' X X' : Scheme.{0}} {f : X ⟶ S} {f' : X' ⟶ S'} {c : Cpt f} {c' : Cpt f'}
  {g : S' ⟶ S} (q : CptSq c' c g)

/-- `diagRes` of an external product under base change. -/
theorem diagBox_bc (n : ℕ) (F G : EtSh Λ X) :
    (((q.prod q).bcS Λ n).app (boxT Λ F G) ≫ ((c'.prod c').Rshriek Λ n).map (boxP q q Λ F G)) ≫
        diagRes Λ c' n (boxT Λ ((pull q.gX Λ).obj F) ((pull q.gX Λ).obj G)) =
      (pull g Λ).map (diagRes Λ c n (boxT Λ F G)) ≫ (q.bcS Λ n).app ((pull (dg f) Λ).obj (boxT Λ F G)) ≫
        (c'.Rshriek Λ n).map (diagPull Λ q.gX (q.prod q).gX (hdg q) (boxT Λ F G) ≫
          (pull (dg f') Λ).map (boxP q q Λ F G)) :=
  diagBox_alg (Q' := EtSh Λ X) ((c'.prod c').Rshriek Λ n) (c'.Rshriek Λ n) (pull (dg f') Λ) (boxP q q Λ F G) _ _ _
    (diagRes_nat c' n (boxP q q Λ F G)) _ _ _ (diagRes_bc Λ q n (boxT Λ F G))

end Diag

end RamanujanPetersson.EtCupA

end

end


