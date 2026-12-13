-- Prove2me | Definitions.hex_2f.hex_e8.Def_RPLib_FX_EtCupA_034
-- name    : RPLib_FX_EtCupA_034
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:39:18.02799+00:00
-- url     : https://prove2.me/theorems/2fe8f30a-1bd6-5184-b50b-ac9fefe21b0e
-- title:
--   The relative cup pairing of an open curve over a base, library file 034
-- statement:
--   File 034 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_SqCan`: S4-EtCup-A, STALK (K2, L5): the canonical cartesian squares (iterated and base change)
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_32.hex_ad.Def_RPLib_FX_EtCupA_004
import Definitions.hex_09.hex_1f.Def_RPLib_FX_EtCupA_014

/-!
# The relative cup pairing of an open curve over a base, library file 034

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

* `S4.Def_RP_EtCupA_SqCan`: S4-EtCup-A, STALK (K2, L5): the canonical cartesian squares (iterated and base change)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_SqCan =====
section

/-!
# S4-EtCup-A, STALK (K2, L5): the canonical cartesian squares (iterated and base change)

* `CptSq.ofIt c g : CptSq (itCpt c g) c g` (the iterated base change): `extS = itExtNat`, `bcS = bcMor`;
* `CptSq.ofBC c g : CptSq (c.baseChange g) c g` (the base change of `Def_RP_EtCompact_BC`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C2
  RamanujanPetersson.EtPBC.C4

universe u

namespace CptSq

section It

variable {Λ : Type u} [CommRing Λ] {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B)

/-- **`bcS` of the iterated square is C1's `bcMor`.** -/
theorem ofIt_bcS (n : ℕ) (F : EtSh Λ X) : ((ofIt c g).bcS Λ n).app F = bcMor Λ c g n F := by
  rw [bcS_app, bcMor_eq_it c g n F (ofIt c g).hf, ofIt_extS]
  rfl

end It

section BC

end BC

end CptSq

end RamanujanPetersson.EtCupA

end

end


