-- Prove2me | Definitions.hex_32.hex_ad.Def_RPLib_FX_EtCupA_004
-- name    : RPLib_FX_EtCupA_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:28:54.552072+00:00
-- url     : https://prove2.me/theorems/32ad90bd-0175-5dff-81dd-92e6501fd088
-- title:
--   The relative cup pairing of an open curve over a base, library file 004
-- statement:
--   File 004 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C4_ProjMorBCa`: Helpers for the base change of the projection morphism (S4-EtPBC-C4, obligation (10))
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_bb.hex_fd.Def_RPLib_FX_EtPBCC2_002

/-!
# The relative cup pairing of an open curve over a base, library file 004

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

* `S4.Def_RP_EtPBC_C4_ProjMorBCa`: Helpers for the base change of the projection morphism (S4-EtPBC-C4, obligation (10))
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C4_ProjMorBCa =====
section

/-!
# Helpers for the base change of the projection morphism (S4-EtPBC-C4, obligation (10))

`kc_bcAlg` (generic algebra of the base-change square), `kc_pmap3` (functor image of a three-step
equation) and `bcMor_eq_it` (`bcMor_eq` restated through `itCpt`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact.PushBC

universe u

variable {Λ : Type u} [CommRing Λ]
variable {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B)

/-- `bcMor_eq` with the base-changed compactification written through `itCpt` (`h' := (itCpt c g).fbar`). -/
theorem bcMor_eq_it (q : ℕ) (F : EtSh Λ X) (wP : (itCpt c g).fbar ≫ g = itgP c g ≫ c.fbar) :
    bcMor Λ c g q F = bcMorSq Λ (itgP c g) g c.fbar (itCpt c g).fbar wP q ((c.ext Λ).obj F) ≫
      ((push (itCpt c g).fbar Λ).rightDerived q).map ((itExtNat Λ c g).hom.app F) :=
  bcMor_eq Λ c g q F

end RamanujanPetersson.EtPBC.C4

end

end


