-- Prove2me | Definitions.hex_d9.hex_9e.Def_RPLib_FX_EtCupA_010
-- name    : RPLib_FX_EtCupA_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:29:09.328669+00:00
-- url     : https://prove2.me/theorems/d99e838c-3e73-56fd-ba4e-4a89afa081dd
-- title:
--   The relative cup pairing of an open curve over a base, library file 010
-- statement:
--   File 010 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C4_ProjMorBCr`: `projMor` and `bcMor` with derived-functor types (S4-EtPBC-C4, obligation (10))
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_68.hex_bd.Def_RPLib_FX_EtPBCC4_006

/-!
# The relative cup pairing of an open curve over a base, library file 010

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

* `S4.Def_RP_EtPBC_C4_ProjMorBCr`: `projMor` and `bcMor` with derived-functor types (S4-EtPBC-C4, obligation (10))
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C4_ProjMorBCr =====
section

/-!
# `projMor` and `bcMor` with derived-functor types (S4-EtPBC-C4, obligation (10))

`projMorR` and `bcMorR` are `projMor` and `bcMor` typed through `(push fbar).rightDerived q ∘ ext`
instead of `Rshriek`, with `projMorR_eq` and `bcMorR_eq`. The kernel pays the `Rshriek`-to-derived
functor conversion once here (generically) instead of at every use in `projMor_bcMor_rd`.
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

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsAlgClosed K]
variable {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B)
  (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP]
  (gP' : (itCpt c g).P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP']

/-- `projMor` with its derived-functor type. -/
def projMorR (L : EtSh Λ B) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms] (q : ℕ) (F : EtSh Λ X) :
    ((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj F) ⊗ L ⟶
      ((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj (F ⊗ (pull f Λ).obj L)) :=
  projMor c gP L q F

/-- `projMor_eq` for `projMorR`. -/
theorem projMorR_eq (L : EtSh Λ B) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms] (q : ℕ) (F : EtSh Λ X) :
    projMorR c gP L q F = projGen Λ c.fbar L q ((c.ext Λ).obj F) ≫
      ((push c.fbar Λ).rightDerived q).map (kappaIso c gP F L).hom :=
  projMor_eq c gP L q F

end RamanujanPetersson.EtPBC.C4

end

end


