-- Prove2me | Definitions.hex_09.hex_1f.Def_RPLib_FX_EtCupA_014
-- name    : RPLib_FX_EtCupA_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:31:27.121593+00:00
-- url     : https://prove2.me/theorems/091f840d-2ae9-56ce-995d-6b595066b8f4
-- title:
--   The relative cup pairing of an open curve over a base, library file 014
-- statement:
--   File 014 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Sq`: S4-EtCup-A, part 6 (STALK framework): cartesian morphisms of compactifications
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003

/-!
# The relative cup pairing of an open curve over a base, library file 014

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

* `S4.Def_RP_EtCupA_Sq`: S4-EtCup-A, part 6 (STALK framework): cartesian morphisms of compactifications
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Sq =====
section

/-!
# S4-EtCup-A, part 6 (STALK framework): cartesian morphisms of compactifications

A **`CptSq c' c gB`** is a morphism of compactifications `c' ⟶ c` over `gB : B' ⟶ B` whose `j`- and
`i`-squares are pullback squares (the `fbar`-square only commutes). Examples: `itCpt c g ⟶ c`, a `CptIso`,
the fibre `A^1_K ⟶ A^1 × S` at a `K`-point.
* `extS q : c.ext ⋙ gP^* ≅ gX^* ⋙ c'.ext` (closed and `j_!` base change of the two pullback squares);
* **`bcS q n : c.Rshriek n ⋙ gB^* ⟶ gX^* ⋙ c'.Rshriek n`**, the base change morphism
  `bcMorSq (gP, gB, c.fbar, c'.fbar)` followed by `R^n c'.fbar_*` of `extS`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

universe u

section Abs

end Abs

section Nat

end Nat

namespace CptSq

variable {Λ : Type u} [CommRing Λ] {X' B' X B : Scheme.{u}} {f' : X' ⟶ B'} {f : X ⟶ B}
  {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B} (q : CptSq c' c gB)

theorem bcS_app (n : ℕ) (F : EtSh Λ X) :
    (q.bcS Λ n).app F = bcMorSq Λ q.gP gB c.fbar c'.fbar q.hf n ((c.ext Λ).obj F) ≫
      ((push c'.fbar Λ).rightDerived n).map ((q.extS Λ).hom.app F) :=
  bcS_app_abs (R := (push c.fbar Λ).rightDerived n) (R' := (push c'.fbar Λ).rightDerived n) (GB := pull gB Λ)
    (bcNat (push c.fbar Λ) (push c'.fbar Λ) (pull q.gP Λ) (pull gB Λ) (bcCell Λ q.gP gB c.fbar c'.fbar q.hf) n)
    (q.extS Λ).hom rfl rfl rfl HEq.rfl HEq.rfl (bcMorSq Λ q.gP gB c.fbar c'.fbar q.hf n) (fun _ => rfl) F _ HEq.rfl

end CptSq

end RamanujanPetersson.EtCupA

end

end


