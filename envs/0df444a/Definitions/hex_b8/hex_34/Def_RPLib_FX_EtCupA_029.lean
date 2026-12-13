-- Prove2me | Definitions.hex_b8.hex_34.Def_RPLib_FX_EtCupA_029
-- name    : RPLib_FX_EtCupA_029
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:36:47.149938+00:00
-- url     : https://prove2.me/theorems/b8342ce3-695c-5421-b741-f98593acb55d
-- title:
--   The relative cup pairing of an open curve over a base, library file 029
-- statement:
--   File 029 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_SqCanI`: S4-EtCup-A, STALK (K2, L6): the cartesian square of a `CptIso`
--   * `S4.Def_RP_EtCupA_Ta`: S4-EtCup-A, STALK (T): identity squares and sections of base changes
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_09.hex_1f.Def_RPLib_FX_EtCupA_014

/-!
# The relative cup pairing of an open curve over a base, library file 029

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

* `S4.Def_RP_EtCupA_SqCanI`: S4-EtCup-A, STALK (K2, L6): the cartesian square of a `CptIso`
* `S4.Def_RP_EtCupA_Ta`: S4-EtCup-A, STALK (T): identity squares and sections of base changes
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_SqCanI =====
section

/-!
# S4-EtCup-A, STALK (K2, L6): the cartesian square of a `CptIso`

`CptSq.ofIso d : CptSq c₂ c₁ d.eB.hom`: `extS = extTr` (`ofIso_extS`), `bcS = cptNatTr` (`ofIso_bcS`).
(KERNEL RULE s11: see `Def_RP_EtCupA_SqCan`.)
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC

universe u

namespace CptSq

section Iso

variable {Λ : Type u} [CommRing Λ] {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂}
  {c₁ : Cpt f₁} (d : CptIso c₂ c₁)

/-- **`bcS` of the square of a `CptIso` is C1's `cptNatTr`.** -/
theorem ofIso_bcS (n : ℕ) (F : EtSh Λ X₁) : ((ofIso d).bcS Λ n).app F = (cptNatTr d Λ n).app F := by
  rw [bcS_app, cptNatTr_app, ofIso_extS]
  rfl

end Iso

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Ta =====
section

/-!
# S4-EtCup-A, STALK (T): identity squares and sections of base changes

* `isIso_bcS_of_isIso`: `bcS` along isomorphisms is an isomorphism;
* **`bcS_one`**: `bcS` of an identity square is the identity constraint;
* `secL`, **`secSq`**: for a section `σ` of `gS : S ⟶ B`, the cartesian morphism `c ⟶ c.baseChange gS` over `σ`;
* **`secPaste`**: pasting a square over a section with a base change square gives the identity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ]

theorem isIso_bcS_of_isIso {X' B' X B : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f}
    {gB : B' ⟶ B} (q : CptSq c' c gB) [IsIso q.gP] [IsIso gB] (n : ℕ) (F : EtSh Λ X) :
    IsIso ((q.bcS Λ n).app F) := by
  have := isIso_bcMorSq_of_isIso Λ q.gP gB c.fbar c'.fbar q.hf n ((c.ext Λ).obj F)
  rw [CptSq.bcS_app]
  infer_instance

section Sec

end Sec

end RamanujanPetersson.EtCupA

end

end


