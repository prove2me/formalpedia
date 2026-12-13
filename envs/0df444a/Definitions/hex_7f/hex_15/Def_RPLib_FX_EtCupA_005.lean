-- Prove2me | Definitions.hex_7f.hex_15.Def_RPLib_FX_EtCupA_005
-- name    : RPLib_FX_EtCupA_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:29:14.865872+00:00
-- url     : https://prove2.me/theorems/7f157685-866a-5780-af8f-ba47defde83e
-- title:
--   The relative cup pairing of an open curve over a base, library file 005
-- statement:
--   File 005 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MHe`: S4-EtCup-A, STALK (K3): `bcS` in terms of `bcF`
--   * `S4.Def_RP_EtCupA_DAmb`: S4-EtCup-A, STALK (D, generic): the closed change of ambient and its base change
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_e2.hex_06.Def_RPLib_FX_EtArithA_003

/-!
# The relative cup pairing of an open curve over a base, library file 005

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
* `S4.Def_RP_EtCupA_DAmb`: S4-EtCup-A, STALK (D, generic): the closed change of ambient and its base change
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

theorem Rsh_obj {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (n : ℕ) (F : EtSh Λ X) :
    (c.Rshriek Λ n).obj F = ((push c.fbar Λ).rightDerived n).obj ((c.ext Λ).obj F) := rfl

section ExtW

end ExtW

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DAmb =====
section

/-!
# S4-EtCup-A, STALK (D, generic): the closed change of ambient and its base change

All schemes and maps are variables.
* `ambCore ι fbar' g h q Y : R^q fbar'_* (ι_* Y) ≅ R^q g_* Y` (`core2` with `i = 𝟙 B`, then `pushId`),
  `ambCore_natural`, and **`ambCore_bc`**: its base change square (`core2_sigma_hom` + `bcCell_id`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ]

section Amb

variable {P₀ P' B P₁ P₁' B₁ : Scheme.{u}}
  (ι : P₀ ⟶ P') [IsClosedImmersion ι] (fbar' : P' ⟶ B) (g : P₀ ⟶ B) (h : ι ≫ fbar' = g)

variable (Λ) in
/-- `R^q fbar'_* (ι_* Y) ≅ R^q g_* Y` for a closed immersion `ι` with `ι ≫ fbar' = g`. -/
def ambCore (q : ℕ) (Y : EtSh Λ P₀) :
    ((push fbar' Λ).rightDerived q).obj ((push ι Λ).obj Y) ≅ ((push g Λ).rightDerived q).obj Y :=
  core2 ι fbar' g (𝟙 B) (by rw [h, Category.comp_id]) q Y ≪≫ (EtPBC.EtMV.pushId Λ B).app _

theorem ambCore_natural (q : ℕ) {Y Y' : EtSh Λ P₀} (φ : Y ⟶ Y') :
    (ambCore Λ ι fbar' g h q Y).hom ≫ ((push g Λ).rightDerived q).map φ =
      ((push fbar' Λ).rightDerived q).map ((push ι Λ).map φ) ≫ (ambCore Λ ι fbar' g h q Y').hom := by
  have hn := core2_natural ι fbar' g (𝟙 B) (by rw [h, Category.comp_id]) q φ
  have hp := (EtPBC.EtMV.pushId Λ B).hom.naturality (((push g Λ).rightDerived q).map φ)
  simp only [Functor.id_map] at hp
  simp only [ambCore, Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [← hp, reassoc_of% hn]

end Amb

end RamanujanPetersson.EtCupA

end

end


