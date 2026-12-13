-- Prove2me | Definitions.hex_48.hex_6b.Def_RPLib_FX_EtCupA_013
-- name    : RPLib_FX_EtCupA_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:31:43.185176+00:00
-- url     : https://prove2.me/theorems/486b33b2-6dfd-589d-a083-330ae788ff84
-- title:
--   The relative cup pairing of an open curve over a base, library file 013
-- statement:
--   File 013 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_14.hex_43.Def_RPLib_FX_EtCupA_002

/-!
# The relative cup pairing of an open curve over a base, library file 013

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

* `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2T_Assoc =====
section

/-!
# S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`

For `g : A ⟶ B`, `f : B ⟶ C`, `e : C ⟶ D` and flexible composites `gf`, `fe`, `gfe`:
* **`etPullCompHom'_assoc`**: the site identity (maps into the triple pullback `g⁻¹ f⁻¹ e⁻¹ V`);
* **`pullCompIso'_assoc`**: `gfe^* Q ⟶ g^* fe^* Q ⟶ g^* f^* e^* Q` equals `gfe^* Q ⟶ gf^* e^* Q ⟶ g^* f^* e^* Q`
  (germ chase on the sections `pbSec`, `pull_hom_ext`); **`pullCompIso'_assoc_inv`**: the same for the inverses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (e : C ⟶ D)
  (gf : A ⟶ C) (fe : B ⟶ D) (gfe : A ⟶ D) (h1 : gfe = g ≫ fe) (h2 : fe = f ≫ e) (h3 : gfe = gf ≫ e)
  (h4 : gf = g ≫ f)

/-- **Associativity of `pullCompIso'`.** -/
theorem pullCompIso'_assoc (Q : EtSh Λ D) :
    (pullCompIso' Λ g fe gfe h1).hom.app Q ≫ (pull g Λ).map ((pullCompIso' Λ f e fe h2).hom.app Q) =
      (pullCompIso' Λ gf e gfe h3).hom.app Q ≫ (pullCompIso' Λ g f gf h4).hom.app ((pull e Λ).obj Q) := by
  refine pull_hom_ext gfe (fun V x => ?_)
  rw [sh_comp_apply, sh_comp_apply]
  dsimp only [Functor.comp_obj]
  rw [pullCompIso'_pbSecN (Λ := Λ) g fe gfe h1 _ rfl]
  rw [pullMap_pbSecO (Λ := Λ) g _]
  rw [pullCompIso'_pbSecN (Λ := Λ) f e fe h2 _ rfl]
  rw [pbSec_restrict, ← mapO_comp_apply]
  rw [pullCompIso'_pbSecN (Λ := Λ) gf e gfe h3 _ rfl]
  rw [pullCompIso'_pbSecON (Λ := Λ) g f gf h4 _ rfl]
  refine map_congr_apply _ ?_ _
  rw [← op_comp, ← op_comp, etPullCompHom'_assoc g f e gf fe gfe h1 h2 h3 h4 V]

end RamanujanPetersson.EtArithB2T

end

end


