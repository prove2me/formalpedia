-- Prove2me | Definitions.hex_1d.hex_97.Def_RPLib_FX_EtCupA_043
-- name    : RPLib_FX_EtCupA_043
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:43:34.461527+00:00
-- url     : https://prove2.me/theorems/1d977237-3eef-570d-ba03-17fb7f2247b7
-- title:
--   The relative cup pairing of an open curve over a base, library file 043
-- statement:
--   File 043 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MEb`: S4-EtCup-A, STALK (K3, sheaf instance): the closed part of `keyIso` as a base change morphism
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_e9.hex_27.Def_RPLib_FX_EtArithA_007
import Definitions.hex_27.hex_d6.Def_RPLib_FX_EtCupA_030
import Definitions.hex_f2.hex_6d.Def_RPLib_FX_EtCupA_035

/-!
# The relative cup pairing of an open curve over a base, library file 043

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

* `S4.Def_RP_EtCupA_MEb`: S4-EtCup-A, STALK (K3, sheaf instance): the closed part of `keyIso` as a base change morphism
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MEb =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): the closed part of `keyIso` as a base change morphism

* `cptP c0 d`, `cptZ c0 d`: the compactification of `X0 ×_S Y` over `d.P` and over `d.Z`;
* `sqKZ`, `sqKY`, `sqK`: the cartesian morphisms `c0.baseChange g → cptZ → cptP` over `d.j`, `d.i`;
* **`closedKey_chi`**: the closed part of `keyIso` is a base change morphism.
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

section Geo

end Geo

section Chi

variable {Λ : Type} [CommRing Λ] {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **The closed part of `keyIso` is the base change morphism of `sqKZ`.** -/
theorem closedKey_chi (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    (pull d.i Λ).map (closedKeyIso c0 d q F).hom ≫ (pullAdj d.i Λ).counit.app (midR c0 d q F) =
      ((sqKZ c0 d).bcS Λ q).app F ≫
        ((cptZ c0 d).Rshriek Λ q).map ((idE Λ (sqKZ c0 d).gX (sqKZ_gX c0 d)).hom.app F) := by
  rw [closedKeyIso_eq]
  exact eq_of_heq ((heq_of_eq (bcU_closed (Λ := Λ) (iD c0 d) d.i (prodJ c0 d) (prodI c0 d)
    (pullback.snd c0.fbar d.fbar) (iP c0 d) (prZ c0 d) (sqKZ c0 d).pbj (sqKZ c0 d).pbi (iP_comp c0 d) (iD_snd c0 d)
    q F)).trans (bcU_bcS (Λ := Λ) (sqKZ c0 d) (sqKZ_gX c0 d) q F).symm)

end Chi

end RamanujanPetersson.EtCupA

end

end


