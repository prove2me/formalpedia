-- Prove2me | Definitions.hex_59.hex_63.Def_RPLib_FX_EtCupA_048
-- name    : RPLib_FX_EtCupA_048
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:46:58.169575+00:00
-- url     : https://prove2.me/theorems/5963cbfb-2b86-5900-886f-ab8be19e4e23
-- title:
--   The relative cup pairing of an open curve over a base, library file 048
-- statement:
--   File 048 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MEd`: S4-EtCup-A, STALK (K3, sheaf instance): pasting of `bcS` without the identity constraints
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_50.hex_03.Def_RPLib_FX_EtCupA_044

/-!
# The relative cup pairing of an open curve over a base, library file 048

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

* `S4.Def_RP_EtCupA_MEd`: S4-EtCup-A, STALK (K3, sheaf instance): pasting of `bcS` without the identity constraints
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MEd =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): pasting of `bcS` without the identity constraints

* **`bcS_paste_id`**: pasting of `bcS` for cartesian morphisms that are the identity on the sources.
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

section Gen

variable {Λ : Type} [CommRing Λ]

variable {X B'' B' B : Scheme.{0}} {f'' : X ⟶ B''} {f' : X ⟶ B'} {f : X ⟶ B} {c'' : Cpt f''} {c' : Cpt f'}
  {c : Cpt f} {gB : B' ⟶ B} {gB' : B'' ⟶ B'} {gBc : B'' ⟶ B} (q₁ : CptSq c' c gB) (q₂ : CptSq c'' c' gB')
  (q : CptSq c'' c gBc)

/-- **`bcS` pastes, with the identity constraints removed.** -/
theorem bcS_paste_id (hB : gBc = gB' ≫ gB) (hX : q.gX = q₂.gX ≫ q₁.gX) (hZ : q.gZ = q₂.gZ ≫ q₁.gZ)
    (hP : q.gP = q₂.gP ≫ q₁.gP) (h1 : q₁.gX = 𝟙 X) (h2 : q₂.gX = 𝟙 X) (h : q.gX = 𝟙 X) (n : ℕ) (F : EtSh Λ X) :
    (pullCompIso' Λ gB' gB gBc hB).hom.app ((c.Rshriek Λ n).obj F) ≫
        (pull gB' Λ).map ((q₁.bcS Λ n).app F ≫ (c'.Rshriek Λ n).map ((idE Λ q₁.gX h1).hom.app F)) ≫
        (q₂.bcS Λ n).app F ≫ (c''.Rshriek Λ n).map ((idE Λ q₂.gX h2).hom.app F) =
      (q.bcS Λ n).app F ≫ (c''.Rshriek Λ n).map ((idE Λ q.gX h).hom.app F) := by
  have hn := (q₂.bcS Λ n).naturality ((idE Λ q₁.gX h1).hom.app F)
  simp only [Functor.comp_map] at hn
  exact pasteK_alg (N1 := (pull q₂.gX Λ).obj ((pull q₁.gX Λ).obj F)) (N2 := (pull q₂.gX Λ).obj F) (N3 := F)
    (M := (pull q.gX Λ).obj F) (B0 := (pull gB Λ).obj ((c.Rshriek Λ n).obj F))
    (B1 := (c'.Rshriek Λ n).obj ((pull q₁.gX Λ).obj F)) (B2 := (c'.Rshriek Λ n).obj F)
    (pull gB' Λ) (c''.Rshriek Λ n) ((pullCompIso' Λ gB' gB gBc hB).hom.app ((c.Rshriek Λ n).obj F))
    ((q₁.bcS Λ n).app F) ((c'.Rshriek Λ n).map ((idE Λ q₁.gX h1).hom.app F)) ((q₂.bcS Λ n).app F)
    ((q₂.bcS Λ n).app ((pull q₁.gX Λ).obj F)) ((pull q₂.gX Λ).map ((idE Λ q₁.gX h1).hom.app F)) hn
    ((idE Λ q₂.gX h2).hom.app F) ((q.bcS Λ n).app F) ((pullCompIso' Λ q₂.gX q₁.gX q.gX hX).hom.app F)
    (CptSq.bcS_comp' q₁ q₂ q hB hX hZ hP n F) ((idE Λ q.gX h).hom.app F)
    (idE_comp3 q₂.gX q₁.gX q.gX hX h1 h2 h F)

end Gen

end RamanujanPetersson.EtCupA

end

end


