-- Prove2me | Definitions.hex_61.hex_35.Def_RPLib_FX_EtCupA_037
-- name    : RPLib_FX_EtCupA_037
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:41:28.716465+00:00
-- url     : https://prove2.me/theorems/6135fc06-260b-574d-b8dd-85e60396e9b3
-- title:
--   The relative cup pairing of an open curve over a base, library file 037
-- statement:
--   File 037 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_SqCompB`: S4-EtCup-A, STALK (K2, L2b): `bcS` of a composite square
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_09.hex_1f.Def_RPLib_FX_EtCupA_014
import Definitions.hex_7d.hex_7f.Def_RPLib_FX_EtCupA_028

/-!
# The relative cup pairing of an open curve over a base, library file 037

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

* `S4.Def_RP_EtCupA_SqCompB`: S4-EtCup-A, STALK (K2, L2b): `bcS` of a composite square
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_SqCompB =====
section

/-!
# S4-EtCup-A, STALK (K2, L2b): `bcS` of a composite square

`bcS_comp`: `θ_B ≫ gB'^*(bcS q₁ F) ≫ bcS q₂ (gX₁^*F) = bcS (q₁.comp q₂) F ≫ R^n_!(c'')(θ_X)`, with `θ = pullCompIso'`.
Proof: `bcS_app`, `bcMorSq_natural`, `bcMorSq_paste` and `extS_comp`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1

universe u

namespace CptSq

variable {Λ : Type u} [CommRing Λ] {X'' B'' X' B' X B : Scheme.{u}} {f'' : X'' ⟶ B''} {f' : X' ⟶ B'}
  {f : X ⟶ B} {c'' : Cpt f''} {c' : Cpt f'} {c : Cpt f} {gB' : B'' ⟶ B'} {gB : B' ⟶ B}
  (q₁ : CptSq c' c gB) (q₂ : CptSq c'' c' gB')

/-- **`bcS` of the composite square** is the paste of the two `bcS`. -/
theorem bcS_comp (n : ℕ) (F : EtSh Λ X) :
    (pullCompIso' Λ gB' gB (gB' ≫ gB) rfl).hom.app ((c.Rshriek Λ n).obj F) ≫
      (pull gB' Λ).map ((q₁.bcS Λ n).app F) ≫ (q₂.bcS Λ n).app ((pull q₁.gX Λ).obj F) =
    ((q₁.comp q₂).bcS Λ n).app F ≫
      (c''.Rshriek Λ n).map ((pullCompIso' Λ q₂.gX q₁.gX (q₁.comp q₂).gX rfl).hom.app F) :=
  bcS_comp_abs (E := c.ext Λ) (R := (push c.fbar Λ).rightDerived n) (E' := c'.ext Λ)
    (R' := (push c'.fbar Λ).rightDerived n) (E'' := c''.ext Λ) (R'' := (push c''.fbar Λ).rightDerived n)
    (pullCompIso' Λ gB' gB (gB' ≫ gB) rfl).hom (pullCompIso' Λ q₂.gP q₁.gP (q₁.comp q₂).gP rfl).hom
    (pullCompIso' Λ q₂.gX q₁.gX (q₁.comp q₂).gX rfl).hom (bcMorSq Λ q₁.gP gB c.fbar c'.fbar q₁.hf n)
    (bcMorSq Λ q₂.gP gB' c'.fbar c''.fbar q₂.hf n) (bcMorSq Λ (q₁.comp q₂).gP (gB' ≫ gB) c.fbar c''.fbar (q₁.comp q₂).hf n)
    (bcMorSq_natural Λ q₂.gP gB' c'.fbar c''.fbar q₂.hf n)
    (bcMorSq_paste (Λ := Λ) q₁.gP gB c.fbar c'.fbar q₁.hf q₂.gP gB' c''.fbar q₂.hf
      (q₁.comp q₂).gP (gB' ≫ gB) rfl rfl (q₁.comp q₂).hf n) (q₁.extS Λ).hom (q₂.extS Λ).hom ((q₁.comp q₂).extS Λ).hom F
    (extS_comp q₁ q₂ F) rfl rfl rfl (q₁.bcS Λ n) (heq_of_eq (bcS_app q₁ n F)) (q₂.bcS Λ n) (heq_of_eq (bcS_app q₂ n _))
    ((q₁.comp q₂).bcS Λ n) (heq_of_eq (bcS_app (q₁.comp q₂) n F))

end CptSq

end RamanujanPetersson.EtCupA

end

end


