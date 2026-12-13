-- Prove2me | Definitions.hex_50.hex_03.Def_RPLib_FX_EtCupA_044
-- name    : RPLib_FX_EtCupA_044
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:44:47.576768+00:00
-- url     : https://prove2.me/theorems/5003114e-e9de-571a-b11f-ff85bc8accb9
-- title:
--   The relative cup pairing of an open curve over a base, library file 044
-- statement:
--   File 044 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_SqCompC`: S4-EtCup-A, STALK (K2, L2c): `bcS` of any square with composite fields
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_61.hex_35.Def_RPLib_FX_EtCupA_037

/-!
# The relative cup pairing of an open curve over a base, library file 044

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

* `S4.Def_RP_EtCupA_SqCompC`: S4-EtCup-A, STALK (K2, L2c): `bcS` of any square with composite fields
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_SqCompC =====
section

/-!
# S4-EtCup-A, STALK (K2, L2c): `bcS` of any square with composite fields

`bcS_comp'`: `bcS_comp` for any `q : CptSq c'' c gBc` whose base and fields are (propositionally) the composites,
with `pullCompIso'` along the given equalities. It replaces the separate `bcS` congruence (L3).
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

/-- **`bcS` of a square with composite fields** is the paste of the two `bcS`. -/
theorem bcS_comp' {gBc : B'' ⟶ B} (q : CptSq c'' c gBc) (hB : gBc = gB' ≫ gB) (hX : q.gX = q₂.gX ≫ q₁.gX)
    (hZ : q.gZ = q₂.gZ ≫ q₁.gZ) (hP : q.gP = q₂.gP ≫ q₁.gP) (n : ℕ) (F : EtSh Λ X) :
    (pullCompIso' Λ gB' gB gBc hB).hom.app ((c.Rshriek Λ n).obj F) ≫
      (pull gB' Λ).map ((q₁.bcS Λ n).app F) ≫ (q₂.bcS Λ n).app ((pull q₁.gX Λ).obj F) =
    (q.bcS Λ n).app F ≫ (c''.Rshriek Λ n).map ((pullCompIso' Λ q₂.gX q₁.gX q.gX hX).hom.app F) := by
  subst hB
  obtain rfl : q = q₁.comp q₂ := by
    obtain ⟨gX, gZ, gP, pbj, pbi, hf⟩ := q
    dsimp only at hX hZ hP
    subst hX hZ hP
    rfl
  -- KERNEL RULE s11: switch the proofs inside `pullCompIso'` at the iso level (not under `.hom.app`)
  have eB : ∀ p p' : gB' ≫ gB = gB' ≫ gB,
      pullCompIso' Λ gB' gB (gB' ≫ gB) p = pullCompIso' Λ gB' gB (gB' ≫ gB) p' := fun _ _ => rfl
  have eX : ∀ p p' : (q₁.comp q₂).gX = q₂.gX ≫ q₁.gX,
      pullCompIso' Λ q₂.gX q₁.gX (q₁.comp q₂).gX p = pullCompIso' Λ q₂.gX q₁.gX (q₁.comp q₂).gX p' :=
    fun _ _ => rfl
  rw [eB _ rfl, eX hX rfl]
  exact bcS_comp q₁ q₂ n F

end CptSq

end RamanujanPetersson.EtCupA

end

end


