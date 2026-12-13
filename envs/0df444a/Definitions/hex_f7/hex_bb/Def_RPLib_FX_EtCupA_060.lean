-- Prove2me | Definitions.hex_f7.hex_bb.Def_RPLib_FX_EtCupA_060
-- name    : RPLib_FX_EtCupA_060
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T09:00:04.238419+00:00
-- url     : https://prove2.me/theorems/f7bbe720-3154-5967-853f-72f84f8d077e
-- title:
--   The relative cup pairing of an open curve over a base, library file 060
-- statement:
--   File 060 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MHk`: S4-EtCup-A, STALK (K3, part 2): **`keyIso_bcP`**, base change of `keyIso` in the form needed by `relLeray_sqT`,
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_f3.hex_9d.Def_RPLib_FX_EtCupA_042
import Definitions.hex_69.hex_28.Def_RPLib_FX_EtCupA_059

/-!
# The relative cup pairing of an open curve over a base, library file 060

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

* `S4.Def_RP_EtCupA_MHk`: S4-EtCup-A, STALK (K3, part 2): **`keyIso_bcP`**, base change of `keyIso` in the form needed by `relLeray_sqT`,
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MHk =====
section

/-!
# S4-EtCup-A, STALK (K3, part 2): **`keyIso_bcP`**, base change of `keyIso` in the form needed by `relLeray_sqT`,
and **`relLerayIso_heq`**: `relLerayIso` unfolded, with `keyP`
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
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

section Iso

end Iso

section Geo

variable {S S' X0 X0' Y Y' : Scheme.{0}} {f0 : X0 ⟶ S} {f0' : X0' ⟶ S'} {g : Y ⟶ S} {g' : Y' ⟶ S'}
  {c0 : Cpt f0} {c0' : Cpt f0'} {d : Cpt g} {d' : Cpt g'} {h : S' ⟶ S} (q1 : CptSq c0' c0 h) (q2 : CptSq d' d h)
  {Λ : Type} [CommRing Λ]

variable {K K' : Type} [Field K] [Field K'] (gZ : d.Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gZ] (gZ' : d'.Z ⟶ Spec (CommRingCat.of K')) [LocallyOfFiniteType gZ']
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (hP' : ∀ x : d'.Z, IsClosed ({x} : Set d'.Z) → x ∉ Set.range d'.j → PBCGood Λ (prZ c0' d') (geomPtAt x))
    (F : EtSh Λ (pullback f0 g)) {F' : EtSh Λ (pullback f0' g')} (ψ : (pull (q1.prod q2).gX Λ).obj F ⟶ F')

/-- **`keyIso_bc` in `bcF` form.** -/
theorem keyIso_bcP (n : ℕ) :
    (pull q2.gP Λ).map (keyP c0 d gZ hP n F).hom ≫
        extT q2 (((c0.baseChange g).Rshriek Λ n).obj F) (midBc q1 q2 F ψ n) =
      bcF (push (prodPr c0 d) Λ) (push (prodPr c0' d') Λ) (pull (q1.prod q2).gP Λ) (pull q2.gP Λ)
        (bcCell Λ (q1.prod q2).gP q2.gP (prodPr c0 d) (prodPr c0' d') (prodPr_sq q1 q2)) n (extT (q1.prod q2) F ψ) ≫
        (keyP c0' d' gZ' hP' n F').hom :=
  fin_heq (congrArg (pull q2.gP Λ).obj (keyP_src c0 d n F)) rfl rfl rfl _ _ _ _ _ _ _ _
    (mapHom_heq (pull q2.gP Λ) (keyP_src c0 d n F) rfl _ _ (keyP_heq c0 d gZ hP n F)) HEq.rfl
    (sqKP_tail q1 q2 n F ψ).symm
    (isoHom_heq (keyP_src c0' d' n F') rfl _ _ (keyP_heq c0' d' gZ' hP' n F'))
    ((keyIso_bc_psi q1 q2 gZ gZ' hP hP' n F ψ ((q2.extS Λ).app (((c0.baseChange g).Rshriek Λ n).obj F))
      (q2.extS_hom_app _)).trans (Category.assoc _ _ _).symm)

end Geo

end RamanujanPetersson.EtCupA

end

end


