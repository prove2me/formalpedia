-- Prove2me | Definitions.hex_4f.hex_0e.Def_RPLib_FX_EtCupA_055
-- name    : RPLib_FX_EtCupA_055
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:54:19.272585+00:00
-- url     : https://prove2.me/theorems/4f0e645f-c8c9-5e37-86d4-15a211caef22
-- title:
--   The relative cup pairing of an open curve over a base, library file 055
-- statement:
--   File 055 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MF`: S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_75.hex_47.Def_RPLib_FX_EtCupA_050
import Definitions.hex_c1.hex_a7.Def_RPLib_FX_EtCupA_052

/-!
# The relative cup pairing of an open curve over a base, library file 055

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

* `S4.Def_RP_EtCupA_MF`: S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MF =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso`

* `sqKP q1 q2 : CptSq (cptP c0' d') (cptP c0 d) q2.gP` for `q1 : CptSq c0' c0 h`, `q2 : CptSq d' d h`;
* **`keyIso_bc`**: `keyIso` commutes with base change.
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

variable {S S' X0 X0' Y Y' : Scheme.{0}} {f0 : X0 ⟶ S} {f0' : X0' ⟶ S'} {g : Y ⟶ S} {g' : Y' ⟶ S'}
  {c0 : Cpt f0} {c0' : Cpt f0'} {d : Cpt g} {d' : Cpt g'} {h : S' ⟶ S}

section Geo

end Geo

variable (q1 : CptSq c0' c0 h) (q2 : CptSq d' d h)

variable {Λ : Type} [CommRing Λ]

/-- **`keyIso` commutes with base change.** -/
theorem keyIso_bc {K K' : Type} [Field K] [Field K'] (gZ : d.Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gZ] (gZ' : d'.Z ⟶ Spec (CommRingCat.of K')) [LocallyOfFiniteType gZ']
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (hP' : ∀ x : d'.Z, IsClosed ({x} : Set d'.Z) → x ∉ Set.range d'.j → PBCGood Λ (prZ c0' d') (geomPtAt x))
    (n : ℕ) (F : EtSh Λ (pullback f0 g))
    (x : (pull q2.gP Λ).obj ((push d.i Λ).obj ((lsh d.j Λ).obj (((c0.baseChange g).Rshriek Λ n).obj F))) ≅
      (push d'.i Λ).obj ((lsh d'.j Λ).obj ((pull q2.gX Λ).obj (((c0.baseChange g).Rshriek Λ n).obj F))))
    (hx : x.hom = (pullPushSq q2.pbi ((lsh d.j Λ).obj (((c0.baseChange g).Rshriek Λ n).obj F))).hom ≫
      (push d'.i Λ).map (pullLshSq q2.pbj (((c0.baseChange g).Rshriek Λ n).obj F)).hom) :
    (pull q2.gP Λ).map (keyIso c0 d gZ hP n F).hom ≫ x.hom ≫ (push d'.i Λ).map ((lsh d'.j Λ).map
        (((q1.bc q2.gX q2.hX).bcS Λ n).app F ≫
          ((c0'.baseChange g').Rshriek Λ n).map ((pullCongr Λ (sqKP_hk q1 q2)).hom.app F))) =
      ((sqKP q1 q2).bcS Λ n).app F ≫ (keyIso c0' d' gZ' hP' n ((pull (sqKP q1 q2).gX Λ).obj F)).hom :=
  key_bc_gen q2 (sqKP q1 q2) (q1.bc q2.gX q2.hX) (sqK c0 d) (sqK c0' d') (sqK_gX c0 d) (sqK_gX c0' d')
    (sqKP_hk q1 q2) (sqKP_hB q2) (sqKP_hZ q1 q2) (sqKP_hP q1 q2) rfl rfl n F (keyIso c0 d gZ hP n F)
    (keyIso c0' d' gZ' hP' n ((pull (sqKP q1 q2).gX Λ).obj F)) (keyIso_chi c0 d gZ hP n F)
    (keyIso_chi c0' d' gZ' hP' n ((pull (sqKP q1 q2).gX Λ).obj F)) x hx

end RamanujanPetersson.EtCupA

end

end


