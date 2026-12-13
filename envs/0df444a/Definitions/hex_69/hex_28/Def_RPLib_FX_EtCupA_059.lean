-- Prove2me | Definitions.hex_69.hex_28.Def_RPLib_FX_EtCupA_059
-- name    : RPLib_FX_EtCupA_059
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:57:56.798687+00:00
-- url     : https://prove2.me/theorems/69284b2e-0e56-5c02-80a8-3ad31c5f13eb
-- title:
--   The relative cup pairing of an open curve over a base, library file 059
-- statement:
--   File 059 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MN`: S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso` with a coefficient map
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_4f.hex_0e.Def_RPLib_FX_EtCupA_055
import Definitions.hex_8f.hex_de.Def_RPLib_FX_EtCupA_056

/-!
# The relative cup pairing of an open curve over a base, library file 059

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

* `S4.Def_RP_EtCupA_MN`: S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso` with a coefficient map
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MN =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso` with a coefficient map

* **`keyIso_bc_psi`**: base change of `keyIso` followed by a map `ψ` of the coefficients.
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

section Bc

variable {S S' X0 X0' Y Y' : Scheme.{0}} {f0 : X0 ⟶ S} {f0' : X0' ⟶ S'} {g : Y ⟶ S} {g' : Y' ⟶ S'}
  {c0 : Cpt f0} {c0' : Cpt f0'} {d : Cpt g} {d' : Cpt g'} {h : S' ⟶ S} (q1 : CptSq c0' c0 h) (q2 : CptSq d' d h)
  {Λ : Type} [CommRing Λ]

/-- **Base change of `keyIso` with a coefficient map.** -/
theorem keyIso_bc_psi {K K' : Type} [Field K] [Field K'] (gZ : d.Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gZ] (gZ' : d'.Z ⟶ Spec (CommRingCat.of K')) [LocallyOfFiniteType gZ']
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (hP' : ∀ x : d'.Z, IsClosed ({x} : Set d'.Z) → x ∉ Set.range d'.j → PBCGood Λ (prZ c0' d') (geomPtAt x))
    (n : ℕ) (F : EtSh Λ (pullback f0 g)) {F' : EtSh Λ (pullback f0' g')} (ψ : (pull (sqKP q1 q2).gX Λ).obj F ⟶ F')
    (x : (pull q2.gP Λ).obj ((push d.i Λ).obj ((lsh d.j Λ).obj (((c0.baseChange g).Rshriek Λ n).obj F))) ≅
      (push d'.i Λ).obj ((lsh d'.j Λ).obj ((pull q2.gX Λ).obj (((c0.baseChange g).Rshriek Λ n).obj F))))
    (hx : x.hom = (pullPushSq q2.pbi ((lsh d.j Λ).obj (((c0.baseChange g).Rshriek Λ n).obj F))).hom ≫
      (push d'.i Λ).map (pullLshSq q2.pbj (((c0.baseChange g).Rshriek Λ n).obj F)).hom) :
    (pull q2.gP Λ).map (keyIso c0 d gZ hP n F).hom ≫ x.hom ≫ (push d'.i Λ).map ((lsh d'.j Λ).map
        (((q1.bc q2.gX q2.hX).bcS Λ n).app F ≫
          ((c0'.baseChange g').Rshriek Λ n).map ((pullCongr Λ (sqKP_hk q1 q2)).hom.app F ≫ ψ))) =
      ((sqKP q1 q2).bcS Λ n).app F ≫ ((cptP c0' d').Rshriek Λ n).map ψ ≫ (keyIso c0' d' gZ' hP' n F').hom :=
  keyPsi_alg (push d'.i Λ) (lsh d'.j Λ) ((pull q2.gP Λ).map (keyIso c0 d gZ hP n F).hom) x.hom
    (((q1.bc q2.gX q2.hX).bcS Λ n).app F ≫
      ((c0'.baseChange g').Rshriek Λ n).map ((pullCongr Λ (sqKP_hk q1 q2)).hom.app F))
    (((c0'.baseChange g').Rshriek Λ n).map ψ) _
    ((congrArg (fun t => _ ≫ t) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _).symm) _
    (keyIso c0' d' gZ' hP' n ((pull (sqKP q1 q2).gX Λ).obj F)).hom _ _
    (keyIso_bc q1 q2 gZ gZ' hP hP' n F x hx) (keyIso_nat c0' d' gZ' hP' n ψ)

end Bc

end RamanujanPetersson.EtCupA

end

end


