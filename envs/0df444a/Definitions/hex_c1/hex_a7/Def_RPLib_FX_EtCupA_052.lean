-- Prove2me | Definitions.hex_c1.hex_a7.Def_RPLib_FX_EtCupA_052
-- name    : RPLib_FX_EtCupA_052
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:51:35.448918+00:00
-- url     : https://prove2.me/theorems/c1a7fe2f-0d04-5808-8494-d20deeccea57
-- title:
--   The relative cup pairing of an open curve over a base, library file 052
-- statement:
--   File 052 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MEc`: S4-EtCup-A, STALK (K3, sheaf instance): the characterisation of `keyIso`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_5a.hex_b8.Def_RPLib_FX_EtCupA_041
import Definitions.hex_1d.hex_97.Def_RPLib_FX_EtCupA_043
import Definitions.hex_59.hex_63.Def_RPLib_FX_EtCupA_048

/-!
# The relative cup pairing of an open curve over a base, library file 052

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

* `S4.Def_RP_EtCupA_MEc`: S4-EtCup-A, STALK (K3, sheaf instance): the characterisation of `keyIso`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MEc =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): the characterisation of `keyIso`

* **`keyIso_chi`**: the restriction of `keyIso` along `d.j ≫ d.i` is the base change morphism of `sqK`.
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

section Chi

variable {Λ : Type} [CommRing Λ] {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **`keyIso` restricted along `d.j ≫ d.i` is a base change morphism.** -/
theorem keyIso_chi {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x)) (q : ℕ)
    (F : EtSh Λ (pullback f0 g)) :
    (pull (d.j ≫ d.i) Λ).map (keyIso c0 d gZ hP q F).hom ≫
        tauE d.j d.i (d.j ≫ d.i) rfl (((c0.baseChange g).Rshriek Λ q).obj F) =
      ((sqK c0 d).bcS Λ q).app F ≫
        ((c0.baseChange g).Rshriek Λ q).map ((idE Λ (sqK c0 d).gX (sqK_gX c0 d)).hom.app F) ≫
        (lshPullAdj d.j Λ).unit.app (((c0.baseChange g).Rshriek Λ q).obj F) := by
  have := isIso_counit_midR c0 d gZ hP q F
  have h1 := key_chi (pull d.i Λ) (push d.i Λ) (pullAdj d.i Λ).counit (lshAdj d.j Λ) (lshPullAdj d.j Λ)
    (pullIsoRes d.j Λ) (lshPullAdj_counit_app d.j) (closedKeyIso c0 d q F) (openKeyIso c0 d q F)
  rw [← keyIso_eq' c0 d gZ hP q F, ← Functor.map_comp] at h1
  exact keyFin_alg (pull d.j Λ) (M := midR c0 d q F) (M' := ((cptZ c0 d).Rshriek Λ q).obj F) rfl _ _ _
    (tauE_map d.j d.i (d.j ≫ d.i) rfl (keyIso c0 d gZ hP q F).hom) _ (openKeyIso c0 d q F).hom
    ((lshPullAdj d.j Λ).unit.app (((c0.baseChange g).Rshriek Λ q).obj F)) h1 _
    (heq_of_eq (closedKey_chi c0 d q F)) _ (heq_of_eq (openKey_chi c0 d q F)) (((sqK c0 d).bcS Λ q).app F) _
    (bcS_paste_id (Λ := Λ) (sqKZ c0 d) (sqKY c0 d) (sqK c0 d) rfl rfl rfl rfl (sqKZ_gX c0 d) (sqKY_gX c0 d)
      (sqK_gX c0 d) q F)

end Chi

end RamanujanPetersson.EtCupA

end

end


