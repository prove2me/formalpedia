-- Prove2me | Definitions.hex_2c.hex_13.Def_RPLib_FX_EtCupA_025
-- name    : RPLib_FX_EtCupA_025
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:36:16.495541+00:00
-- url     : https://prove2.me/theorems/2c13343c-d98f-59d4-9783-4fd331143fc1
-- title:
--   The relative cup pairing of an open curve over a base, library file 025
-- statement:
--   File 025 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MC`: S4-EtCup-A, STALK (K3, sheaf instance): restriction of `c.ext G` to the open part
--   * `S4.Def_RP_EtCupA_DResA`: S4-EtCup-A, STALK (D, part A): normal forms for the base change of `diagRes`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_48.hex_6b.Def_RPLib_FX_EtCupA_013
import Definitions.hex_9a.hex_a5.Def_RPLib_FX_EtCupA_022

/-!
# The relative cup pairing of an open curve over a base, library file 025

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

* `S4.Def_RP_EtCupA_MC`: S4-EtCup-A, STALK (K3, sheaf instance): restriction of `c.ext G` to the open part
* `S4.Def_RP_EtCupA_DResA`: S4-EtCup-A, STALK (D, part A): normal forms for the base change of `diagRes`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MC =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): restriction of `c.ext G` to the open part

* `tauE c e he G : e^*(c.ext G) ⟶ j^* j_! G` for `e = c.j ≫ c.i`, natural (`tauE_nat`);
* `tauE_inj`: a map from an object in the image of `c.ext` into `c.ext G` is determined by its restriction;
* **`extS_tau`**: `extS` restricts to the identity constraint.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2T

section FunctorLevel

end FunctorLevel

variable {Λ : Type} [CommRing Λ]

section Tau

end Tau

section Sq

variable {X' B' X B : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB)

/-- Coherence: the composite pull square `(gX, gP; j ≫ i)` is the paste of the `i`- and `j`-squares. -/
theorem sqQ_pasteE {X X' Z Z' P P' : Scheme.{0}} (j : X ⟶ Z) (i : Z ⟶ P) (j' : X' ⟶ Z') (i' : Z' ⟶ P')
    (gX : X' ⟶ X) (gZ : Z' ⟶ Z) (gP : P' ⟶ P) (wj : gX ≫ j = j' ≫ gZ) (wi : i' ≫ gP = gZ ≫ i)
    (e : X ⟶ P) (he : e = j ≫ i) (e' : X' ⟶ P') (he' : e' = j' ≫ i') (w : e' ≫ gP = gX ≫ e) (Q : EtSh Λ P) :
    (Mate.sqQ (Λ := Λ) gX gP e e' w).hom.app Q ≫ (pull gX Λ).map ((pullCompIso' Λ j i e he).hom.app Q) ≫
        (Mate.sqQ (Λ := Λ) j' j gZ gX wj).hom.app ((pull i Λ).obj Q) =
      (pullCompIso' Λ j' i' e' he').hom.app ((pull gP Λ).obj Q) ≫
        (pull j' Λ).map ((Mate.sqQ (Λ := Λ) gZ gP i i' wi).hom.app Q) := by
  have hs1 : e' ≫ gP = (gX ≫ j) ≫ i := by rw [w, he, Category.assoc]
  have hs2 : e' ≫ gP = j' ≫ i' ≫ gP := by rw [he', Category.assoc]
  have a1 := pullCompIso'_assoc (Λ := Λ) gX j i (gX ≫ j) e (e' ≫ gP) w he hs1 rfl Q
  have a2 := pullCompIso'_assoc (Λ := Λ) j' i' gP e' (i' ≫ gP) (e' ≫ gP) hs2 rfl rfl he' Q
  have a3 := pullCompIso'_assoc (Λ := Λ) j' gZ i (gX ≫ j) (i' ≫ gP) (e' ≫ gP) hs2 wi hs1 wj Q
  exact paste_alg ((pullCompIso' Λ e' gP (e' ≫ gP) rfl).app Q) ((pullCompIso' Λ gX e (e' ≫ gP) w).app Q) _
    ((pullCompIso' Λ gX j (gX ≫ j) rfl).app ((pull i Λ).obj Q))
    ((pullCompIso' Λ j' gZ (gX ≫ j) wj).app ((pull i Λ).obj Q)) _ a1 _
    ((pullCompIso' Λ j' (i' ≫ gP) (e' ≫ gP) hs2).app Q)
    ((pull j' Λ).mapIso ((pullCompIso' Λ i' gP (i' ≫ gP) rfl).app Q)) a2 _ a3
    _ (sqQ_hom_app_pc' gX gP e e' w Q) _ (sqQ_hom_app_pc' j' j gZ gX wj ((pull i Λ).obj Q)) _
    ((congrArg (fun t => (pull j' Λ).map t) (sqQ_hom_app_pc' gZ gP i i' wi Q)).trans (Functor.map_comp _ _ _))

section Kap

end Kap

/-- **`extS` restricts to the identity constraint.** -/
theorem extS_tau (e : X ⟶ c.P) (he : e = c.j ≫ c.i) (e' : X' ⟶ c'.P) (he' : e' = c'.j ≫ c'.i)
    (w : e' ≫ q.gP = q.gX ≫ e) (G : EtSh Λ X)
    (x : (pull q.gP Λ).obj ((push c.i Λ).obj ((lsh c.j Λ).obj G)) ⟶
      (push c'.i Λ).obj ((lsh c'.j Λ).obj ((pull q.gX Λ).obj G)))
    (hx : x = (pullPushSq q.pbi ((lsh c.j Λ).obj G)).hom ≫ (push c'.i Λ).map (pullLshSq q.pbj G).hom) :
    (pull e' Λ).map x ≫ tauE c'.j c'.i e' he' ((pull q.gX Λ).obj G) =
      (Mate.sqQ (Λ := Λ) q.gX q.gP e e' w).hom.app ((push c.i Λ).obj ((lsh c.j Λ).obj G)) ≫
        (pull q.gX Λ).map (tauE c.j c.i e he G) ≫ kapE c.j c'.j q.gX q.gZ q.pbj.w G (pullLshSq q.pbj G) := by
  exact extTau_gen (pullAdj c.i Λ).counit (pullAdj c'.i Λ).counit (pullCompIso' Λ c.j c.i e he)
    (pullCompIso' Λ c'.j c'.i e' he') (bcCell Λ q.gZ q.gP c.i c'.i q.pbi.w.symm)
    (Mate.sqQ (Λ := Λ) q.gZ q.gP c.i c'.i q.pbi.w.symm) (Mate.sqQ (Λ := Λ) c'.j c.j q.gZ q.gX q.pbj.w)
    (Mate.sqQ (Λ := Λ) q.gX q.gP e e' w) G (pullLshSq q.pbj G) _
    (hx.trans (by rw [pullPushSq_hom_eq]))
    (bcCell_counit Λ q.gZ q.gP c.i c'.i q.pbi.w.symm ((lsh c.j Λ).obj G))
    (sqQ_pasteE c.j c.i c'.j c'.i q.gX q.gZ q.gP q.pbj.w q.pbi.w.symm e he e' he' w
      ((push c.i Λ).obj ((lsh c.j Λ).obj G))) _ (kapE_def c.j c'.j q.gX q.gZ q.pbj.w G (pullLshSq q.pbj G))
    _ (tauE_def c.j c.i e he G) _ (tauE_def c'.j c'.i e' he' ((pull q.gX Λ).obj G))

end Sq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DResA =====
section

/-!
# S4-EtCup-A, STALK (D, part A): normal forms for the base change of `diagRes`

* `diagRes_eq` (rfl): `diagRes c q E = R^q(diagP) ≫ R^q(extPA.hom) ≫ ambCore.hom`, with `R^q` carrying the
  instance terms of statements (the body of `diagRes` carries abstracted `_proof_` instances; comparing the two
  costs the kernel a deep unfolding, paid once here);
* `rshriek_map'` (rfl): `R^n c_!` on morphisms;
* `dAlgL`, `dAlgR`: the algebra of the two sides of D on variables.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

section Gen

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- `diagRes` with its `R^q` written with the statement-level instances and `ambIso` split (rfl). -/
theorem diagRes_eq (q : ℕ) (E : EtSh Λ (pullback f f)) :
    diagRes Λ c q E =
      CategoryStruct.comp
        (X := ((push (c.prod c).fbar Λ).rightDerived q).obj ((push (c.prod c).i Λ).obj ((lsh (c.prod c).j Λ).obj E)))
        (((push (c.prod c).fbar Λ).rightDerived q).map (diagP Λ c E))
        (((push (c.prod c).fbar Λ).rightDerived q).map
          (c.extPushAlongIso (dP c) (c.prod c).fbar (dP_fbar c) ((pull (dg f) Λ).obj E)).hom ≫
          (ambCore Λ (dP c) (c.prod c).fbar c.fbar (dP_fbar c) q ((c.ext Λ).obj ((pull (dg f) Λ).obj E))).hom) :=
  rfl

end Gen

end RamanujanPetersson.EtCupA

end

end


