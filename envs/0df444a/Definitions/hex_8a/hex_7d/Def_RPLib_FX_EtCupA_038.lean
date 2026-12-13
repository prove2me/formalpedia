-- Prove2me | Definitions.hex_8a.hex_7d.Def_RPLib_FX_EtCupA_038
-- name    : RPLib_FX_EtCupA_038
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:42:23.769269+00:00
-- url     : https://prove2.me/theorems/8a7d06f5-18cf-5273-bc3a-6f4dae6ff18d
-- title:
--   The relative cup pairing of an open curve over a base, library file 038
-- statement:
--   File 038 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_DResL`: S4-EtCup-A, STALK (D, part L): the left side of the base change of `diagRes`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_4f.hex_0e.Def_RPLib_FX_EtCupA_008
import Definitions.hex_09.hex_1f.Def_RPLib_FX_EtCupA_014
import Definitions.hex_9c.hex_ed.Def_RPLib_FX_EtCupA_020
import Definitions.hex_2c.hex_13.Def_RPLib_FX_EtCupA_025

/-!
# The relative cup pairing of an open curve over a base, library file 038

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

* `S4.Def_RP_EtCupA_DResL`: S4-EtCup-A, STALK (D, part L): the left side of the base change of `diagRes`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_DResL =====
section

/-!
# S4-EtCup-A, STALK (D, part L): the left side of the base change of `diagRes`

**`diagRes_bc_L`**: `gB^*(diagRes c n E) ≫ q.bcS n (Δ^*E) ≫ R^n c'_!(diagPull)` equals
`bcMorSq ≫ R^n cc'.fbar_*(diagC-left side) ≫ ambCore'` (`ambCore_bc`, `ambCore_natural`, `bcMorSq_natural`;
heavy morphisms are generalized to variables and `dAlgL` does the algebra).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

variable {Λ : Type} [CommRing Λ] {X B X' B' : Scheme.{0}} {f : X ⟶ B} {f' : X' ⟶ B'} {c : Cpt f}
  {c' : Cpt f'} {gB : B' ⟶ B} (q : CptSq c' c gB)

variable (Λ) in
/-- **D, left side**: `gB^*(diagRes c) ≫ q.bcS ≫ R^n c'_!(diagPull)` in `bcMorSq ≫ R^n(·) ≫ ambCore` form. -/
theorem diagRes_bc_L (n : ℕ) (E : EtSh Λ (pullback f f)) :
    (pull gB Λ).map (diagRes Λ c n E) ≫ (q.bcS Λ n).app ((pull (dg f) Λ).obj E) ≫
      (c'.Rshriek Λ n).map (diagPull Λ q.gX (q.prod q).gX (hdg q) E) =
    bcMorSq Λ (q.prod q).gP gB (c.prod c).fbar (c'.prod c').fbar (q.prod q).hf n (((c.prod c).ext Λ).obj E) ≫
      ((push (c'.prod c').fbar Λ).rightDerived n).map
        ((pull (q.prod q).gP Λ).map (diagP Λ c E ≫
          (c.extPushAlongIso (dP c) (c.prod c).fbar (dP_fbar c) ((pull (dg f) Λ).obj E)).hom) ≫
        (bcCell Λ q.gP (q.prod q).gP (dP c) (dP c') (wdP q)).app ((c.ext Λ).obj ((pull (dg f) Λ).obj E)) ≫
        (push (dP c') Λ).map ((q.extS Λ).hom.app ((pull (dg f) Λ).obj E) ≫
          (c'.ext Λ).map (diagPull Λ q.gX (q.prod q).gX (hdg q) E))) ≫
      (ambCore Λ (dP c') (c'.prod c').fbar c'.fbar (dP_fbar c') n
        ((c'.ext Λ).obj ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E)))).hom := by
  have h1 := ambCore_bc (Λ := Λ) (dP c) (c.prod c).fbar c.fbar (dP_fbar c) (dP c') (c'.prod c').fbar
    c'.fbar (dP_fbar c') q.gP (q.prod q).gP gB (wdP q) (q.prod q).hf q.hf n
    ((c.ext Λ).obj ((pull (dg f) Λ).obj E))
  have h2 := ambCore_natural (Λ := Λ) (dP c') (c'.prod c').fbar c'.fbar (dP_fbar c') n
    (Y := (pull q.gP Λ).obj ((c.ext Λ).obj ((pull (dg f) Λ).obj E)))
    (Y' := (c'.ext Λ).obj ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E)))
    ((q.extS Λ).hom.app ((pull (dg f) Λ).obj E) ≫
      (c'.ext Λ).map (diagPull Λ q.gX (q.prod q).gX (hdg q) E))
  have h3 := bcMorSq_natural Λ (q.prod q).gP gB (c.prod c).fbar (c'.prod c').fbar (q.prod q).hf n
    (G := ((c.prod c).ext Λ).obj E)
    (G' := (push (dP c) Λ).obj ((c.ext Λ).obj ((pull (dg f) Λ).obj E)))
    (diagP Λ c E ≫ (c.extPushAlongIso (dP c) (c.prod c).fbar (dP_fbar c) ((pull (dg f) Λ).obj E)).hom)
  rw [diagRes_eq, CptSq.bcS_app, rshriek_map']
  simp only [Functor.map_comp, Category.assoc] at h1 h2 h3
  generalize diagP Λ c E = l1,
    (c.extPushAlongIso (dP c) (c.prod c).fbar (dP_fbar c) ((pull (dg f) Λ).obj E)).hom = l2,
    (ambCore Λ (dP c) (c.prod c).fbar c.fbar (dP_fbar c) n ((c.ext Λ).obj ((pull (dg f) Λ).obj E))).hom = l3,
    bcMorSq Λ q.gP gB c.fbar c'.fbar q.hf n ((c.ext Λ).obj ((pull (dg f) Λ).obj E)) = l4,
    (q.extS Λ).hom.app ((pull (dg f) Λ).obj E) = l5,
    (c'.ext Λ).map (diagPull Λ q.gX (q.prod q).gX (hdg q) E) = l6,
    bcMorSq Λ (q.prod q).gP gB (c.prod c).fbar (c'.prod c').fbar (q.prod q).hf n
      ((push (dP c) Λ).obj ((c.ext Λ).obj ((pull (dg f) Λ).obj E))) = l7,
    (bcCell Λ q.gP (q.prod q).gP (dP c) (dP c') (wdP q)).app ((c.ext Λ).obj ((pull (dg f) Λ).obj E)) = l8,
    (ambCore Λ (dP c') (c'.prod c').fbar c'.fbar (dP_fbar c') n
      ((pull q.gP Λ).obj ((c.ext Λ).obj ((pull (dg f) Λ).obj E)))).hom = l9,
    (ambCore Λ (dP c') (c'.prod c').fbar c'.fbar (dP_fbar c') n
      ((c'.ext Λ).obj ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E)))).hom = l10,
    bcMorSq Λ (q.prod q).gP gB (c.prod c).fbar (c'.prod c').fbar (q.prod q).hf n
      (((c.prod c).ext Λ).obj E) = l11 at h1 h2 h3 ⊢
  exact dAlgL (pull gB Λ) _ (pull (q.prod q).gP Λ) (push (dP c') Λ) h1 h2 h3

end RamanujanPetersson.EtCupA

end

end


