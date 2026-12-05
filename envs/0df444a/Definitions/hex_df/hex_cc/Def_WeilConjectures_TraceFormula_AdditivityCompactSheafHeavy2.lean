-- Prove2me | Definitions.hex_df.hex_cc.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy2
-- name    : WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:02:17.998157+00:00
-- url     : https://prove2.me/theorems/dfccd077-d0c9-5ad9-a6ff-6d1d9b00ca2a
-- title:
--   Higher direct images of an extension by zero factor through the closed subscheme
-- statement:
--   With the notation of `AdditivityCompactSheaf`, `higherDirectImageShriekIso` gives $R^qp_*(\mathrm{extZeroPull'}\,G')\cong i_{Z*}(\mathrm{Fq}\;q\;G')$, from $p\circ i_Z'=i_Z\circ p_Z$ and the exactness of pushforward along a closed immersion.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.6 (tag 0733), p. 23 (if $R^qf_*F=0$ for $q>0$ then $H^p(C,F)=H^p(D,f_*F)$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4e.hex_34.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLerayHeavy
import Definitions.hex_8e.hex_47.Def_WeilConjectures_TraceFormula_AdditivityCompactSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images of an extension by zero factor through the closed subscheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

section Setup

variable {X X' : Scheme.{0}} (p : X' ⟶ X) (L : LocClosed X)

/-- `R^q p_*` of the extension by zero of `G'` is the pushforward along `i_Z` of `Fq q G'`. -/
def higherDirectImageShriekIso (q : ℕ) (G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))) :
    (higherDirectImage p q).obj (extZeroPull' p L G') ≅
      (smallEtalePushforward L.iZ).obj (Fq p L q G') :=
  Finiteness.higherDirectImagePushforwardIso (iZ' p L) p (EZ p L G') q ≪≫
    eqToIso (by rw [iZ'_comp]) ≪≫
    Finiteness.higherDirectImageCompIso (bcZ L p) L.iZ (EZ p L G') q

end Setup

end WeilConjectures.TraceFormula.Additivity


