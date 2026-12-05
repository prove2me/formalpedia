-- Prove2me | Definitions.hex_36.hex_77.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy2
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:50:46.555741+00:00
-- url     : https://prove2.me/theorems/36771e37-34f3-5de7-9e20-b3434644a3da
-- title:
--   Matrix entries of $(f\circ a)_!\to f_*a_!$
-- statement:
--   For an open immersion $a:V\to C$, $f$ finite with $f\circ a$ étale and a geometric point $s$ of $X$, `shriekCompFiniteMatrixEntry a f s G w t` is the entry from the stalk of $G$ at a fibre point $w$ of $f\circ a$ to the stalk of $a_!G$ at a fibre point $t$ of $f$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c5.hex_71.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy
import Definitions.hex_d3.hex_cf.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Matrix entries of $(f\circ a)_!\to f_*a_!$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)
  (G : SmallEtaleAbelianSheaf V)


/-- An entry of the stalk matrix of `(a ≫ f)_! ⟶ f_* a_!`. -/
def shriekCompFiniteMatrixEntry (w : FibPt (a ≫ f) s) (t : FibPt f s) :
    (Scheme.pointSmallEtale w.val).sheafFiber.obj G ⟶
      (Scheme.pointSmallEtale t.val).sheafFiber.obj ((shriek a).obj G) :=
  shriekStalkGenerator (a ≫ f) s w G ≫
    (Scheme.pointSmallEtale s).sheafFiber.map ((shriekCompFiniteMap a f).app G) ≫
    stalkMap f s ((shriek a).obj G) t

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)]

end WeilConjectures.Etale.TraceFlat


