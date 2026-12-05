-- Prove2me | Definitions.hex_d4.hex_f2.Def_WeilConjectures_CurveTrace_Nonreduced_Q2CompactPullback
-- name    : WeilConjectures_CurveTrace_Nonreduced_Q2CompactPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:42.274785+00:00
-- url     : https://prove2.me/theorems/d4f2d2f0-ce85-5a56-8896-17979795d397
-- title:
--   Pullback of $H^2_c(\,\cdot\,,\mu_n)$ along a cartesian square
-- statement:
--   For a cartesian square $(u,v,j,b)$ with $j$, $v$ open immersions, `q2CompactPullback` is $H^2(P,j_!\mu_n)\to H^2(P',b^*j_!\mu_n)\cong H^2(P',v_!u^*\mu_n)\to H^2(P',v_!\mu_n)$.\n\nFor an open immersion $j:X\to P$, `compactH j r` is the functor $F\mapsto H^r(P,j_!F)$; `HcTwo j n` is $H^2(P,j_!\mu_n)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3–1.1.4, pp. 306–307. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction
import Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of $H^2_c(\,\cdot\,,\mu_n)$ along a cartesian square -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.CurveTrace.Nonreduced

/-- Pullback `H²(P, j_! μ_n) →+ H²(P', v_! μ_n)` along a cartesian square, through the base change isomorphism of `j_!` and `u^* μ_n ⟶ μ_n`. -/
def q2CompactPullback {X P X' P' : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (b : P' ⟶ P) (u : X' ⟶ X) (v : X' ⟶ P') [IsOpenImmersion v]
    (h : IsPullback u v j b) (n : ℕ) : HcTwo j n →+ HcTwo v n :=
  (Sheaf.H.map ((shriek v).map (muRestriction u n)) 2).comp
    ((Sheaf.H.map ((shriekCartesianIso j b u v h).hom.app (mu X n)) 2).comp
      (pullbackCoeff b ((adjG b).unit.app ((shriek j).obj (mu X n))) 2))

end WeilConjectures.CurveTrace.Nonreduced


