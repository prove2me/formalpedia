-- Prove2me | Definitions.hex_07.hex_5d.Def_WeilConjectures_TraceFormula_AdditivityCompactLocalHeavy2
-- name    : WeilConjectures_TraceFormula_AdditivityCompactLocalHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:48.497253+00:00
-- url     : https://prove2.me/theorems/075da7ec-721f-51a0-aa80-184e03921004
-- title:
--   Compact-support comparison for locally projective morphisms
-- statement:
--   Under `ProjStalkHyp`, for $K$ perfect, $p:X'\to X$ locally projective over $K$, $L$ a locally closed $W\subset X$ with $p_W$ an isomorphism, and $G'$ a torsion sheaf on $p^{-1}(W)$ killed by $n>0$: `HcCompactIso_locallyProjective` is the isomorphism $H^q(X',\mathrm{ext}_0G')\cong$ `L.Hc q` $(p_{W*}G')$ for all $q\in\mathbb Z$, obtained from `HcCompactIso` and the fibre vanishing of `AdditivityCompactLocalHeavy1`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$ are the cohomology of the geometric fibre). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ce.hex_b6.Def_WeilConjectures_TraceFormula_AdditivityCompactDerivedHeavy
import Definitions.hex_0c.hex_37.Def_WeilConjectures_TraceFormula_AdditivityCompactLocalHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compact-support comparison for locally projective morphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- For locally projective `p` and torsion `G'`, the hypercohomology of the extension by zero of `G'` on `X'` agrees with `L.Hc q` of its pushforward. -/
def HcCompactIso_locallyProjective (hP : ProjStalkHyp) (K : Type) [Field K] [PerfectField K]
    {X X' : Scheme.{0}} (p : X' ⟶ X) (hp : LocallyProjective K p) (L : LocClosed X)
    [IsIso (bcW L p)] (G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))) {n : ℕ}
    (hn : 0 < n) (hG : n • 𝟙 G' = 0) (q : ℤ) :
    HH X' q (single (extZeroPull' p L G')) ≅
      L.Hc q (single ((smallEtalePushforward (bcW L p)).obj G')) :=
  HcCompactIso (shriekFibreVanish_of_locallyProjective hP K p hp L G' hn hG) q

end WeilConjectures.TraceFormula.Additivity


