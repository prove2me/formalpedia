-- Prove2me | Definitions.hex_3f.hex_71.Def_WeilConjectures_TraceFormula_AdditivityLongProjHeavy
-- name    : WeilConjectures_TraceFormula_AdditivityLongProjHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:28:29.35307+00:00
-- url     : https://prove2.me/theorems/3f7144c6-7394-546f-8c76-772308cb6286
-- title:
--   Compact-support comparison for locally projective morphisms, unconditionally
-- statement:
--   `HcCompactIso_locallyProjective'` is the isomorphism of `HcCompactIso_locallyProjective` with the hypothesis `ProjStalkHyp` discharged by `projStalkHyp`: for $K$ perfect, $p:X'\to X$ locally projective over $K$, $L$ locally closed with $p_W$ an isomorphism and $G'$ killed by $n>0$, $H^q(X',\mathrm{ext}_0G')\cong$ `L.Hc q` $(p_{W*}G')$ for every $q\in\mathbb Z$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$ are the cohomology of the geometric fibre). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_07.hex_5d.Def_WeilConjectures_TraceFormula_AdditivityCompactLocalHeavy2
import Definitions.hex_12.hex_59.Def_WeilConjectures_TraceFormula_AdditivityProjStalkHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compact-support comparison for locally projective morphisms, unconditionally -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- The compact-support comparison for locally projective morphisms, with `ProjStalkHyp` supplied. -/
def HcCompactIso_locallyProjective' (K : Type) [Field K] [PerfectField K]
    {X X' : Scheme.{0}} (p : X' ⟶ X) (hp : LocallyProjective K p) (L : LocClosed X)
    [IsIso (bcW L p)] (G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))) {n : ℕ}
    (hn : 0 < n) (hG : n • 𝟙 G' = 0) (q : ℤ) :
    HH X' q (single (extZeroPull' p L G')) ≅
      L.Hc q (single ((smallEtalePushforward (bcW L p)).obj G')) :=
  HcCompactIso_locallyProjective projStalkHyp K p hp L G' hn hG q

end WeilConjectures.TraceFormula.Additivity


