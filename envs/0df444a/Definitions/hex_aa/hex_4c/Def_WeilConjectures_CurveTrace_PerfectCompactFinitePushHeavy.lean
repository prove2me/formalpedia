-- Prove2me | Definitions.hex_aa.hex_4c.Def_WeilConjectures_CurveTrace_PerfectCompactFinitePushHeavy
-- name    : WeilConjectures_CurveTrace_PerfectCompactFinitePushHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:08.16869+00:00
-- url     : https://prove2.me/theorems/aa4c7f5d-224f-5360-960d-ffbe09870f57
-- title:
--   Extension by zero commutes with finite pushforward of constant sheaves
-- statement:
--   For a cartesian square $Y=U\times_XC$ with $j:U\to X$ open, $f:C\to X$ finite, $a:Y\to C$ open, and $X$ covered by $U$ and a closed $Z$ disjoint from it: `compactFinitePushIso`: $j_!p_*\underline M\cong f_*a_!\underline M$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.9 (tag 0GJ1): $f_*\circ j'_!=j_!\circ g_*$ for $f$ finite and $j$ an open immersion, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_83.Def_WeilConjectures_CurveTrace_LccCurveCartesian
import Definitions.hex_d9.hex_0c.Def_WeilConjectures_CurveTrace_LccShriekTransportHeavy1
import Definitions.hex_79.hex_eb.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidPushHeavy
import Definitions.hex_e0.hex_90.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero commutes with finite pushforward of constant sheaves -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {Y U C X Z : Scheme.{0}} (p : Y ⟶ U) (a : Y ⟶ C) [IsOpenImmersion a]
  (j : U ⟶ X) [IsOpenImmersion j] (f : C ⟶ X) [IsFinite f]
  (i : Z ⟶ X) [IsEmpty ↥(pullback j i)]
  (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i)
  (h : IsPullback p a j f) (M : Ab.{1})

/-- `j_! p_* M ≅ f_* a_! M` for a finite map extending a finite cover of an open. -/
def compactFinitePushIso :
    (shriek j).obj ((smallEtalePushforward p).obj (const Y M)) ≅
      (smallEtalePushforward f).obj ((shriek a).obj (const Y M)) := by
  let e := h.isoPullback
  let t := pullback.fst j f
  let s := pullback.snd j f
  have hp : e.hom ≫ t = p := h.isoPullback_hom_fst
  have ha : e.hom ≫ s = a := h.isoPullback_hom_snd
  let eP : (smallEtalePushforward p).obj (const Y M) ≅
      (smallEtalePushforward t).obj (const _ M) :=
    (pushforwardEqIso hp.symm).app _ ≪≫ ((smallEtalePushforwardComp e.hom t).app _).symm ≪≫
      (smallEtalePushforward t).mapIso
        (pushforwardIsoPullbackInv e _ ≪≫ constIso e.inv M)
  let eA : (shriek s).obj (const _ M) ≅ (shriek a).obj (const Y M) :=
    (shriek s).mapIso (shriekConstIsoOfIso e.hom M).symm ≪≫
      ((shriekCompIso e.hom s).app _).symm ≪≫ (shriekEqIso ha).app _
  exact (shriek j).mapIso eP ≪≫ shriekPushforwardIso j i hcov f (const _ M) ≪≫
    (smallEtalePushforward f).mapIso eA

end WeilConjectures.CurveTrace


