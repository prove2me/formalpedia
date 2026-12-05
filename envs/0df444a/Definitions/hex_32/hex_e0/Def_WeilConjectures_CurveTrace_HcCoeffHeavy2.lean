-- Prove2me | Definitions.hex_32.hex_e0.Def_WeilConjectures_CurveTrace_HcCoeffHeavy2
-- name    : WeilConjectures_CurveTrace_HcCoeffHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:46.098679+00:00
-- url     : https://prove2.me/theorems/32e0367e-a2df-560a-8e8b-e97c314cedd3
-- title:
--   Schemes finite over a separably closed field have no higher cohomology
-- statement:
--   For $Z$ finite over a separably closed field and every abelian sheaf $G$, $H^{q+1}(Z,G)=0$ (`subsingleton_H_succ_of_isFinite`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.2 (tag 03QU): étale cohomology of $\operatorname{Spec}K$ is Galois cohomology of the absolute Galois group, p. 92. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_65.hex_ee.Def_WeilConjectures_CurveTrace_HcCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Schemes finite over a separably closed field have no higher cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

section FiniteOverField

variable {Z : Scheme.{0}} {k : Type} [Field k] (g : Z ⟶ Spec (CommRingCat.of k)) [IsFinite g]

include g in

theorem subsingleton_H_succ_of_isFinite [IsSepClosed k] (G : SmallEtaleAbelianSheaf Z) (q : ℕ) :
    Subsingleton (G.H (q + 1)) :=
  have : Subsingleton (SmallEtaleCohomology (SK k) ((smallEtalePushforward g).obj G) (q + 1)) :=
    inferInstance
  (HFiniteEquiv g G (q + 1)).symm.toEquiv.subsingleton

end FiniteOverField

section Curve

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

end Curve

end WeilConjectures.CurveTrace


