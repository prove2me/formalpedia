-- Prove2me | Definitions.hex_22.hex_50.Def_WeilConjectures_CurveTrace_PerfectFinitePointDerivedHeavy
-- name    : WeilConjectures_CurveTrace_PerfectFinitePointDerivedHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:38:54.455589+00:00
-- url     : https://prove2.me/theorems/22501b43-7a75-5bf9-8467-12c6cf1ac58e
-- title:
--   Sheaves on a scheme finite over a separably closed field are acyclic
-- statement:
--   For $g:Z\to\operatorname{Spec}K$ finite with $K$ separably closed, every abelian sheaf on $Z_{ét}$ is acyclic for global sections (`finitePoint_extAcyclic`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.2 (tag 03QU): étale cohomology of $\operatorname{Spec}K$ is Galois cohomology of the absolute Galois group, p. 92. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_32.hex_e0.Def_WeilConjectures_CurveTrace_HcCoeffHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheaves on a scheme finite over a separably closed field are acyclic -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Z : Scheme.{0}} {K : Type} [Field K] [IsSepClosed K]
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (F : SmallEtaleAbelianSheaf Z)

include g in
theorem finitePoint_extAcyclic : IsExtAcyclic (Godement.integralSheaf Z) F := by
  intro q
  exact subsingleton_H_succ_of_isFinite g F q

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

end WeilConjectures.CurveTrace


