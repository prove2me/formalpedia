-- Prove2me | Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
-- name    : WeilConjectures_Etale_EtalePointDataHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:41.367903+00:00
-- url     : https://prove2.me/theorems/23afa5ee-b828-5644-89c4-7ef21094fd74
-- title:
--   The divisor-type sheaf of a point system on a quasi-compact scheme is acyclic
-- statement:
--   Let $X$ be a quasi-compact, locally noetherian scheme (universe $u$) and $P$ a set of geometric points $\operatorname{Spec}\Omega\to X$, $\Omega$ separably closed. The sheaf of integer-valued functions on the points of $P$ that have finite support over quasi-compact étale objects (`Cech.Dsheaf` of the point data `pointData_etale`) has $H^{p+1}(X_{ét},-)=0$ for all $p\ge 0$ (`H_D_etale_subsingleton`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_4a.Def_WeilConjectures_Etale_PointSheafHeavy
import Definitions.hex_64.hex_50.Def_WeilConjectures_Etale_EtalePointData

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The divisor-type sheaf of a point system on a quasi-compact scheme is acyclic -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] (P : Set (Spec (.of Ω) ⟶ X))

variable {P}

section Data

variable [IsLocallyNoetherian X]

variable [IsSepClosed Ω]

theorem H_D_etale_subsingleton [CompactSpace X] (p : ℕ) :
    Subsingleton ((Cech.Dsheaf (pointData_etale (P := P))).H (p + 1)) :=
  Cech.H_D_subsingleton _ (termIsTerminal X)
    (show termObj X ∈ qcObj X from (inferInstance : CompactSpace X)) p

end Data

end WeilConjectures.Etale


