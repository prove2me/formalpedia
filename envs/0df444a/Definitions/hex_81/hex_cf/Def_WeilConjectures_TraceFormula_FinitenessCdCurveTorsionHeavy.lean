-- Prove2me | Definitions.hex_81.hex_cf.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:22.736471+00:00
-- url     : https://prove2.me/theorems/81cf6c74-11da-5506-a804-cfda802bef3b
-- title:
--   Cohomological dimension of a proper curve for torsion sheaves
-- statement:
--   For $k$ algebraically closed, $X$ integral, proper and smooth of relative dimension 1 over $k$, $n\ne0$ in $k$ and $F$ killed by $n$ with finite locally constant generic restriction, $H^{q+3}(X,F)=0$ for all $q$ (`subsingleton_H_of_properCurve`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC), p. 156 ($H^q(X,F)=0$ for $q>2$, a curve over an algebraically closed field, $F$ torsion). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_31.hex_49.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_curve_torsion
import Definitions.hex_82.hex_9c.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomological dimension of a proper curve for torsion sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

set_option maxHeartbeats 800000 in
include c in

theorem subsingleton_H_of_properCurve [IsAlgClosed k] [IsProper c] (n : ℕ) (hn : (n : k) ≠ 0)
    (F : SmallEtaleAbelianSheaf X)
    (hF : IsFiniteLocallyConstant ((smallEtalePullback (genericMap X)).obj F))
    (hnF : n • 𝟙 F = 0) (q : ℕ) : Subsingleton (F.H (q + 3)) := by
  obtain ⟨_, _⟩ := exists_finiteDimensional_ratFunc c
  have := compactSpace_of_isProper c
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated c
  exact WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_curve_torsion c n hn F hF hnF q

end WeilConjectures.TraceFormula.Finiteness


