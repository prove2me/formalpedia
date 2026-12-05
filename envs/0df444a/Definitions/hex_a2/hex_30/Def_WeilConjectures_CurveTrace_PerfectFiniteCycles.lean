-- Prove2me | Definitions.hex_a2.hex_30.Def_WeilConjectures_CurveTrace_PerfectFiniteCycles
-- name    : WeilConjectures_CurveTrace_PerfectFiniteCycles
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:48.976853+00:00
-- url     : https://prove2.me/theorems/a230618f-6b30-5975-93d8-8b28bec043fd
-- title:
--   Finiteness of cycles from finiteness of the source of boundaries and of homology
-- statement:
--   For modules over a ring $R$: in a short complex $S_1\to S_2\to S_3$ with $S_1$ and its homology finite, $\ker(S_2\to S_3)$ is finite. Consequently, for a cochain complex $K$ indexed by $\mathbb Z$ with $K^{q-1}$ and $H^q(K)$ finite, the cocycles $\ker(d^q)$ are finite.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.GroupTheory.QuotientGroup.Finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finiteness of cycles from finiteness of the source of boundaries and of homology -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace

variable {R : Type} [Ring R] (S : ShortComplex (ModuleCat.{1} R))

theorem finite_cycles_of_finite_homology [Finite S.X₁] [Finite S.homology] :
    Finite (LinearMap.ker S.g.hom) := by
  let B := LinearMap.range S.moduleCatToCycles
  let : Finite B := Finite.of_surjective S.moduleCatToCycles.rangeRestrict (by
    rintro ⟨x, y, rfl⟩
    exact ⟨y, rfl⟩)
  let : Finite ((LinearMap.ker S.g.hom) ⧸ B) :=
    Finite.of_equiv S.homology S.moduleCatHomologyIso.toLinearEquiv.toEquiv
  let : Finite ((LinearMap.ker S.g.hom) ⧸ B.toAddSubgroup) :=
    inferInstanceAs (Finite ((LinearMap.ker S.g.hom) ⧸ B))
  exact Finite.of_addSubgroup_quotient B.toAddSubgroup

end WeilConjectures.CurveTrace

namespace WeilConjectures.CurveTrace

variable {R : Type} [Ring R] (K : CochainComplex (ModuleCat.{1} R) ℤ) (q : ℤ)

theorem finite_complex_cycles [Finite (K.X (q - 1))] [Finite (K.homology q)] :
    Finite (LinearMap.ker (K.d q (q + 1)).hom) := by
  let S := K.sc' (q - 1) q (q + 1)
  let : Finite S.X₁ := inferInstanceAs (Finite (K.X (q - 1)))
  let : Finite S.homology := Finite.of_equiv (K.homology q)
    (K.homologyIsoSc' (q - 1) q (q + 1) (by simp) (by simp)).toLinearEquiv.toEquiv
  exact finite_cycles_of_finite_homology S

end WeilConjectures.CurveTrace


