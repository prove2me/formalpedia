-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.exists_chart_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:29.833157+00:00
-- url     : https://prove2.me/submissions/0d6375c1-1ca0-4665-8f5b-4d90d0dc248c

import Mathlib
import Definitions.hex_ee.hex_be.Def_WeilConjectures_Betti_ProjCharts
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.exists_chart_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial FiniteFields.Betti FiniteFields.Betti.ProjCharts

namespace WeilConjectures.PoincareDuality.FundSucc

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Algebras of finite type are quotients of polynomial charts -/
theorem _root_.solution {K B : Type} [Field K] [CommRing B] (σ : K →+* B)
    (hσ : σ.FiniteType) :
    ∃ (m : ℕ) (ψ : Chart K m 0 →+* B), Function.Surjective ψ ∧ ψ.comp (chartBase K m 0) = σ := by
  let : Algebra K B := σ.toAlgebra
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hσ
  let v : Fin (m + 1) → B := Fin.cons 1 (fun j ↦ f (X j))
  have hv : v 0 = 1 := rfl
  refine ⟨m, chartEval σ 0 v hv, fun b ↦ ?_, chartEval_comp_base σ 0 v hv⟩
  obtain ⟨p, rfl⟩ := hf b
  refine ⟨eval₂ (chartBase K m 0) (fun j ↦ ratio 0 j.succ) p, ?_⟩
  rw [eval₂_comp_left, chartEval_comp_base]
  have hfun : ((chartEval σ 0 v hv) ∘ fun j : Fin m ↦ ratio (k := K) 0 j.succ) =
      fun j ↦ f (X j) := by
    funext j
    simp only [Function.comp_apply, chartEval_ratio, v, Fin.cons_succ]
  rw [hfun]
  conv_rhs => rw [MvPolynomial.aeval_unique f]
  rfl

end WeilConjectures.PoincareDuality.FundSucc
end

end
