-- Prove2me | Definitions.hex_98.hex_d5.Def_WeilConjectures_TraceFormula_GlueProjAux
-- name    : WeilConjectures_TraceFormula_GlueProjAux
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:13:59.766856+00:00
-- url     : https://prove2.me/theorems/98d54cfd-8114-5cb5-b439-3e1b179af641
-- title:
--   Affine space as the last standard chart of projective space
-- statement:
--   Over a field $\kappa$: the ring of the last standard chart of $\mathbb P^{N+1}_\kappa$ is the polynomial ring in $N+1$ variables (`chartEquiv`), so `affChart` $:\mathbb A^{N+1}_\kappa\to\mathbb P^{N+1}_\kappa$ is an open immersion over $\kappa$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ee.hex_be.Def_WeilConjectures_Betti_ProjCharts
import Definitions.hex_28.hex_51.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyper

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Affine space as the last standard chart of projective space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.TraceFormula.ModEll.PNHc WeilConjectures.Etale
open FiniteFields.Betti.ProjCharts

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (κ : Type) [Field κ] (N : ℕ)

lemma projectiveSpace_toSpec_eq_over (M : ℕ) :
    projectiveSpace.toSpec κ M = FiniteFields.Betti.projectiveSpaceOver.toSpec κ M := rfl

/-- The point `(x₀, …, x_N, 1)` used to evaluate the last chart. -/
abbrev chartVec : Fin (N + 1 + 1) → MvPolynomial (Fin (N + 1)) κ := Fin.lastCases 1 X

/-- The ring map from the last chart of `ℙ^{N+1}_κ` to `κ[x₀, …, x_N]`. -/
abbrev chartFwd : Chart κ (N + 1) (Fin.last (N + 1)) →+* MvPolynomial (Fin (N + 1)) κ :=
  chartEval (C : κ →+* MvPolynomial (Fin (N + 1)) κ) (Fin.last (N + 1)) (chartVec κ N)
    (by simp [chartVec])

/-- The ring map from `κ[x₀, …, x_N]` to the last chart of `ℙ^{N+1}_κ`. -/
abbrev chartBwd : MvPolynomial (Fin (N + 1)) κ →+* Chart κ (N + 1) (Fin.last (N + 1)) :=
  eval₂Hom (chartBase κ (N + 1) (Fin.last (N + 1))) fun j ↦ ratio (Fin.last (N + 1)) j.castSucc

lemma chartFwd_comp_base :
    (chartFwd κ N).comp (chartBase κ (N + 1) (Fin.last (N + 1))) = C :=
  chartEval_comp_base _ _ _ _

lemma chartFwd_comp_bwd : (chartFwd κ N).comp (chartBwd κ N) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
  · simp only [RingHom.comp_apply, RingHom.id_apply, chartBwd, eval₂Hom_C]
    exact RingHom.congr_fun (chartFwd_comp_base κ N) c
  · simp only [RingHom.comp_apply, RingHom.id_apply, chartBwd, eval₂Hom_X']
    rw [chartFwd, chartEval_ratio]
    simp [chartVec]

lemma chartBwd_comp_fwd : (chartBwd κ N).comp (chartFwd κ N) = RingHom.id _ := by
  refine chart_hom_ext (σ := chartBase κ (N + 1) (Fin.last (N + 1))) ?_ (RingHom.id_comp _)
    fun j ↦ ?_
  · rw [RingHom.comp_assoc, chartFwd_comp_base]
    exact MvPolynomial.eval₂Hom_comp_C _ _
  · rw [RingHom.comp_apply, chartFwd, chartEval_ratio, RingHom.id_apply]
    induction j using Fin.lastCases with
    | last => simp [chartVec, ratio_self]
    | cast j => simp [chartVec]

/-- The last chart of `ℙ^{N+1}_κ` is the polynomial ring in `N + 1` variables. -/
def chartEquiv : Chart κ (N + 1) (Fin.last (N + 1)) ≃+* MvPolynomial (Fin (N + 1)) κ :=
  RingEquiv.ofRingHom (chartFwd κ N) (chartBwd κ N) (chartFwd_comp_bwd κ N)
    (chartBwd_comp_fwd κ N)

/-- The open immersion `𝔸^{N+1}_κ ⟶ ℙ^{N+1}_κ` onto the last standard chart. -/
def affChart : 𝔸(Fin (N + 1); Spec (.of κ)) ⟶ projectiveSpace κ (N + 1) :=
  (AffineSpace.SpecIso (Fin (N + 1)) (.of κ)).hom ≫
    Spec.map (chartEquiv κ N).toCommRingCatIso.hom ≫ chartι κ (N + 1) (Fin.last (N + 1))

/-- `affChart κ N` is an open immersion. Registered as an instance. -/
instance instIsOpenImmersionAffChart : IsOpenImmersion (affChart κ N) := by
  unfold affChart; infer_instance

lemma affChart_toSpec :
    affChart κ N ≫ projectiveSpace.toSpec κ (N + 1) =
      𝔸(Fin (N + 1); Spec (.of κ)) ↘ Spec (.of κ) := by
  rw [affChart, Category.assoc, Category.assoc, projectiveSpace_toSpec_eq_over, chartι_toSpec,
    ← Spec.map_comp]
  have h : CommRingCat.ofHom (chartBase κ (N + 1) (Fin.last (N + 1))) ≫
      (chartEquiv κ N).toCommRingCatIso.hom =
      CommRingCat.ofHom (C : κ →+* MvPolynomial (Fin (N + 1)) κ) := by
    refine CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_)
    exact RingHom.congr_fun (chartFwd_comp_base κ N) c
  rw [h]
  exact ((Iso.inv_comp_eq _).mp (AffineSpace.SpecIso_inv_over (n := Fin (N + 1)) (.of κ))).symm

end WeilConjectures.TraceFormula.Glue


