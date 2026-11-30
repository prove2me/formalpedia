-- Prove2me | solution 1 for PositivityTheory.Xgp.fib_hess.jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:02:45.315387+00:00
-- url     : https://prove2.me/submissions/d7668720-5d93-4e74-a8c2-97216f20a5e2

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFibHess
import Theorems.hex_f5.hex_65.Thm_PositivityTheory_Xgp_fib_hess_tl_apply
import Theorems.hex_85.hex_fb.Thm_PositivityTheory_Xgp_fib_hess_tl_cons
import Theorems.hex_06.hex_4d.Thm_PositivityTheory_Xgp_fib_hess_xi_eq
import Theorems.hex_0c.hex_f7.Thm_PositivityTheory_Xgp_fib_hess_J_atom
import Theorems.hex_c5.hex_9b.Thm_PositivityTheory_Xgp_fib_hess_J_clm
import Theorems.hex_b1.hex_5c.Thm_PositivityTheory_Xgp_fib_hess_J_comp
import Theorems.hex_ed.hex_54.Thm_PositivityTheory_Xgp_fib_hess_J_congr
import Theorems.hex_0a.hex_18.Thm_PositivityTheory_Xgp_fib_hess_main_jet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_hess
namespace PositivityTheory.Xgp.fib_hess
theorem _root_.solution (d : ℕ) (G : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (y : Fin d → ℂ)
    (hC : ∀ p q, ContDiffAt ℝ 2 (fun y' => G y' p q) y) (h1 : G y = 1)
    (h0 : ∀ p q, fderiv ℝ (fun y' => G y' p q) y = 0) (a : ℂ)
    (A B : Fin 2 → Fin 2 → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ)
    (hA : ∀ p q, A p q = fderiv ℝ (fderiv ℝ (fun y' => (G y' p q).re)) y)
    (hB : ∀ p q, B p q = fderiv ℝ (fderiv ℝ (fun y' => (G y' p q).im)) y) :
    ContDiffAt ℝ 2 (fun z : Fin (d + 1) → ℂ => xiPot (G (Fin.tail z)) (z 0)) (Fin.cons a y) ∧
    ∀ u v, fderiv ℝ (fderiv ℝ (fun z : Fin (d + 1) → ℂ => xiPot (G (Fin.tail z)) (z 0)))
        (Fin.cons a y) u v =
      -((1 + (a.re ^ 2 + a.im ^ 2))⁻¹ * (A 0 0 (tl d u) (tl d v)
          + a.re * (A 0 1 (tl d u) (tl d v) + A 1 0 (tl d u) (tl d v))
          + a.im * (B 1 0 (tl d u) (tl d v) - B 0 1 (tl d u) (tl d v))
          + (a.re ^ 2 + a.im ^ 2) * A 1 1 (tl d u) (tl d v)
          + 2 * ((u 0).re * (v 0).re + (u 0).im * (v 0).im))
        - (2 * a.re * (u 0).re + 2 * a.im * (u 0).im) * (2 * a.re * (v 0).re + 2 * a.im * (v 0).im)
          / (1 + (a.re ^ 2 + a.im ^ 2)) ^ 2)
        + (1 / 2) * (A 0 0 (tl d u) (tl d v) + A 1 1 (tl d u) (tl d v)) := by
  have hT : tl d (Fin.cons a y) = y := tl_cons d a y
  have hJ : ∀ (l : ℂ →L[ℝ] ℝ) (p q : Fin 2), J (fun z : Fin (d + 1) → ℂ => l (G (tl d z) p q))
      (Fin.cons a y) (l (G y p q)) (fun _ => 0)
      (fun u w => fderiv ℝ (fderiv ℝ fun y' => l (G y' p q)) y (tl d u) (tl d w)) := by
    intro l p q
    refine J.comp (tl d) (f := fun y' => l (G y' p q)) (v := l (G y p q)) (L := fun _ => 0)
      (B := fun u w => fderiv ℝ (fderiv ℝ fun y' => l (G y' p q)) y u w) ?_
    rw [hT]
    exact J.atom (hC p q) (h0 p q) l
  have hRe : ∀ p q, J (fun z : Fin (d + 1) → ℂ => Complex.reCLM (G (tl d z) p q))
      (Fin.cons a y) (if p = q then 1 else 0) (fun _ => 0) (fun u w => A p q (tl d u) (tl d w)) := by
    intro p q
    refine (hJ Complex.reCLM p q).congr ?_ (fun _ => rfl) ?_
    · rw [h1]
      by_cases h : p = q
      · subst h
        simp
      · simp [h, Matrix.one_apply_ne h]
    · intro u w
      rw [hA]
      rfl
  have hIm : ∀ p q, J (fun z : Fin (d + 1) → ℂ => Complex.imCLM (G (tl d z) p q))
      (Fin.cons a y) 0 (fun _ => 0) (fun u w => B p q (tl d u) (tl d w)) := by
    intro p q
    refine (hJ Complex.imCLM p q).congr ?_ (fun _ => rfl) ?_
    · rw [h1]
      by_cases h : p = q
      · subst h
        simp
      · simp [Matrix.one_apply_ne h]
    · intro u w
      rw [hB]
      rfl
  have hx : J (fun z : Fin (d + 1) → ℂ => (Complex.reCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) 0)) z)
      (Fin.cons a y) a.re (fun u => (u 0).re) (fun _ _ => 0) :=
    (J.clm _ _).congr (by simp) (fun u => by simp) (fun _ _ => rfl)
  have hw : J (fun z : Fin (d + 1) → ℂ => (Complex.imCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) 0)) z)
      (Fin.cons a y) a.im (fun u => (u 0).im) (fun _ _ => 0) :=
    (J.clm _ _).congr (by simp) (fun u => by simp) (fun _ _ => rfl)
  have key := main_jet hx hw (by simpa using hRe 0 0) (by simpa using hRe 0 1)
    (by simpa using hRe 1 0) (by simpa using hRe 1 1) (hIm 0 0) (hIm 0 1) (hIm 1 0) (hIm 1 1)
    (φ := fun z : Fin (d + 1) → ℂ => xiPot (G (Fin.tail z)) (z 0)) (fun z => by
      simp only [tl_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, ContinuousLinearMap.proj_apply]
      exact xi_eq _ _)
  exact key
end PositivityTheory.Xgp.fib_hess
