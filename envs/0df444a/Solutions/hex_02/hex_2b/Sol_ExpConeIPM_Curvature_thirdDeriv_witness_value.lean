-- Prove2me | solution 1 for ExpConeIPM.Curvature.thirdDeriv_witness_value
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:39.349818+00:00
-- url     : https://prove2.me/submissions/e209a752-2a7f-42ff-95eb-5d86cfbd4d87

import Mathlib
import Definitions.hex_f5.hex_8a.Def_ExpConeIPM_Curvature_ExpCone
import Definitions.hex_55.hex_d8.Def_ExpConeIPM_Curvature_NegativeCurvature

open scoped InnerProductSpace
open Filter Topology ExpConeIPM.Curvature SelfScaledIPM.ShortStep

local notation "E" => EuclideanSpace ℝ (Fin 3)

private def Regular (x : E) : Prop := x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ psi x ≠ 0

private lemma coord_smooth (x : E) (i : Fin 3) :
    ContDiffAt ℝ 3 (fun y : E => y i) x :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.contDiffAt

private lemma psi_smooth {x : E} (hx : Regular x) : ContDiffAt ℝ 3 psi x :=
  ((coord_smooth x 1).mul (((coord_smooth x 0).div (coord_smooth x 1) hx.2.1).log
    (div_ne_zero hx.1 hx.2.1))).sub (coord_smooth x 2)

private lemma regular_near {x : E} (hx : Regular x) : ∀ᶠ y in 𝓝 x, Regular y :=
  ((coord_smooth x 0).continuousAt.eventually_ne hx.1).and
    (((coord_smooth x 1).continuousAt.eventually_ne hx.2.1).and
      ((psi_smooth hx).continuousAt.eventually_ne hx.2.2))

private lemma barrier_smooth {x : E} (hx : Regular x) : ContDiffAt ℝ 3 barrier x :=
  ((((psi_smooth hx).log hx.2.2).neg).sub ((coord_smooth x 0).log hx.1)).sub
    ((coord_smooth x 1).log hx.2.1)

private lemma gradient_smooth {x : E} (hx : Regular x) :
    ContDiffAt ℝ 2 (gradient barrier) x := by
  have hd : ContDiffAt ℝ 2 (fderiv ℝ barrier) x :=
    (barrier_smooth hx).fderiv_right (by norm_num)
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x hd

noncomputable section

private def path (x w : E) (t : ℝ) : E := x + t • w

private lemma path_zero (x w : E) : path x w 0 = x := by simp [path]

private lemma coord_deriv (x w : E) (i : Fin 3) :
    HasDerivAt (fun t => path x w t i) (w i) 0 :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.hasLineDerivAt w

private lemma ratio_deriv (x w v : E) (i : Fin 3) (hi : x i ≠ 0) :
    HasDerivAt (fun t => v i / path x w t i) (-(v i / x i) * (w i / x i)) 0 := by
  apply ((hasDerivAt_const (0 : ℝ) (v i)).fun_div (coord_deriv x w i)
    (by simpa only [path_zero] using hi)).congr_deriv
  rw [path_zero]
  ring

private lemma log_ratio_deriv {x : E} (hx : Regular x) (w : E) :
    HasDerivAt (fun t => Real.log (path x w t 0 / path x w t 1))
      (w 0 / x 0 - w 1 / x 1) 0 := by
  apply (((coord_deriv x w 0).fun_div (coord_deriv x w 1)
    (by simpa only [path_zero] using hx.2.1)).log
      (by simpa only [path_zero] using div_ne_zero hx.1 hx.2.1)).congr_deriv
  rw [path_zero]
  field_simp [hx.1, hx.2.1]

-- First and mixed second differentials of the logarithm's argument.
private def dp (v x : E) : ℝ :=
  v 1 * (Real.log (x 0 / x 1) - 1) + x 1 * (v 0 / x 0) - v 2

private def ddp (v w x : E) : ℝ :=
  -x 1 * (v 0 / x 0 - v 1 / x 1) * (w 0 / x 0 - w 1 / x 1)

private lemma psi_deriv {x : E} (hx : Regular x) (w : E) :
    HasDerivAt (fun t => psi (path x w t)) (dp w x) 0 := by
  apply (((coord_deriv x w 1).fun_mul (log_ratio_deriv hx w)).fun_sub
    (coord_deriv x w 2)).congr_deriv
  rw [path_zero, dp]
  field_simp [hx.1, hx.2.1]
  ring

private lemma dp_deriv {x : E} (hx : Regular x) (v w : E) :
    HasDerivAt (fun t => dp v (path x w t)) (ddp v w x) 0 := by
  have ha := ((log_ratio_deriv hx w).sub_const 1).const_mul (v 1)
  have hb := (coord_deriv x w 1).fun_mul (ratio_deriv x w v 0 hx.1)
  apply ((ha.fun_add hb).sub_const (v 2)).congr_deriv
  rw [path_zero, ddp]
  field_simp [hx.1, hx.2.1]
  ring

private def first (v x : E) : ℝ := -(dp v x / psi x) - v 0 / x 0 - v 1 / x 1

private def second (v x : E) : ℝ :=
  (dp v x / psi x) ^ 2 - ddp v v x / psi x + (v 0 / x 0) ^ 2 + (v 1 / x 1) ^ 2

private lemma first_eq {x : E} (hx : Regular x) (v : E) :
    ⟪gradient barrier x, v⟫_ℝ = first v x := by
  rw [inner_gradient_left]
  apply (((barrier_smooth hx).differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt v).unique
  have hp := (psi_deriv hx v).log (by simpa only [path_zero] using hx.2.2)
  have ha := (coord_deriv x v 0).log (by simpa only [path_zero] using hx.1)
  have hb := (coord_deriv x v 1).log (by simpa only [path_zero] using hx.2.1)
  simpa only [path_zero, first, HasLineDerivAt] using! (hp.fun_neg.fun_sub ha).fun_sub hb

private lemma first_deriv {x : E} (hx : Regular x) (v : E) :
    HasLineDerivAt ℝ (first v) (second v x) x v := by
  have hp := (dp_deriv hx v v).fun_div (psi_deriv hx v)
    (by simpa only [path_zero] using hx.2.2)
  have ha := ratio_deriv x v v 0 hx.1
  have hb := ratio_deriv x v v 1 hx.2.1
  apply ((hp.fun_neg.fun_sub ha).fun_sub hb).congr_deriv
  rw [path_zero, second]
  field_simp [hx.2.2]
  ring

private lemma second_eq {x : E} (hx : Regular x) (v : E) :
    ⟪hess barrier x v, v⟫_ℝ = second v x := by
  have hg : HasDerivAt (fun t => gradient barrier (path x v t)) (hess barrier x v) 0 :=
    ((gradient_smooth hx).differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt v
  have hd : HasLineDerivAt ℝ (fun y => ⟪gradient barrier y, v⟫_ℝ)
      ⟪hess barrier x v, v⟫_ℝ x v := by
    simpa only [inner_zero_right, zero_add, HasLineDerivAt] using!
      hg.inner ℝ (hasDerivAt_const 0 v)
  apply hd.unique
  apply (first_deriv hx v).congr_of_eventuallyEq
  exact (regular_near hx).mono fun _ hy => first_eq hy v

private lemma third_eq {x : E} (hx : Regular x) (u v : E) :
    HasLineDerivAt ℝ (second v) ⟪thirdDeriv barrier x u v, v⟫_ℝ x u := by
  have hh : ContDiffAt ℝ 1 (hess barrier) x :=
    (gradient_smooth hx).fderiv_right (by norm_num)
  have hd : HasDerivAt (fun t => hess barrier (path x u t)) (thirdDeriv barrier x u) 0 :=
    (hh.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt u
  have hq : HasLineDerivAt ℝ (fun y => ⟪hess barrier y v, v⟫_ℝ)
      ⟪thirdDeriv barrier x u v, v⟫_ℝ x u := by
    simpa only [map_zero, add_zero, inner_zero_right, zero_add, HasLineDerivAt] using!
      (hd.clm_apply (hasDerivAt_const 0 v)).inner ℝ (hasDerivAt_const 0 v)
  exact hq.congr_of_eventuallyEq ((regular_near hx).mono fun _ hy => (second_eq hy v).symm)

end

theorem solution :
    ⟪thirdDeriv barrier !₂[1, Real.exp (-2), 0] !₂[1, 0, 0]
        !₂[1, 8 * Real.exp (-2), 4 * Real.exp (-2)],
      !₂[1, 8 * Real.exp (-2), 4 * Real.exp (-2)]⟫_ℝ = 4 := by
  let b := Real.exp (-2)
  let x : E := !₂[1, b, 0]
  let u : E := !₂[1, 0, 0]
  let v : E := !₂[1, 8 * b, 4 * b]
  have hb : b ≠ 0 := Real.exp_ne_zero _
  have hl : Real.log (x 0 / x 1) = 2 := by simp [x, b, Real.log_inv]
  have hp : psi x = 2 * b := by rw [psi, hl]; simp [x, mul_comm]
  have hx : Regular x := by
    rw [Regular, hp]
    simp [x, hb]
  apply (third_eq hx u v).unique
  have ha := ratio_deriv x u v 0 hx.1
  have hc := ratio_deriv x u v 1 hx.2.1
  have hq : HasDerivAt (fun t => ddp v v (path x u t)) (-14 * b) 0 := by
    have hz := ha.fun_sub hc
    apply (((coord_deriv x u 1).fun_neg.fun_mul hz).fun_mul hz).congr_deriv
    rw [path_zero]
    norm_num [x, u, v, hb]
    ring
  have hn : psi (path x u 0) ≠ 0 := by rw [path_zero]; exact hx.2.2
  have hg := psi_deriv hx u
  have hr := (dp_deriv hx v u).fun_div hg hn
  have hs := hq.fun_div hg hn
  apply ((((hr.fun_pow 2).fun_sub hs).fun_add (ha.fun_pow 2)).fun_add
    (hc.fun_pow 2)).congr_deriv
  rw [path_zero, hp]
  simp only [dp, ddp, hl, show u 2 = 0 from rfl, show v 2 = 4 * b from rfl]
  norm_num [x, v, u, hb]
  field_simp [hb]
  ring
