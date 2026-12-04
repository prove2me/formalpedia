-- Prove2me | solution 1 for NAGFlow.PredCorr.corrector_relation
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-04T05:48:02.883678+00:00
-- url     : https://prove2.me/submissions/5e3926de-4df8-4593-90ab-fa1196455d76

import Mathlib
import Definitions.hex_c9.hex_c4.Def_NAGFlow_PredCorr_Setting

open NAGFlow NAGFlow.PredCorr
namespace P2MHole01_f512d130
universe u_1
private lemma h_shift {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
    (a : ℝ) (ha : (0 : ℝ) < a) (xk yk vk : V) (heq : ((1 : ℝ) / a) • (yk - xk) = vk - yk) :
    yk - xk = a • (vk - yk) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hA : a * (1 / a) = 1 := by { rw [one_div, mul_inv_cancel₀ ha_ne] }
  calc
    yk - xk = 1 • (yk - xk) := (one_smul ℝ (yk - xk)).symm
    _ = (a * (1 / a)) • (yk - xk) := by { rw [hA] }
    _ = a • ((1 / a) • (yk - xk)) := by { rw [smul_smul] }
    _ = a • (vk - yk) := by { rw [heq] }

private lemma h_sum {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
    (a : ℝ) (ha : (0 : ℝ) < a) (xk yk vk : V) (heq : ((1 : ℝ) / a) • (yk - xk) = vk - yk) :
    (1 + a) • yk = xk + a • vk := by
  have ins : yk = yk - xk + xk := by { rw [sub_add_cancel] }
  calc
    (1 + a) • yk = 1 • yk + a • yk := by { rw [add_smul] }
    _ = yk + a • yk := congrArg (fun z => z + a • yk) (one_smul ℝ yk)
    _ = (yk - xk) + xk + a • yk := congrArg (fun z => z + a • yk) ins
    _ = xk + a • vk := by
      rw [h_shift a ha xk yk vk heq, smul_sub]
      abel

private lemma h_inv_prod (a : ℝ) (ha : (0 : ℝ) < a) : (1 / (1 + a)) * (1 + a) = 1 := by
  rw [one_div, inv_mul_cancel₀ (show (1 + a) ≠ 0 by linarith)]

private lemma h_scal (a : ℝ) : (1 / (1 + a)) * a = a / (1 + a) := by
  rw [one_div, div_eq_mul_inv, mul_comm]

theorem solution {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] (a : ℝ)
  (ha : (0 : ℝ) < a) (xk yk vk : V) (heq : ((1 : ℝ) / a) • (yk - xk) = vk - yk) :
  yk = ((1 : ℝ) / ((1 : ℝ) + a)) • xk + (a / ((1 : ℝ) + a)) • vk := by
  have h1 : yk - xk = a • (vk - yk) := h_shift a ha xk yk vk heq
  calc
    yk = 1 • yk := (one_smul ℝ yk).symm
    _ = ((1 / (1 + a)) * (1 + a)) • yk := by { rw [h_inv_prod a ha] }
    _ = (1 / (1 + a)) • ((1 + a) • yk) := by { rw [← smul_smul] }
    _ = (1 / (1 + a)) • (xk + a • vk) := by { rw [h_sum a ha xk yk vk heq] }
    _ = (1 / (1 + a)) • xk + (a / (1 + a)) • vk := by
      rw [smul_add, smul_smul, h_scal a]
end P2MHole01_f512d130

/-- The `y_k` line of (83), `(1/a) • (y − x) = v − y`, solved for `y`: `y = (1/(1+a)) • x + (a/(1+a)) • v`, for `a > 0`. -/
-- riskiest
lemma pc_solve_y {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : ℝ) (ha : 0 < a)
    (xk yk vk : V) (heq : (1 / a) • (yk - xk) = vk - yk) :
    yk = (1 / (1 + a)) • xk + (a / (1 + a)) • vk := by
  (first | exact P2MHole01_f512d130.solution a ha xk yk vk heq | (apply P2MHole01_f512d130.solution <;> assumption))

namespace P2MHole02_37486bd5
universe u_1
theorem solution {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] (a : ℝ)
  (ha : (0 : ℝ) < a) (xk x' v' : V) (heq : ((1 : ℝ) / a) • (x' - xk) = v' - x') :
  x' = ((1 : ℝ) / ((1 : ℝ) + a)) • xk + (a / ((1 : ℝ) + a)) • v' := by
  have hne : a ≠ 0 := ne_of_gt ha
  have hstep : x' - xk = a • (v' - x') := by
    rw [← heq, smul_smul]
    field_simp [hne]
    rw [one_smul]
  have hX2 : x' = xk + a • (v' - x') := by
    calc
      x' = x' - xk + xk := by rw [sub_add_cancel]
      _ = xk + (x' - xk) := by rw [add_comm]
      _ = xk + a • (v' - x') := by rw [hstep]
  have h2 : x' + a • x' = (xk + a • (v' - x')) + a • x' :=
    congrArg (fun w : V => w + a • x') hX2
  have hmain : (1 + a) • x' = xk + a • v' := by
    calc
      (1 + a) • x' = x' + a • x' := by rw [add_smul, one_smul]
      _ = (xk + a • (v' - x')) + a • x' := by exact h2
      _ = xk + (a • (v' - x') + a • x') := by rw [add_assoc]
      _ = xk + a • ((v' - x') + x') := by rw [← smul_add]
      _ = xk + a • v' := by rw [sub_add_cancel]
  have hpos : 0 < 1 + a := by linarith [ha]
  have h1a : 1 + a ≠ 0 := ne_of_gt hpos
  calc
    x' = (1 / (1 + a)) • ((1 + a) • x') := by
        rw [smul_smul]
        field_simp [h1a]
        rw [one_smul]
    _ = (1 / (1 + a)) • (xk + a • v') := by rw [hmain]
    _ = (1 / (1 + a)) • xk + (1 / (1 + a)) • (a • v') := by rw [smul_add]
    _ = (1 / (1 + a)) • xk + ((1 / (1 + a)) * a) • v' := by rw [smul_smul]
    _ = (1 / (1 + a)) • xk + (a / (1 + a)) • v' := by
        rw [show (1 / (1 + a)) * a = a / (1 + a) by field_simp [h1a]]
end P2MHole02_37486bd5

/-- The `x_{k+1}` line of (83), `(1/a) • (x' − x) = v' − x'`, solved for `x'`: `x' = (1/(1+a)) • x + (a/(1+a)) • v'`, for `a > 0`. -/
lemma pc_solve_x {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : ℝ) (ha : 0 < a)
    (xk x' v' : V) (heq : (1 / a) • (x' - xk) = v' - x') :
    x' = (1 / (1 + a)) • xk + (a / (1 + a)) • v' := by
  (first | exact P2MHole02_37486bd5.solution a ha xk x' v' heq | (apply P2MHole02_37486bd5.solution <;> assumption))

namespace P2MHole03_ae744b9a
universe u_1
theorem solution {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] (a : ℝ)
  (xk v' vk : V) :
  ((1 : ℝ) / ((1 : ℝ) + a)) • xk + (a / ((1 : ℝ) + a)) • v' -
      (((1 : ℝ) / ((1 : ℝ) + a)) • xk + (a / ((1 : ℝ) + a)) • vk) =
    (a / ((1 : ℝ) + a)) • (v' - vk) := by
  rw [smul_sub]
  abel
end P2MHole03_ae744b9a

/-- Subtracting the two solved forms: the common `(1/(1+a)) • x` cancels, leaving `(a/(1+a)) • (v' − v)` (real-module algebra). -/
lemma pc_combine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : ℝ)
    (xk v' vk : V) :
    (1 / (1 + a)) • xk + (a / (1 + a)) • v' - ((1 / (1 + a)) • xk + (a / (1 + a)) • vk) =
    (a / (1 + a)) • (v' - vk) := by
  (first | exact P2MHole03_ae744b9a.solution a xk v' vk | (apply P2MHole03_ae744b9a.solution <;> assumption))

/-- The corrector relation of §5.2 (Luo & Chen, arXiv:1909.03145v4, display after the ℒ̂_k bound,
p. 20). For a run `(x, y, v)` of the predictor–corrector scheme (83) with step sizes `α_k > 0`, the
updates for `y_k` and `x_{k+1}` give `x_{k+1} − y_k = (α_k/(1 + α_k))(v_{k+1} − v_k)` for every `k`. -/
theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (gradf : V → V) (μ : ℝ) (α γ : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (x y v : ℕ → V) (hrun : IsPCRun gradf μ α γ x y v) (k : ℕ) :
    x (k + 1) - y k = (α k / (1 + α k)) • (v (k + 1) - v k) := by
  have hy := pc_solve_y (α k) (hα k) (x k) (y k) (v k) (hrun.y_eq k)
  have hx := pc_solve_x (α k) (hα k) (x k) (x (k + 1)) (v (k + 1)) (hrun.x_eq k)
  rw [hy, hx]
  exact pc_combine (α k) (x k) (v (k + 1)) (v k)
