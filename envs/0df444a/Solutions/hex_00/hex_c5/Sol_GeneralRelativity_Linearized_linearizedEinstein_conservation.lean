-- Prove2me | solution 1 for GeneralRelativity.Linearized.linearizedEinstein_conservation
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T14:01:07.405187+00:00
-- url     : https://prove2.me/submissions/7fae52e7-41a5-41a3-b9aa-511a54def4fb

import Mathlib
import Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation
open GeneralRelativity.Linearized GeneralRelativity.Metrics GeneralRelativity.CoordinateCurvature

namespace LinRicciAux

/-- Second coordinate derivatives `∂_b ∂_c h_{ij}`. -/
noncomputable def H (P : MetricPerturbation) (b c i j : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  coordDeriv b (fun z => coordDeriv c (fun w => P.h w i j) z) y

lemma cd3 (μ : Fin 4) (c : ℝ) (f1 f2 f3 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (h1 : DifferentiableAt ℝ f1 x) (h2 : DifferentiableAt ℝ f2 x)
    (h3 : DifferentiableAt ℝ f3 x) :
    coordDeriv μ (fun y => c * (f1 y + f2 y - f3 y)) x
      = c * (coordDeriv μ f1 x + coordDeriv μ f2 x - coordDeriv μ f3 x) := by
  rw [coordDeriv_const_mul]
  rw [coordDeriv_sub μ x (f := fun y => f1 y + f2 y) (g := f3)
    (slice_differentiableAt μ (h1.add h2)) (slice_differentiableAt μ h3)]
  rw [coordDeriv_add μ x (slice_differentiableAt μ h1) (slice_differentiableAt μ h2)]

lemma christoffel_deriv (P : MetricPerturbation) (y : Fin 4 → ℝ)
    (hy : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) y) (m k i j : Fin 4) :
    coordDeriv m (fun z => linearizedChristoffel P z k i j) y
      = (1 / 2) * minkowskiMetric4 k k * (H P m j k i y + H P m i k j y - H P m k i j y) := by
  have hd : ∀ c a b, DifferentiableAt ℝ (fun z => coordDeriv c (fun w => P.h w a b) z) y :=
    fun c a b => coordDeriv_differentiableAt c ((hy a b).of_le (by norm_num))
  simp only [linearizedChristoffel]
  exact cd3 m _ _ _ _ y (hd _ _ _) (hd _ _ _) (hd _ _ _)

/-- Ricci tensor in terms of second derivatives. -/
noncomputable def RicE (P : MetricPerturbation) (y : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ r : Fin 4, (1 / 2) * minkowskiMetric4 r r *
    (H P r i r j y + H P r j r i y - H P r r j i y - H P j i r r y)

lemma ricci_eq (P : MetricPerturbation) (y : Fin 4 → ℝ)
    (hy : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) y) (i j : Fin 4) :
    linearizedRicci P y i j = RicE P y i j := by
  simp only [linearizedRicci, linearizedRiemann, christoffel_deriv P y hy, RicE]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma ricci_eventually (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (i j : Fin 4) :
    (fun y => linearizedRicci P y i j) =ᶠ[nhds x] fun y => RicE P y i j := by
  have : ∀ᶠ y in nhds x, ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) y := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    exact (hP a b).eventually (by simp)
  filter_upwards [this] with y hy
  exact ricci_eq P y hy i j

lemma H_diff (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (b c i j : Fin 4) :
    DifferentiableAt ℝ (H P b c i j) x :=
  coordDeriv_differentiableAt b (contDiffAt_coordDeriv c (hP i j))

lemma cd_comb (μ : Fin 4) (c : ℝ) (f1 f2 f3 f4 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (h1 : DifferentiableAt ℝ f1 x) (h2 : DifferentiableAt ℝ f2 x)
    (h3 : DifferentiableAt ℝ f3 x) (h4 : DifferentiableAt ℝ f4 x) :
    coordDeriv μ (fun y => c * (f1 y + f2 y - f3 y - f4 y)) x
      = c * (coordDeriv μ f1 x + coordDeriv μ f2 x - coordDeriv μ f3 x - coordDeriv μ f4 x) := by
  rw [coordDeriv_const_mul]
  rw [coordDeriv_sub μ x (f := fun y => f1 y + f2 y - f3 y) (g := f4)
    (slice_differentiableAt μ ((h1.add h2).sub h3)) (slice_differentiableAt μ h4)]
  rw [coordDeriv_sub μ x (f := fun y => f1 y + f2 y) (g := f3)
    (slice_differentiableAt μ (h1.add h2)) (slice_differentiableAt μ h3)]
  rw [coordDeriv_add μ x (slice_differentiableAt μ h1) (slice_differentiableAt μ h2)]

lemma RicE_diff (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y => RicE P y i j) x := by
  have hd := H_diff P x hP
  simp only [RicE]
  refine DifferentiableAt.fun_sum fun r _ => ?_
  exact (differentiableAt_const _).mul ((((hd _ _ _ _).add (hd _ _ _ _)).sub (hd _ _ _ _)).sub
    (hd _ _ _ _))

lemma RicE_deriv (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (μ i j : Fin 4) :
    coordDeriv μ (fun y => RicE P y i j) x
      = ∑ r : Fin 4, (1 / 2) * minkowskiMetric4 r r *
        (coordDeriv μ (H P r i r j) x + coordDeriv μ (H P r j r i) x
          - coordDeriv μ (H P r r j i) x - coordDeriv μ (H P j i r r) x) := by
  have hd := H_diff P x hP
  simp only [RicE]
  rw [coordDeriv_sum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    exact cd_comb μ _ _ _ _ _ x (hd _ _ _ _) (hd _ _ _ _) (hd _ _ _ _) (hd _ _ _ _)
  · intro r
    exact slice_differentiableAt μ ((differentiableAt_const _).mul
      ((((hd _ _ _ _).add (hd _ _ _ _)).sub (hd _ _ _ _)).sub (hd _ _ _ _)))

/-- Third derivatives `∂_a ∂_b ∂_c h_{ij}` at `x`. -/
noncomputable def T (P : MetricPerturbation) (x : Fin 4 → ℝ) (a b c i j : Fin 4) : ℝ :=
  coordDeriv a (H P b c i j) x

lemma T_ab (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (a b c i j : Fin 4) :
    T P x a b c i j = T P x b a c i j :=
  coordDeriv_comm a b (contDiffAt_coordDeriv c (hP i j))

lemma T_bc (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (a b c i j : Fin 4) :
    T P x a b c i j = T P x a c b i j := by
  apply coordDeriv_congr_nhds
  filter_upwards [(hP i j).eventually (by simp)] with y hy
  exact coordDeriv_comm b c (hy.of_le (by norm_num))

lemma T_ij (P : MetricPerturbation) (x : Fin 4 → ℝ) (a b c i j : Fin 4) :
    T P x a b c i j = T P x a b c j i := by
  have : (fun w => P.h w i j) = fun w => P.h w j i := funext fun w => P.symm_apply w i j
  unfold T H
  rw [this]

lemma algebra (e : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hab : ∀ a b c i j, T a b c i j = T b a c i j)
    (hbc : ∀ a b c i j, T a b c i j = T a c b i j)
    (hij : ∀ a b c i j, T a b c i j = T a b c j i) (ν : Fin 4) :
    ∑ μ : Fin 4, e μ * ∑ r : Fin 4, (1 / 2) * e r *
        (T μ r μ r ν + T μ r ν r μ - T μ r r ν μ - T μ ν μ r r)
      = (1 / 2) * ∑ i : Fin 4, e i * ∑ r : Fin 4, (1 / 2) * e r *
        (T ν r i r i + T ν r i r i - T ν r r i i - T ν i i r r) := by
  have ha : ∑ μ : Fin 4, ∑ r : Fin 4, e μ * e r * T μ r μ r ν
      = ∑ μ : Fin 4, ∑ r : Fin 4, e μ * e r * T μ r r ν μ := by
    rw [Finset.sum_comm (f := fun μ r => e μ * e r * T μ r r ν μ)]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun r _ => ?_
    rw [hab, hij, mul_comm (e μ)]
  have hb : ∑ μ : Fin 4, ∑ r : Fin 4, e μ * e r * T μ r ν r μ
      = ∑ μ : Fin 4, ∑ r : Fin 4, e μ * e r * T ν r μ r μ := by
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun r _ => ?_
    rw [hbc, hab, hbc]
  have hc : ∑ μ : Fin 4, ∑ r : Fin 4, e μ * e r * T μ ν μ r r
      = ∑ μ : Fin 4, ∑ r : Fin 4, e μ * e r * T ν μ μ r r := by
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun r _ => ?_
    rw [hab]
  have hd : ∑ μ : Fin 4, ∑ r : Fin 4, e μ * e r * T ν r r μ μ
      = ∑ μ : Fin 4, ∑ r : Fin 4, e μ * e r * T ν μ μ r r := by
    rw [Finset.sum_comm (f := fun μ r => e μ * e r * T ν μ μ r r)]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm (e μ)]
  simp only [Fin.sum_univ_four] at ha hb hc hd ⊢
  linear_combination (1 / 2) * ha + (1 / 2) * hb - (1 / 2) * hc + (1 / 4) * hd

lemma ricci_deriv (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (μ i j : Fin 4) :
    coordDeriv μ (fun y => linearizedRicci P y i j) x
      = ∑ r : Fin 4, (1 / 2) * minkowskiMetric4 r r *
        (T P x μ r i r j + T P x μ r j r i - T P x μ r r j i - T P x μ j i r r) := by
  rw [coordDeriv_congr_nhds μ x (ricci_eventually P x hP i j), RicE_deriv P x hP]
  rfl

lemma ricciScalar_deriv (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (ν : Fin 4) :
    coordDeriv ν (fun y => linearizedRicciScalar P y) x
      = ∑ i : Fin 4, minkowskiMetric4 i i * coordDeriv ν (fun y => linearizedRicci P y i i) x := by
  have hev : (fun y => linearizedRicciScalar P y) =ᶠ[nhds x]
      fun y => ∑ i : Fin 4, minkowskiMetric4 i i * RicE P y i i := by
    filter_upwards [(ricci_eventually P x hP 0 0), (ricci_eventually P x hP 1 1),
      (ricci_eventually P x hP 2 2), (ricci_eventually P x hP 3 3)] with y h0 h1 h2 h3
    simp only [linearizedRicciScalar, Fin.sum_univ_four, h0, h1, h2, h3]
  rw [coordDeriv_congr_nhds ν x hev, coordDeriv_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordDeriv_const_mul, coordDeriv_congr_nhds ν x (ricci_eventually P x hP i i)]
  · intro i
    exact slice_differentiableAt ν ((differentiableAt_const _).mul (RicE_diff P x hP i i))

lemma ricci_conservation (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (ν : Fin 4) :
    ∑ μ : Fin 4, minkowskiMetric4 μ μ *
      coordDeriv μ (fun y => linearizedRicci P y μ ν) x
      = (1 / 2) * coordDeriv ν (fun y => linearizedRicciScalar P y) x := by
  rw [ricciScalar_deriv P x hP]
  simp only [ricci_deriv P x hP]
  exact algebra (fun k => minkowskiMetric4 k k) (T P x) (T_ab P x hP) (T_bc P x hP) (T_ij P x) ν

lemma ricci_diff (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y => linearizedRicci P y i j) x :=
  (RicE_diff P x hP i j).congr_of_eventuallyEq (ricci_eventually P x hP i j)

lemma ricciScalar_diff (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) :
    DifferentiableAt ℝ (fun y => linearizedRicciScalar P y) x := by
  simp only [linearizedRicciScalar]
  exact DifferentiableAt.fun_sum fun i _ => (differentiableAt_const _).mul (ricci_diff P x hP i i)

end LinRicciAux

open GeneralRelativity LinRicciAux in
theorem solution (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (ν : Fin 4) :
    ∑ μ : Fin 4, minkowskiMetric4 μ μ *
      CoordinateCurvature.coordDeriv μ (fun y => linearizedEinstein P y μ ν) x = 0 := by
  have hsplit : ∀ μ, coordDeriv μ (fun y => linearizedEinstein P y μ ν) x
      = coordDeriv μ (fun y => linearizedRicci P y μ ν) x
        - (1 / 2) * minkowskiMetric4 μ ν * coordDeriv μ (fun y => linearizedRicciScalar P y) x := by
    intro μ
    simp only [linearizedEinstein]
    rw [coordDeriv_sub μ x (f := fun y => linearizedRicci P y μ ν)
      (g := fun y => (1 / 2) * minkowskiMetric4 μ ν * linearizedRicciScalar P y)
      (slice_differentiableAt μ (ricci_diff P x hP μ ν))
      (slice_differentiableAt μ ((differentiableAt_const _).mul (ricciScalar_diff P x hP))),
      coordDeriv_const_mul]
  simp only [hsplit, mul_sub, Finset.sum_sub_distrib, ricci_conservation P x hP ν]
  fin_cases ν <;> simp [Fin.sum_univ_four]
