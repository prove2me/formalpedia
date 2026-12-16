-- Prove2me | Definitions.hex_29.hex_d0.Def_Chemotaxis_Paper2_IntervalDomainMConjugateDuhamelMap
-- name    : Chemotaxis_Paper2_IntervalDomainMConjugateDuhamelMap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:05:23.881928+00:00
-- url     : https://prove2.me/theorems/29d0db67-d1f7-5a66-b800-e756b4ee56a1
-- title:
--   Conjugate Duhamel formulation for the general power chemotaxis flux
-- statement:
--   For a spatial profile $w$ on $[0,1]$, write $W$ for its zero extension and $V$ for the lift of its Neumann chemical concentration. The lifted flux $Q_w$ uses the lifted resolver gradient $V_x$. The conjugate Duhamel map $\mathcal D$ combines Neumann semigroup evolution $S(t)$, the conjugate kernel operator $K(t)$, and the reaction Duhamel contribution $\mathcal R[u]$.
--   $$
--   Q_w=\frac{W^m V_x}{(1+V)^\beta},\qquad
--   \mathcal D[u](t,x)=(S(t)u_0)(x)-\chi_0\int_0^t\bigl(K(t-s)Q_{u(s)}\bigr)(x)\,ds+\mathcal R[u](t,x).
--   $$
--   The fixed-point condition is $u(t,x)=\mathcal D[u](t,x)$ for every $0<t\le T$ and every $x\in[0,1]$. Auxiliary facts include a scalar Lipschitz estimate for the flux quotient with a separate Lipschitz constant for the mass factor and with $\beta\ge0$ and nonnegative chemical values. Joint measurability of $(s,x)\mapsto u(s,x)$ gives joint measurability of $(s,y)\mapsto Q_{u(s)}(y)$. The flux vanishes at $0$ and $1$ for every profile. For a continuous profile with $0<c\le M$, $c\le w(x)$, and $|w(x)|\le M$ throughout $[0,1]$, the lifted flux has a uniform absolute bound, is continuous on $[0,1]$ and on $\mathbb R$, and is integrable with respect to Lebesgue measure restricted to $[0,1]$.
--
--   The definitions specify the mild solution equation. The auxiliary facts control the flux used in its chemotaxis integral and record its endpoint compatibility with the Neumann problem.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateDuhamelMap.lean, lines 30-468, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d6.hex_4e.Def_Chemotaxis_Paper2_ChemMildHolderBootstrap
import Definitions.hex_6a.hex_93.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelMap
import Definitions.hex_bc.hex_29.Def_Chemotaxis_Paper2_IntervalPositiveFloorNonlinearLipschitz
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz
open Chemotaxis.IntervalResolverWeakBounds
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Lifted general-`m` chemotaxis flux from the published equation. -/
def chemFluxMLifted (p : CM2Params)
    (w : intervalDomainPoint → ℝ) (y : ℝ) : ℝ :=
  intervalDomainLift w y ^ p.m * resolverGradReal p w y /
    (1 + intervalDomainLift (intervalNeumannResolverR p w) y) ^ p.β
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The B-form Picard map for the faithful general-`m` equation. -/
def intervalConjugateDuhamelMapM (p : CM2Params)
    (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (x : intervalDomainPoint) : ℝ :=
  intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
    + (-p.χ₀) * (∫ s in (0 : ℝ)..t,
        intervalConjugateKernelOperator (t - s) (chemFluxMLifted p (u s)) x.1)
    + ∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) x.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Fixed-point predicate for the faithful general-`m` B-form map. -/
def IntervalConjugateMildSolutionM (p : CM2Params) (T : ℝ)
    (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ T → ∀ x,
    u t x = intervalConjugateDuhamelMapM p u₀ u t x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Telescoping estimate when the mass factor has its own Lipschitz
constant.  This is the scalar algebra behind the general-`m` flux bound. -/
theorem chemFlux_div_lipschitz_with_massLip
    {β A B d LA LG LR : ℝ} (hβ : 0 ≤ β)
    {a₁ a₂ g₁ g₂ v₁ v₂ : ℝ}
    (ha₂ : |a₂| ≤ A) (hg₁ : |g₁| ≤ B) (hg₂ : |g₂| ≤ B)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (had : |a₁ - a₂| ≤ LA * d)
    (hgd : |g₁ - g₂| ≤ LG * d)
    (hvd : |v₁ - v₂| ≤ LR * d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hLA : 0 ≤ LA)
    (hLG : 0 ≤ LG) (_hLR : 0 ≤ LR) (hd : 0 ≤ d) :
    |a₁ * g₁ / (1 + v₁) ^ β - a₂ * g₂ / (1 + v₂) ^ β| ≤
      (LA * B + A * LG + A * B * β * LR) * d := by
  have hcv : ∀ {v : ℝ}, 0 ≤ v →
      (1 + v) ^ (-β) = ((1 + v) ^ β)⁻¹ := by
    intro v hv
    rw [Real.rpow_neg (by linarith)]
  have heq : ∀ {a g v : ℝ}, 0 ≤ v →
      a * g / (1 + v) ^ β = a * g * (1 + v) ^ (-β) := by
    intro a g v hv
    rw [hcv hv, div_eq_mul_inv]
  rw [heq hv₁, heq hv₂]
  let w₁ := (1 + v₁) ^ (-β)
  let w₂ := (1 + v₂) ^ (-β)
  have hw₁nn : 0 ≤ w₁ := Real.rpow_nonneg (by linarith) _
  have hw₁le : w₁ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hw₁abs : |w₁| ≤ 1 := by simpa [abs_of_nonneg hw₁nn]
  have hwd : |w₁ - w₂| ≤ β * (LR * d) := by
    calc
      |w₁ - w₂| ≤ β * |v₁ - v₂| :=
        Chemotaxis.IntervalChemFluxLipschitz.oneAddRpow_neg_lipschitz hβ hv₁ hv₂
      _ ≤ β * (LR * d) := mul_le_mul_of_nonneg_left hvd hβ
  have htel :
      a₁ * g₁ * w₁ - a₂ * g₂ * w₂ =
        (a₁ - a₂) * g₁ * w₁ + a₂ * (g₁ - g₂) * w₁ +
          a₂ * g₂ * (w₁ - w₂) := by ring
  rw [htel]
  calc
    |(a₁ - a₂) * g₁ * w₁ + a₂ * (g₁ - g₂) * w₁ +
        a₂ * g₂ * (w₁ - w₂)|
        ≤ |(a₁ - a₂) * g₁ * w₁| +
            |a₂ * (g₁ - g₂) * w₁| + |a₂ * g₂ * (w₁ - w₂)| := by
          linarith [abs_add_le ((a₁ - a₂) * g₁ * w₁)
            (a₂ * (g₁ - g₂) * w₁),
            abs_add_le ((a₁ - a₂) * g₁ * w₁ + a₂ * (g₁ - g₂) * w₁)
              (a₂ * g₂ * (w₁ - w₂))]
    _ ≤ (LA * d) * B * 1 + A * (LG * d) * 1 +
          A * B * (β * (LR * d)) := by
        gcongr
        · simpa [abs_mul] using
            mul_le_mul (mul_le_mul had hg₁ (abs_nonneg _) (by positivity))
              hw₁abs (abs_nonneg _) (by positivity)
        · simpa [abs_mul] using
            mul_le_mul (mul_le_mul ha₂ hgd (abs_nonneg _) (by positivity))
              hw₁abs (abs_nonneg _) (by positivity)
        · simpa [abs_mul] using
            mul_le_mul (mul_le_mul ha₂ hg₂ (abs_nonneg _) (by positivity))
              hwd (abs_nonneg _) (by positivity)
    _ = (LA * B + A * LG + A * B * β * LR) * d := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A positive bounded slice has an explicit general-`m` flux bound. -/
theorem chemFluxMLifted_abs_le_of_pos_slice
    (p : CM2Params) {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M)
    {u : intervalDomainPoint → ℝ}
    (hu_bound : ∀ x, |u x| ≤ M) (hu_floor : ∀ x, c ≤ u x)
    (hu_cont : Continuous u) (y : ℝ) :
    |chemFluxMLifted p u y| ≤
      M ^ p.m *
        (Real.sqrt (∑' k : ℕ,
          (intervalNeumannResolverGradWeight p k) ^ 2) *
            (2 * (p.ν * M ^ p.γ))) := by
  unfold chemFluxMLifted
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · have hM : 0 < M := hc.trans_le hcM
    have hcont_u : ContinuousOn (intervalDomainLift u) (Set.Icc (0 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift u) = u := by
        ext ⟨x, hx⟩
        simp [Set.domRestrict, intervalDomainLift, hx]
      rw [heq]
      exact hu_cont
    have hU0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ intervalDomainLift u x := by
      intro x hx
      simpa [intervalDomainLift, hx] using hc.le.trans (hu_floor ⟨x, hx⟩)
    have hUM : ∀ x ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift u x ≤ M := by
      intro x hx
      simpa [intervalDomainLift, hx] using (abs_le.mp (hu_bound ⟨x, hx⟩)).2
    have hgrad := resolverGrad_sup_le_of_bounded p hcont_u hU0 hUM hy
    have hR : 0 ≤ intervalDomainLift (intervalNeumannResolverR p u) y := by
      simp only [intervalDomainLift, dif_pos hy]
      exact resolverR_nonneg_of_continuous_nonneg p hu_cont
        (fun x => hc.le.trans (hu_floor x)) ⟨y, hy⟩
    have hden : 1 ≤ (1 + intervalDomainLift (intervalNeumannResolverR p u) y) ^ p.β :=
      Real.one_le_rpow (by linarith) p.hβ
    have hBG : 0 ≤ Real.sqrt (∑' k : ℕ,
        (intervalNeumannResolverGradWeight p k) ^ 2) *
          (2 * (p.ν * M ^ p.γ)) := by
      exact mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (mul_nonneg p.hν.le (Real.rpow_nonneg hM.le _)))
    rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hU0 y hy) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hR]) _)]
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2 <| by
      calc
        intervalDomainLift u y ^ p.m * |resolverGradReal p u y| ≤
            M ^ p.m *
              (Real.sqrt (∑' k : ℕ,
                (intervalNeumannResolverGradWeight p k) ^ 2) *
                  (2 * (p.ν * M ^ p.γ))) :=
          mul_le_mul
            (Real.rpow_le_rpow (hU0 y hy) (hUM y hy) p.hm.le)
            hgrad (abs_nonneg _)
            (Real.rpow_nonneg hM.le _)
        _ ≤ _ * (1 + intervalDomainLift
            (intervalNeumannResolverR p u) y) ^ p.β :=
          le_mul_of_one_le_right
            (mul_nonneg (Real.rpow_nonneg hM.le _) hBG) hden
  · simp only [intervalDomainLift, dif_neg hy, Real.zero_rpow p.hm.ne',
      zero_mul, zero_div, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg (hc.le.trans hcM) _) (by
      exact mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (mul_nonneg p.hν.le
            (Real.rpow_nonneg (hc.le.trans hcM) _))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Joint measurability of the faithful general-`m` flux family. -/
theorem chemFluxMLifted_uncurry_measurable
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ}
    (hmeas : HasJointMeasurability u) :
    Measurable (Function.uncurry (fun s => chemFluxMLifted p (u s))) := by
  have hR := Chemotaxis.Paper2.resolverR_lift_uncurry_measurable
    (p := p) (w := u) hmeas
  have hG := Chemotaxis.Paper2.resolverGradReal_uncurry_measurable
    (p := p) (w := u) hmeas
  have hpow : Measurable (fun q : ℝ × ℝ =>
      intervalDomainLift (u q.1) q.2 ^ p.m) := by
    exact (by fun_prop : Measurable (fun z : ℝ => z ^ p.m)).comp hmeas
  have hden : Measurable (fun q : ℝ × ℝ =>
      (1 + intervalDomainLift (intervalNeumannResolverR p (u q.1)) q.2) ^ p.β) := by
    exact (by fun_prop : Measurable (fun z : ℝ => z ^ p.β)).comp
      (measurable_const.add hR)
  exact (hpow.mul hG).div hden
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A positive continuous slice has a continuous faithful flux on the closed
physical interval. -/
theorem chemFluxMLifted_continuousOn_Icc_of_pos_slice
    (p : CM2Params) {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M)
    {u : intervalDomainPoint → ℝ}
    (hu_bound : ∀ x, |u x| ≤ M) (hu_floor : ∀ x, c ≤ u x)
    (hu_cont : Continuous u) :
    ContinuousOn (chemFluxMLifted p u) (Set.Icc (0 : ℝ) 1) := by
  have _ := hcM
  have _ := hu_bound
  have hcont_u : ContinuousOn (intervalDomainLift u) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift u) = u := by
      ext ⟨x, hx⟩
      simp [Set.domRestrict, intervalDomainLift, hx]
    rw [heq]
    exact hu_cont
  have hgrad : Continuous (resolverGradReal p u) :=
    Chemotaxis.Paper2.resolverGradReal_continuous_of_continuousOn
      p hcont_u
  have hval : Continuous (fun x : ℝ => ∑' k : ℕ,
      (intervalNeumannResolverCoeff p u k).re * unitIntervalCosineMode k x) :=
    Chemotaxis.IntervalDuhamelIntegrability.resolverValueReal_continuous_of_continuousOn
      p hcont_u
  have hR : ∀ x, 0 ≤ intervalNeumannResolverR p u x :=
    resolverR_nonneg_of_continuous_nonneg p hu_cont
      (fun x => hc.le.trans (hu_floor x))
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1) (chemFluxMLifted p u) =
      fun x : ↑(Set.Icc (0 : ℝ) 1) =>
        u x ^ p.m * resolverGradReal p u x.1 /
          (1 + intervalNeumannResolverR p u x) ^ p.β := by
    ext ⟨x, hx⟩
    simp [Set.domRestrict, chemFluxMLifted, intervalDomainLift, hx]
  rw [heq]
  refine Continuous.div
    (((hu_cont.comp (continuous_subtype_val.subtype_mk _)).rpow_const
        (fun _ => Or.inr p.hm.le)).mul
      (hgrad.comp continuous_subtype_val))
    ((continuous_const.add (hval.comp continuous_subtype_val)).rpow_const
      (fun _ => Or.inr p.hβ)) ?_
  intro x
  exact ne_of_gt (Real.rpow_pos_of_pos (by linarith [hR x]) _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The general-`m` B-form flux vanishes at the Neumann endpoints. -/
theorem chemFluxMLifted_endpoint_zero (p : CM2Params)
    (u : intervalDomainPoint → ℝ) : chemFluxMLifted p u 0 = 0 := by
  simp [chemFluxMLifted, intervalDomainLift, resolverGradReal_zero]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem chemFluxMLifted_endpoint_one (p : CM2Params)
    (u : intervalDomainPoint → ℝ) : chemFluxMLifted p u 1 = 0 := by
  simp [chemFluxMLifted, intervalDomainLift, resolverGradReal_one]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A continuous positive-strip slice has a globally continuous zero-extended
general-`m` flux. -/
theorem chemFluxMLifted_continuous_of_pos_slice
    (p : CM2Params) {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M)
    {u : intervalDomainPoint → ℝ}
    (hu_bound : ∀ x, |u x| ≤ M) (hu_floor : ∀ x, c ≤ u x)
    (hu_cont : Continuous u) :
    Continuous (chemFluxMLifted p u) := by
  classical
  have hflux_cont_on := chemFluxMLifted_continuousOn_Icc_of_pos_slice
    p hc hcM hu_bound hu_floor hu_cont
  have hfrontier : ∀ a ∈ frontier (Set.Icc (0 : ℝ) 1),
      chemFluxMLifted p u a = (fun _ : ℝ => (0 : ℝ)) a := by
    intro a ha
    have ha01 : a ∈ ({(0 : ℝ), 1} : Set ℝ) := by
      simpa [frontier_Icc (show (0 : ℝ) ≤ 1 by norm_num)] using ha
    rcases ha01 with ha0 | ha1
    · subst a
      exact chemFluxMLifted_endpoint_zero p u
    · subst a
      exact chemFluxMLifted_endpoint_one p u
  have hpiece : Continuous (Set.piecewise (Set.Icc (0 : ℝ) 1)
      (chemFluxMLifted p u) (fun _ : ℝ => (0 : ℝ))) := by
    refine continuous_piecewise (s := Set.Icc (0 : ℝ) 1)
      (f := chemFluxMLifted p u) (g := fun _ : ℝ => (0 : ℝ)) hfrontier ?_ ?_
    · simpa [closure_Icc] using hflux_cont_on
    · exact continuous_const.continuousOn
  have heq_piece : Set.piecewise (Set.Icc (0 : ℝ) 1)
      (chemFluxMLifted p u) (fun _ : ℝ => (0 : ℝ)) = chemFluxMLifted p u := by
    funext y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · simp [Set.piecewise, hy]
    · simp [Set.piecewise, hy, chemFluxMLifted, intervalDomainLift,
        Real.zero_rpow p.hm.ne']
  rwa [heq_piece] at hpiece
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A continuous slice in a positive strip has integrable faithful flux. -/
theorem chemFluxMLifted_integrable_of_pos_slice
    (p : CM2Params) {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M)
    {u : intervalDomainPoint → ℝ}
    (hu_bound : ∀ x, |u x| ≤ M) (hu_floor : ∀ x, c ≤ u x)
    (hu_cont : Continuous u) :
    Integrable (chemFluxMLifted p u) (intervalMeasure 1) := by
  have hcont_u : ContinuousOn (intervalDomainLift u) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift u) = u := by
      ext ⟨x, hx⟩
      simp [Set.domRestrict, intervalDomainLift, hx]
    rw [heq]
    exact hu_cont
  have hgrad : Continuous (resolverGradReal p u) :=
    Chemotaxis.Paper2.resolverGradReal_continuous_of_continuousOn
      p hcont_u
  have hval : Continuous (fun x : ℝ => ∑' k : ℕ,
      (intervalNeumannResolverCoeff p u k).re * unitIntervalCosineMode k x) :=
    Chemotaxis.IntervalDuhamelIntegrability.resolverValueReal_continuous_of_continuousOn
      p hcont_u
  have hR : ∀ x, 0 ≤ intervalNeumannResolverR p u x :=
    resolverR_nonneg_of_continuous_nonneg p hu_cont
      (fun x => hc.le.trans (hu_floor x))
  have hflux_cont : ContinuousOn (chemFluxMLifted p u) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1) (chemFluxMLifted p u) =
        fun x : ↑(Set.Icc (0 : ℝ) 1) =>
          u x ^ p.m * resolverGradReal p u x.1 /
            (1 + intervalNeumannResolverR p u x) ^ p.β := by
      ext ⟨x, hx⟩
      simp [Set.domRestrict, chemFluxMLifted, intervalDomainLift, hx]
    rw [heq]
    refine Continuous.div
      (((hu_cont.comp (continuous_subtype_val.subtype_mk _)).rpow_const
          (fun _ => Or.inr p.hm.le)).mul
        (hgrad.comp continuous_subtype_val))
      ((continuous_const.add (hval.comp continuous_subtype_val)).rpow_const
        (fun _ => Or.inr p.hβ)) ?_
    intro x
    exact ne_of_gt (Real.rpow_pos_of_pos (by linarith [hR x]) _)
  have hmeas : AEStronglyMeasurable (chemFluxMLifted p u) (intervalMeasure 1) :=
    hflux_cont.aestronglyMeasurable measurableSet_Icc
  let CQ := M ^ p.m *
    (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverGradWeight p k) ^ 2) *
      (2 * (p.ν * M ^ p.γ)))
  exact Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound hmeas
    (fun y => by
      simpa [CQ] using chemFluxMLifted_abs_le_of_pos_slice
        p hc hcM hu_bound hu_floor hu_cont y)
end Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
end
end


