-- Prove2me | Definitions.hex_e6.hex_00.Def_Chemotaxis_Paper2_IntervalTruncatedGradientWindow
-- name    : Chemotaxis_Paper2_IntervalTruncatedGradientWindow
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:30:10.236575+00:00
-- url     : https://prove2.me/theorems/e6006a6f-a9de-5872-b7d2-80010b46db04
-- title:
--   Affine gradient control on a shifted time window
-- statement:
--   For Neumann heat flow on $[0,1]$, let $C_H$ denote the $L^\infty$ heat-gradient constant. The definitions collect the ordinary source and differentiated flux into the bound $A_L+|\chi|(A_F+B_FG)$ and define the affine gradient update $G\mapsto A+BG$ and its candidate $G_*=A/(1-B)$. With restart time $a$ and window $[\ell,h]$, the coefficients are
--   $$
--   \begin{aligned}
--   A&=\frac{C_H M}{\sqrt{\ell-a}}+2C_H\sqrt{h-a}\,(A_L+|\chi|A_F),\\
--   B&=2C_H\sqrt{h-a}\,|\chi|B_F.
--   \end{aligned}
--   $$
--   The gradient property requires that at every $t\in[\ell,h]$ the lifted $n$th spatial slice have absolute derivative at most $G$ at every real argument and be differentiable at every point of $(0,1)$. Auxiliary facts allow the bound to increase and allow adjacent closed windows with the same bound to be joined. If $|L|\le A_L$ and $|F'|\le A_F+B_FG$, then $|L-\chi F'|\le A_L+|\chi|(A_F+B_FG)$. The short-window condition $C_H(2|\chi|B_F)\sqrt{h-a}<1$ gives $B<1$, and $B<1$ yields $A+BG_*\le G_*$. The window hypotheses include $M,A_L,A_F,B_F,G\ge0$, $a<\ell\le h$, the closure inequality $A+BG\le G$, and gradient control on $[a,\ell]$ for every iterate. Under the full window hypotheses, the gradient property passes from iterate $n$ to iterate $n+1$ and holds for every $n\ge0$. An auxiliary shifted Duhamel estimate bounds the spatial derivative integral at each real evaluation point when $0\le a<t\le T$, each source slice is integrable on $[0,1]$, all source values satisfy $|q(s,y)|\le C_q$ with $C_q\ge0$, and the time integrand is interval integrable on $[a,t]$.
--
--   The affine update separates the gradient contribution from the restarted slice and the contribution from the accumulated sources. Its closure condition preserves the same gradient bound across all iterates on the later window.
-- source:
--   Chemotaxis/Paper2/IntervalTruncatedGradientWindow.lean, lines 28-224, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_92.hex_89.Def_Chemotaxis_PDE_Interval_IntervalGradDuhamelBound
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
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped BigOperators Topology Real
noncomputable section
namespace Chemotaxis.Paper2.TruncatedGradientWindow
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
def truncWindowSourceCL (A_L A_F B_F χ G : ℝ) : ℝ :=
  A_L + |χ| * (A_F + B_F * G)
def truncWindowA (M A_L A_F χ a lo hi : ℝ) : ℝ :=
  heatGradientLinftyLinftyConstant / Real.sqrt (lo - a) * M
    + heatGradientLinftyLinftyConstant * (2 * Real.sqrt (hi - a))
        * (A_L + |χ| * A_F)
def truncWindowB (B_F χ a hi : ℝ) : ℝ :=
  heatGradientLinftyLinftyConstant * (2 * Real.sqrt (hi - a)) * |χ| * B_F
/-- Short-window contraction: since `truncWindowB ∝ √(hi−a)`, a short enough window makes the
contraction coefficient `< 1`.  The hypothesis is the definitional product regrouped so a caller can
choose the window length `hi − a` small against the fixed constants `Cg·2|χ|·B_F`. -/
theorem truncWindowB_lt_one_of_sqrt_prod {B_F χ a hi : ℝ}
    (hprod :
      heatGradientLinftyLinftyConstant * (2 * (|χ| * B_F)) * Real.sqrt (hi - a) < 1) :
    truncWindowB B_F χ a hi < 1 := by
  unfold truncWindowB
  calc
    heatGradientLinftyLinftyConstant * (2 * Real.sqrt (hi - a)) * |χ| * B_F
        = heatGradientLinftyLinftyConstant * (2 * (|χ| * B_F)) * Real.sqrt (hi - a) := by ring
    _ < 1 := hprod
def truncWindowAffine
    (M A_L A_F B_F χ a lo hi G : ℝ) : ℝ :=
  truncWindowA M A_L A_F χ a lo hi
    + truncWindowB B_F χ a hi * G
def truncWindowFixedG (M A_L A_F B_F χ a lo hi : ℝ) : ℝ :=
  truncWindowA M A_L A_F χ a lo hi /
    (1 - truncWindowB B_F χ a hi)
theorem affine_fixed_closes {A B : ℝ} (hB : B < 1) :
    A + B * (A / (1 - B)) ≤ A / (1 - B) := by
  have hden_pos : 0 < 1 - B := sub_pos.mpr hB
  have hden_ne : 1 - B ≠ 0 := ne_of_gt hden_pos
  have hEq : A + B * (A / (1 - B)) = A / (1 - B) := by
    field_simp [hden_ne]
    ring
  exact le_of_eq hEq
abbrev IterGradOnWindow
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (lo hi : ℝ) (n : ℕ) (G : ℝ) : Prop :=
  ∀ t, lo ≤ t → t ≤ hi →
    (∀ x : ℝ, |deriv (intervalDomainLift (U n t)) x| ≤ G) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (intervalDomainLift (U n t)) x
theorem IterGradOnWindow.mono
    {U : ℕ → ℝ → intervalDomainPoint → ℝ}
    {lo hi : ℝ} {n : ℕ} {G₁ G₂ : ℝ}
    (hG : G₁ ≤ G₂) (H : IterGradOnWindow U lo hi n G₁) :
    IterGradOnWindow U lo hi n G₂ := by
  intro t htlo hthi
  exact ⟨fun x => ((H t htlo hthi).1 x).trans hG, (H t htlo hthi).2⟩
theorem IterGradOnWindow.glue_left
    {U : ℕ → ℝ → intervalDomainPoint → ℝ}
    {a lo hi G : ℝ} {n : ℕ}
    (Hleft : IterGradOnWindow U a lo n G)
    (Hright : IterGradOnWindow U lo hi n G) :
    IterGradOnWindow U a hi n G := by
  intro t hta hthi
  by_cases htlo : t ≤ lo
  · exact Hleft t hta htlo
  · have hlot : lo ≤ t := le_of_lt (lt_of_not_ge htlo)
    exact Hright t hlot hthi
theorem abs_logistic_sub_chi_flux_le
    {L Fp A_L A_F B_F χ G : ℝ}
    (hL : |L| ≤ A_L)
    (hF : |Fp| ≤ A_F + B_F * G) :
    |L - χ * Fp| ≤ truncWindowSourceCL A_L A_F B_F χ G := by
  unfold truncWindowSourceCL
  calc
    |L - χ * Fp| ≤ |L| + |χ * Fp| := by
      simpa using (abs_sub_le L 0 (χ * Fp))
    _ = |L| + |χ| * |Fp| := by rw [abs_mul]
    _ ≤ A_L + |χ| * (A_F + B_F * G) := by
      exact add_le_add hL (mul_le_mul_of_nonneg_left hF (abs_nonneg χ))
structure TruncatedGradientWindowImplication
    (p : CM2Params)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (M A_L A_F B_F a lo hi G : ℝ) : Prop where
  hM_nonneg : 0 ≤ M
  hAL_nonneg : 0 ≤ A_L
  hAF_nonneg : 0 ≤ A_F
  hBF_nonneg : 0 ≤ B_F
  hG_nonneg : 0 ≤ G
  ha_lt_lo : a < lo
  hlo_le_hi : lo ≤ hi
  hclosed : truncWindowAffine M A_L A_F B_F p.χ₀ a lo hi G ≤ G
  hleft : ∀ n : ℕ, IterGradOnWindow U a lo n G
  hbase : IterGradOnWindow U lo hi 0 G
  hsource_of_grad : ∀ n : ℕ,
    IterGradOnWindow U a hi n G →
      ∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
        |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G
  hkernel_step : ∀ n : ℕ,
    IterGradOnWindow U a hi n G →
    (∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
      |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G) →
      IterGradOnWindow U lo hi (n + 1)
        (truncWindowAffine M A_L A_F B_F p.χ₀ a lo hi G)
theorem truncatedGradientWindow_succ
    {p : CM2Params}
    {U : ℕ → ℝ → intervalDomainPoint → ℝ}
    {Src : ℕ → ℝ → ℝ → ℝ}
    {M A_L A_F B_F a lo hi G : ℝ}
    (W : TruncatedGradientWindowImplication p U Src M A_L A_F B_F a lo hi G)
    {n : ℕ}
    (IH : IterGradOnWindow U lo hi n G) :
    IterGradOnWindow U lo hi (n + 1) G := by
  have HsrcInterval : IterGradOnWindow U a hi n G :=
    IterGradOnWindow.glue_left (W.hleft n) IH
  have Hsrc := W.hsource_of_grad n HsrcInterval
  have Hraw := W.hkernel_step n HsrcInterval Hsrc
  exact IterGradOnWindow.mono W.hclosed Hraw
theorem truncatedGradientWindow_all
    {p : CM2Params}
    {U : ℕ → ℝ → intervalDomainPoint → ℝ}
    {Src : ℕ → ℝ → ℝ → ℝ}
    {M A_L A_F B_F a lo hi G : ℝ}
    (W : TruncatedGradientWindowImplication p U Src M A_L A_F B_F a lo hi G) :
    ∀ n : ℕ, IterGradOnWindow U lo hi n G := by
  intro n
  induction n with
  | zero => exact W.hbase
  | succ n IH => exact truncatedGradientWindow_succ W IH
end Chemotaxis.Paper2.TruncatedGradientWindow
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped BigOperators Topology Real
noncomputable section
namespace Chemotaxis.Paper2.TruncatedGradientWindow
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
theorem gradDuhamel_shifted_sup_bound
    {a t T : ℝ} (_ha : 0 ≤ a) (hat : a < t) (htT : t ≤ T)
    {q : ℝ → ℝ → ℝ}
    (hq_int : ∀ s, Integrable (q s) (intervalMeasure 1))
    {Cq : ℝ} (hCq : 0 ≤ Cq) (hq_sup : ∀ s y, |q s y| ≤ Cq) (x : ℝ)
    (hg_int : IntervalIntegrable
      (fun s : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (q s) z) x) volume a t) :
    |∫ s in a..t, deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (q s) z) x|
      ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt (T - a)) * Cq := by
  let F : ℝ → ℝ := fun s : ℝ =>
    deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) (q s) z) x
  let qshift : ℝ → ℝ → ℝ := fun r : ℝ => q (r + a)
  have hdt_pos : 0 < t - a := sub_pos.mpr hat
  have hdtT : t - a ≤ T - a := sub_le_sub_right htT a
  have hq_int_shift : ∀ r, Integrable (qshift r) (intervalMeasure 1) := by
    intro r; dsimp [qshift]; exact hq_int (r + a)
  have hq_sup_shift : ∀ r y, |qshift r y| ≤ Cq := by
    intro r y; dsimp [qshift]; exact hq_sup (r + a) y
  have hgF_int : IntervalIntegrable F volume a t := by
    simpa [F] using hg_int
  have hF_shift :
      (fun r : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator ((t - a) - r) (qshift r) z) x)
        = fun r : ℝ => F (r + a) := by
    funext r; dsimp [F, qshift]
    rw [show (t - a) - r = t - (r + a) by ring]
  have hg_shift : IntervalIntegrable
      (fun r : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator ((t - a) - r) (qshift r) z) x)
      volume 0 (t - a) := by
    rw [hF_shift]
    simpa using (hgF_int.comp_add_right a)
  have hbound_shift :=
    Chemotaxis.IntervalGradDuhamelBound.gradDuhamel_sup_bound
      (t := t - a) (T := T - a) hdt_pos hdtT
      (q := qshift) hq_int_shift hCq hq_sup_shift x hg_shift
  have hIntegral_shift :
      (∫ r in (0 : ℝ)..(t - a), deriv
        (fun z : ℝ => intervalFullSemigroupOperator ((t - a) - r) (qshift r) z) x)
        = ∫ s in a..t, F s := by
    rw [hF_shift]
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := F) (a := (0 : ℝ)) (b := t - a) a
    rw [zero_add, sub_add_cancel] at hcomp
    exact hcomp
  have hfinal :
      |∫ s in a..t, F s|
        ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt (T - a)) * Cq := by
    rw [← hIntegral_shift]; exact hbound_shift
  simpa [F] using hfinal
end Chemotaxis.Paper2.TruncatedGradientWindow
end
end


