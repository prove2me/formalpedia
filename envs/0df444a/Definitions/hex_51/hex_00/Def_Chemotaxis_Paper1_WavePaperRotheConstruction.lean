-- Prove2me | Definitions.hex_51.hex_00.Def_Chemotaxis_Paper1_WavePaperRotheConstruction
-- name    : Chemotaxis_Paper1_WavePaperRotheConstruction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:06:04.925182+00:00
-- url     : https://prove2.me/theorems/5100d628-64ab-52e1-a2ad-68d0e19c59a8
-- title:
--   Weighted Green sources for an implicit chemotaxis wave step
-- statement:
--   For profiles on $\mathbb R$, let $V$ be the frozen elliptic field associated with $u$. The part of the wave operator other than $W''+cW'$ and the corresponding source for the previous profile $Z$ are
--   $$
--   N_u(W)=-\chi mW^{m-1}V'W'+W\bigl[1-\chi W^{m-1}V-(W^\alpha-\chi W^{m+\gamma-1})\bigr],\qquad N_u(W)+\lambda Z.
--   $$
--   The weighted source class uses the exponent $\beta=m-1$ for $1<m<2$ and $\beta=1$ for $m=1$ or $m\ge2$. Its auxiliary bounds are $0<\beta\le1$. Write $b(x)=\min\{M,e^{-\kappa x}\}$. The spatial truncation replaces the profile values inside powers by their projection onto $[0,b(x)]$ and leaves the linear transport on the genuine profile. The truncated wave operator adds $W''+cW'$ to this modified nonlinearity, and the implicit residual subtracts $h$ times that operator from $W$. The source map evaluates the modified nonlinearity at the Green convolution of the input source and adds $\lambda Z$. If $M\ge0$ and the convolution lies in $[0,b(x)]$ at every $x$, this map agrees with the untruncated source evaluated at that convolution. The local weighted Hölder source class imposes no common modulus at $-\infty$. A separate global Hölder bound consists of constants $C,H\ge0$ with $|f(x)|\le C$ for every $x$ and $|f(x)-f(y)|\le H|x-y|^\beta$ for every $x,y$.
--
--   The auxiliary estimates control the projection and its powers, Lipschitz moduli for powers of exponent at least one on $[0,M]$, and Hölder moduli for powers of exponent between zero and one on nonnegative arguments. They also control the variation of $b$ for $\kappa,M\ge0$, including the local bound $\kappa e^\kappa M|x-y|$ when $|x-y|\le1$. Further facts concern Green integrability, weighted bounds for the convolution and its derivative, local compactness and continuity of the source map, fixed-source regularity, and upper-barrier criteria. Together these objects formulate the implicit step as a fixed-point problem for the source in the topology of local uniform convergence and distinguish the truncated equation from its untruncated counterpart.
-- source:
--   Chemotaxis/Paper1/WavePaperRotheConstruction.lean, lines 49-4454, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Definitions.hex_83.hex_2f.Def_Chemotaxis_Paper1_WaveConvRepr
import Definitions.hex_73.hex_54.Def_Chemotaxis_Paper1_WaveFluxIBP
import Definitions.hex_80.hex_f6.Def_Chemotaxis_Paper1_WaveRotheC1
import Definitions.hex_98.hex_07.Def_Chemotaxis_Paper1_WaveRotheConcrete
import Definitions.hex_54.hex_20.Def_Chemotaxis_Paper1_WaveRotheGreenRegularity
import Definitions.hex_bf.hex_b4.Def_Chemotaxis_Paper1_WaveRotheHelly
import Definitions.hex_70.hex_e5.Def_Chemotaxis_Paper1_WaveRotheTrap
import Definitions.hex_a4.hex_56.Def_Chemotaxis_Paper1_WaveRotheTrunc
import Definitions.hex_63.hex_8b.Def_Chemotaxis_Paper1_WaveSuperBarrier
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- The non-`W'' + cW'` part of the expanded paper wave operator. -/
def paperStepNonlinearity (p : CMParams) (u W : ℝ → ℝ) (x : ℝ) : ℝ :=
  let V := frozenElliptic p u
  (-p.χ * p.m * (W x) ^ (p.m - 1) * deriv V x * deriv W x
    + W x * (1 - p.χ * (W x) ^ (p.m - 1) * V x
      - ((W x) ^ p.α - p.χ * (W x) ^ (p.m + p.γ - 1))))
/-- The Green source for the paper implicit Euler step. -/
def paperStepSource
    (p : CMParams) (_c lam : ℝ) (u Z W : ℝ → ℝ) (x : ℝ) : ℝ :=
  paperStepNonlinearity p u W x + lam * Z x
/-- The Hölder exponent used by the weighted source box.

The endpoint `m = 1` is Lipschitz, not exponent zero.  For `1 < m < 2` the
power `s^(m-1)` is only `(m-1)`-Hölder at zero, and for `m ≥ 2` the bounded
interval gives a Lipschitz modulus. -/
def paperWeightedHolderExponent (p : CMParams) : ℝ :=
  if p.m = 1 then 1 else if p.m < 2 then p.m - 1 else 1
theorem paperWeightedHolderExponent_pos (p : CMParams) :
    0 < paperWeightedHolderExponent p := by
  unfold paperWeightedHolderExponent
  by_cases hm1 : p.m = 1
  · rw [if_pos hm1]
    norm_num
  · rw [if_neg hm1]
    by_cases hm2 : p.m < 2
    · rw [if_pos hm2]
      exact sub_pos.mpr (lt_of_le_of_ne p.hm (Ne.symm hm1))
    · rw [if_neg hm2]
      norm_num
theorem paperWeightedHolderExponent_le_one (p : CMParams) :
    paperWeightedHolderExponent p ≤ 1 := by
  unfold paperWeightedHolderExponent
  by_cases hm1 : p.m = 1
  · rw [if_pos hm1]
  · rw [if_neg hm1]
    by_cases hm2 : p.m < 2
    · rw [if_pos hm2]
      linarith
    · rw [if_neg hm2]
/-- Spatial clamp to `[0, upperBarrier κ M x]`. -/
def paperWeightedClamp (κ M : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  clampIcc (upperBarrier κ M x) (W x)
/-- The non-`W'' + cW'` part of the spatially truncated paper wave operator.

The linear transport still uses the genuine Green profile `W`; only the spatial
profile values inside the powers are clamped to `[0, upperBarrier κ M x]`. -/
def paperStepTruncatedNonlinearity
    (p : CMParams) (_c M κ : ℝ) (u W : ℝ → ℝ) (x : ℝ) : ℝ :=
  let Θ : ℝ → ℝ := paperWeightedClamp κ M W
  let V : ℝ → ℝ := frozenElliptic p u
  (-p.χ * p.m * (Θ x) ^ (p.m - 1) * deriv V x * deriv W x
    + Θ x * (1 - p.χ * (Θ x) ^ (p.m - 1) * V x
      - ((Θ x) ^ p.α - p.χ * (Θ x) ^ (p.m + p.γ - 1))))
/-- The spatially truncated paper wave operator used only for the non-circular
source-box maximum principle. -/
def paperWaveOperator_truncated
    (p : CMParams) (c M κ : ℝ) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x =>
    iteratedDeriv 2 W x + c * deriv W x +
      paperStepTruncatedNonlinearity p c M κ u W x
/-- The implicit Euler residual for the spatially truncated paper operator. -/
def paperImplicitStepOp_truncated
    (p : CMParams) (c h M κ : ℝ) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => W x - h * paperWaveOperator_truncated p c M κ u W x
@[simp] theorem paperImplicitStepOp_truncated_apply
    (p : CMParams) (c h M κ : ℝ) (u W : ℝ → ℝ) (x : ℝ) :
    paperImplicitStepOp_truncated p c h M κ u W x =
      W x - h * paperWaveOperator_truncated p c M κ u W x := rfl
/-- The local weighted-Hölder source-space box.

This is the compact-open Schauder set actually needed for the fixed-source
equation.  It deliberately carries no condition at `-∞`: a shared left-tail
modulus is not preserved by a Rothe orbit, while the three fields below are
closed under local-uniform convergence and give local Arzelà--Ascoli
compactness. -/
structure PaperLocalHolderSourceBox
    (κ M β B H : ℝ) (R : ℝ → ℝ) : Prop where
  cont : Continuous R
  bound : ∀ x, |R x| ≤ B * upperBarrier κ M x
  holder : ∀ x y, |R x - R y| ≤ H * |x - y| ^ β
/-- The paper source with the Green profile spatially clamped to
`[0, upperBarrier κ M x]`. -/
def paperStepSource_truncated
    (p : CMParams) (c lam M κ : ℝ) (u Z R : ℝ → ℝ) (x : ℝ) : ℝ :=
  let W : ℝ → ℝ := fun y => greenConv c lam R y
  paperStepTruncatedNonlinearity p c M κ u W x + lam * Z x
/-- The weighted fixed-source map on source profiles. -/
def paperFixedSourceMap
    (p : CMParams) (c lam M κ : ℝ) (u Z : ℝ → ℝ) (R : ℝ → ℝ) : ℝ → ℝ :=
  paperStepSource_truncated p c lam M κ u Z R
/-- On a profile already trapped by the spatial upper barrier, the weighted
truncated paper source is the genuine paper source. -/
theorem paperStepSource_truncated_eq_paperStepSource_of_Icc
    (p : CMParams) {c lam M κ : ℝ} {u Z R : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hW : ∀ x,
      (fun y => greenConv c lam R y) x ∈ Set.Icc (0 : ℝ) (upperBarrier κ M x)) :
    paperFixedSourceMap p c lam M κ u Z R =
      paperStepSource p c lam u Z (fun x => greenConv c lam R x) := by
  funext x
  have hclamp :
      clampIcc (upperBarrier κ M x) (greenConv c lam R x) =
        greenConv c lam R x := by
    exact (clampIcc_eqOn_Icc (M := upperBarrier κ M x)
      (upperBarrier_nonneg hM x)) (hW x)
  unfold paperFixedSourceMap paperStepSource_truncated paperStepTruncatedNonlinearity
    paperWeightedClamp paperStepSource paperStepNonlinearity
  dsimp only
  rw [hclamp]
theorem paperWeightedClamp_mem_Icc
    {κ M : ℝ} {W : ℝ → ℝ} (hM : 0 ≤ M) (x : ℝ) :
    paperWeightedClamp κ M W x ∈
      Set.Icc (0 : ℝ) (upperBarrier κ M x) := by
  unfold paperWeightedClamp
  exact clampIcc_mem_Icc (upperBarrier_nonneg hM x) (W x)
theorem paperWeightedClamp_eq_upperBarrier_of_upper_le
    {κ M : ℝ} {W : ℝ → ℝ} (hM : 0 ≤ M) {x : ℝ}
    (hx : upperBarrier κ M x ≤ W x) :
    paperWeightedClamp κ M W x = upperBarrier κ M x := by
  unfold paperWeightedClamp clampIcc
  rw [min_eq_left hx, max_eq_right (upperBarrier_nonneg hM x)]
theorem paperWeightedClamp_eq_zero_of_nonpos
    {κ M : ℝ} {W : ℝ → ℝ} (hM : 0 ≤ M) {x : ℝ}
    (hx : W x ≤ 0) :
    paperWeightedClamp κ M W x = 0 := by
  unfold paperWeightedClamp clampIcc
  have hWU : W x ≤ upperBarrier κ M x :=
    le_trans hx (upperBarrier_nonneg hM x)
  rw [min_eq_right hWU, max_eq_left hx]
theorem paperWeightedClamp_rpow_abs_le_M
    {κ M a : ℝ} {W : ℝ → ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (x : ℝ) :
    |(paperWeightedClamp κ M W x) ^ a| ≤ M ^ a := by
  have hmem := paperWeightedClamp_mem_Icc (κ := κ) (M := M) (W := W) hM x
  have hθM : paperWeightedClamp κ M W x ≤ M :=
    le_trans hmem.2 (upperBarrier_le_M κ M x)
  have hpownn : 0 ≤ (paperWeightedClamp κ M W x) ^ a :=
    Real.rpow_nonneg hmem.1 a
  rw [abs_of_nonneg hpownn]
  exact Real.rpow_le_rpow hmem.1 hθM ha
theorem rpow_abs_sub_le_lip_on_Icc
    {a M s t : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M)
    (hs : s ∈ Set.Icc (0 : ℝ) M) (ht : t ∈ Set.Icc (0 : ℝ) M) :
    |s ^ a - t ^ a| ≤ rpowLip a M * |s - t| := by
  have hLip := rpow_m_lipschitz_on_Icc (m := a) (M := M) ha hM
  have hL0 : 0 ≤ rpowLip a M := rpowLip_nonneg ha hM
  have hdist := hLip hs ht
  rw [edist_dist, edist_dist] at hdist
  have hd : dist (s ^ a) (t ^ a) ≤
      (Real.toNNReal (rpowLip a M) : ℝ) * dist s t := by
    have := hdist
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this
  rw [Real.coe_toNNReal _ hL0] at hd
  simpa [Real.dist_eq] using hd
theorem rpow_abs_sub_le_abs_sub_rpow
    {a s t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) :
    |s ^ a - t ^ a| ≤ |s - t| ^ a := by
  by_cases hst : s ≤ t
  · have hdiff0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hmono : s ^ a ≤ t ^ a := Real.rpow_le_rpow hs0 hst ha0
    have hconc :
        (s + (t - s)) ^ a ≤ s ^ a + (t - s) ^ a :=
      rpow_add_le_add_rpow hs0 hdiff0 ha0 ha1
    have ht_eq : s + (t - s) = t := by ring
    have hsub : t ^ a - s ^ a ≤ (t - s) ^ a := by
      rw [ht_eq] at hconc
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
    have habs : |s - t| = t - s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    simpa [habs] using hsub
  · have hts : t ≤ s := le_of_not_ge hst
    have hdiff0 : 0 ≤ s - t := sub_nonneg.mpr hts
    have hmono : t ^ a ≤ s ^ a := Real.rpow_le_rpow ht0 hts ha0
    have hconc :
        (t + (s - t)) ^ a ≤ t ^ a + (s - t) ^ a :=
      rpow_add_le_add_rpow ht0 hdiff0 ha0 ha1
    have hs_eq : t + (s - t) = s := by ring
    have hsub : s ^ a - t ^ a ≤ (s - t) ^ a := by
      rw [hs_eq] at hconc
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    have habs : |s - t| = s - t := abs_of_nonneg hdiff0
    simpa [habs] using hsub
theorem upperBarrier_shift_le_exp_abs_mul
    {κ M x y : ℝ} (hκ : 0 ≤ κ) (hM : 0 ≤ M) :
    upperBarrier κ M y ≤
      Real.exp (κ * |x - y|) * upperBarrier κ M x := by
  by_cases hxM : M ≤ Real.exp (-κ * x)
  · rw [upperBarrier_eq_M_of_le_exp hxM]
    have hC : 1 ≤ Real.exp (κ * |x - y|) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hκ (abs_nonneg _))
    calc
      upperBarrier κ M y ≤ M := upperBarrier_le_M κ M y
      _ = 1 * M := by ring
      _ ≤ Real.exp (κ * |x - y|) * M :=
        mul_le_mul_of_nonneg_right hC hM
  · have hxexp : Real.exp (-κ * x) ≤ M := (not_le.mp hxM).le
    rw [upperBarrier_eq_exp_of_exp_le hxexp]
    have hxy : x - y ≤ |x - y| := le_abs_self (x - y)
    have hmul : κ * (x - y) ≤ κ * |x - y| :=
      mul_le_mul_of_nonneg_left hxy hκ
    have hexp_arg : -κ * y ≤ κ * |x - y| + -κ * x := by
      linarith
    calc
      upperBarrier κ M y ≤ Real.exp (-κ * y) := upperBarrier_le_exp κ M y
      _ ≤ Real.exp (κ * |x - y| + -κ * x) :=
        Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (κ * |x - y|) * Real.exp (-κ * x) := by
        rw [Real.exp_add]
theorem exp_sub_one_le_self_mul_exp (t : ℝ) :
    Real.exp t - 1 ≤ t * Real.exp t := by
  have hsmall : 1 - Real.exp (-t) ≤ t := by
    have h := Real.add_one_le_exp (-t)
    linarith
  have hrewrite : Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) := by
    rw [mul_sub, ← Real.exp_add]
    rw [show t + -t = 0 by ring, Real.exp_zero]
    ring
  rw [hrewrite]
  calc
    Real.exp t * (1 - Real.exp (-t)) ≤ Real.exp t * t :=
      mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
    _ = t * Real.exp t := by ring
theorem upperBarrier_abs_sub_le_local
    {κ M x y : ℝ} (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hxy : |x - y| ≤ 1) :
    |upperBarrier κ M x - upperBarrier κ M y| ≤
      (κ * Real.exp κ * M) * |x - y| := by
  set d : ℝ := |x - y| with hd
  have hd0 : 0 ≤ d := by simp [hd]
  have htd0 : 0 ≤ κ * d := mul_nonneg hκ hd0
  have htd_le : κ * d ≤ κ := by
    calc
      κ * d ≤ κ * 1 := mul_le_mul_of_nonneg_left (by simpa [hd] using hxy) hκ
      _ = κ := by ring
  have hexp_minus :
      Real.exp (κ * d) - 1 ≤ κ * d * Real.exp κ := by
    calc
      Real.exp (κ * d) - 1 ≤ (κ * d) * Real.exp (κ * d) :=
        exp_sub_one_le_self_mul_exp (κ * d)
      _ ≤ (κ * d) * Real.exp κ := by
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr htd_le) htd0
      _ = κ * d * Real.exp κ := by ring
  have hminus_nonneg : 0 ≤ Real.exp (κ * d) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp htd0)
  have hkde_nonneg : 0 ≤ κ * d * Real.exp κ := by positivity
  have hUx0 : 0 ≤ upperBarrier κ M x := upperBarrier_nonneg hM x
  have hUy0 : 0 ≤ upperBarrier κ M y := upperBarrier_nonneg hM y
  have hUxM : upperBarrier κ M x ≤ M := upperBarrier_le_M κ M x
  have hUyM : upperBarrier κ M y ≤ M := upperBarrier_le_M κ M y
  have hyx :
      upperBarrier κ M y - upperBarrier κ M x ≤
        (κ * Real.exp κ * M) * d := by
    have hshift := upperBarrier_shift_le_exp_abs_mul
      (κ := κ) (M := M) (x := x) (y := y) hκ hM
    have hstep :
        upperBarrier κ M y - upperBarrier κ M x ≤
          (Real.exp (κ * d) - 1) * upperBarrier κ M x := by
      calc
        upperBarrier κ M y - upperBarrier κ M x
            ≤ Real.exp (κ * d) * upperBarrier κ M x -
                upperBarrier κ M x := by
              exact sub_le_sub_right (by simpa [hd] using hshift) _
        _ = (Real.exp (κ * d) - 1) * upperBarrier κ M x := by ring
    calc
      upperBarrier κ M y - upperBarrier κ M x
          ≤ (Real.exp (κ * d) - 1) * upperBarrier κ M x := hstep
      _ ≤ (κ * d * Real.exp κ) * upperBarrier κ M x := by
            exact mul_le_mul_of_nonneg_right hexp_minus hUx0
      _ ≤ (κ * d * Real.exp κ) * M := by
            exact mul_le_mul_of_nonneg_left hUxM hkde_nonneg
      _ = (κ * Real.exp κ * M) * d := by ring
  have hxy' :
      upperBarrier κ M x - upperBarrier κ M y ≤
        (κ * Real.exp κ * M) * d := by
    have hshift := upperBarrier_shift_le_exp_abs_mul
      (κ := κ) (M := M) (x := y) (y := x) hκ hM
    have hstep :
        upperBarrier κ M x - upperBarrier κ M y ≤
          (Real.exp (κ * d) - 1) * upperBarrier κ M y := by
      calc
        upperBarrier κ M x - upperBarrier κ M y
            ≤ Real.exp (κ * d) * upperBarrier κ M y -
                upperBarrier κ M y := by
              have hsym : |y - x| = d := by
                rw [hd, abs_sub_comm]
              exact sub_le_sub_right (by simpa [hsym] using hshift) _
        _ = (Real.exp (κ * d) - 1) * upperBarrier κ M y := by ring
    calc
      upperBarrier κ M x - upperBarrier κ M y
          ≤ (Real.exp (κ * d) - 1) * upperBarrier κ M y := hstep
      _ ≤ (κ * d * Real.exp κ) * upperBarrier κ M y := by
            exact mul_le_mul_of_nonneg_right hexp_minus hUy0
      _ ≤ (κ * d * Real.exp κ) * M := by
            exact mul_le_mul_of_nonneg_left hUyM hkde_nonneg
      _ = (κ * Real.exp κ * M) * d := by ring
  rw [abs_le]
  constructor
  · have := hyx
    linarith
  · simpa [hd] using hxy'
/-- A real function with a uniform absolute bound and a global Hölder modulus. -/
structure HolderQuant (β : ℝ) (f : ℝ → ℝ) where
  C : ℝ
  H : ℝ
  C_nonneg : 0 ≤ C
  H_nonneg : 0 ≤ H
  bound : ∀ x, |f x| ≤ C
  holder : ∀ x y, |f x - f y| ≤ H * |x - y| ^ β
structure HolderBudget where
  C : ℝ
  H : ℝ
  C_nonneg : 0 ≤ C
  H_nonneg : 0 ≤ H
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
namespace HolderBudget
def const (a : ℝ) : HolderBudget where
  C := |a|
  H := 0
  C_nonneg := abs_nonneg a
  H_nonneg := le_rfl
def add (hf hg : HolderBudget) : HolderBudget where
  C := hf.C + hg.C
  H := hf.H + hg.H
  C_nonneg := add_nonneg hf.C_nonneg hg.C_nonneg
  H_nonneg := add_nonneg hf.H_nonneg hg.H_nonneg
def neg (hf : HolderBudget) : HolderBudget := hf
def sub (hf hg : HolderBudget) : HolderBudget :=
  hf.add hg.neg
def const_mul (a : ℝ) (hf : HolderBudget) : HolderBudget where
  C := |a| * hf.C
  H := |a| * hf.H
  C_nonneg := mul_nonneg (abs_nonneg a) hf.C_nonneg
  H_nonneg := mul_nonneg (abs_nonneg a) hf.H_nonneg
def mul (hf hg : HolderBudget) : HolderBudget where
  C := hf.C * hg.C
  H := hf.C * hg.H + hg.C * hf.H
  C_nonneg := mul_nonneg hf.C_nonneg hg.C_nonneg
  H_nonneg :=
    add_nonneg (mul_nonneg hf.C_nonneg hg.H_nonneg)
      (mul_nonneg hg.C_nonneg hf.H_nonneg)
end HolderBudget
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
namespace HolderQuant
def const (β a : ℝ) : HolderQuant β (fun _ : ℝ => a) where
  C := |a|
  H := 0
  C_nonneg := abs_nonneg a
  H_nonneg := le_rfl
  bound := by intro x; simp
  holder := by intro x y; simp
def add {β : ℝ} {f g : ℝ → ℝ}
    (hf : HolderQuant β f) (hg : HolderQuant β g) :
    HolderQuant β (fun x => f x + g x) where
  C := hf.C + hg.C
  H := hf.H + hg.H
  C_nonneg := add_nonneg hf.C_nonneg hg.C_nonneg
  H_nonneg := add_nonneg hf.H_nonneg hg.H_nonneg
  bound := by
    intro x
    calc
      |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
      _ ≤ hf.C + hg.C := add_le_add (hf.bound x) (hg.bound x)
  holder := by
    intro x y
    calc
      |(f x + g x) - (f y + g y)|
          = |(f x - f y) + (g x - g y)| := by ring_nf
      _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
      _ ≤ hf.H * |x - y| ^ β + hg.H * |x - y| ^ β :=
        add_le_add (hf.holder x y) (hg.holder x y)
      _ = (hf.H + hg.H) * |x - y| ^ β := by ring
def neg {β : ℝ} {f : ℝ → ℝ} (hf : HolderQuant β f) :
    HolderQuant β (fun x => -f x) where
  C := hf.C
  H := hf.H
  C_nonneg := hf.C_nonneg
  H_nonneg := hf.H_nonneg
  bound := by intro x; simpa using hf.bound x
  holder := by
    intro x y
    have hdiff : (-f x) - (-f y) = -(f x - f y) := by ring
    rw [hdiff, abs_neg]
    exact hf.holder x y
def sub {β : ℝ} {f g : ℝ → ℝ}
    (hf : HolderQuant β f) (hg : HolderQuant β g) :
    HolderQuant β (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
def const_mul {β a : ℝ} {f : ℝ → ℝ} (hf : HolderQuant β f) :
    HolderQuant β (fun x => a * f x) where
  C := |a| * hf.C
  H := |a| * hf.H
  C_nonneg := mul_nonneg (abs_nonneg a) hf.C_nonneg
  H_nonneg := mul_nonneg (abs_nonneg a) hf.H_nonneg
  bound := by
    intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.bound x) (abs_nonneg a)
  holder := by
    intro x y
    rw [← mul_sub, abs_mul]
    calc
      |a| * |f x - f y| ≤ |a| * (hf.H * |x - y| ^ β) :=
        mul_le_mul_of_nonneg_left (hf.holder x y) (abs_nonneg a)
      _ = |a| * hf.H * |x - y| ^ β := by ring
def mul {β : ℝ} {f g : ℝ → ℝ}
    (hf : HolderQuant β f) (hg : HolderQuant β g) :
    HolderQuant β (fun x => f x * g x) where
  C := hf.C * hg.C
  H := hf.C * hg.H + hg.C * hf.H
  C_nonneg := mul_nonneg hf.C_nonneg hg.C_nonneg
  H_nonneg :=
    add_nonneg (mul_nonneg hf.C_nonneg hg.H_nonneg)
      (mul_nonneg hg.C_nonneg hf.H_nonneg)
  bound := by
    intro x
    rw [abs_mul]
    exact mul_le_mul (hf.bound x) (hg.bound x)
      (abs_nonneg _) hf.C_nonneg
  holder := by
    intro x y
    have hsplit :
        f x * g x - f y * g y =
          f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [hsplit]
    calc
      |f x * (g x - g y) + g y * (f x - f y)|
          ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
      _ = |f x| * |g x - g y| + |g y| * |f x - f y| := by
        rw [abs_mul, abs_mul]
      _ ≤ hf.C * (hg.H * |x - y| ^ β) +
            hg.C * (hf.H * |x - y| ^ β) := by
        exact add_le_add
          (mul_le_mul (hf.bound x) (hg.holder x y)
            (abs_nonneg _) hf.C_nonneg)
          (mul_le_mul (hg.bound y) (hf.holder x y)
            (abs_nonneg _) hg.C_nonneg)
      _ = (hf.C * hg.H + hg.C * hf.H) * |x - y| ^ β := by ring
def inflate {β : ℝ} {f : ℝ → ℝ} (hf : HolderQuant β f)
    {C' H' : ℝ} (hC' : 0 ≤ C') (hH' : 0 ≤ H')
    (hC : hf.C ≤ C') (hH : hf.H ≤ H') :
    HolderQuant β f where
  C := C'
  H := H'
  C_nonneg := hC'
  H_nonneg := hH'
  bound := by
    intro x
    exact le_trans (hf.bound x) hC
  holder := by
    intro x y
    calc
      |f x - f y| ≤ hf.H * |x - y| ^ β := hf.holder x y
      _ ≤ H' * |x - y| ^ β :=
        mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg (abs_nonneg _) β)
end HolderQuant
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
theorem abs_sub_le_two_bounds {f : ℝ → ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) (x y : ℝ) :
    |f x - f y| ≤ 2 * C := by
  calc
    |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
    _ ≤ C + C := add_le_add (hf x) (hf y)
    _ = 2 * C := by ring
/-- A bounded Lipschitz estimate is a global β-Hölder estimate for `0 < β ≤ 1`. -/
theorem holder_of_lipschitz_of_bounded
    {β L C : ℝ} {f : ℝ → ℝ}
    (hβpos : 0 < β) (hβle : β ≤ 1) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hbound : ∀ x, |f x| ≤ C)
    (hlip : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    ∀ x y, |f x - f y| ≤ max L (2 * C) * |x - y| ^ β := by
  intro x y
  set d : ℝ := |x - y| with hd
  have hd0 : 0 ≤ d := by simp [hd]
  have hcoefL : L ≤ max L (2 * C) := le_max_left _ _
  have hcoefC : 2 * C ≤ max L (2 * C) := le_max_right _ _
  by_cases hdle : d ≤ 1
  · have hd_pow_ge : d ≤ d ^ β := by
      by_cases hdz : d = 0
      · rw [hdz]
        exact Real.rpow_nonneg (le_refl 0) β
      · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdz)
        calc
          d = d ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ d ^ β := by
            exact Real.rpow_le_rpow_of_exponent_ge hdpos hdle hβle
    calc
      |f x - f y| ≤ L * d := by simpa [hd] using hlip x y
      _ ≤ L * d ^ β := mul_le_mul_of_nonneg_left hd_pow_ge hL
      _ ≤ max L (2 * C) * d ^ β :=
        mul_le_mul_of_nonneg_right hcoefL (Real.rpow_nonneg hd0 β)
  · have hone_le_d : 1 ≤ d := le_of_not_ge hdle
    have hone_le_pow : 1 ≤ d ^ β := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ β := by rw [Real.one_rpow]
        _ ≤ d ^ β := Real.rpow_le_rpow zero_le_one hone_le_d hβpos.le
    calc
      |f x - f y| ≤ 2 * C := abs_sub_le_two_bounds hC hbound x y
      _ ≤ max L (2 * C) := hcoefC
      _ ≤ max L (2 * C) * d ^ β := by
        have hcoef_nonneg : 0 ≤ max L (2 * C) :=
          le_trans hL hcoefL
        calc
          max L (2 * C) = max L (2 * C) * 1 := by ring
          _ ≤ max L (2 * C) * d ^ β :=
            mul_le_mul_of_nonneg_left hone_le_pow hcoef_nonneg
/-- A bounded locally-Lipschitz estimate on unit spatial scales is a global
β-Hölder estimate for `0 < β ≤ 1`. -/
theorem holder_of_local_lipschitz_of_bounded
    {β L C : ℝ} {f : ℝ → ℝ}
    (hβpos : 0 < β) (hβle : β ≤ 1) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hbound : ∀ x, |f x| ≤ C)
    (hlip : ∀ x y, |x - y| ≤ 1 → |f x - f y| ≤ L * |x - y|) :
    ∀ x y, |f x - f y| ≤ max L (2 * C) * |x - y| ^ β := by
  intro x y
  set d : ℝ := |x - y| with hd
  have hd0 : 0 ≤ d := by simp [hd]
  have hcoefL : L ≤ max L (2 * C) := le_max_left _ _
  have hcoefC : 2 * C ≤ max L (2 * C) := le_max_right _ _
  by_cases hdle : d ≤ 1
  · have hd_pow_ge : d ≤ d ^ β := by
      by_cases hdz : d = 0
      · rw [hdz]
        exact Real.rpow_nonneg (le_refl 0) β
      · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdz)
        calc
          d = d ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ d ^ β := by
            exact Real.rpow_le_rpow_of_exponent_ge hdpos hdle hβle
    calc
      |f x - f y| ≤ L * d := by
        simpa [hd] using hlip x y (by simpa [hd] using hdle)
      _ ≤ L * d ^ β := mul_le_mul_of_nonneg_left hd_pow_ge hL
      _ ≤ max L (2 * C) * d ^ β :=
        mul_le_mul_of_nonneg_right hcoefL (Real.rpow_nonneg hd0 β)
  · have hone_le_d : 1 ≤ d := le_of_not_ge hdle
    have hone_le_pow : 1 ≤ d ^ β := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ β := by rw [Real.one_rpow]
        _ ≤ d ^ β := Real.rpow_le_rpow zero_le_one hone_le_d hβpos.le
    calc
      |f x - f y| ≤ 2 * C := abs_sub_le_two_bounds hC hbound x y
      _ ≤ max L (2 * C) := hcoefC
      _ ≤ max L (2 * C) * d ^ β := by
        have hcoef_nonneg : 0 ≤ max L (2 * C) :=
          le_trans hL hcoefL
        calc
          max L (2 * C) = max L (2 * C) * 1 := by ring
          _ ≤ max L (2 * C) * d ^ β :=
            mul_le_mul_of_nonneg_left hone_le_pow hcoef_nonneg
theorem abs_sub_le_of_deriv_abs_le_core
    {f : ℝ → ℝ} {A : ℝ}
    (hf : Differentiable ℝ f) (hderiv : ∀ x, |deriv f x| ≤ A) :
    ∀ x y, |f x - f y| ≤ A * |x - y| := by
  intro x y
  have h :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (G := ℝ) (f := f) (s := Set.univ)
      (x := y) (y := x)
      (fun z _hz => hf z)
      (fun z _hz => by simpa [Real.norm_eq_abs] using hderiv z)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs, abs_sub_comm] using h
structure LocalLipQuant (f : ℝ → ℝ) where
  C : ℝ
  L : ℝ
  C_nonneg : 0 ≤ C
  L_nonneg : 0 ≤ L
  bound : ∀ x, |f x| ≤ C
  local_lip : ∀ x y, |x - y| ≤ 1 → |f x - f y| ≤ L * |x - y|
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
namespace LocalLipQuant
def toHolder
    {β : ℝ} {f : ℝ → ℝ} (q : LocalLipQuant f)
    (hβpos : 0 < β) (hβle : β ≤ 1) :
    HolderQuant β f where
  C := q.C
  H := max q.L (2 * q.C)
  C_nonneg := q.C_nonneg
  H_nonneg := le_trans q.L_nonneg (le_max_left _ _)
  bound := q.bound
  holder :=
    holder_of_local_lipschitz_of_bounded hβpos hβle q.L_nonneg q.C_nonneg
      q.bound q.local_lip
def of_lipschitz
    {C L : ℝ} {f : ℝ → ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hbound : ∀ x, |f x| ≤ C)
    (hlip : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    LocalLipQuant f where
  C := C
  L := L
  C_nonneg := hC
  L_nonneg := hL
  bound := hbound
  local_lip := fun x y _ => hlip x y
end LocalLipQuant
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
def upperBarrier_localLipQuant
    {κ M : ℝ} (hκ : 0 ≤ κ) (hM : 0 ≤ M) :
    LocalLipQuant (upperBarrier κ M) where
  C := M
  L := κ * Real.exp κ * M
  C_nonneg := hM
  L_nonneg := by positivity
  bound := by
    intro x
    rw [abs_of_nonneg (upperBarrier_nonneg hM x)]
    exact upperBarrier_le_M κ M x
  local_lip := fun x y hxy => upperBarrier_abs_sub_le_local hκ hM hxy
theorem paperWeightedClamp_abs_sub_le
    {κ M : ℝ} {W : ℝ → ℝ} (x y : ℝ) :
    |paperWeightedClamp κ M W x - paperWeightedClamp κ M W y| ≤
      |upperBarrier κ M x - upperBarrier κ M y| + |W x - W y| := by
  unfold paperWeightedClamp clampIcc
  have hmax := abs_max_sub_max_le_max (0 : ℝ)
    (min (upperBarrier κ M x) (W x)) (0 : ℝ)
    (min (upperBarrier κ M y) (W y))
  have hmin := abs_min_sub_min_le_max (upperBarrier κ M x) (W x)
    (upperBarrier κ M y) (W y)
  calc
    |max 0 (min (upperBarrier κ M x) (W x)) -
        max 0 (min (upperBarrier κ M y) (W y))|
        ≤ max |(0 : ℝ) - 0|
            |min (upperBarrier κ M x) (W x) -
              min (upperBarrier κ M y) (W y)| := hmax
    _ = |min (upperBarrier κ M x) (W x) -
          min (upperBarrier κ M y) (W y)| := by simp
    _ ≤ max |upperBarrier κ M x - upperBarrier κ M y| |W x - W y| := hmin
    _ ≤ |upperBarrier κ M x - upperBarrier κ M y| + |W x - W y| := by
      exact max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
def paperWeightedClamp_localLipQuant
    {κ M : ℝ} {W : ℝ → ℝ} (hM : 0 ≤ M)
    (hU : LocalLipQuant (upperBarrier κ M)) (hW : LocalLipQuant W) :
    LocalLipQuant (fun x => paperWeightedClamp κ M W x) where
  C := M
  L := hU.L + hW.L
  C_nonneg := hM
  L_nonneg := add_nonneg hU.L_nonneg hW.L_nonneg
  bound := by
    intro x
    have hmem := paperWeightedClamp_mem_Icc (κ := κ) (M := M) (W := W) hM x
    rw [abs_of_nonneg hmem.1]
    exact le_trans hmem.2 (upperBarrier_le_M κ M x)
  local_lip := by
    intro x y hxy
    calc
      |paperWeightedClamp κ M W x - paperWeightedClamp κ M W y|
          ≤ |upperBarrier κ M x - upperBarrier κ M y| + |W x - W y| :=
        paperWeightedClamp_abs_sub_le x y
      _ ≤ hU.L * |x - y| + hW.L * |x - y| :=
        add_le_add (hU.local_lip x y hxy) (hW.local_lip x y hxy)
      _ = (hU.L + hW.L) * |x - y| := by ring
def HolderQuant.of_lipschitz
    {β C L : ℝ} {f : ℝ → ℝ}
    (hβpos : 0 < β) (hβle : β ≤ 1)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hbound : ∀ x, |f x| ≤ C)
    (hlip : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    HolderQuant β f where
  C := C
  H := max L (2 * C)
  C_nonneg := hC
  H_nonneg := le_trans hL (le_max_left _ _)
  bound := hbound
  holder := holder_of_lipschitz_of_bounded hβpos hβle hL hC hbound hlip
def HolderQuant.rpow_lipschitz_on_Icc
    {β a M : ℝ} {f : ℝ → ℝ}
    (hf : HolderQuant β f) (ha : 1 ≤ a) (hM : 0 ≤ M)
    (hrange : ∀ x, f x ∈ Set.Icc (0 : ℝ) M) :
    HolderQuant β (fun x => (f x) ^ a) where
  C := M ^ a
  H := rpowLip a M * hf.H
  C_nonneg := Real.rpow_nonneg hM a
  H_nonneg := mul_nonneg (rpowLip_nonneg ha hM) hf.H_nonneg
  bound := by
    intro x
    have hx := hrange x
    have hpownn : 0 ≤ (f x) ^ a := Real.rpow_nonneg hx.1 a
    rw [abs_of_nonneg hpownn]
    exact Real.rpow_le_rpow hx.1 hx.2 (by linarith)
  holder := by
    intro x y
    have hL0 : 0 ≤ rpowLip a M := rpowLip_nonneg ha hM
    calc
      |(f x) ^ a - (f y) ^ a|
          ≤ rpowLip a M * |f x - f y| :=
        rpow_abs_sub_le_lip_on_Icc ha hM (hrange x) (hrange y)
      _ ≤ rpowLip a M * (hf.H * |x - y| ^ β) :=
        mul_le_mul_of_nonneg_left (hf.holder x y) hL0
      _ = (rpowLip a M * hf.H) * |x - y| ^ β := by ring
def LocalLipQuant.rpow_selfHolderOnIcc
    {β M : ℝ} {f : ℝ → ℝ}
    (q : LocalLipQuant f) (hβpos : 0 < β) (hβle : β ≤ 1)
    (hM : 0 ≤ M) (hrange : ∀ x, f x ∈ Set.Icc (0 : ℝ) M) :
    HolderQuant β (fun x => (f x) ^ β) where
  C := M ^ β
  H := max (q.L ^ β) (2 * M ^ β)
  C_nonneg := Real.rpow_nonneg hM β
  H_nonneg := by
    exact le_trans (Real.rpow_nonneg q.L_nonneg β) (le_max_left _ _)
  bound := by
    intro x
    have hx := hrange x
    have hpownn : 0 ≤ (f x) ^ β := Real.rpow_nonneg hx.1 β
    rw [abs_of_nonneg hpownn]
    exact Real.rpow_le_rpow hx.1 hx.2 hβpos.le
  holder := by
    intro x y
    set d : ℝ := |x - y| with hd
    have hd0 : 0 ≤ d := by simp [hd]
    have hcoefL : q.L ^ β ≤ max (q.L ^ β) (2 * M ^ β) := le_max_left _ _
    have hcoefC : 2 * M ^ β ≤ max (q.L ^ β) (2 * M ^ β) := le_max_right _ _
    by_cases hdle : d ≤ 1
    · have hloc : |f x - f y| ≤ q.L * d := by
        simpa [hd] using q.local_lip x y (by simpa [hd] using hdle)
      have hpow :
          |(f x) ^ β - (f y) ^ β| ≤ |f x - f y| ^ β :=
        rpow_abs_sub_le_abs_sub_rpow hβpos.le hβle (hrange x).1 (hrange y).1
      have hlocpow : |f x - f y| ^ β ≤ (q.L * d) ^ β :=
        Real.rpow_le_rpow (abs_nonneg _) hloc hβpos.le
      calc
        |(f x) ^ β - (f y) ^ β| ≤ |f x - f y| ^ β := hpow
        _ ≤ (q.L * d) ^ β := hlocpow
        _ = q.L ^ β * d ^ β := by
          rw [Real.mul_rpow q.L_nonneg hd0]
        _ ≤ max (q.L ^ β) (2 * M ^ β) * d ^ β :=
          mul_le_mul_of_nonneg_right hcoefL (Real.rpow_nonneg hd0 β)
    · have hone_le_d : 1 ≤ d := le_of_not_ge hdle
      have hone_le_pow : 1 ≤ d ^ β := by
        calc
          (1 : ℝ) = (1 : ℝ) ^ β := by rw [Real.one_rpow]
          _ ≤ d ^ β := Real.rpow_le_rpow zero_le_one hone_le_d hβpos.le
      have hbound : ∀ z, |(f z) ^ β| ≤ M ^ β := by
        intro z
        have hz := hrange z
        have hpownn : 0 ≤ (f z) ^ β := Real.rpow_nonneg hz.1 β
        rw [abs_of_nonneg hpownn]
        exact Real.rpow_le_rpow hz.1 hz.2 hβpos.le
      calc
        |(f x) ^ β - (f y) ^ β| ≤ 2 * (M ^ β) :=
          abs_sub_le_two_bounds (Real.rpow_nonneg hM β) hbound x y
        _ ≤ max (q.L ^ β) (2 * M ^ β) := hcoefC
        _ ≤ max (q.L ^ β) (2 * M ^ β) * d ^ β := by
          have hcoef_nonneg : 0 ≤ max (q.L ^ β) (2 * M ^ β) :=
            le_trans (Real.rpow_nonneg q.L_nonneg β) hcoefL
          calc
            max (q.L ^ β) (2 * M ^ β) =
                max (q.L ^ β) (2 * M ^ β) * 1 := by ring
            _ ≤ max (q.L ^ β) (2 * M ^ β) * d ^ β :=
              mul_le_mul_of_nonneg_left hone_le_pow hcoef_nonneg
theorem PaperLocalHolderSourceBox.abs_le_const
    {κ M β B H : ℝ} {R : ℝ → ℝ}
    (hBnn : 0 ≤ B) (hR : PaperLocalHolderSourceBox κ M β B H R) :
    ∀ y, |R y| ≤ B * M := by
  intro y
  calc
    |R y| ≤ B * upperBarrier κ M y := hR.bound y
    _ ≤ B * M := mul_le_mul_of_nonneg_left (upperBarrier_le_M κ M y) hBnn
theorem paperWaveOperator_eq_linear_add_paperStepNonlinearity
    (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) (x : ℝ) :
    paperWaveOperator p c u W x =
      iteratedDeriv 2 W x + c * deriv W x
        + paperStepNonlinearity p u W x := by
  unfold paperWaveOperator paperStepNonlinearity
  ring_nf
/-- `greenConv c lam H` solves `L_lam w = -H`, with genuine derivatives. -/
theorem greenConv_variation_negative
    (hlam : 0 < lam) {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ,
      IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ,
      IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t))
    (x : ℝ) :
    iteratedDeriv 2 (greenConv c lam H) x
        + c * deriv (greenConv c lam H) x
        - lam * greenConv c lam H x
      = -H x := by
  have hw' : ∀ y, HasDerivAt (greenConv c lam H)
      (greenConvDeriv c lam H y) y := fun y =>
    greenConv_hasDerivAt (c := c) (lam := lam) hH hHi hLo y
  have hderiv_eq :
      deriv (greenConv c lam H) = fun y => greenConvDeriv c lam H y :=
    funext fun y => (hw' y).deriv
  have hw'' : HasDerivAt (deriv (greenConv c lam H))
      (greenConvDeriv2 c lam H x) x := by
    rw [hderiv_eq]
    exact greenConvDeriv_hasDerivAt (c := c) (lam := lam) hH hHi hLo x
  have hiter : iteratedDeriv 2 (greenConv c lam H) x =
      greenConvDeriv2 c lam H x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hw''.deriv
  rw [hiter, hderiv_eq]
  exact greenConv_solves (c := c) (lam := lam) hlam (H := H) x
/-- A Green-represented paper source satisfies the paper implicit step equation. -/
theorem paperImplicitStepOp_of_greenConv_source
    {p : CMParams} {u Z W R : ℝ → ℝ}
    (hlam : 0 < lam)
    (hR : R = paperStepSource p c lam u Z W)
    (hgreen : W = fun x => greenConv c lam R x)
    (hRcont : Continuous R)
    (hRhi : ∀ x,
      IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi x))
    (hRlo : ∀ x,
      IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic x)) :
    ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x := by
  intro x
  have hL :
      iteratedDeriv 2 W x + c * deriv W x - lam * W x = -R x := by
    rw [hgreen]
    exact greenConv_variation_negative
      (c := c) (lam := lam) hlam hRcont hRhi hRlo x
  have hsource_x : R x = paperStepSource p c lam u Z W x := by
    rw [hR]
  have hpaper :
      paperWaveOperator p c u W x = lam * (W x - Z x) := by
    rw [paperWaveOperator_eq_linear_add_paperStepNonlinearity]
    rw [hsource_x] at hL
    unfold paperStepSource at hL
    nlinarith
  rw [paperImplicitStepOp_apply, hpaper]
  field_simp [ne_of_gt hlam]
  ring
/-- A Green-represented fixed source for the spatially truncated source solves
the truncated implicit Euler step. -/
theorem paperImplicitStepOp_truncated_of_green_fixed_source
    {p : CMParams} {M κ : ℝ} {u Z R : ℝ → ℝ}
    (hlam : 0 < lam)
    (hRfix : R = paperFixedSourceMap p c lam M κ u Z R)
    (hRcont : Continuous R)
    (hRhi : ∀ x,
      IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi x))
    (hRlo : ∀ x,
      IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic x)) :
    ∀ x,
      paperImplicitStepOp_truncated p c (1 / lam) M κ u
        (fun y => greenConv c lam R y) x = Z x := by
  intro x
  have hL :
      iteratedDeriv 2 (fun y => greenConv c lam R y) x +
          c * deriv (fun y => greenConv c lam R y) x -
            lam * greenConv c lam R x = -R x :=
    greenConv_variation_negative
      (c := c) (lam := lam) hlam hRcont hRhi hRlo x
  have hsource_x :
      R x = paperFixedSourceMap p c lam M κ u Z R x := by
    exact congrFun hRfix x
  have hpaper :
      paperWaveOperator_truncated p c M κ u
          (fun y => greenConv c lam R y) x =
        lam * (greenConv c lam R x - Z x) := by
    unfold paperFixedSourceMap paperStepSource_truncated at hsource_x
    unfold paperWaveOperator_truncated at ⊢
    nlinarith
  rw [paperImplicitStepOp_truncated_apply, hpaper]
  field_simp [ne_of_gt hlam]
  ring
/-- `C¹` regularity of the expanded paper-step source away from zeros of `W`.

This is the smooth-source bootstrap used by the mollified approximants once a
strict-positivity/nonzero input is available.  Without such an input, the real
powers `W^r` at zeros are the remaining source-regularity frontier. -/
theorem paperStepSource_contDiff_one_of_nonzero
    (p : CMParams) (c lam : ℝ) {u Z W : ℝ → ℝ}
    (hZ : ContDiff ℝ 1 Z)
    (hW : ContDiff ℝ 2 W)
    (hWnz : ∀ x, W x ≠ 0)
    (hV : ContDiff ℝ 2 (frozenElliptic p u)) :
    ContDiff ℝ 1 (paperStepSource p c lam u Z W) := by
  let V := frozenElliptic p u
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have hWd : ContDiff ℝ 1 (deriv W) := by
    have hW2 : ContDiff ℝ ((1 : ℕ∞) + 1) W := by (have hsimpa := hW;
                                                  simp only [WithTop.coe_one] at hsimpa ⊢;
                                                  exact hsimpa)
    exact (contDiff_succ_iff_deriv.mp hW2).2.2
  have hVd : ContDiff ℝ 1 (deriv V) := by
    have hV2 : ContDiff ℝ ((1 : ℕ∞) + 1) V := by (have hsimpa := hV;
                                                  simp only [WithTop.coe_one, V] at hsimpa ⊢;
                                                  exact hsimpa)
    exact (contDiff_succ_iff_deriv.mp hV2).2.2
  have hWm1 : ContDiff ℝ 1 (fun x => W x ^ (p.m - 1)) :=
    hW1.rpow_const_of_ne hWnz
  have hWa : ContDiff ℝ 1 (fun x => W x ^ p.α) :=
    hW1.rpow_const_of_ne hWnz
  have hWmg : ContDiff ℝ 1 (fun x => W x ^ (p.m + p.γ - 1)) :=
    hW1.rpow_const_of_ne hWnz
  have hchem : ContDiff ℝ 1
      (fun x => -p.χ * p.m * W x ^ (p.m - 1) * deriv V x * deriv W x) := by
    exact (((contDiff_const :
      ContDiff ℝ 1 (fun _ : ℝ => -p.χ * p.m)).mul hWm1).mul hVd).mul hWd
  have hinner1 : ContDiff ℝ 1
      (fun x => p.χ * W x ^ (p.m - 1) * V x) := by
    exact (((contDiff_const :
      ContDiff ℝ 1 (fun _ : ℝ => p.χ)).mul hWm1).mul hV1)
  have hinner2 : ContDiff ℝ 1
      (fun x => W x ^ p.α - p.χ * W x ^ (p.m + p.γ - 1)) := by
    have hright : ContDiff ℝ 1
        (fun x => p.χ * W x ^ (p.m + p.γ - 1)) := by
      exact contDiff_const.mul hWmg
    exact hWa.sub hright
  have hbracket : ContDiff ℝ 1
      (fun x => 1 - p.χ * W x ^ (p.m - 1) * V x -
        (W x ^ p.α - p.χ * W x ^ (p.m + p.γ - 1))) := by
    exact (contDiff_const.sub hinner1).sub hinner2
  have hreac : ContDiff ℝ 1
      (fun x => W x * (1 - p.χ * W x ^ (p.m - 1) * V x -
        (W x ^ p.α - p.χ * W x ^ (p.m + p.γ - 1)))) :=
    hW1.mul hbracket
  have hlin : ContDiff ℝ 1 (fun x => lam * Z x) :=
    contDiff_const.mul hZ
  have htotal : ContDiff ℝ 1
      (fun x =>
        (-p.χ * p.m * W x ^ (p.m - 1) * deriv V x * deriv W x +
          W x * (1 - p.χ * W x ^ (p.m - 1) * V x -
            (W x ^ p.α - p.χ * W x ^ (p.m + p.γ - 1)))) +
          lam * Z x) :=
    (hchem.add hreac).add hlin
  exact htotal
/-- Green analytic data for one paper step. -/
structure PaperStepAnalytic
    (p : CMParams) (c lam M κ Λ : ℝ) (u Z W : ℝ → ℝ) where
  R : ℝ → ℝ
  source_eq : R = paperStepSource p c lam u Z W
  green_repr : W = fun x => greenConv c lam R x
  conv_form : W = fun x => ∫ y, greenKernel c lam (x - y) * R y
  R_cont : Continuous R
  R_bound : ∃ B : ℝ, (∀ y, |R y| ≤ B) ∧
    Λ = 2 * (greenDelta c lam)⁻¹ * B
  R_hi : ∀ x, IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi x)
  R_lo : ∀ x, IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic x)
  R_int_trans : ∀ x, Integrable (fun t => greenKernel c lam (-t) * R (x + t))
theorem paperStep_deriv_le
    {p : CMParams} {M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam) (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x, |deriv W x| ≤ Λ := by
  obtain ⟨B, hBbd, hΛ⟩ := ha.R_bound
  intro x
  have hbound : |deriv (greenConv c lam ha.R) x|
      ≤ 2 * (greenDelta c lam)⁻¹ * B :=
    crossImplicitStep_deriv_bound (c := c) (lam := lam) hlam
      ha.R_cont hBbd ha.R_hi ha.R_lo x
  have hderivEq : deriv W x = deriv (greenConv c lam ha.R) x :=
    congrArg (fun f => deriv f x) ha.green_repr
  calc
    |deriv W x| = |deriv (greenConv c lam ha.R) x| := congrArg abs hderivEq
    _ ≤ 2 * (greenDelta c lam)⁻¹ * B := hbound
    _ = Λ := hΛ.symm
theorem paperStep_diff
    {p : CMParams} {M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (_hlam : 0 < lam) (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    Differentiable ℝ W := by
  rw [ha.green_repr]
  intro x
  exact (greenConv_hasDerivAt
    (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo x).differentiableAt
theorem paperStep_cont
    {p : CMParams} {M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam) (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    Continuous W :=
  (paperStep_diff (c := c) (lam := lam) hlam ha).continuous
theorem tailHi_contDiff_one {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight r H) (Ioi t)) :
    ContDiff ℝ 1 (tailHi r H) := by
  have hdiff : Differentiable ℝ (tailHi r H) :=
    fun x => (tailHi_hasDerivAt hH hHi x).differentiableAt
  have hderiv : deriv (tailHi r H) = fun x => -gWeight r H x := by
    funext x
    exact (tailHi_hasDerivAt hH hHi x).deriv
  have hcont : Continuous (deriv (tailHi r H)) := by
    rw [hderiv]
    exact (gWeight_continuous (r := r) hH).neg
  exact contDiff_one_iff_deriv.2 ⟨hdiff, hcont⟩
theorem tailLo_contDiff_one {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight r H) (Iic t)) :
    ContDiff ℝ 1 (tailLo r H) := by
  have hdiff : Differentiable ℝ (tailLo r H) :=
    fun x => (tailLo_hasDerivAt hH hLo x).differentiableAt
  have hderiv : deriv (tailLo r H) = fun x => gWeight r H x := by
    funext x
    exact (tailLo_hasDerivAt hH hLo x).deriv
  have hcont : Continuous (deriv (tailLo r H)) := by
    rw [hderiv]
    exact gWeight_continuous (r := r) hH
  exact contDiff_one_iff_deriv.2 ⟨hdiff, hcont⟩
theorem greenConvDeriv2_contDiff_one {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t)) :
    ContDiff ℝ 1 (greenConvDeriv2 c lam H) := by
  unfold greenConvDeriv2
  have hHc : Continuous H := hH.continuous
  have hTH : ContDiff ℝ 1 (tailHi (greenRootPlus c lam) H) :=
    tailHi_contDiff_one hHc hHi
  have hTL : ContDiff ℝ 1 (tailLo (greenRootMinus c lam) H) :=
    tailLo_contDiff_one hHc hLo
  fun_prop
theorem greenConvDeriv_contDiff_two {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t)) :
    ContDiff ℝ 2 (greenConvDeriv c lam H) := by
  have hHc : Continuous H := hH.continuous
  have hdiff : Differentiable ℝ (greenConvDeriv c lam H) :=
    fun x => (greenConvDeriv_hasDerivAt hHc hHi hLo x).differentiableAt
  have hderiv : deriv (greenConvDeriv c lam H) = greenConvDeriv2 c lam H := by
    funext x
    exact (greenConvDeriv_hasDerivAt hHc hHi hLo x).deriv
  have hone : ContDiff ℝ 1 (deriv (greenConvDeriv c lam H)) := by
    rw [hderiv]
    exact greenConvDeriv2_contDiff_one hH hHi hLo
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hdiff, ?_, hone⟩
  intro hω
  exact absurd hω (by decide)
theorem greenConv_contDiff_three {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t)) :
    ContDiff ℝ 3 (greenConv c lam H) := by
  have hHc : Continuous H := hH.continuous
  have hdiff : Differentiable ℝ (greenConv c lam H) :=
    fun x => (greenConv_hasDerivAt hHc hHi hLo x).differentiableAt
  have hderiv : deriv (greenConv c lam H) = greenConvDeriv c lam H := by
    funext x
    exact (greenConv_hasDerivAt hHc hHi hLo x).deriv
  have htwo : ContDiff ℝ 2 (deriv (greenConv c lam H)) := by
    rw [hderiv]
    exact greenConvDeriv_contDiff_two hH hHi hLo
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hdiff, ?_, htwo⟩
  intro hω
  exact absurd hω (by decide)
theorem paperStep_step_op
    {p : CMParams} {M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam) (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x :=
  paperImplicitStepOp_of_greenConv_source
    (c := c) (lam := lam) hlam ha.source_eq ha.green_repr
    ha.R_cont ha.R_hi ha.R_lo
theorem gWeight_integrableOn_Ioi_of_bounded {r B : ℝ} {H : ℝ → ℝ}
    (hr : 0 < r) (hH : Continuous H) (hB : ∀ y, |H y| ≤ B) (x : ℝ) :
    IntegrableOn (gWeight r H) (Ioi x) := by
  have hdom : IntegrableOn (fun y : ℝ => B * Real.exp (-r * y)) (Ioi x) :=
    (integrableOn_exp_mul_Ioi (a := -r) (by linarith) x).const_mul B
  refine hdom.mono'
    (show AEStronglyMeasurable (gWeight r H) (volume.restrict (Ioi x)) from
      (gWeight_continuous (r := r) hH).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun y => ?_)
  rw [gWeight, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-r * y) * |H y|
      ≤ Real.exp (-r * y) * B :=
        mul_le_mul_of_nonneg_left (hB y) (Real.exp_pos _).le
    _ = B * Real.exp (-r * y) := by ring
theorem gWeight_integrableOn_Iic_of_bounded {r B : ℝ} {H : ℝ → ℝ}
    (hr : r < 0) (hH : Continuous H) (hB : ∀ y, |H y| ≤ B) (x : ℝ) :
    IntegrableOn (gWeight r H) (Iic x) := by
  have hdom : IntegrableOn (fun y : ℝ => B * Real.exp (-r * y)) (Iic x) :=
    (integrableOn_exp_mul_Iic (a := -r) (by linarith) x).const_mul B
  refine hdom.mono'
    (show AEStronglyMeasurable (gWeight r H) (volume.restrict (Iic x)) from
      (gWeight_continuous (r := r) hH).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun y => ?_)
  rw [gWeight, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-r * y) * |H y|
      ≤ Real.exp (-r * y) * B :=
        mul_le_mul_of_nonneg_left (hB y) (Real.exp_pos _).le
    _ = B * Real.exp (-r * y) := by ring
theorem PaperLocalHolderSourceBox.gWeight_Ioi
    {κ M β B H : ℝ} {R : ℝ → ℝ}
    (hlam : 0 < lam) (hBnn : 0 ≤ B)
    (hR : PaperLocalHolderSourceBox κ M β B H R) :
    ∀ t, IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi t) :=
  fun t => gWeight_integrableOn_Ioi_of_bounded
    (greenRootPlus_pos (c := c) hlam) hR.cont
    (hR.abs_le_const (B := B) hBnn) t
theorem PaperLocalHolderSourceBox.gWeight_Iic
    {κ M β B H : ℝ} {R : ℝ → ℝ}
    (hlam : 0 < lam) (hBnn : 0 ≤ B)
    (hR : PaperLocalHolderSourceBox κ M β B H R) :
    ∀ t, IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic t) :=
  fun t => gWeight_integrableOn_Iic_of_bounded
    (greenRootMinus_neg (c := c) hlam) hR.cont
    (hR.abs_le_const (B := B) hBnn) t
theorem tailHi_upperBarrier_abs_le_on
    {r κ M B : ℝ} {H : ℝ → ℝ}
    (hrκ : 0 < r - κ) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hHint : ∀ x, IntegrableOn (gWeight r H) (Ioi x))
    {x : ℝ} (hB : ∀ y, |H y| ≤ B * upperBarrier κ M y) :
    Real.exp (r * x) * |tailHi r H x| ≤
      B * upperBarrier κ M x / (r - κ) := by
  let C : ℝ := B * upperBarrier κ M x * Real.exp (-κ * x)
  have hdom : IntegrableOn (fun y : ℝ => C * Real.exp (-(r - κ) * y)) (Ioi x) :=
    (integrableOn_exp_mul_Ioi (a := -(r - κ)) (by linarith) x).const_mul C
  have hstep1 : |tailHi r H x| ≤ ∫ y in Ioi x, |gWeight r H y| := by
    rw [tailHi]
    have := norm_integral_le_integral_norm
      (μ := (volume : Measure ℝ).restrict (Ioi x)) (gWeight r H)
    simpa [Real.norm_eq_abs] using this
  have hptbd : ∀ y ∈ Ioi x,
      |gWeight r H y| ≤ C * Real.exp (-(r - κ) * y) := by
    intro y hy
    rw [Set.mem_Ioi] at hy
    have hyx : x ≤ y := hy.le
    have habs : |x - y| = y - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
      ring
    have hshift :
        upperBarrier κ M y ≤
          Real.exp (κ * (y - x)) * upperBarrier κ M x := by
      simpa [habs] using
        (upperBarrier_shift_le_exp_abs_mul
          (κ := κ) (M := M) (x := x) (y := y) hκ hM)
    have hHy : |H y| ≤ B * (Real.exp (κ * (y - x)) * upperBarrier κ M x) := by
      exact (hB y).trans (mul_le_mul_of_nonneg_left hshift hBnn)
    rw [gWeight, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-r * y) * |H y|
          ≤ Real.exp (-r * y) *
              (B * (Real.exp (κ * (y - x)) * upperBarrier κ M x)) :=
            mul_le_mul_of_nonneg_left hHy (Real.exp_pos _).le
      _ = C * Real.exp (-(r - κ) * y) := by
        dsimp [C]
        rw [show Real.exp (-r * y) *
              (B * (Real.exp (κ * (y - x)) * upperBarrier κ M x))
              = B * upperBarrier κ M x *
                (Real.exp (-r * y) * Real.exp (κ * (y - x))) by ring,
            ← Real.exp_add]
        have harg : -r * y + κ * (y - x) = -κ * x + -(r - κ) * y := by
          ring
        rw [harg, Real.exp_add]
        ring
  have hstep2 :
      (∫ y in Ioi x, |gWeight r H y|) ≤
        ∫ y in Ioi x, C * Real.exp (-(r - κ) * y) :=
    setIntegral_mono_on ((hHint x).abs) hdom measurableSet_Ioi hptbd
  have hval :
      (∫ y in Ioi x, C * Real.exp (-(r - κ) * y))
        = C * (Real.exp (-(r - κ) * x) / (r - κ)) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -(r - κ)) (by linarith) x]
    have hne : r - κ ≠ 0 := ne_of_gt hrκ
    field_simp [hne]
  have htail_abs :
      |tailHi r H x| ≤ C * (Real.exp (-(r - κ) * x) / (r - κ)) :=
    le_trans hstep1 (le_trans hstep2 (le_of_eq hval))
  have hmul := mul_le_mul_of_nonneg_left htail_abs (Real.exp_pos (r * x)).le
  refine le_trans hmul (le_of_eq ?_)
  dsimp [C]
  have hne : r - κ ≠ 0 := ne_of_gt hrκ
  have hexp :
      Real.exp (r * x) * Real.exp (-κ * x) *
          Real.exp (-(r - κ) * x) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have harg : r * x + -κ * x + -(r - κ) * x = 0 := by ring
    rw [harg, Real.exp_zero]
  field_simp [hne]
  rw [show Real.exp (-(x * κ)) = Real.exp (-κ * x) by ring_nf,
    show Real.exp (-(x * (r - κ))) = Real.exp (-(r - κ) * x) by ring_nf,
    show Real.exp (r * x) * B * upperBarrier κ M x *
        Real.exp (-κ * x) * Real.exp (-(r - κ) * x)
        = B * upperBarrier κ M x *
          (Real.exp (r * x) * Real.exp (-κ * x) *
            Real.exp (-(r - κ) * x)) by ring,
    hexp]
  ring
theorem tailLo_upperBarrier_abs_le_on
    {r κ M B : ℝ} {H : ℝ → ℝ}
    (hrκ : r + κ < 0) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hHint : ∀ x, IntegrableOn (gWeight r H) (Iic x))
    {x : ℝ} (hB : ∀ y, |H y| ≤ B * upperBarrier κ M y) :
    Real.exp (r * x) * |tailLo r H x| ≤
      B * upperBarrier κ M x / (-(r + κ)) := by
  let C : ℝ := B * upperBarrier κ M x * Real.exp (κ * x)
  have hpos : 0 < -(r + κ) := by linarith
  have hdom : IntegrableOn (fun y : ℝ => C * Real.exp (-(r + κ) * y)) (Iic x) :=
    (integrableOn_exp_mul_Iic (a := -(r + κ)) hpos x).const_mul C
  have hstep1 : |tailLo r H x| ≤ ∫ y in Iic x, |gWeight r H y| := by
    rw [tailLo]
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm
        (μ := (volume : Measure ℝ).restrict (Iic x)) (gWeight r H)
  have hptbd : ∀ y ∈ Iic x,
      |gWeight r H y| ≤ C * Real.exp (-(r + κ) * y) := by
    intro y hy
    rw [Set.mem_Iic] at hy
    have habs : |x - y| = x - y := abs_of_nonneg (sub_nonneg.mpr hy)
    have hshift :
        upperBarrier κ M y ≤
          Real.exp (κ * (x - y)) * upperBarrier κ M x := by
      simpa [habs] using
        (upperBarrier_shift_le_exp_abs_mul
          (κ := κ) (M := M) (x := x) (y := y) hκ hM)
    have hHy : |H y| ≤ B * (Real.exp (κ * (x - y)) * upperBarrier κ M x) := by
      exact (hB y).trans (mul_le_mul_of_nonneg_left hshift hBnn)
    rw [gWeight, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-r * y) * |H y|
          ≤ Real.exp (-r * y) *
              (B * (Real.exp (κ * (x - y)) * upperBarrier κ M x)) :=
            mul_le_mul_of_nonneg_left hHy (Real.exp_pos _).le
      _ = C * Real.exp (-(r + κ) * y) := by
        dsimp [C]
        rw [show Real.exp (-r * y) *
              (B * (Real.exp (κ * (x - y)) * upperBarrier κ M x))
              = B * upperBarrier κ M x *
                (Real.exp (-r * y) * Real.exp (κ * (x - y))) by ring,
            ← Real.exp_add]
        have harg : -r * y + κ * (x - y) = κ * x + -(r + κ) * y := by
          ring
        rw [harg, Real.exp_add]
        ring
  have hstep2 :
      (∫ y in Iic x, |gWeight r H y|) ≤
        ∫ y in Iic x, C * Real.exp (-(r + κ) * y) :=
    setIntegral_mono_on ((hHint x).abs) hdom measurableSet_Iic hptbd
  have hval :
      (∫ y in Iic x, C * Real.exp (-(r + κ) * y))
        = C * (Real.exp (-(r + κ) * x) / (-(r + κ))) := by
    rw [integral_const_mul, integral_exp_mul_Iic (a := -(r + κ)) hpos x]
  have htail_abs :
      |tailLo r H x| ≤ C * (Real.exp (-(r + κ) * x) / (-(r + κ))) :=
    le_trans hstep1 (le_trans hstep2 (le_of_eq hval))
  have hmul := mul_le_mul_of_nonneg_left htail_abs (Real.exp_pos (r * x)).le
  refine le_trans hmul (le_of_eq ?_)
  dsimp [C]
  have hne : -(r + κ) ≠ 0 := ne_of_gt hpos
  have hexp :
      Real.exp (r * x) * Real.exp (κ * x) *
          Real.exp (-(r + κ) * x) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have harg : r * x + κ * x + -(r + κ) * x = 0 := by ring
    rw [harg, Real.exp_zero]
  field_simp [hne]
  rw [show Real.exp (x * κ) = Real.exp (κ * x) by ring_nf,
    show Real.exp (-(x * (r + κ))) = Real.exp (-(r + κ) * x) by ring_nf,
    show Real.exp (r * x) * B * upperBarrier κ M x *
        Real.exp (κ * x) * Real.exp (-(r + κ) * x)
        = B * upperBarrier κ M x *
          (Real.exp (r * x) * Real.exp (κ * x) *
            Real.exp (-(r + κ) * x)) by ring,
    hexp]
  ring
/-- Weighted Green mass bound for the explicit convolution.  The source is
measured in the same `upperBarrier` weight as the source box. -/
theorem greenConv_abs_le_upperBarrier_of_source_bound
    (hlam : 0 < lam) {κ M B : ℝ} {H : ℝ → ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hB : ∀ y, |H y| ≤ B * upperBarrier κ M y)
    (hHi : ∀ x, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi x))
    (hLo : ∀ x, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic x))
    (x : ℝ) :
    |greenConv c lam H x| ≤
      (greenDelta c lam)⁻¹ *
        (B * upperBarrier κ M x / (greenRootPlus c lam - κ) +
          B * upperBarrier κ M x / (-(greenRootMinus c lam + κ))) := by
  have hδ : 0 < (greenDelta c lam)⁻¹ :=
    inv_pos.mpr (greenDelta_pos (c := c) hlam)
  have hrpκ' : 0 < greenRootPlus c lam - κ := by linarith
  have hrmκ' : greenRootMinus c lam + κ < 0 := by linarith
  have hHi_bd :
      Real.exp (greenRootPlus c lam * x) *
          |tailHi (greenRootPlus c lam) H x| ≤
        B * upperBarrier κ M x / (greenRootPlus c lam - κ) :=
    tailHi_upperBarrier_abs_le_on
      (r := greenRootPlus c lam) (κ := κ) (M := M) (B := B)
      hrpκ' hκ hM hBnn hHi hB
  have hLo_bd :
      Real.exp (greenRootMinus c lam * x) *
          |tailLo (greenRootMinus c lam) H x| ≤
        B * upperBarrier κ M x / (-(greenRootMinus c lam + κ)) :=
    tailLo_upperBarrier_abs_le_on
      (r := greenRootMinus c lam) (κ := κ) (M := M) (B := B)
      hrmκ' hκ hM hBnn hLo hB
  rw [greenConv, abs_mul, abs_of_pos hδ]
  have hsum :
      |Real.exp (greenRootPlus c lam * x) *
            tailHi (greenRootPlus c lam) H x
        + Real.exp (greenRootMinus c lam * x) *
            tailLo (greenRootMinus c lam) H x|
        ≤ B * upperBarrier κ M x / (greenRootPlus c lam - κ) +
          B * upperBarrier κ M x / (-(greenRootMinus c lam + κ)) := by
    have hA :
        |Real.exp (greenRootPlus c lam * x) *
            tailHi (greenRootPlus c lam) H x|
          =
        Real.exp (greenRootPlus c lam * x) *
            |tailHi (greenRootPlus c lam) H x| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hBtail :
        |Real.exp (greenRootMinus c lam * x) *
            tailLo (greenRootMinus c lam) H x|
          =
        Real.exp (greenRootMinus c lam * x) *
            |tailLo (greenRootMinus c lam) H x| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |Real.exp (greenRootPlus c lam * x) *
            tailHi (greenRootPlus c lam) H x
        + Real.exp (greenRootMinus c lam * x) *
            tailLo (greenRootMinus c lam) H x|
          ≤ |Real.exp (greenRootPlus c lam * x) *
              tailHi (greenRootPlus c lam) H x|
            + |Real.exp (greenRootMinus c lam * x) *
              tailLo (greenRootMinus c lam) H x| := abs_add_le _ _
      _ = Real.exp (greenRootPlus c lam * x) *
              |tailHi (greenRootPlus c lam) H x|
            + Real.exp (greenRootMinus c lam * x) *
              |tailLo (greenRootMinus c lam) H x| := by rw [hA, hBtail]
      _ ≤ B * upperBarrier κ M x / (greenRootPlus c lam - κ) +
          B * upperBarrier κ M x / (-(greenRootMinus c lam + κ)) :=
        add_le_add hHi_bd hLo_bd
  exact mul_le_mul_of_nonneg_left hsum hδ.le
/-- Weighted Green mass bound for the explicit derivative formula. -/
theorem greenConvDeriv_abs_le_upperBarrier_of_source_bound
    (hlam : 0 < lam) {κ M B : ℝ} {H : ℝ → ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hB : ∀ y, |H y| ≤ B * upperBarrier κ M y)
    (hHi : ∀ x, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi x))
    (hLo : ∀ x, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic x))
    (x : ℝ) :
    |greenConvDeriv c lam H x| ≤
      (greenDelta c lam)⁻¹ *
        (greenRootPlus c lam *
            (B * upperBarrier κ M x / (greenRootPlus c lam - κ)) +
          (-greenRootMinus c lam) *
            (B * upperBarrier κ M x / (-(greenRootMinus c lam + κ)))) := by
  have hrp : 0 < greenRootPlus c lam := greenRootPlus_pos (c := c) hlam
  have hrm : greenRootMinus c lam < 0 := greenRootMinus_neg (c := c) hlam
  have hδ : 0 < (greenDelta c lam)⁻¹ :=
    inv_pos.mpr (greenDelta_pos (c := c) hlam)
  have hrpκ' : 0 < greenRootPlus c lam - κ := by linarith
  have hrmκ' : greenRootMinus c lam + κ < 0 := by linarith
  have hHi_bd :
      Real.exp (greenRootPlus c lam * x) *
          |tailHi (greenRootPlus c lam) H x| ≤
        B * upperBarrier κ M x / (greenRootPlus c lam - κ) :=
    tailHi_upperBarrier_abs_le_on
      (r := greenRootPlus c lam) (κ := κ) (M := M) (B := B)
      hrpκ' hκ hM hBnn hHi hB
  have hLo_bd :
      Real.exp (greenRootMinus c lam * x) *
          |tailLo (greenRootMinus c lam) H x| ≤
        B * upperBarrier κ M x / (-(greenRootMinus c lam + κ)) :=
    tailLo_upperBarrier_abs_le_on
      (r := greenRootMinus c lam) (κ := κ) (M := M) (B := B)
      hrmκ' hκ hM hBnn hLo hB
  have hHi_term :
      greenRootPlus c lam * Real.exp (greenRootPlus c lam * x) *
          |tailHi (greenRootPlus c lam) H x| ≤
        greenRootPlus c lam *
          (B * upperBarrier κ M x / (greenRootPlus c lam - κ)) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hHi_bd hrp.le
  have hLo_term :
      (-greenRootMinus c lam) * Real.exp (greenRootMinus c lam * x) *
          |tailLo (greenRootMinus c lam) H x| ≤
        (-greenRootMinus c lam) *
          (B * upperBarrier κ M x / (-(greenRootMinus c lam + κ))) := by
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left hLo_bd (neg_nonneg.mpr hrm.le)
  rw [greenConvDeriv, abs_mul, abs_of_pos hδ]
  have hsum :
      |greenRootPlus c lam * Real.exp (greenRootPlus c lam * x) *
            tailHi (greenRootPlus c lam) H x
        + greenRootMinus c lam * Real.exp (greenRootMinus c lam * x) *
            tailLo (greenRootMinus c lam) H x|
        ≤ greenRootPlus c lam *
            (B * upperBarrier κ M x / (greenRootPlus c lam - κ)) +
          (-greenRootMinus c lam) *
            (B * upperBarrier κ M x / (-(greenRootMinus c lam + κ))) := by
    have hA :
        |greenRootPlus c lam * Real.exp (greenRootPlus c lam * x) *
            tailHi (greenRootPlus c lam) H x|
          =
        greenRootPlus c lam * Real.exp (greenRootPlus c lam * x) *
            |tailHi (greenRootPlus c lam) H x| := by
      rw [abs_mul, abs_mul, abs_of_pos hrp, abs_of_pos (Real.exp_pos _),
        mul_assoc]
    have hBtail :
        |greenRootMinus c lam * Real.exp (greenRootMinus c lam * x) *
            tailLo (greenRootMinus c lam) H x|
          =
        (-greenRootMinus c lam) * Real.exp (greenRootMinus c lam * x) *
            |tailLo (greenRootMinus c lam) H x| := by
      rw [abs_mul, abs_mul, abs_of_neg hrm, abs_of_pos (Real.exp_pos _),
        mul_assoc]
    calc
      |greenRootPlus c lam * Real.exp (greenRootPlus c lam * x) *
            tailHi (greenRootPlus c lam) H x
        + greenRootMinus c lam * Real.exp (greenRootMinus c lam * x) *
            tailLo (greenRootMinus c lam) H x|
          ≤ |greenRootPlus c lam * Real.exp (greenRootPlus c lam * x) *
              tailHi (greenRootPlus c lam) H x|
            + |greenRootMinus c lam * Real.exp (greenRootMinus c lam * x) *
              tailLo (greenRootMinus c lam) H x| := abs_add_le _ _
      _ = greenRootPlus c lam * Real.exp (greenRootPlus c lam * x) *
              |tailHi (greenRootPlus c lam) H x|
            + (-greenRootMinus c lam) * Real.exp (greenRootMinus c lam * x) *
              |tailLo (greenRootMinus c lam) H x| := by rw [hA, hBtail]
      _ ≤ greenRootPlus c lam *
            (B * upperBarrier κ M x / (greenRootPlus c lam - κ)) +
          (-greenRootMinus c lam) *
            (B * upperBarrier κ M x / (-(greenRootMinus c lam + κ))) :=
        add_le_add hHi_term hLo_term
  exact mul_le_mul_of_nonneg_left hsum hδ.le
/-- Weighted derivative bound for the genuine derivative of `greenConv`. -/
theorem deriv_greenConv_abs_le_upperBarrier_of_source_bound
    (hlam : 0 < lam) {κ M B : ℝ} {H : ℝ → ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hHcont : Continuous H)
    (hB : ∀ y, |H y| ≤ B * upperBarrier κ M y)
    (hHi : ∀ x, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi x))
    (hLo : ∀ x, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic x))
    (x : ℝ) :
    |deriv (greenConv c lam H) x| ≤
      (greenDelta c lam)⁻¹ *
        (greenRootPlus c lam *
            (B * upperBarrier κ M x / (greenRootPlus c lam - κ)) +
          (-greenRootMinus c lam) *
            (B * upperBarrier κ M x / (-(greenRootMinus c lam + κ)))) := by
  have hderiv :
      deriv (greenConv c lam H) x = greenConvDeriv c lam H x :=
    (greenConv_hasDerivAt (c := c) (lam := lam) hHcont hHi hLo x).deriv
  rw [hderiv]
  exact greenConvDeriv_abs_le_upperBarrier_of_source_bound
    (c := c) (lam := lam) hlam hrpκ hrmκ hκ hM hBnn hB hHi hLo x
/-- Weighted `L¹` mass of the Green kernel against `exp(κ|·|)`. -/
def greenWeightedMass0 (c lam κ : ℝ) : ℝ :=
  (greenDelta c lam)⁻¹ *
    ((greenRootPlus c lam - κ)⁻¹ +
      (-(greenRootMinus c lam + κ))⁻¹)
/-- Weighted `L¹` mass of the Green-kernel derivative against `exp(κ|·|)`. -/
def greenWeightedMass1 (c lam κ : ℝ) : ℝ :=
  (greenDelta c lam)⁻¹ *
    (greenRootPlus c lam * (greenRootPlus c lam - κ)⁻¹ +
      (-greenRootMinus c lam) * (-(greenRootMinus c lam + κ))⁻¹)
theorem greenWeightedMass0_nonneg
    (hlam : 0 < lam) {κ : ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam) :
    0 ≤ greenWeightedMass0 c lam κ := by
  unfold greenWeightedMass0
  have hδ : 0 ≤ (greenDelta c lam)⁻¹ :=
    (inv_pos.mpr (greenDelta_pos (c := c) hlam)).le
  have hp : 0 < greenRootPlus c lam - κ := by linarith
  have hm : 0 < -(greenRootMinus c lam + κ) := by linarith
  exact mul_nonneg hδ (add_nonneg (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hm.le))
theorem greenWeightedMass1_nonneg
    (hlam : 0 < lam) {κ : ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam) :
    0 ≤ greenWeightedMass1 c lam κ := by
  unfold greenWeightedMass1
  have hδ : 0 ≤ (greenDelta c lam)⁻¹ :=
    (inv_pos.mpr (greenDelta_pos (c := c) hlam)).le
  have hrp : 0 ≤ greenRootPlus c lam := (greenRootPlus_pos (c := c) hlam).le
  have hrm : 0 ≤ -greenRootMinus c lam :=
    neg_nonneg.mpr (greenRootMinus_neg (c := c) hlam).le
  have hp : 0 < greenRootPlus c lam - κ := by linarith
  have hm : 0 < -(greenRootMinus c lam + κ) := by linarith
  have hs :
      0 ≤ greenRootPlus c lam * (greenRootPlus c lam - κ)⁻¹ +
        (-greenRootMinus c lam) * (-(greenRootMinus c lam + κ))⁻¹ :=
    add_nonneg
      (mul_nonneg hrp (inv_nonneg.mpr hp.le))
      (mul_nonneg hrm (inv_nonneg.mpr hm.le))
  exact mul_nonneg hδ hs
theorem greenConv_abs_le_upperBarrier_mass
    (hlam : 0 < lam) {κ M B : ℝ} {H : ℝ → ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hB : ∀ y, |H y| ≤ B * upperBarrier κ M y)
    (hHi : ∀ x, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi x))
    (hLo : ∀ x, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic x))
    (x : ℝ) :
    |greenConv c lam H x| ≤
      greenWeightedMass0 c lam κ * (B * upperBarrier κ M x) := by
  have hraw := greenConv_abs_le_upperBarrier_of_source_bound
    (c := c) (lam := lam) hlam hrpκ hrmκ hκ hM hBnn hB hHi hLo x
  refine hraw.trans (le_of_eq ?_)
  unfold greenWeightedMass0
  ring
theorem deriv_greenConv_abs_le_upperBarrier_mass
    (hlam : 0 < lam) {κ M B : ℝ} {H : ℝ → ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hHcont : Continuous H)
    (hB : ∀ y, |H y| ≤ B * upperBarrier κ M y)
    (hHi : ∀ x, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi x))
    (hLo : ∀ x, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic x))
    (x : ℝ) :
    |deriv (greenConv c lam H) x| ≤
      greenWeightedMass1 c lam κ * (B * upperBarrier κ M x) := by
  have hraw := deriv_greenConv_abs_le_upperBarrier_of_source_bound
    (c := c) (lam := lam) hlam hrpκ hrmκ hκ hM hBnn hHcont hB hHi hLo x
  refine hraw.trans (le_of_eq ?_)
  unfold greenWeightedMass1
  ring
/-- Source-box specialization of the weighted Green profile bound. -/
theorem PaperLocalHolderSourceBox.greenConv_abs_le
    {β Hbox : ℝ} (hlam : 0 < lam) {κ M B : ℝ} {R : ℝ → ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hR : PaperLocalHolderSourceBox κ M β B Hbox R)
    (x : ℝ) :
    |greenConv c lam R x| ≤
      greenWeightedMass0 c lam κ * (B * upperBarrier κ M x) := by
  have hR_const : ∀ y, |R y| ≤ B * M := by
    intro y
    calc
      |R y| ≤ B * upperBarrier κ M y := hR.bound y
      _ ≤ B * M :=
        mul_le_mul_of_nonneg_left (upperBarrier_le_M κ M y) hBnn
  have hHi : ∀ t,
      IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi t) :=
    fun t => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) hR.cont hR_const t
  have hLo : ∀ t,
      IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic t) :=
    fun t => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) hR.cont hR_const t
  exact greenConv_abs_le_upperBarrier_mass
    (c := c) (lam := lam) hlam hrpκ hrmκ hκ hM hBnn hR.bound hHi hLo x
/-- Source-box specialization of the weighted Green derivative bound. -/
theorem PaperLocalHolderSourceBox.deriv_greenConv_abs_le
    {β Hbox : ℝ} (hlam : 0 < lam) {κ M B : ℝ} {R : ℝ → ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hR : PaperLocalHolderSourceBox κ M β B Hbox R)
    (x : ℝ) :
    |deriv (greenConv c lam R) x| ≤
      greenWeightedMass1 c lam κ * (B * upperBarrier κ M x) := by
  have hR_const : ∀ y, |R y| ≤ B * M := by
    intro y
    calc
      |R y| ≤ B * upperBarrier κ M y := hR.bound y
      _ ≤ B * M :=
        mul_le_mul_of_nonneg_left (upperBarrier_le_M κ M y) hBnn
  have hHi : ∀ t,
      IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi t) :=
    fun t => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) hR.cont hR_const t
  have hLo : ∀ t,
      IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic t) :=
    fun t => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) hR.cont hR_const t
  exact deriv_greenConv_abs_le_upperBarrier_mass
    (c := c) (lam := lam) hlam hrpκ hrmκ hκ hM hBnn hR.cont hR.bound hHi hLo x
/-- Source-box Green profile as a bounded locally-Lipschitz factor. -/
def PaperLocalHolderSourceBox.greenConv_localLipQuant
    {β Hbox : ℝ} (hlam : 0 < lam) {κ M B : ℝ} {R : ℝ → ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hR : PaperLocalHolderSourceBox κ M β B Hbox R) :
    LocalLipQuant (fun x => greenConv c lam R x) := by
  let Cw : ℝ := greenWeightedMass0 c lam κ * (B * M)
  let Lw : ℝ := greenWeightedMass1 c lam κ * (B * M)
  have hmass0 : 0 ≤ greenWeightedMass0 c lam κ :=
    greenWeightedMass0_nonneg (c := c) (lam := lam) hlam hrpκ hrmκ
  have hmass1 : 0 ≤ greenWeightedMass1 c lam κ :=
    greenWeightedMass1_nonneg (c := c) (lam := lam) hlam hrpκ hrmκ
  have hBM : 0 ≤ B * M := mul_nonneg hBnn hM
  have hCw : 0 ≤ Cw := mul_nonneg hmass0 hBM
  have hLw : 0 ≤ Lw := mul_nonneg hmass1 hBM
  have hbound : ∀ x, |greenConv c lam R x| ≤ Cw := by
    intro x
    calc
      |greenConv c lam R x|
          ≤ greenWeightedMass0 c lam κ * (B * upperBarrier κ M x) :=
        hR.greenConv_abs_le (c := c) (lam := lam) hlam hrpκ hrmκ
          hκ hM hBnn x
      _ ≤ greenWeightedMass0 c lam κ * (B * M) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (upperBarrier_le_M κ M x) hBnn) hmass0
  have hHi := hR.gWeight_Ioi (c := c) (lam := lam) hlam hBnn
  have hLo := hR.gWeight_Iic (c := c) (lam := lam) hlam hBnn
  have hdiff : Differentiable ℝ (fun x => greenConv c lam R x) := by
    intro x
    exact (greenConv_hasDerivAt (c := c) (lam := lam) hR.cont hHi hLo x).differentiableAt
  have hderiv_bound : ∀ x, |deriv (fun x => greenConv c lam R x) x| ≤ Lw := by
    intro x
    calc
      |deriv (fun x => greenConv c lam R x) x|
          ≤ greenWeightedMass1 c lam κ * (B * upperBarrier κ M x) :=
        hR.deriv_greenConv_abs_le (c := c) (lam := lam) hlam hrpκ hrmκ
          hκ hM hBnn x
      _ ≤ greenWeightedMass1 c lam κ * (B * M) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (upperBarrier_le_M κ M x) hBnn) hmass1
  exact LocalLipQuant.of_lipschitz hCw hLw hbound
    (abs_sub_le_of_deriv_abs_le_core hdiff hderiv_bound)
/-- Source-box Green derivative as a bounded β-Hölder factor. -/
def PaperLocalHolderSourceBox.greenConvDeriv_holderQuant
    {β Hbox : ℝ} (hlam : 0 < lam) {κ M B : ℝ} {R : ℝ → ℝ}
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hβpos : 0 < β) (hβle : β ≤ 1)
    (hR : PaperLocalHolderSourceBox κ M β B Hbox R) :
    HolderQuant β (fun x => greenConvDeriv c lam R x) := by
  let Cw : ℝ := greenWeightedMass0 c lam κ * (B * M)
  let Cwd : ℝ := greenWeightedMass1 c lam κ * (B * M)
  let Lwd : ℝ := B * M + |c| * Cwd + lam * Cw
  have hmass0 : 0 ≤ greenWeightedMass0 c lam κ :=
    greenWeightedMass0_nonneg (c := c) (lam := lam) hlam hrpκ hrmκ
  have hmass1 : 0 ≤ greenWeightedMass1 c lam κ :=
    greenWeightedMass1_nonneg (c := c) (lam := lam) hlam hrpκ hrmκ
  have hBM : 0 ≤ B * M := mul_nonneg hBnn hM
  have hCw : 0 ≤ Cw := mul_nonneg hmass0 hBM
  have hCwd : 0 ≤ Cwd := mul_nonneg hmass1 hBM
  have hLwd : 0 ≤ Lwd := by
    dsimp [Lwd]
    positivity
  have hHi := hR.gWeight_Ioi (c := c) (lam := lam) hlam hBnn
  have hLo := hR.gWeight_Iic (c := c) (lam := lam) hlam hBnn
  have hWbound : ∀ x, |greenConv c lam R x| ≤ Cw := by
    intro x
    calc
      |greenConv c lam R x|
          ≤ greenWeightedMass0 c lam κ * (B * upperBarrier κ M x) :=
        hR.greenConv_abs_le (c := c) (lam := lam) hlam hrpκ hrmκ
          hκ hM hBnn x
      _ ≤ greenWeightedMass0 c lam κ * (B * M) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (upperBarrier_le_M κ M x) hBnn) hmass0
  have hDbound : ∀ x, |greenConvDeriv c lam R x| ≤ Cwd := by
    intro x
    calc
      |greenConvDeriv c lam R x|
          ≤ greenWeightedMass1 c lam κ * (B * upperBarrier κ M x) := by
        have hraw := greenConvDeriv_abs_le_upperBarrier_of_source_bound
          (c := c) (lam := lam) hlam hrpκ hrmκ hκ hM hBnn hR.bound hHi hLo x
        refine hraw.trans (le_of_eq ?_)
        unfold greenWeightedMass1
        ring
      _ ≤ greenWeightedMass1 c lam κ * (B * M) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (upperBarrier_le_M κ M x) hBnn) hmass1
  have hdiff : Differentiable ℝ (fun x => greenConvDeriv c lam R x) := by
    intro x
    exact (greenConvDeriv_hasDerivAt (c := c) (lam := lam) hR.cont hHi hLo x).differentiableAt
  have hderiv_bound : ∀ x, |deriv (fun x => greenConvDeriv c lam R x) x| ≤ Lwd := by
    intro x
    have hderiv_eq :
        deriv (fun x => greenConvDeriv c lam R x) x = greenConvDeriv2 c lam R x :=
      (greenConvDeriv_hasDerivAt (c := c) (lam := lam) hR.cont hHi hLo x).deriv
    have hsolve := greenConv_solves (c := c) (lam := lam) hlam (H := R) x
    have hG2 : greenConvDeriv2 c lam R x =
        -R x - c * greenConvDeriv c lam R x + lam * greenConv c lam R x := by
      linarith
    rw [hderiv_eq, hG2]
    calc
      |-R x - c * greenConvDeriv c lam R x + lam * greenConv c lam R x|
          ≤ |-R x| + |c * greenConvDeriv c lam R x| +
              |lam * greenConv c lam R x| := by
            calc
              |-R x - c * greenConvDeriv c lam R x + lam * greenConv c lam R x|
                  ≤ |-R x - c * greenConvDeriv c lam R x| +
                      |lam * greenConv c lam R x| :=
                    abs_add_le _ _
              _ ≤ (|-R x| + |c * greenConvDeriv c lam R x|) +
                      |lam * greenConv c lam R x| := by
                    exact add_le_add (abs_sub (-R x) (c * greenConvDeriv c lam R x)) le_rfl
              _ = |-R x| + |c * greenConvDeriv c lam R x| +
                      |lam * greenConv c lam R x| := by ring
      _ = |R x| + |c| * |greenConvDeriv c lam R x| +
            lam * |greenConv c lam R x| := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos hlam]
      _ ≤ B * M + |c| * Cwd + lam * Cw := by
            exact add_le_add
              (add_le_add (hR.abs_le_const (B := B) hBnn x)
                (mul_le_mul_of_nonneg_left (hDbound x) (abs_nonneg c)))
              (mul_le_mul_of_nonneg_left (hWbound x) hlam.le)
  have hlip : ∀ x y,
      |greenConvDeriv c lam R x - greenConvDeriv c lam R y| ≤ Lwd * |x - y| :=
    abs_sub_le_of_deriv_abs_le_core hdiff hderiv_bound
  exact HolderQuant.of_lipschitz hβpos hβle hCwd hLwd hDbound hlip
theorem greenKernel_comp_const_sub_mul_integrable_of_bounded
    (hlam : 0 < lam) {H : ℝ → ℝ} {B : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B) (x : ℝ) :
    Integrable (fun y => greenKernel c lam (x - y) * H y) := by
  have hK : Integrable (fun y => greenKernel c lam (x - y)) :=
    (greenKernel_integrable (c := c) hlam).comp_sub_left x
  exact hK.mul_bdd hH.aestronglyMeasurable
    (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hB y)
theorem greenConv_raw_eq_of_bounded
    (hlam : 0 < lam) {H : ℝ → ℝ} {B : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B) (x : ℝ) :
    (∫ y, greenKernel c lam (x - y) * H y) = greenConv c lam H x := by
  have hfull := greenKernel_comp_const_sub_mul_integrable_of_bounded
    (c := c) (lam := lam) hlam hH hB x
  exact kernelConv_eq_greenConv (c := c) (lam := lam) H x
    hfull.integrableOn hfull.integrableOn
theorem greenConv_eq_translated_integral_of_bounded
    (hlam : 0 < lam) {H : ℝ → ℝ} {B : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B) (x : ℝ) :
    greenConv c lam H x =
      ∫ t, greenKernel c lam (-t) * H (x + t) := by
  rw [← greenKernelConv_eq_translated (c := c) (lam := lam) H x]
  exact (greenConv_raw_eq_of_bounded (c := c) (lam := lam) hlam hH hB x).symm
theorem greenKernelDeriv_measurable_for_leftTail :
    Measurable (greenKernelDeriv c lam) := by
  unfold greenKernelDeriv
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
  · exact Continuous.measurable (by fun_prop)
  · exact Continuous.measurable (by fun_prop)
theorem greenKernelDeriv_integrable_signed_for_leftTail
    (hlam : 0 < lam) :
    Integrable (greenKernelDeriv c lam) := by
  refine (greenKernelDeriv_integrable (c := c) hlam).mono'
    (greenKernelDeriv_measurable_for_leftTail (c := c) (lam := lam)).aestronglyMeasurable ?_
  filter_upwards with z
  simp [Real.norm_eq_abs]
theorem greenKernelDeriv_comp_const_sub_mul_integrable_of_bounded_for_leftTail
    (hlam : 0 < lam) {H : ℝ → ℝ} {B : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B) (x : ℝ) :
    Integrable (fun y => greenKernelDeriv c lam (x - y) * H y) := by
  have hK : Integrable (fun y => greenKernelDeriv c lam (x - y)) := by
    simpa using
      (greenKernelDeriv_integrable_signed_for_leftTail
        (c := c) (lam := lam) hlam).comp_sub_left x
  exact hK.mul_bdd hH.aestronglyMeasurable
    (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hB y)
theorem greenKernelDerivConv_eq_translated_for_leftTail
    (c lam : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    (∫ y, greenKernelDeriv c lam (x - y) * H y)
      = ∫ t, greenKernelDeriv c lam (-t) * H (x + t) := by
  let g : ℝ → ℝ := fun y => greenKernelDeriv c lam (x - y) * H y
  have htrans := integral_add_right_eq_self (μ := (volume : Measure ℝ)) g x
  calc
    (∫ y, greenKernelDeriv c lam (x - y) * H y) = ∫ y, g y := rfl
    _ = ∫ t, g (t + x) := htrans.symm
    _ = ∫ t, greenKernelDeriv c lam (-t) * H (x + t) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        dsimp [g]
        rw [show x - (t + x) = -t by ring]
        ring_nf
theorem greenKernelDerivConv_eq_greenConvDeriv_for_leftTail
    (hlam : 0 < lam) {H : ℝ → ℝ} {B : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B) (x : ℝ) :
    (∫ y, greenKernelDeriv c lam (x - y) * H y)
      = greenConvDeriv c lam H x := by
  have hfull := greenKernelDeriv_comp_const_sub_mul_integrable_of_bounded_for_leftTail
    (c := c) (lam := lam) hlam hH hB x
  have hsplit := MeasureTheory.integral_add_compl
    (s := Set.Iic x) measurableSet_Iic hfull
  simp only [Set.compl_Iic] at hsplit
  have hLeft :
      ∫ y in Set.Iic x, greenKernelDeriv c lam (x - y) * H y
        = (greenDelta c lam)⁻¹ * greenRootMinus c lam *
            Real.exp (greenRootMinus c lam * x) *
              tailLo (greenRootMinus c lam) H x := by
    have hae : ∀ᵐ y : ℝ ∂volume, y ≠ x := by
      rw [ae_iff]
      have hsimpa := (measure_singleton (μ := volume) x)
      simp only [not_not] at hsimpa ⊢; exact hsimpa
    calc
      ∫ y in Set.Iic x, greenKernelDeriv c lam (x - y) * H y
          = ∫ y in Set.Iic x,
              (greenDelta c lam)⁻¹ * greenRootMinus c lam *
                Real.exp (greenRootMinus c lam * x) *
                  gWeight (greenRootMinus c lam) H y := by
            apply MeasureTheory.setIntegral_congr_ae measurableSet_Iic
            filter_upwards [hae] with y hyne hy
            rw [Set.mem_Iic] at hy
            have hxy_pos : 0 < x - y := sub_pos.mpr (lt_of_le_of_ne hy hyne)
            simp only [greenKernelDeriv, if_neg (not_le.mpr hxy_pos)]
            simp only [gWeight]
            rw [show greenRootMinus c lam * (x - y)
                = greenRootMinus c lam * x + (-greenRootMinus c lam) * y by ring,
              Real.exp_add]
            ring
      _ = (greenDelta c lam)⁻¹ * greenRootMinus c lam *
            Real.exp (greenRootMinus c lam * x) *
              tailLo (greenRootMinus c lam) H x := by
            rw [MeasureTheory.integral_const_mul]
            rfl
  have hRight :
      ∫ y in Set.Ioi x, greenKernelDeriv c lam (x - y) * H y
        = (greenDelta c lam)⁻¹ * greenRootPlus c lam *
            Real.exp (greenRootPlus c lam * x) *
              tailHi (greenRootPlus c lam) H x := by
    calc
      ∫ y in Set.Ioi x, greenKernelDeriv c lam (x - y) * H y
          = ∫ y in Set.Ioi x,
              (greenDelta c lam)⁻¹ * greenRootPlus c lam *
                Real.exp (greenRootPlus c lam * x) *
                  gWeight (greenRootPlus c lam) H y := by
            apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
            intro y hy
            rw [Set.mem_Ioi] at hy
            have hxy_neg : x - y ≤ 0 := by linarith
            simp only [greenKernelDeriv, if_pos hxy_neg]
            simp only [gWeight]
            rw [show greenRootPlus c lam * (x - y)
                = greenRootPlus c lam * x + (-greenRootPlus c lam) * y by ring,
              Real.exp_add]
            ring
      _ = (greenDelta c lam)⁻¹ * greenRootPlus c lam *
            Real.exp (greenRootPlus c lam * x) *
              tailHi (greenRootPlus c lam) H x := by
            rw [MeasureTheory.integral_const_mul]
            rfl
  rw [← hsplit, hLeft, hRight, greenConvDeriv]
  ring
theorem greenConvDeriv_eq_translated_integral_of_bounded_for_leftTail
    (hlam : 0 < lam) {H : ℝ → ℝ} {B : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B) (x : ℝ) :
    greenConvDeriv c lam H x =
      ∫ t, greenKernelDeriv c lam (-t) * H (x + t) := by
  rw [← greenKernelDerivConv_eq_translated_for_leftTail c lam H x]
  exact (greenKernelDerivConv_eq_greenConvDeriv_for_leftTail
    (c := c) (lam := lam) hlam hH hB x).symm
theorem greenKernel_neg_mul_translate_integrable_of_bounded
    (hlam : 0 < lam) {H : ℝ → ℝ} {B : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B) (x : ℝ) :
    Integrable (fun t => greenKernel c lam (-t) * H (x + t)) := by
  have hK : Integrable (fun t => greenKernel c lam (-t)) :=
    (greenKernel_integrable (c := c) hlam).comp_neg
  have hshift : AEStronglyMeasurable (fun t : ℝ => H (x + t)) volume :=
    (hH.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  exact hK.mul_bdd hshift
    (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hB (x + t))
/-- Pointwise continuity of the Green convolution under locally uniform source
convergence and a shared uniform bound. -/
theorem paperGreenConv_tendsto_of_source_locallyUniform_of_uniform_bound
    {c lam : ℝ} (hlam : 0 < lam) {Rs : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {B : ℝ}
    (hRs_cont : ∀ n, Continuous (Rs n))
    (hR_cont : Continuous R)
    (hRs_bound : ∀ n y, |Rs n y| ≤ B)
    (hR_bound : ∀ y, |R y| ≤ B)
    (hRs_lim : LocallyUniformConverges Rs R) :
    ∀ x, Tendsto (fun n : ℕ => greenConv c lam (Rs n) x) atTop
      (𝓝 (greenConv c lam R x)) := by
  intro x
  let F : ℕ → ℝ → ℝ := fun n t => greenKernel c lam (-t) * Rs n (x + t)
  let G : ℝ → ℝ := fun t => greenKernel c lam (-t) * R (x + t)
  let bound : ℝ → ℝ := fun t => |greenKernel c lam (-t)| * B
  have hbound_int : Integrable bound := by
    have hK : Integrable (fun t => |greenKernel c lam (-t)|) :=
      ((greenKernel_integrable (c := c) hlam).abs).comp_neg
    simpa [bound] using hK.mul_const B
  have hF_meas :
      ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F n) volume := by
    refine Eventually.of_forall ?_
    intro n
    exact ((greenKernel_continuous (c := c) (lam := lam)).comp
        (continuous_neg.comp continuous_id) |>.mul
      ((hRs_cont n).comp (continuous_const.add continuous_id))).aestronglyMeasurable
  have h_bound :
      ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂volume, ‖F n t‖ ≤ bound t := by
    refine Eventually.of_forall ?_
    intro n
    refine Eventually.of_forall ?_
    intro t
    dsimp [F, bound]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hRs_bound n (x + t)) (abs_nonneg _)
  have h_lim :
      ∀ᵐ t ∂volume, Tendsto (fun n : ℕ => F n t) atTop (𝓝 (G t)) := by
    refine Eventually.of_forall ?_
    intro t
    exact (hRs_lim.tendsto_at (x + t)).const_mul (greenKernel c lam (-t))
  have hInt_tendsto :
      Tendsto (fun n : ℕ => ∫ t, F n t) atTop (𝓝 (∫ t, G t)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := atTop) (F := F) (f := G)
      bound hF_meas h_bound hbound_int h_lim
  have hseq :
      (fun n : ℕ => ∫ t, F n t)
        = fun n : ℕ => greenConv c lam (Rs n) x := by
    funext n
    exact (greenConv_eq_translated_integral_of_bounded
      (c := c) (lam := lam) hlam (hRs_cont n) (hRs_bound n) x).symm
  have htarget : (∫ t, G t) = greenConv c lam R x := by
    exact (greenConv_eq_translated_integral_of_bounded
      (c := c) (lam := lam) hlam hR_cont hR_bound x).symm
  simpa [hseq, htarget] using hInt_tendsto
/-- Pointwise continuity of the differentiated Green convolution under locally
uniform source convergence and a shared uniform bound. -/
theorem paperGreenConvDeriv_tendsto_of_source_locallyUniform_of_uniform_bound
    {c lam : ℝ} (hlam : 0 < lam) {Rs : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {B : ℝ}
    (hRs_cont : ∀ n, Continuous (Rs n))
    (hR_cont : Continuous R)
    (hRs_bound : ∀ n y, |Rs n y| ≤ B)
    (hR_bound : ∀ y, |R y| ≤ B)
    (hRs_lim : LocallyUniformConverges Rs R) :
    ∀ x, Tendsto (fun n : ℕ => greenConvDeriv c lam (Rs n) x) atTop
      (𝓝 (greenConvDeriv c lam R x)) := by
  intro x
  let F : ℕ → ℝ → ℝ := fun n t => greenKernelDeriv c lam (-t) * Rs n (x + t)
  let G : ℝ → ℝ := fun t => greenKernelDeriv c lam (-t) * R (x + t)
  let bound : ℝ → ℝ := fun t => |greenKernelDeriv c lam (-t)| * B
  have hbound_int : Integrable bound := by
    have hK : Integrable (fun t => |greenKernelDeriv c lam (-t)|) :=
      (greenKernelDeriv_integrable (c := c) hlam).comp_neg
    simpa [bound] using hK.mul_const B
  have hK_meas :
      AEStronglyMeasurable (fun t : ℝ => greenKernelDeriv c lam (-t)) volume :=
    ((greenKernelDeriv_measurable_for_leftTail (c := c) (lam := lam)).comp
      measurable_neg).aestronglyMeasurable
  have hF_meas :
      ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F n) volume := by
    refine Eventually.of_forall ?_
    intro n
    exact hK_meas.mul
      ((hRs_cont n).comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have h_bound :
      ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂volume, ‖F n t‖ ≤ bound t := by
    refine Eventually.of_forall ?_
    intro n
    refine Eventually.of_forall ?_
    intro t
    dsimp [F, bound]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hRs_bound n (x + t)) (abs_nonneg _)
  have h_lim :
      ∀ᵐ t ∂volume, Tendsto (fun n : ℕ => F n t) atTop (𝓝 (G t)) := by
    refine Eventually.of_forall ?_
    intro t
    exact (hRs_lim.tendsto_at (x + t)).const_mul (greenKernelDeriv c lam (-t))
  have hInt_tendsto :
      Tendsto (fun n : ℕ => ∫ t, F n t) atTop (𝓝 (∫ t, G t)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := atTop) (F := F) (f := G)
      bound hF_meas h_bound hbound_int h_lim
  have hseq :
      (fun n : ℕ => ∫ t, F n t)
        = fun n : ℕ => greenConvDeriv c lam (Rs n) x := by
    funext n
    exact (greenConvDeriv_eq_translated_integral_of_bounded_for_leftTail
      (c := c) (lam := lam) hlam (hRs_cont n) (hRs_bound n) x).symm
  have htarget : (∫ t, G t) = greenConvDeriv c lam R x := by
    exact (greenConvDeriv_eq_translated_integral_of_bounded_for_leftTail
      (c := c) (lam := lam) hlam hR_cont hR_bound x).symm
  simpa [hseq, htarget] using hInt_tendsto
/-- Spatial continuity of the truncated fixed-source map from a continuous
weighted source and the frozen-field continuity data. -/
theorem paperFixedSourceMap_continuous_of_localSourceBox
    (p : CMParams) {c lam M κ β B H : ℝ} {u Z R : ℝ → ℝ}
    (hlam : 0 < lam) (hB : 0 ≤ B)
    (hZ : Continuous Z)
    (hV : Continuous (frozenElliptic p u))
    (hVderiv : Continuous (deriv (frozenElliptic p u)))
    (hR : PaperLocalHolderSourceBox κ M β B H R) :
    Continuous (paperFixedSourceMap p c lam M κ u Z R) := by
  have hR_const : ∀ y, |R y| ≤ B * M := by
    intro y
    calc
      |R y| ≤ B * upperBarrier κ M y := hR.bound y
      _ ≤ B * M :=
        mul_le_mul_of_nonneg_left (upperBarrier_le_M κ M y) hB
  have hHi : ∀ t,
      IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi t) :=
    fun t => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) hR.cont hR_const t
  have hLo : ∀ t,
      IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic t) :=
    fun t => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) hR.cont hR_const t
  have hW2 : ContDiff ℝ 2 (fun x => greenConv c lam R x) :=
    greenConv_contDiff_two hR.cont hHi hLo
  have hW : Continuous (fun x => greenConv c lam R x) :=
    hW2.continuous
  have hWderiv : Continuous (deriv (fun x => greenConv c lam R x)) :=
    hW2.continuous_deriv (by norm_num)
  have hΘ : Continuous
      (fun x => paperWeightedClamp κ M (fun y => greenConv c lam R y) x) := by
    unfold paperWeightedClamp clampIcc
    exact continuous_const.max ((upperBarrier_continuous κ M).min hW)
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hα : 0 ≤ p.α := by linarith [p.hα]
  have hmg1 : 0 ≤ p.m + p.γ - 1 := by linarith [p.hm, p.hγ]
  have hΘm1 : Continuous
      (fun x => (paperWeightedClamp κ M
        (fun y => greenConv c lam R y) x) ^ (p.m - 1)) :=
    hΘ.rpow_const (fun _ => Or.inr hm1)
  have hΘα : Continuous
      (fun x => (paperWeightedClamp κ M
        (fun y => greenConv c lam R y) x) ^ p.α) :=
    hΘ.rpow_const (fun _ => Or.inr hα)
  have hΘmg1 : Continuous
      (fun x => (paperWeightedClamp κ M
        (fun y => greenConv c lam R y) x) ^ (p.m + p.γ - 1)) :=
    hΘ.rpow_const (fun _ => Or.inr hmg1)
  have hchem : Continuous (fun x =>
      -p.χ * p.m *
        (paperWeightedClamp κ M (fun y => greenConv c lam R y) x) ^ (p.m - 1) *
        deriv (frozenElliptic p u) x *
          deriv (fun y => greenConv c lam R y) x) :=
    (((continuous_const.mul hΘm1).mul hVderiv).mul hWderiv)
  have hinner : Continuous (fun x =>
      1 - p.χ *
          (paperWeightedClamp κ M
            (fun y => greenConv c lam R y) x) ^ (p.m - 1) *
          frozenElliptic p u x
        - ((paperWeightedClamp κ M
              (fun y => greenConv c lam R y) x) ^ p.α
          - p.χ *
              (paperWeightedClamp κ M
                (fun y => greenConv c lam R y) x) ^ (p.m + p.γ - 1))) :=
    (continuous_const.sub ((continuous_const.mul hΘm1).mul hV)).sub
      (hΘα.sub (continuous_const.mul hΘmg1))
  have htotal : Continuous (fun x =>
      (-p.χ * p.m *
          (paperWeightedClamp κ M
            (fun y => greenConv c lam R y) x) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x *
            deriv (fun y => greenConv c lam R y) x
        + paperWeightedClamp κ M (fun y => greenConv c lam R y) x *
            (1 - p.χ *
              (paperWeightedClamp κ M
                (fun y => greenConv c lam R y) x) ^ (p.m - 1) *
              frozenElliptic p u x
              - ((paperWeightedClamp κ M
                    (fun y => greenConv c lam R y) x) ^ p.α
                - p.χ *
                    (paperWeightedClamp κ M
                      (fun y => greenConv c lam R y) x) ^ (p.m + p.γ - 1))))
        + lam * Z x) :=
    (hchem.add (hΘ.mul hinner)).add (continuous_const.mul hZ)
  unfold paperFixedSourceMap paperStepSource_truncated
  dsimp only
  exact htotal
/-- Pointwise continuous dependence of the truncated fixed-source map on the
source profile, for locally uniform source convergence inside one source box. -/
theorem paperFixedSourceMap_tendsto_of_source_locallyUniform_localSourceBox
    (p : CMParams) {c lam M κ β B H : ℝ}
    {u Z : ℝ → ℝ} {Rs : ℕ → ℝ → ℝ} {R : ℝ → ℝ}
    (hlam : 0 < lam) (hBnn : 0 ≤ B)
    (hRs : ∀ n, PaperLocalHolderSourceBox κ M β B H (Rs n))
    (hR : PaperLocalHolderSourceBox κ M β B H R)
    (hLU : LocallyUniformConverges Rs R) :
    ∀ x, Tendsto
      (fun n : ℕ => paperFixedSourceMap p c lam M κ u Z (Rs n) x) atTop
        (𝓝 (paperFixedSourceMap p c lam M κ u Z R x)) := by
  intro x
  have hRs_bound : ∀ n y, |Rs n y| ≤ B * M := by
    intro n y
    exact (hRs n).abs_le_const (B := B) hBnn y
  have hR_bound : ∀ y, |R y| ≤ B * M :=
    hR.abs_le_const (B := B) hBnn
  have hW :
      Tendsto (fun n : ℕ => greenConv c lam (Rs n) x) atTop
        (𝓝 (greenConv c lam R x)) :=
    paperGreenConv_tendsto_of_source_locallyUniform_of_uniform_bound
      (c := c) (lam := lam) hlam
      (fun n => (hRs n).cont) hR.cont hRs_bound hR_bound hLU x
  have hWd :
      Tendsto (fun n : ℕ => greenConvDeriv c lam (Rs n) x) atTop
        (𝓝 (greenConvDeriv c lam R x)) :=
    paperGreenConvDeriv_tendsto_of_source_locallyUniform_of_uniform_bound
      (c := c) (lam := lam) hlam
      (fun n => (hRs n).cont) hR.cont hRs_bound hR_bound hLU x
  have hderiv_seq :
      (fun n : ℕ => deriv (fun y => greenConv c lam (Rs n) y) x) =
        fun n : ℕ => greenConvDeriv c lam (Rs n) x := by
    funext n
    exact (greenConv_hasDerivAt
      (c := c) (lam := lam) (hRs n).cont
      ((hRs n).gWeight_Ioi (c := c) (lam := lam) hlam hBnn)
      ((hRs n).gWeight_Iic (c := c) (lam := lam) hlam hBnn) x).deriv
  have hderiv_target :
      deriv (fun y => greenConv c lam R y) x = greenConvDeriv c lam R x :=
    (greenConv_hasDerivAt
      (c := c) (lam := lam) hR.cont
      (hR.gWeight_Ioi (c := c) (lam := lam) hlam hBnn)
      (hR.gWeight_Iic (c := c) (lam := lam) hlam hBnn) x).deriv
  let Θs : ℕ → ℝ := fun n =>
    paperWeightedClamp κ M (fun y => greenConv c lam (Rs n) y) x
  let Θ : ℝ := paperWeightedClamp κ M (fun y => greenConv c lam R y) x
  have hΘ : Tendsto Θs atTop (𝓝 Θ) := by
    unfold Θs Θ paperWeightedClamp
    exact
      ((clampIcc_lipschitz (upperBarrier κ M x)).continuous.tendsto
        (greenConv c lam R x)).comp hW
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hα : 0 ≤ p.α := by linarith [p.hα]
  have hmg1 : 0 ≤ p.m + p.γ - 1 := by linarith [p.hm, p.hγ]
  have hΘm1 : Tendsto (fun n : ℕ => (Θs n) ^ (p.m - 1)) atTop
      (𝓝 (Θ ^ (p.m - 1))) :=
    hΘ.rpow_const (Or.inr hm1)
  have hΘα : Tendsto (fun n : ℕ => (Θs n) ^ p.α) atTop
      (𝓝 (Θ ^ p.α)) :=
    hΘ.rpow_const (Or.inr hα)
  have hΘmg1 : Tendsto (fun n : ℕ => (Θs n) ^ (p.m + p.γ - 1)) atTop
      (𝓝 (Θ ^ (p.m + p.γ - 1))) :=
    hΘ.rpow_const (Or.inr hmg1)
  have hderiv_tendsto :
      Tendsto (fun n : ℕ => deriv (fun y => greenConv c lam (Rs n) y) x) atTop
        (𝓝 (deriv (fun y => greenConv c lam R y) x)) := by
    simpa [hderiv_seq, hderiv_target] using hWd
  have hchem :
      Tendsto
        (fun n : ℕ =>
          -p.χ * p.m * (Θs n) ^ (p.m - 1) *
            deriv (frozenElliptic p u) x *
              deriv (fun y => greenConv c lam (Rs n) y) x)
        atTop
        (𝓝
          (-p.χ * p.m * Θ ^ (p.m - 1) *
            deriv (frozenElliptic p u) x *
              deriv (fun y => greenConv c lam R y) x)) := by
    have hprod :=
      (hΘm1.const_mul (-p.χ * p.m * deriv (frozenElliptic p u) x)).mul
        hderiv_tendsto
    simpa [mul_assoc, mul_left_comm, mul_comm] using hprod
  have hinner :
      Tendsto
        (fun n : ℕ =>
          1 - p.χ * (Θs n) ^ (p.m - 1) * frozenElliptic p u x
            - ((Θs n) ^ p.α - p.χ * (Θs n) ^ (p.m + p.γ - 1)))
        atTop
        (𝓝
          (1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
            - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1)))) := by
    have hone :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds
    have hterm1 :
        Tendsto
          (fun n : ℕ =>
            p.χ * (Θs n) ^ (p.m - 1) * frozenElliptic p u x)
          atTop
          (𝓝 (p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x)) := by
      have hraw := hΘm1.const_mul (p.χ * frozenElliptic p u x)
      simpa [mul_assoc, mul_left_comm, mul_comm] using hraw
    have hterm2 :
        Tendsto
          (fun n : ℕ => p.χ * (Θs n) ^ (p.m + p.γ - 1))
          atTop
          (𝓝 (p.χ * Θ ^ (p.m + p.γ - 1))) :=
      hΘmg1.const_mul p.χ
    have hparen :
        Tendsto
          (fun n : ℕ =>
            (Θs n) ^ p.α - p.χ * (Θs n) ^ (p.m + p.γ - 1))
          atTop
          (𝓝 (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1))) :=
      hΘα.sub hterm2
    have hraw := (hone.sub hterm1).sub hparen
    simpa [mul_assoc, mul_left_comm, mul_comm] using hraw
  have hreact :
      Tendsto
        (fun n : ℕ =>
          Θs n *
            (1 - p.χ * (Θs n) ^ (p.m - 1) * frozenElliptic p u x
              - ((Θs n) ^ p.α - p.χ * (Θs n) ^ (p.m + p.γ - 1))))
        atTop
        (𝓝
          (Θ *
            (1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
              - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1))))) :=
    hΘ.mul hinner
  have hlin :
      Tendsto (fun _ : ℕ => lam * Z x) atTop (𝓝 (lam * Z x)) :=
    tendsto_const_nhds
  have htotal := (hchem.add hreact).add hlin
  simpa [paperFixedSourceMap, paperStepSource_truncated,
    paperStepTruncatedNonlinearity, Θs, Θ, hderiv_seq, hderiv_target,
    mul_assoc, mul_left_comm, mul_comm] using htotal
/-- Weighted source-box bound for the truncated fixed-source map.  The only
non-box analytic inputs are the standard frozen-field bounds and the scalar
large-`B` inequality. -/
theorem paperFixedSourceMap_bound_of_localSourceBox
    (p : CMParams) {c lam M κ β B H BV BVd : ℝ} {u Z R : ℝ → ℝ}
    (hlam : 0 < lam)
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hBnn : 0 ≤ B)
    (hBVnn : 0 ≤ BV) (hBVdnn : 0 ≤ BVd)
    (hZ0 : ∀ x, 0 ≤ Z x)
    (hZB : ∀ x, Z x ≤ upperBarrier κ M x)
    (hVbound : ∀ x, |frozenElliptic p u x| ≤ BV)
    (hVderiv_bound : ∀ x, |deriv (frozenElliptic p u) x| ≤ BVd)
    (hscalar :
      |(-p.χ * p.m)| * M ^ (p.m - 1) * BVd *
            greenWeightedMass1 c lam κ * B
        + (1 + |p.χ| * M ^ (p.m - 1) * BV
            + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1))
        + lam ≤ B)
    (hR : PaperLocalHolderSourceBox κ M β B H R) :
    ∀ x, |paperFixedSourceMap p c lam M κ u Z R x| ≤
      B * upperBarrier κ M x := by
  intro x
  let W : ℝ → ℝ := fun y => greenConv c lam R y
  let Θ : ℝ := paperWeightedClamp κ M W x
  let Ux : ℝ := upperBarrier κ M x
  have hUx0 : 0 ≤ Ux := by
    dsimp [Ux]
    exact upperBarrier_nonneg hM x
  have hΘmem :
      Θ ∈ Set.Icc (0 : ℝ) Ux := by
    dsimp [Θ, W, Ux]
    exact paperWeightedClamp_mem_Icc (κ := κ) (M := M)
      (W := fun y => greenConv c lam R y) hM x
  have hΘabs : |Θ| ≤ Ux := by
    rw [abs_of_nonneg hΘmem.1]
    exact hΘmem.2
  have hm1_nonneg : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hα_nonneg : 0 ≤ p.α := by linarith [p.hα]
  have hmg1_nonneg : 0 ≤ p.m + p.γ - 1 := by linarith [p.hm, p.hγ]
  have hΘm1 :
      |Θ ^ (p.m - 1)| ≤ M ^ (p.m - 1) := by
    dsimp [Θ, W]
    exact paperWeightedClamp_rpow_abs_le_M
      (κ := κ) (M := M) (a := p.m - 1)
      (W := fun y => greenConv c lam R y) hM hm1_nonneg x
  have hΘα :
      |Θ ^ p.α| ≤ M ^ p.α := by
    dsimp [Θ, W]
    exact paperWeightedClamp_rpow_abs_le_M
      (κ := κ) (M := M) (a := p.α)
      (W := fun y => greenConv c lam R y) hM hα_nonneg x
  have hΘmg1 :
      |Θ ^ (p.m + p.γ - 1)| ≤ M ^ (p.m + p.γ - 1) := by
    dsimp [Θ, W]
    exact paperWeightedClamp_rpow_abs_le_M
      (κ := κ) (M := M) (a := p.m + p.γ - 1)
      (W := fun y => greenConv c lam R y) hM hmg1_nonneg x
  have hWderiv :
      |deriv W x| ≤
        greenWeightedMass1 c lam κ * (B * Ux) := by
    dsimp [W, Ux]
    exact PaperLocalHolderSourceBox.deriv_greenConv_abs_le
      (c := c) (lam := lam) (β := β) (Hbox := H)
      hlam hrpκ hrmκ hκ hM hBnn hR x
  have hmass1_nonneg : 0 ≤ greenWeightedMass1 c lam κ :=
    greenWeightedMass1_nonneg (c := c) (lam := lam) hlam hrpκ hrmκ
  have hM_m1_nonneg : 0 ≤ M ^ (p.m - 1) :=
    Real.rpow_nonneg hM (p.m - 1)
  have hM_α_nonneg : 0 ≤ M ^ p.α :=
    Real.rpow_nonneg hM p.α
  have hM_mg1_nonneg : 0 ≤ M ^ (p.m + p.γ - 1) :=
    Real.rpow_nonneg hM (p.m + p.γ - 1)
  have hderivCoeff_nonneg :
      0 ≤ |(-p.χ * p.m)| * M ^ (p.m - 1) * BVd *
          greenWeightedMass1 c lam κ * B := by
    positivity
  have hinnerCoeff_nonneg :
      0 ≤ 1 + |p.χ| * M ^ (p.m - 1) * BV
          + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1) := by
    positivity
  have hlinearCoeff_nonneg : 0 ≤ lam := hlam.le
  have hchem :
      |(-p.χ * p.m) * Θ ^ (p.m - 1) *
          deriv (frozenElliptic p u) x * deriv W x|
        ≤ (|(-p.χ * p.m)| * M ^ (p.m - 1) * BVd *
            greenWeightedMass1 c lam κ * B) * Ux := by
    calc
      |(-p.χ * p.m) * Θ ^ (p.m - 1) *
          deriv (frozenElliptic p u) x * deriv W x|
          = |(-p.χ * p.m)| * |Θ ^ (p.m - 1)| *
              |deriv (frozenElliptic p u) x| * |deriv W x| := by
            rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |(-p.χ * p.m)| * M ^ (p.m - 1) *
              BVd * (greenWeightedMass1 c lam κ * (B * Ux)) := by
            gcongr
            exact hVderiv_bound x
      _ = (|(-p.χ * p.m)| * M ^ (p.m - 1) * BVd *
              greenWeightedMass1 c lam κ * B) * Ux := by
            ring
  have hχΘm1V :
      |p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x|
        ≤ |p.χ| * M ^ (p.m - 1) * BV := by
    calc
      |p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x|
          = |p.χ| * |Θ ^ (p.m - 1)| * |frozenElliptic p u x| := by
            rw [abs_mul, abs_mul]
      _ ≤ |p.χ| * M ^ (p.m - 1) * BV := by
            gcongr
            exact hVbound x
  have hχΘmg1 :
      |p.χ * Θ ^ (p.m + p.γ - 1)|
        ≤ |p.χ| * M ^ (p.m + p.γ - 1) := by
    calc
      |p.χ * Θ ^ (p.m + p.γ - 1)|
          = |p.χ| * |Θ ^ (p.m + p.γ - 1)| := by
            rw [abs_mul]
      _ ≤ |p.χ| * M ^ (p.m + p.γ - 1) := by
            gcongr
  have hinner :
      |1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
          - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1))|
        ≤ 1 + |p.χ| * M ^ (p.m - 1) * BV
          + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1) := by
    let A : ℝ := p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
    let Pα : ℝ := Θ ^ p.α
    let Cγ : ℝ := p.χ * Θ ^ (p.m + p.γ - 1)
    have hrewrite :
        1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
            - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1))
          = (1 + -A + -Pα) + Cγ := by
      dsimp [A, Pα, Cγ]
      ring
    rw [hrewrite]
    have htri₁ :
        |(1 + -A + -Pα) + Cγ| ≤ |1 + -A + -Pα| + |Cγ| :=
      abs_add_le _ _
    have htri₂ :
        |1 + -A + -Pα| ≤ |1 + -A| + |Pα| := by
      simpa using abs_add_le (1 + -A) (-Pα)
    have htri₃ : |1 + -A| ≤ |(1 : ℝ)| + |A| := by
      simpa using abs_add_le (1 : ℝ) (-A)
    have htri :
        |(1 + -A + -Pα) + Cγ| ≤ |(1 : ℝ)| + |A| + |Pα| + |Cγ| := by
      linarith
    have hA : |A| ≤ |p.χ| * M ^ (p.m - 1) * BV := by
      dsimp [A]
      exact hχΘm1V
    have hP : |Pα| ≤ M ^ p.α := by
      dsimp [Pα]
      exact hΘα
    have hC : |Cγ| ≤ |p.χ| * M ^ (p.m + p.γ - 1) := by
      dsimp [Cγ]
      exact hχΘmg1
    have h1 : |(1 : ℝ)| = 1 := abs_of_nonneg zero_le_one
    linarith
  have hreact :
      |Θ *
          (1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
            - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1)))|
        ≤ (1 + |p.χ| * M ^ (p.m - 1) * BV
          + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1)) * Ux := by
    calc
      |Θ *
          (1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
            - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1)))|
          = |Θ| *
              |1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
                - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1))| := by
            rw [abs_mul]
      _ ≤ Ux *
            (1 + |p.χ| * M ^ (p.m - 1) * BV
              + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1)) := by
            gcongr
      _ = (1 + |p.χ| * M ^ (p.m - 1) * BV
              + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1)) * Ux := by
            ring
  have hZabs : |Z x| ≤ Ux := by
    rw [abs_of_nonneg (hZ0 x)]
    exact hZB x
  have hlin :
      |lam * Z x| ≤ lam * Ux := by
    calc
      |lam * Z x| = lam * |Z x| := by
        rw [abs_mul, abs_of_nonneg hlam.le]
      _ ≤ lam * Ux := mul_le_mul_of_nonneg_left hZabs hlam.le
  unfold paperFixedSourceMap paperStepSource_truncated paperStepTruncatedNonlinearity
    paperWeightedClamp
  dsimp only [W, Θ, Ux] at *
  calc
    |(-p.χ * p.m * Θ ^ (p.m - 1) *
          deriv (frozenElliptic p u) x * deriv W x
        + Θ *
          (1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
            - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1)))
        + lam * Z x)|
        ≤ |(-p.χ * p.m) * Θ ^ (p.m - 1) *
              deriv (frozenElliptic p u) x * deriv W x|
            + |Θ *
              (1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
                - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1)))|
            + |lam * Z x| := by
          have htri := abs_add_le
            ((-p.χ * p.m) * Θ ^ (p.m - 1) *
              deriv (frozenElliptic p u) x * deriv W x
              + Θ *
                (1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
                  - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1))))
            (lam * Z x)
          have htri₂ := abs_add_le
            ((-p.χ * p.m) * Θ ^ (p.m - 1) *
              deriv (frozenElliptic p u) x * deriv W x)
            (Θ *
              (1 - p.χ * Θ ^ (p.m - 1) * frozenElliptic p u x
                - (Θ ^ p.α - p.χ * Θ ^ (p.m + p.γ - 1))))
          linarith
    _ ≤ (|(-p.χ * p.m)| * M ^ (p.m - 1) * BVd *
            greenWeightedMass1 c lam κ * B) * Ux
        + (1 + |p.χ| * M ^ (p.m - 1) * BV
            + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1)) * Ux
        + lam * Ux := by
          linarith
    _ = (|(-p.χ * p.m)| * M ^ (p.m - 1) * BVd *
            greenWeightedMass1 c lam κ * B
        + (1 + |p.χ| * M ^ (p.m - 1) * BV
            + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1))
        + lam) * Ux := by
          ring
    _ ≤ B * Ux := mul_le_mul_of_nonneg_right hscalar hUx0
/-- Paper-step analytic data with the bounded-source Green tails omitted.

The omitted fields are closed by `paperStepAnalytic_of_core`; source existence,
continuity, and boundedness remain explicit data. -/
structure PaperStepAnalyticCore
    (p : CMParams) (c lam M κ Λ : ℝ) (u Z W : ℝ → ℝ) where
  R : ℝ → ℝ
  source_eq : R = paperStepSource p c lam u Z W
  green_repr : W = fun x => greenConv c lam R x
  R_cont : Continuous R
  R_bound_const : ℝ
  R_bound : ∀ y, |R y| ≤ R_bound_const
  R_bound_eq : Λ = 2 * (greenDelta c lam)⁻¹ * R_bound_const
/-- Build the analytic core once the fixed source has been produced.

This is the exact interface between the nonlinear fixed-point step
`R = source(u,Z,greenConv R)` and the Green/resolvent bookkeeping used by the
paper producer. -/
def paperStepAnalyticCore_of_fixed_source
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z R : ℝ → ℝ}
    (hsource : R = paperStepSource p c lam u Z (fun x => greenConv c lam R x))
    (hRcont : Continuous R) (B : ℝ) (hRbound : ∀ y, |R y| ≤ B)
    (hΛ : Λ = 2 * (greenDelta c lam)⁻¹ * B) :
    PaperStepAnalyticCore p c lam M κ Λ u Z (fun x => greenConv c lam R x) :=
  { R := R
    source_eq := hsource
    green_repr := rfl
    R_cont := hRcont
    R_bound_const := B
    R_bound := hRbound
    R_bound_eq := hΛ }
/-- The exact fixed-source payload needed after the nonlinear fixed-point step.

This is deliberately only the nonlinear fixed-source conclusion:
`R = paperStepSource ... (greenConv R)`, plus the continuous bounded source data
needed by `paperStepAnalyticCore_of_fixed_source`.  Barrier and Route-A data are
assembled in `WavePaperWaveDerivative.lean`. -/
structure PaperStepFixedSourceCore
    (p : CMParams) (c lam M κ Λ : ℝ) (u Z : ℝ → ℝ) where
  R : ℝ → ℝ
  source_eq : R = paperStepSource p c lam u Z (fun x => greenConv c lam R x)
  R_cont : Continuous R
  R_bound_const : ℝ
  R_bound : ∀ y, |R y| ≤ R_bound_const
  R_bound_eq : Λ = 2 * (greenDelta c lam)⁻¹ * R_bound_const
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
namespace PaperStepFixedSourceCore
/-- The Green profile produced by a fixed source. -/
def W
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z : ℝ → ℝ}
    (h : PaperStepFixedSourceCore p c lam M κ Λ u Z) : ℝ → ℝ :=
  fun x => greenConv c lam h.R x
/-- A fixed source immediately gives the analytic core consumed downstream. -/
def analyticCore
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z : ℝ → ℝ}
    (h : PaperStepFixedSourceCore p c lam M κ Λ u Z) :
    PaperStepAnalyticCore p c lam M κ Λ u Z h.W :=
  paperStepAnalyticCore_of_fixed_source
    (p := p) (c := c) (lam := lam) (M := M) (κ := κ) (Λ := Λ)
    (u := u) (Z := Z) (R := h.R)
    h.source_eq h.R_cont h.R_bound_const h.R_bound h.R_bound_eq
end PaperStepFixedSourceCore
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- Sup bound for a Green convolution from a bounded continuous source. -/
theorem greenConv_abs_le_of_bound
    (hlam : 0 < lam) {H : ℝ → ℝ} {B : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B) (x : ℝ) :
    |greenConv c lam H x| ≤ lam⁻¹ * B := by
  let Hb : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup H hH B
      (fun y => by simpa [Real.norm_eq_abs] using hB y)
  have hraw :
      (∫ y, greenKernel c lam (x - y) * H y) = greenConv c lam H x :=
    greenConv_raw_eq_of_bounded (c := c) (lam := lam) hlam hH hB x
  rw [← hraw]
  have hker :
      |kernelConvVal (greenKernel c lam) Hb x|
        ≤ (∫ z, |greenKernel c lam z|) * ‖Hb‖ :=
    kernelConvVal_abs_le (K := greenKernel c lam)
      (greenKernel_integrable (c := c) hlam) Hb x
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hnorm : ‖Hb‖ ≤ B :=
    (BoundedContinuousFunction.norm_le hB_nonneg).2
      (fun y => by (have hsimpa := hB y; simp only [norm_eq_abs, ge_iff_le] at hsimpa ⊢;
                    exact hsimpa))
  have hl1_nonneg : 0 ≤ ∫ z, |greenKernel c lam z| :=
    integral_nonneg fun z => abs_nonneg _
  calc
    |∫ y, greenKernel c lam (x - y) * H y|
        = |kernelConvVal (greenKernel c lam) Hb x| := by rfl
    _ ≤ (∫ z, |greenKernel c lam z|) * ‖Hb‖ := hker
    _ ≤ (∫ z, |greenKernel c lam z|) * B :=
      mul_le_mul_of_nonneg_left hnorm hl1_nonneg
    _ = lam⁻¹ * B := by rw [greenKernel_l1_eq (c := c) hlam]
/-- Small-radius choice for a Hölder modulus. -/
theorem exists_pos_radius_holder_mul_le
    {H β ε : ℝ} (hH : 0 ≤ H) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ η > 0, H * η ^ β ≤ ε := by
  let base : ℝ := ε / (H + 1)
  let η : ℝ := base ^ β⁻¹
  have hden : 0 < H + 1 := by linarith
  have hbase : 0 < base := div_pos hε hden
  have hη : 0 < η := by
    dsimp [η]
    exact Real.rpow_pos_of_pos hbase β⁻¹
  refine ⟨η, hη, ?_⟩
  have hηpow : η ^ β = base := by
    dsimp [η, base]
    rw [Real.rpow_inv_rpow hbase.le (ne_of_gt hβ)]
  rw [hηpow]
  dsimp [base]
  have hmuldiv : H * (ε / (H + 1)) = (H * ε) / (H + 1) := by ring
  rw [hmuldiv, div_le_iff₀ hden]
  nlinarith
/-- Pointwise convergence plus a shared Hölder modulus upgrades to local-uniform
convergence on compact intervals. -/
theorem locallyUniform_of_pointwise_of_equiHolder
    {z : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {H β : ℝ}
    (hH : 0 ≤ H) (hβ : 0 < β)
    (hpt : ∀ x, Tendsto (fun k => z k x) atTop (𝓝 (f x)))
    (hzH : ∀ k, ∀ x y, |z k x - z k y| ≤ H * |x - y| ^ β)
    (hfH : ∀ x y, |f x - f y| ≤ H * |x - y| ^ β) :
    LocallyUniformConverges z f := by
  intro R hR ε hε
  obtain ⟨η, hη_pos, hHη⟩ :=
    exists_pos_radius_holder_mul_le (H := H) (β := β) (ε := ε / 3)
      hH hβ (by linarith)
  obtain ⟨Nnode, hNnode⟩ := exists_nat_gt (2 * R / η)
  set node : ℕ → ℝ := fun i => -R + (i : ℝ) * η with hnode_def
  have hcover : ∀ x ∈ Set.Icc (-R) R, ∃ i : ℕ, i ≤ Nnode ∧ |x - node i| ≤ η := by
    intro x hx
    rw [Set.mem_Icc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    set t : ℝ := (x + R) / η with ht_def
    have ht_nonneg : 0 ≤ t := by
      rw [ht_def]
      exact div_nonneg (by linarith) hη_pos.le
    set i : ℕ := ⌊t⌋₊ with hi_def
    refine ⟨i, ?_, ?_⟩
    · have hi_le_t : (i : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_le : t ≤ 2 * R / η := by
        rw [ht_def]
        have hnum : x + R ≤ 2 * R := by nlinarith [hx2]
        gcongr
      have hiR : (i : ℝ) < (Nnode : ℝ) :=
        lt_of_le_of_lt (le_trans hi_le_t ht_le) hNnode
      have : i < Nnode := by exact_mod_cast hiR
      exact le_of_lt this
    · have hi_le_t : (i : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_lt : t < (i : ℝ) + 1 := Nat.lt_floor_add_one t
      have hlow : (i : ℝ) * η ≤ x + R := by
        have := mul_le_mul_of_nonneg_right hi_le_t hη_pos.le
        rwa [ht_def, div_mul_cancel₀ _ (ne_of_gt hη_pos)] at this
      have hhigh : x + R < ((i : ℝ) + 1) * η := by
        have := mul_lt_mul_of_pos_right ht_lt hη_pos
        rwa [ht_def, div_mul_cancel₀ _ (ne_of_gt hη_pos)] at this
      rw [hnode_def, abs_le]
      constructor <;> [nlinarith [hlow]; nlinarith [hhigh]]
  have hpt3 : ∀ i : ℕ, ∀ᶠ k in atTop, |z k (node i) - f (node i)| < ε / 3 := by
    intro i
    have h2 := Metric.tendsto_atTop.mp (hpt (node i)) (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := h2
    rw [eventually_atTop]
    exact ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩
  have hfin : ∀ᶠ k in atTop,
      ∀ i : ℕ, i ≤ Nnode → |z k (node i) - f (node i)| < ε / 3 := by
    have : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (Nnode + 1),
        |z k (node i) - f (node i)| < ε / 3 := by
      apply (eventually_all_finset (Finset.range (Nnode + 1))).mpr
      intro i _; exact hpt3 i
    filter_upwards [this] with k hk i hi
    exact hk i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  filter_upwards [hfin] with k hk x hx
  obtain ⟨i, hi_le, hxnode⟩ := hcover x hx
  have hnode_conv := hk i hi_le
  have hHstep : H * |x - node i| ^ β ≤ ε / 3 := by
    have hpow : |x - node i| ^ β ≤ η ^ β :=
      Real.rpow_le_rpow (abs_nonneg _) hxnode hβ.le
    exact le_trans (mul_le_mul_of_nonneg_left hpow hH) hHη
  have hHstep' : H * |node i - x| ^ β ≤ ε / 3 := by
    rw [abs_sub_comm]
    exact hHstep
  have hL1 : |z k x - z k (node i)| ≤ ε / 3 :=
    le_trans (hzH k x (node i)) hHstep
  have hL3 : |f (node i) - f x| ≤ ε / 3 :=
    le_trans (hfH (node i) x) hHstep'
  have htri1 : |z k x - f x|
      ≤ |z k x - z k (node i)| + |z k (node i) - f (node i)| +
        |f (node i) - f x| := by
    have e : z k x - f x =
        (z k x - z k (node i)) + (z k (node i) - f (node i)) +
          (f (node i) - f x) := by
      ring
    rw [e]
    calc
      |(z k x - z k (node i)) + (z k (node i) - f (node i)) +
          (f (node i) - f x)|
          ≤ |(z k x - z k (node i)) +
              (z k (node i) - f (node i))| + |f (node i) - f x| :=
            abs_add_le _ _
      _ ≤ |z k x - z k (node i)| + |z k (node i) - f (node i)| +
          |f (node i) - f x| := by
            have := abs_add_le (z k x - z k (node i))
              (z k (node i) - f (node i))
            linarith
  have : |z k x - z k (node i)| + |z k (node i) - f (node i)| +
      |f (node i) - f x| < ε := by
    linarith [hL1, hL3, hnode_conv]
  linarith [htri1, this]
/-- Pointwise selection for uniformly bounded families with a shared Hölder
modulus.  The proof is the same rational diagonal as Helly, with a Hölder
squeeze from rationals to all real points. -/
def HolderPointwiseSelection (A H β : ℝ) : Prop :=
  ∀ gs : ℕ → ℝ → ℝ,
    (∀ k, ∀ x y, |gs k x - gs k y| ≤ H * |x - y| ^ β) →
    (∀ k x, |gs k x| ≤ A) →
      ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
        ∃ g : ℝ → ℝ,
          (∀ x, Tendsto (fun n => gs (subseq n) x) atTop (𝓝 (g x))) ∧
          (∀ x y, |g x - g y| ≤ H * |x - y| ^ β)
theorem holder_pointwise_selection
    (A H β : ℝ) (_hA : 0 ≤ A) (hH : 0 ≤ H) (hβ : 0 < β) :
    HolderPointwiseSelection A H β := by
  intro gs hHolder hB
  obtain ⟨φ, hφ, f₀, hrat⟩ := helly_rational_diagonal gs hB
  have hcauchy : ∀ x : ℝ, CauchySeq (fun n => gs (φ n) x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hHδ⟩ :=
      exists_pos_radius_holder_mul_le (H := H) (β := β) (ε := ε / 4)
        hH hβ (by linarith)
    obtain ⟨q, hq⟩ := exists_rat_near x hδpos
    have hqCauchy : CauchySeq (fun n => gs (φ n) (q : ℝ)) :=
      (hrat q).cauchySeq
    rw [Metric.cauchySeq_iff] at hqCauchy
    obtain ⟨N, hN⟩ := hqCauchy (ε / 3) (by linarith)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hxm :
        |gs (φ m) x - gs (φ m) (q : ℝ)| ≤ H * |x - q| ^ β :=
      hHolder (φ m) x q
    have hxn :
        |gs (φ n) x - gs (φ n) (q : ℝ)| ≤ H * |x - q| ^ β :=
      hHolder (φ n) x q
    have hmid : dist (gs (φ m) (q : ℝ)) (gs (φ n) (q : ℝ)) < ε / 3 :=
      hN m hm n hn
    rw [Real.dist_eq] at hmid ⊢
    have hHqbound : H * |x - q| ^ β ≤ ε / 4 := by
      have hpow : |x - (q : ℝ)| ^ β ≤ δ ^ β :=
        Real.rpow_le_rpow (abs_nonneg _) (le_of_lt hq) hβ.le
      exact le_trans (mul_le_mul_of_nonneg_left hpow hH) hHδ
    have htri : |gs (φ m) x - gs (φ n) x|
        ≤ |gs (φ m) x - gs (φ m) (q : ℝ)|
          + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|
          + |gs (φ n) (q : ℝ) - gs (φ n) x| := by
      calc
        |gs (φ m) x - gs (φ n) x|
            = |(gs (φ m) x - gs (φ m) (q : ℝ))
                + (gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ))
                + (gs (φ n) (q : ℝ) - gs (φ n) x)| := by
              ring_nf
        _ ≤ |(gs (φ m) x - gs (φ m) (q : ℝ))
              + (gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ))|
              + |gs (φ n) (q : ℝ) - gs (φ n) x| := abs_add_le _ _
        _ ≤ (|gs (φ m) x - gs (φ m) (q : ℝ)|
              + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|)
              + |gs (φ n) (q : ℝ) - gs (φ n) x| := by
              gcongr
              exact abs_add_le _ _
    have hxn' :
        |gs (φ n) (q : ℝ) - gs (φ n) x| ≤ H * |x - q| ^ β := by
      rw [abs_sub_comm]
      exact hxn
    have hmid' : |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)| < ε / 3 := hmid
    calc
      |gs (φ m) x - gs (φ n) x|
          ≤ |gs (φ m) x - gs (φ m) (q : ℝ)|
              + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|
              + |gs (φ n) (q : ℝ) - gs (φ n) x| := htri
      _ < ε / 4 + ε / 3 + ε / 4 := by
            have h1 : |gs (φ m) x - gs (φ m) (q : ℝ)| ≤ ε / 4 :=
              le_trans hxm hHqbound
            have h3 : |gs (φ n) (q : ℝ) - gs (φ n) x| ≤ ε / 4 :=
              le_trans hxn' hHqbound
            linarith
      _ ≤ ε := by linarith
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  refine ⟨φ, hφ, g, hg, ?_⟩
  intro x y
  have htend : Tendsto (fun n => |gs (φ n) x - gs (φ n) y|) atTop
      (𝓝 (|g x - g y|)) := by
    have := ((hg x).sub (hg y)).abs
    simpa using this
  refine le_of_tendsto htend ?_
  filter_upwards with n
  exact hHolder (φ n) x y
/-- Close the Green bookkeeping fields of `PaperStepAnalytic` from bounded
continuous source data. -/
def paperStepAnalytic_of_core
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam) (hc : PaperStepAnalyticCore p c lam M κ Λ u Z W) :
    PaperStepAnalytic p c lam M κ Λ u Z W :=
  { R := hc.R
    source_eq := hc.source_eq
    green_repr := hc.green_repr
    conv_form := by
      calc
        W = fun x => greenConv c lam hc.R x := hc.green_repr
        _ = fun x => ∫ y, greenKernel c lam (x - y) * hc.R y := by
          funext x
          exact (greenConv_raw_eq_of_bounded
            (c := c) (lam := lam) hlam hc.R_cont hc.R_bound x).symm
    R_cont := hc.R_cont
    R_bound := ⟨hc.R_bound_const, hc.R_bound, hc.R_bound_eq⟩
    R_hi := fun x =>
      gWeight_integrableOn_Ioi_of_bounded
        (greenRootPlus_pos (c := c) hlam) hc.R_cont hc.R_bound x
    R_lo := fun x =>
      gWeight_integrableOn_Iic_of_bounded
        (greenRootMinus_neg (c := c) hlam) hc.R_cont hc.R_bound x
    R_int_trans := fun x =>
      greenKernel_neg_mul_translate_integrable_of_bounded
        (c := c) (lam := lam) hlam hc.R_cont hc.R_bound x }
theorem paperStep_contDiff_two_of_core
    {p : CMParams} {M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam) (hc : PaperStepAnalyticCore p c lam M κ Λ u Z W) :
    ContDiff ℝ 2 W := by
  let ha := paperStepAnalytic_of_core (c := c) (lam := lam) hlam hc
  rw [ha.green_repr]
  exact greenConv_contDiff_two ha.R_cont ha.R_hi ha.R_lo
theorem paperStep_contDiff_three_of_core_reg
    {p : CMParams} {M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam) (hc : PaperStepAnalyticCore p c lam M κ Λ u Z W)
    (hRreg : ContDiff ℝ 1 hc.R) :
    ContDiff ℝ 3 W := by
  let ha := paperStepAnalytic_of_core (c := c) (lam := lam) hlam hc
  rw [ha.green_repr]
  exact greenConv_contDiff_three hRreg ha.R_hi ha.R_lo
/-- Smooth-source C³ Green bootstrap away from zeros of the produced step.

The holds C² Green bootstrap supplies `W ∈ C²`; the previous source
regularity lemma gives `R ∈ C¹` under the displayed nonzero hypothesis, and the
existing Green bootstrap then yields `W ∈ C³`. -/
theorem paperStep_contDiff_three_of_core_smooth_nonzero
    {p : CMParams} {M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (hc : PaperStepAnalyticCore p c lam M κ Λ u Z W)
    (hZ : ContDiff ℝ 1 Z)
    (hV : ContDiff ℝ 2 (frozenElliptic p u))
    (hWnz : ∀ x, W x ≠ 0) :
    ContDiff ℝ 3 W := by
  have hW2 : ContDiff ℝ 2 W :=
    paperStep_contDiff_two_of_core (c := c) (lam := lam) hlam hc
  have hRreg : ContDiff ℝ 1 hc.R := by
    rw [hc.source_eq]
    exact paperStepSource_contDiff_one_of_nonzero
      (p := p) (c := c) (lam := lam) hZ hW2 hWnz hV
  exact paperStep_contDiff_three_of_core_reg
    (c := c) (lam := lam) hlam hc hRreg
def frozenElliptic_holderQuant_of_trap
    (p : CMParams) {κ M β : ℝ} {u : ℝ → ℝ}
    (hM : 0 < M) (hu : InWaveTrapSet κ M u)
    (hβpos : 0 < β) (hβle : β ≤ 1) :
    HolderQuant β (fun x => frozenElliptic p u x) := by
  let C : ℝ := M ^ p.γ
  have hC : 0 ≤ C := Real.rpow_nonneg hM.le p.γ
  have hbound : ∀ x, |frozenElliptic p u x| ≤ C := by
    intro x
    rw [abs_of_nonneg (frozenElliptic_nonneg_of_inWaveTrapSet p hu x)]
    exact frozenElliptic_le_rpow_of_inWaveTrapSet p hM hu x
  have hderiv : ∀ x, |deriv (fun x => frozenElliptic p u x) x| ≤ C := by
    intro x
    calc
      |deriv (fun x => frozenElliptic p u x) x|
          = |deriv (frozenElliptic p u) x| := rfl
      _ ≤ frozenElliptic p u x :=
        frozenElliptic_deriv_abs_le p hu.cunif_bdd hu.nonneg x
      _ ≤ C := frozenElliptic_le_rpow_of_inWaveTrapSet p hM hu x
  have hdiff : Differentiable ℝ (fun x => frozenElliptic p u x) :=
    frozenElliptic_differentiable p hu.cunif_bdd hu.nonneg
  exact HolderQuant.of_lipschitz hβpos hβle hC hC hbound
    (abs_sub_le_of_deriv_abs_le_core hdiff hderiv)
def frozenEllipticDeriv_holderQuant_of_trap
    (p : CMParams) {κ M β : ℝ} {u : ℝ → ℝ}
    (hM : 0 < M) (hu : InWaveTrapSet κ M u)
    (hβpos : 0 < β) (hβle : β ≤ 1) :
    HolderQuant β (fun x => deriv (frozenElliptic p u) x) := by
  let C : ℝ := M ^ p.γ
  let L : ℝ := 2 * C
  have hC : 0 ≤ C := Real.rpow_nonneg hM.le p.γ
  have hL : 0 ≤ L := by positivity
  have huγ_bound : ∀ x, (u x) ^ p.γ ≤ C := by
    intro x
    have huM : u x ≤ M := le_trans (hu.le_upperBarrier x) (upperBarrier_le_M κ M x)
    exact Real.rpow_le_rpow (hu.nonneg x) huM (by linarith [p.hγ])
  have hbound : ∀ x, |deriv (frozenElliptic p u) x| ≤ C := by
    intro x
    calc
      |deriv (frozenElliptic p u) x| ≤ frozenElliptic p u x :=
        frozenElliptic_deriv_abs_le p hu.cunif_bdd hu.nonneg x
      _ ≤ C := frozenElliptic_le_rpow_of_inWaveTrapSet p hM hu x
  have hdiff : Differentiable ℝ (fun x => deriv (frozenElliptic p u) x) := by
    intro x
    exact frozenElliptic_deriv_differentiableAt p hu.cunif_bdd hu.nonneg x
  have hderiv : ∀ x, |deriv (fun x => deriv (frozenElliptic p u) x) x| ≤ L := by
    intro x
    have hV : |frozenElliptic p u x| ≤ C := by
      rw [abs_of_nonneg (frozenElliptic_nonneg_of_inWaveTrapSet p hu x)]
      exact frozenElliptic_le_rpow_of_inWaveTrapSet p hM hu x
    have huγ0 : 0 ≤ (u x) ^ p.γ := Real.rpow_nonneg (hu.nonneg x) p.γ
    have huγabs : |(u x) ^ p.γ| ≤ C := by
      rw [abs_of_nonneg huγ0]
      exact huγ_bound x
    calc
      |deriv (fun x => deriv (frozenElliptic p u) x) x|
          = |deriv (deriv (frozenElliptic p u)) x| := rfl
      _ = |frozenElliptic p u x - (u x) ^ p.γ| := by
        rw [frozenElliptic_deriv_deriv_eq p hu.cunif_bdd hu.nonneg x]
      _ ≤ |frozenElliptic p u x| + |(u x) ^ p.γ| := abs_sub _ _
      _ ≤ C + C := add_le_add hV huγabs
      _ = L := by ring
  exact HolderQuant.of_lipschitz hβpos hβle hC hL hbound
    (abs_sub_le_of_deriv_abs_le_core hdiff hderiv)
def PaperIterateBase.localLipQuant
    {p : CMParams} {c κ M : ℝ} {u Z : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hZ : PaperIterateBase p c κ M u Z) :
    LocalLipQuant Z := by
  let LZ : ℝ := Classical.choose hZ.deriv_le
  have hLZ : 0 ≤ LZ := (Classical.choose_spec hZ.deriv_le).1
  have hderivZ : ∀ x, |deriv Z x| ≤ LZ :=
    (Classical.choose_spec hZ.deriv_le).2
  let LU : ℝ := κ * Real.exp κ * M
  let L : ℝ := max LU LZ
  have hLU : 0 ≤ LU := by positivity
  have hL : 0 ≤ L := le_trans hLU (le_max_left _ _)
  have hbound : ∀ x, |Z x| ≤ M := by
    intro x
    rw [abs_of_nonneg (hZ.nonneg x)]
    exact le_trans (hZ.le_barrier x) (upperBarrier_le_M κ M x)
  have hlocal : ∀ x y, |x - y| ≤ 1 → |Z x - Z y| ≤ L * |x - y| := by
    intro x y hxy
    rcases hZ.diff with hEq | hdiff
    · subst Z
      calc
        |upperBarrier κ M x - upperBarrier κ M y|
            ≤ LU * |x - y| := upperBarrier_abs_sub_le_local hκ hM hxy
        _ ≤ L * |x - y| :=
          mul_le_mul_of_nonneg_right (le_max_left LU LZ) (abs_nonneg _)
    · have hlip := abs_sub_le_of_deriv_abs_le_core hdiff hderivZ x y
      calc
        |Z x - Z y| ≤ LZ * |x - y| := hlip
        _ ≤ L * |x - y| :=
          mul_le_mul_of_nonneg_right (le_max_right LU LZ) (abs_nonneg _)
  exact
    { C := M
      L := L
      C_nonneg := hM
      L_nonneg := hL
      bound := hbound
      local_lip := hlocal }
/-- The old-profile fields actually consumed by the fixed-source Schauder
construction.  A supersolution inequality and spatial monotonicity belong to
the Rothe order argument, not to source existence. -/
structure PaperFixedSourceOldData
    (κ M : ℝ) (Z : ℝ → ℝ) : Type where
  cont : Continuous Z
  nonneg : ∀ x, 0 ≤ Z x
  le_barrier : ∀ x, Z x ≤ upperBarrier κ M x
  L : ℝ
  L_nonneg : 0 ≤ L
  local_lip : ∀ x y, |x - y| ≤ 1 → |Z x - Z y| ≤ L * |x - y|
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
namespace PaperFixedSourceOldData
def localLipQuant
    {κ M : ℝ} {Z : ℝ → ℝ}
    (hZ : PaperFixedSourceOldData κ M Z) : LocalLipQuant Z :=
  { C := M
    L := hZ.L
    C_nonneg := le_trans (hZ.nonneg 0)
      ((hZ.le_barrier 0).trans (upperBarrier_le_M κ M 0))
    L_nonneg := hZ.L_nonneg
    bound := fun x => by
      rw [abs_of_nonneg (hZ.nonneg x)]
      exact (hZ.le_barrier x).trans (upperBarrier_le_M κ M x)
    local_lip := hZ.local_lip }
def holderQuant
    {κ M β : ℝ} {Z : ℝ → ℝ}
    (hZ : PaperFixedSourceOldData κ M Z)
    (hβpos : 0 < β) (hβle : β ≤ 1) : HolderQuant β Z :=
  hZ.localLipQuant.toHolder hβpos hβle
end PaperFixedSourceOldData
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- Forget the order fields of the legacy Rothe old-iterate package. -/
def PaperIterateBase.toFixedSourceOldData
    {p : CMParams} {c κ M : ℝ} {u Z : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hZ : PaperIterateBase p c κ M u Z) :
    PaperFixedSourceOldData κ M Z := by
  let q := hZ.localLipQuant (κ := κ) (M := M) hκ hM
  exact
    { cont := hZ.cont
      nonneg := hZ.nonneg
      le_barrier := hZ.le_barrier
      L := q.L
      L_nonneg := q.L_nonneg
      local_lip := q.local_lip }
theorem paperFixedSourceMap_holder_kernel_of_oldData
    (p : CMParams) {c lam M κ B : ℝ} {u Z : ℝ → ℝ}
    (hlam : 0 < lam)
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 < M) (hBnn : 0 ≤ B)
    (hu : InWaveTrapSet κ M u)
    (hZ : PaperFixedSourceOldData κ M Z) :
    ∃ H0 : ℝ, 0 ≤ H0 ∧
      ∀ (Hbox : ℝ), (ω : ℝ → ℝ) → ∀ R,
        PaperLocalHolderSourceBox κ M (paperWeightedHolderExponent p) B Hbox R →
        ∀ x y,
          |paperFixedSourceMap p c lam M κ u Z R x -
              paperFixedSourceMap p c lam M κ u Z R y| ≤
            H0 * |x - y| ^ paperWeightedHolderExponent p := by
  let β : ℝ := paperWeightedHolderExponent p
  have hβpos : 0 < β := by
    dsimp [β]
    exact paperWeightedHolderExponent_pos p
  have hβle : β ≤ 1 := by
    dsimp [β]
    exact paperWeightedHolderExponent_le_one p
  let BM : ℝ := B * M
  let Cw : ℝ := greenWeightedMass0 c lam κ * BM
  let Lw : ℝ := greenWeightedMass1 c lam κ * BM
  let Cwd : ℝ := greenWeightedMass1 c lam κ * BM
  let Lwd : ℝ := BM + |c| * Cwd + lam * Cw
  let LU : ℝ := κ * Real.exp κ * M
  let Lθ : ℝ := LU + Lw
  let CV : ℝ := M ^ p.γ
  let LZ : ℝ := hZ.L
  let bΘ : HolderBudget :=
    { C := M
      H := max Lθ (2 * M)
      C_nonneg := hM.le
      H_nonneg := by
        have hmass1 : 0 ≤ greenWeightedMass1 c lam κ :=
          greenWeightedMass1_nonneg (c := c) (lam := lam) hlam hrpκ hrmκ
        have hBM : 0 ≤ BM := by dsimp [BM]; positivity
        have hLw : 0 ≤ Lw := by dsimp [Lw]; positivity
        have hLU : 0 ≤ LU := by dsimp [LU]; positivity
        exact le_trans (add_nonneg hLU hLw) (le_max_left _ _) }
  let bWd : HolderBudget :=
    { C := Cwd
      H := max Lwd (2 * Cwd)
      C_nonneg := by
        have hmass1 : 0 ≤ greenWeightedMass1 c lam κ :=
          greenWeightedMass1_nonneg (c := c) (lam := lam) hlam hrpκ hrmκ
        dsimp [Cwd, BM]
        positivity
      H_nonneg := by
        have hmass0 : 0 ≤ greenWeightedMass0 c lam κ :=
          greenWeightedMass0_nonneg (c := c) (lam := lam) hlam hrpκ hrmκ
        have hmass1 : 0 ≤ greenWeightedMass1 c lam κ :=
          greenWeightedMass1_nonneg (c := c) (lam := lam) hlam hrpκ hrmκ
        have hBM : 0 ≤ BM := by dsimp [BM]; positivity
        have hCw : 0 ≤ Cw := by dsimp [Cw]; positivity
        have hCwd : 0 ≤ Cwd := by dsimp [Cwd]; positivity
        have hLwd : 0 ≤ Lwd := by dsimp [Lwd, BM]; positivity
        exact le_trans hLwd (le_max_left _ _) }
  let bV : HolderBudget :=
    { C := CV
      H := max CV (2 * CV)
      C_nonneg := by dsimp [CV]; positivity
      H_nonneg := by
        have hCV : 0 ≤ CV := by dsimp [CV]; positivity
        exact le_trans hCV (le_max_left _ _) }
  let bVd : HolderBudget :=
    { C := CV
      H := max (2 * CV) (2 * CV)
      C_nonneg := by dsimp [CV]; positivity
      H_nonneg := by
        have hCV : 0 ≤ CV := by dsimp [CV]; positivity
        exact le_trans (by positivity : 0 ≤ 2 * CV) (le_max_left _ _) }
  let bZ : HolderBudget :=
    { C := M
      H := max LZ (2 * M)
      C_nonneg := hM.le
      H_nonneg := by
        have hLZ : 0 ≤ LZ := hZ.L_nonneg
        exact le_trans hLZ (le_max_left _ _) }
  let Hself_m1 : ℝ := max (Lθ ^ β) (2 * M ^ β)
  let Hlip_m1 : ℝ := rpowLip (p.m - 1) M * bΘ.H
  let bm1 : HolderBudget :=
    { C := M ^ (p.m - 1)
      H := max Hself_m1 Hlip_m1
      C_nonneg := by positivity
      H_nonneg := by
        have hLθ : 0 ≤ Lθ := by
          have hmass1 : 0 ≤ greenWeightedMass1 c lam κ :=
            greenWeightedMass1_nonneg (c := c) (lam := lam) hlam hrpκ hrmκ
          dsimp [Lθ, LU, Lw, BM]
          positivity
        have hself : 0 ≤ Hself_m1 := by
          dsimp [Hself_m1]
          exact le_trans (Real.rpow_nonneg hLθ β) (le_max_left _ _)
        exact le_trans hself (le_max_left _ _) }
  let bα : HolderBudget :=
    { C := M ^ p.α
      H := rpowLip p.α M * bΘ.H
      C_nonneg := by positivity
      H_nonneg := by
        have hLip : 0 ≤ rpowLip p.α M := rpowLip_nonneg p.hα hM.le
        exact mul_nonneg hLip bΘ.H_nonneg }
  let bmg : HolderBudget :=
    { C := M ^ (p.m + p.γ - 1)
      H := rpowLip (p.m + p.γ - 1) M * bΘ.H
      C_nonneg := by positivity
      H_nonneg := by
        have hpow : 1 ≤ p.m + p.γ - 1 := by linarith [p.hm, p.hγ]
        have hLip : 0 ≤ rpowLip (p.m + p.γ - 1) M := rpowLip_nonneg hpow hM.le
        exact mul_nonneg hLip bΘ.H_nonneg }
  let bChem : HolderBudget :=
    HolderBudget.const_mul (-p.χ * p.m) ((bm1.mul bVd).mul bWd)
  let bInner : HolderBudget :=
    (HolderBudget.const 1).sub
      (HolderBudget.const_mul p.χ (bm1.mul bV)) |>.sub
      (bα.sub (HolderBudget.const_mul p.χ bmg))
  let bReact : HolderBudget := bΘ.mul bInner
  let bLin : HolderBudget := HolderBudget.const_mul lam bZ
  let bTotal : HolderBudget := (bChem.add bReact).add bLin
  refine ⟨bTotal.H, bTotal.H_nonneg, ?_⟩
  intro Hbox ω R hR x y
  let W : ℝ → ℝ := fun z => greenConv c lam R z
  let Θ : ℝ → ℝ := fun z => paperWeightedClamp κ M W z
  let hWloc : LocalLipQuant W := by
    simpa [W, BM, Cw, Lw] using
      PaperLocalHolderSourceBox.greenConv_localLipQuant
        (c := c) (lam := lam) (β := β) (Hbox := Hbox)
        hlam hrpκ hrmκ hκ hM.le hBnn hR
  let hΘloc : LocalLipQuant Θ := by
    simpa [Θ, W, LU, Lθ, BM, Cw, Lw] using
      paperWeightedClamp_localLipQuant (κ := κ) (M := M) (W := W)
        hM.le (upperBarrier_localLipQuant hκ hM.le) hWloc
  have hΘrange : ∀ z, Θ z ∈ Set.Icc (0 : ℝ) M := by
    intro z
    have hz := paperWeightedClamp_mem_Icc (κ := κ) (M := M) (W := W) hM.le z
    exact ⟨hz.1, le_trans hz.2 (upperBarrier_le_M κ M z)⟩
  let hΘQ : HolderQuant β Θ := by
    exact (hΘloc.toHolder hβpos hβle).inflate bΘ.C_nonneg bΘ.H_nonneg
      (by dsimp [hΘloc, bΘ]; rfl)
      (by dsimp [hΘloc, bΘ, Lθ]; rfl)
  let hVQ : HolderQuant β (fun z => frozenElliptic p u z) := by
    exact (frozenElliptic_holderQuant_of_trap p hM hu hβpos hβle).inflate
      bV.C_nonneg bV.H_nonneg
      (by dsimp [frozenElliptic_holderQuant_of_trap, bV, CV]; rfl)
      (by dsimp [frozenElliptic_holderQuant_of_trap, bV, CV]; rfl)
  let hVdQ : HolderQuant β (fun z => deriv (frozenElliptic p u) z) := by
    exact (frozenEllipticDeriv_holderQuant_of_trap p hM hu hβpos hβle).inflate
      bVd.C_nonneg bVd.H_nonneg
      (by dsimp [frozenEllipticDeriv_holderQuant_of_trap, bVd, CV]; rfl)
      (by dsimp [frozenEllipticDeriv_holderQuant_of_trap, bVd, CV]; rfl)
  have hHi := hR.gWeight_Ioi (c := c) (lam := lam) hlam hBnn
  have hLo := hR.gWeight_Iic (c := c) (lam := lam) hlam hBnn
  have hWderiv_eq :
      (fun z => deriv W z) = fun z => greenConvDeriv c lam R z := by
    funext z
    dsimp [W]
    exact (greenConv_hasDerivAt (c := c) (lam := lam) hR.cont hHi hLo z).deriv
  let hWdQ : HolderQuant β (fun z => greenConvDeriv c lam R z) := by
    exact (PaperLocalHolderSourceBox.greenConvDeriv_holderQuant
        (c := c) (lam := lam) (β := β) (Hbox := Hbox)
        hlam hrpκ hrmκ hκ hM.le hBnn hβpos hβle hR).inflate
      bWd.C_nonneg bWd.H_nonneg
      (by dsimp [PaperLocalHolderSourceBox.greenConvDeriv_holderQuant, bWd, BM, Cw, Cwd, Lwd]; rfl)
      (by dsimp [PaperLocalHolderSourceBox.greenConvDeriv_holderQuant, bWd, BM, Cw, Cwd, Lwd]; rfl)
  let hZQ : HolderQuant β Z := by
    exact (hZ.holderQuant hβpos hβle).inflate
      bZ.C_nonneg bZ.H_nonneg
      (by dsimp [PaperFixedSourceOldData.holderQuant,
        PaperFixedSourceOldData.localLipQuant, bZ, LZ]; rfl)
      (by dsimp [PaperFixedSourceOldData.holderQuant,
        PaperFixedSourceOldData.localLipQuant, bZ, LZ]; rfl)
  let hΘm1Q : HolderQuant β (fun z => Θ z ^ (p.m - 1)) := by
    by_cases hm1 : p.m = 1
    · have hfun : (fun z => Θ z ^ (p.m - 1)) = fun _ : ℝ => (1 : ℝ) := by
        funext z
        simp [hm1]
      let hconst : HolderQuant β (fun _ : ℝ => (1 : ℝ)) :=
        (HolderQuant.const β 1).inflate bm1.C_nonneg bm1.H_nonneg
          (by dsimp [HolderQuant.const, bm1]; simp [hm1])
          (by exact bm1.H_nonneg)
      have hconstC : hconst.C = bm1.C := by
        dsimp [hconst, HolderQuant.inflate]
      have hconstH : hconst.H = bm1.H := by
        dsimp [hconst, HolderQuant.inflate]
      refine
        { C := bm1.C
          H := bm1.H
          C_nonneg := bm1.C_nonneg
          H_nonneg := bm1.H_nonneg
          bound := ?_
          holder := ?_ }
      · intro z
        have := hconst.bound z
        simpa [hm1, hconstC] using this
      · intro z z'
        have := hconst.holder z z'
        simpa [hm1, hconstH] using this
    · by_cases hm2 : p.m < 2
      · have hβeq : β = p.m - 1 := by
          dsimp [β, paperWeightedHolderExponent]
          rw [if_neg hm1, if_pos hm2]
        let hinfl : HolderQuant β (fun z => Θ z ^ β) :=
          (hΘloc.rpow_selfHolderOnIcc hβpos hβle hM.le hΘrange).inflate
            bm1.C_nonneg bm1.H_nonneg
            (by
              change M ^ β ≤ M ^ (p.m - 1)
              rw [hβeq])
            (by
              change max (hΘloc.L ^ β) (2 * M ^ β) ≤ max Hself_m1 Hlip_m1
              calc
                max (hΘloc.L ^ β) (2 * M ^ β) = Hself_m1 := by
                  dsimp [Hself_m1, hΘloc, Lθ]
                  rfl
                _ ≤ max Hself_m1 Hlip_m1 := le_max_left _ _)
        have hinflC : hinfl.C = bm1.C := by
          dsimp [hinfl, HolderQuant.inflate]
        have hinflH : hinfl.H = bm1.H := by
          dsimp [hinfl, HolderQuant.inflate]
        refine
          { C := bm1.C
            H := bm1.H
            C_nonneg := bm1.C_nonneg
            H_nonneg := bm1.H_nonneg
            bound := ?_
            holder := ?_ }
        · intro z
          have := hinfl.bound z
          simpa [hβeq, hinflC] using this
        · intro z z'
          have := hinfl.holder z z'
          simpa [hβeq, hinflH] using this
      · have hpow : 1 ≤ p.m - 1 := by linarith
        refine (hΘQ.rpow_lipschitz_on_Icc hpow hM.le hΘrange).inflate
          bm1.C_nonneg bm1.H_nonneg ?_ ?_
        · dsimp [bm1]
          rfl
        · dsimp [bm1, Hlip_m1]
          exact le_max_right Hself_m1 Hlip_m1
  let hΘαQ : HolderQuant β (fun z => Θ z ^ p.α) :=
    (hΘQ.rpow_lipschitz_on_Icc p.hα hM.le hΘrange).inflate
      bα.C_nonneg bα.H_nonneg (by rfl) (by rfl)
  let hΘmgQ : HolderQuant β (fun z => Θ z ^ (p.m + p.γ - 1)) := by
    have hpow : 1 ≤ p.m + p.γ - 1 := by linarith [p.hm, p.hγ]
    exact (hΘQ.rpow_lipschitz_on_Icc hpow hM.le hΘrange).inflate
      bmg.C_nonneg bmg.H_nonneg (by rfl) (by rfl)
  let hChemQ : HolderQuant β (fun z =>
      (-p.χ * p.m) *
        ((Θ z ^ (p.m - 1) * deriv (frozenElliptic p u) z) *
          greenConvDeriv c lam R z)) :=
    HolderQuant.const_mul ((hΘm1Q.mul hVdQ).mul hWdQ)
  let hInnerQ : HolderQuant β (fun z =>
      (1 - p.χ * (Θ z ^ (p.m - 1) * frozenElliptic p u z)) -
        (Θ z ^ p.α - p.χ * Θ z ^ (p.m + p.γ - 1))) :=
    ((HolderQuant.const β 1).sub
      (HolderQuant.const_mul (hΘm1Q.mul hVQ))).sub
      (hΘαQ.sub (HolderQuant.const_mul hΘmgQ))
  let hReactQ : HolderQuant β (fun z => Θ z *
      ((1 - p.χ * (Θ z ^ (p.m - 1) * frozenElliptic p u z)) -
        (Θ z ^ p.α - p.χ * Θ z ^ (p.m + p.γ - 1)))) :=
    hΘQ.mul hInnerQ
  let hLinQ : HolderQuant β (fun z => lam * Z z) :=
    HolderQuant.const_mul hZQ
  let hTotalQ : HolderQuant β (fun z =>
      ((-p.χ * p.m) *
          ((Θ z ^ (p.m - 1) * deriv (frozenElliptic p u) z) *
            greenConvDeriv c lam R z)
        + Θ z *
          ((1 - p.χ * (Θ z ^ (p.m - 1) * frozenElliptic p u z)) -
            (Θ z ^ p.α - p.χ * Θ z ^ (p.m + p.γ - 1))))
        + lam * Z z) :=
    (hChemQ.add hReactQ).add hLinQ
  have hholder := hTotalQ.holder x y
  have hΘC : hΘQ.C = bΘ.C := by
    dsimp [hΘQ, HolderQuant.inflate]
  have hΘH : hΘQ.H = bΘ.H := by
    dsimp [hΘQ, HolderQuant.inflate]
  have hVC : hVQ.C = bV.C := by
    dsimp [hVQ, HolderQuant.inflate]
  have hVH : hVQ.H = bV.H := by
    dsimp [hVQ, HolderQuant.inflate]
  have hVdC : hVdQ.C = bVd.C := by
    dsimp [hVdQ, HolderQuant.inflate]
  have hVdH : hVdQ.H = bVd.H := by
    dsimp [hVdQ, HolderQuant.inflate]
  have hWdC : hWdQ.C = bWd.C := by
    dsimp [hWdQ, HolderQuant.inflate]
  have hWdH : hWdQ.H = bWd.H := by
    dsimp [hWdQ, HolderQuant.inflate]
  have hZC : hZQ.C = bZ.C := by
    dsimp [hZQ, HolderQuant.inflate]
  have hZH : hZQ.H = bZ.H := by
    dsimp [hZQ, HolderQuant.inflate]
  have hΘm1C : hΘm1Q.C = bm1.C := by
    dsimp [hΘm1Q]
    by_cases hm1 : p.m = 1
    · simp [hm1]
    · by_cases hm2 : p.m < 2
      · simp [hm1, hm2]
      · simp [hm1, hm2, HolderQuant.inflate]
  have hΘm1H : hΘm1Q.H = bm1.H := by
    dsimp [hΘm1Q]
    by_cases hm1 : p.m = 1
    · simp [hm1]
    · by_cases hm2 : p.m < 2
      · simp [hm1, hm2]
      · simp [hm1, hm2, HolderQuant.inflate]
  have hΘαC : hΘαQ.C = bα.C := by
    dsimp [hΘαQ, HolderQuant.inflate]
  have hΘαH : hΘαQ.H = bα.H := by
    dsimp [hΘαQ, HolderQuant.inflate]
  have hΘmgC : hΘmgQ.C = bmg.C := by
    dsimp [hΘmgQ, HolderQuant.inflate]
  have hΘmgH : hΘmgQ.H = bmg.H := by
    dsimp [hΘmgQ, HolderQuant.inflate]
  have hHtotal : hTotalQ.H = bTotal.H := by
    dsimp [hTotalQ, hChemQ, hInnerQ, hReactQ, hLinQ,
      bTotal, bChem, bInner, bReact, bLin,
      HolderQuant.add, HolderBudget.add, HolderQuant.mul, HolderBudget.mul,
      HolderQuant.const_mul, HolderBudget.const_mul, HolderQuant.sub,
      HolderBudget.sub, HolderQuant.neg, HolderBudget.neg,
      HolderQuant.const, HolderBudget.const]
    rw [hΘm1C, hΘm1H, hΘC, hΘH, hVC, hVH, hVdC, hVdH,
      hWdC, hWdH, hZH, hΘαC, hΘαH, hΘmgC, hΘmgH]
  rw [hHtotal] at hholder
  have hWdx :
      deriv (fun y => greenConv c lam R y) x = greenConvDeriv c lam R x := by
    simpa [W] using congrArg (fun f : ℝ → ℝ => f x) hWderiv_eq
  have hWdy :
      deriv (fun y => greenConv c lam R y) y = greenConvDeriv c lam R y := by
    simpa [W] using congrArg (fun f : ℝ → ℝ => f y) hWderiv_eq
  unfold paperFixedSourceMap paperStepSource_truncated paperStepTruncatedNonlinearity
  dsimp only [W, Θ, β] at hholder ⊢
  rw [hWdx, hWdy]
  convert hholder using 1
  ring_nf
/-- Backwards-compatible holder-kernel wrapper for a legacy Rothe iterate. -/
theorem paperFixedSourceMap_holder_kernel
    (p : CMParams) {c lam M κ B : ℝ} {u Z : ℝ → ℝ}
    (hlam : 0 < lam)
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 < M) (hBnn : 0 ≤ B)
    (hu : InWaveTrapSet κ M u)
    (hZ : PaperIterateBase p c κ M u Z) :
    ∃ H0 : ℝ, 0 ≤ H0 ∧
      ∀ (Hbox : ℝ), (ω : ℝ → ℝ) → ∀ R,
        PaperLocalHolderSourceBox κ M (paperWeightedHolderExponent p) B Hbox R →
        ∀ x y,
          |paperFixedSourceMap p c lam M κ u Z R x -
              paperFixedSourceMap p c lam M κ u Z R y| ≤
            H0 * |x - y| ^ paperWeightedHolderExponent p :=
  paperFixedSourceMap_holder_kernel_of_oldData p hlam hrpκ hrmκ hκ hM hBnn
    hu (hZ.toFixedSourceOldData hκ hM.le)
/-- Scalar hypotheses which make the paper upper barrier a super-solution at
the only points where the truncated upper maximum principle consumes it.

This is deliberately a scalar bundle, not the super-solution proposition itself:
`Lemma_4_1_neg_holds_away_from_interface` supplies the genuine paper barrier
root, and `maxSub_upperBarrier_ne_interface` proves that a differentiable
Green-produced `W` cannot make `W - upperBarrier` attain its positive maximum at
the interface kink. -/
structure PaperUpperBarrierSuperScalarConditions
    (p : CMParams) (c κ M : ℝ) : Prop where
  hχ : p.χ ≤ 0
  hα : p.α ≤ p.m + p.γ - 1
  hκ1 : κ < 1
  hγκ : p.γ * κ < 1
  hmκ : κ * p.m ≤ 1
  hM : 1 ≤ M
  hMbound :
    |p.χ| * (1 + p.m * p.γ * κ ^ 2) /
        (1 - p.γ ^ 2 * κ ^ 2) *
        M ^ (p.m + p.γ - p.α - 1) ≤
      1 + |p.χ| * M ^ (p.m + p.γ - p.α - 1)
  hc : c = κ + κ⁻¹
/-- At the interface kink, the paper operator of `upperBarrier` has the same
value as the constant-`M` paper barrier: the classical derivative values of the
barrier are the Mathlib junk value `0` there. -/
theorem paperWaveOperator_upperBarrier_interface_eq
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (hM : 0 < M)
    {x : ℝ} (hx : Real.exp (-κ * x) = M) :
    paperWaveOperator p c u (upperBarrier κ M) x =
      M * (1 - p.χ * M ^ (p.m - 1) * frozenElliptic p u x
        - (M ^ p.α - p.χ * M ^ (p.m + p.γ - 1))) := by
  unfold paperWaveOperator
  rw [upperBarrier_iteratedDeriv_two_eq_zero_at_interface hκ hM hx,
    upperBarrier_deriv_eq_zero_at_interface hκ hM hx,
    upperBarrier_eq_M_at_interface hx]
  ring
/-- Interface branch of the paper upper-barrier super-solution, proved from the
same scalar conditions as the constant-region branch. -/
theorem paperWaveOperator_upperBarrier_interface_nonpos_neg
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (hκ : 0 < κ) (hM : 1 ≤ M)
    (hu : InWaveTrapSet κ M u)
    {x : ℝ} (hx : Real.exp (-κ * x) = M) :
    paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hconst := paperWaveOperator_const_nonpos_neg
    p (c := c) hχ hα hκ hM hu x
  rw [paperWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x] at hconst
  rw [paperWaveOperator_upperBarrier_interface_eq p hκ hMpos hx]
  exact hconst
/-- Full paper upper-barrier super-solution from scalar wave-speed/barrier
conditions.

Away from the kink this is exactly the committed Lemma 4.1 paper branch.  At
the kink the paper operator is the constant-`M` expression and is closed by the
same scalar constant-barrier estimate. -/
theorem paperUpperBarrier_super_of_scalar
    {p : CMParams} {c κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ)
    (hscalar : PaperUpperBarrierSuperScalarConditions p c κ M)
    (hu : InMonotoneWaveTrapSet κ M u) :
    ∀ x, paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  intro x
  by_cases hx : Real.exp (-κ * x) = M
  · exact paperWaveOperator_upperBarrier_interface_nonpos_neg
      (p := p) (c := c) (κ := κ) (M := M) (u := u)
      hscalar.hχ hscalar.hα hκ hscalar.hM hu.trap hx
  · exact
      Lemma_4_1_neg_holds_away_from_interface
        (p := p) (c := c) (κ := κ) (M := M) (u := u)
        hscalar.hχ hscalar.hα hκ hscalar.hκ1 hscalar.hγκ
        hscalar.hmκ hscalar.hM hscalar.hMbound hu.trap hscalar.hc
        x hx
end Chemotaxis.Paper1
end
end


