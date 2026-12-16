-- Prove2me | Definitions.hex_fa.hex_bf.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineSuccessor
-- name    : Chemotaxis_Paper1_WholeLineChiPosHalfLineSuccessor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:22:36.052957+00:00
-- url     : https://prove2.me/theorems/fabfc4ab-48e4-59ff-b2c9-34f34f10de2e
-- title:
--   Positive co-moving restart data
-- statement:
--   Consider the canonical whole-line Cauchy solution $u$ in the ceiling regime, with bounded uniformly continuous initial data that are nonnegative everywhere and strictly positive at the left end. Fix a real frame speed $c$ and a restart time $t_0>0$. Assume that $u(t,x)\le G$ for every $t\ge0$ and every $x\in\mathbb R$. The continuous restart profile uses the following extension to all real restart times $s$ and positions $z$.
--   $$
--   q(s,z)=u_c\bigl(t_0+\max\{s,0\},z\bigr),\qquad u_c(t,z)=u(t,z+ct).
--   $$
--
--   The restart data package the regularity and range of the orbit in moving coordinates. The extension holds the restart slice fixed for $s<0$ and agrees with the physical orbit for every $s\ge0$.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosHalfLineSuccessor.lean, lines 25-166, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b2.hex_ac.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCoMovingComparisonNatural
import Definitions.hex_36.hex_ae.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGlobalStrictPositivityNatural
import Definitions.hex_4d.hex_f3.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPlateauComparisonNatural
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Regularity and range data for the canonical orbit restarted at `t₀` in
the co-moving coordinate.  The clamp by `max s 0` gives a globally continuous
representative while agreeing with the physical restart for `s ≥ 0`. -/
structure WholeLineChiPosCoMovingRestartData
    (p : CMParams) (u₀ : WholeLineBUC) (c t₀ G : ℝ) where
  q : ℝ → ℝ → ℝ
  eq_global : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ z,
    q s z = coMovingPath c (wholeLineCauchyGlobalU p u₀) (t₀ + s) z
  continuous : Continuous (fun z : ℝ × ℝ => q z.1 z.2)
  mem_Icc : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ z, q s z ∈ Set.Icc (0 : ℝ) G
  positive : ∀ ⦃s z : ℝ⦄, 0 < s → 0 < q s z
  time_operator : ∀ ⦃s z : ℝ⦄, 0 < s →
    HasDerivAt (fun r : ℝ => q r z)
      (paperWaveOperator p c (q s) (q s) z) s
  slice_contDiff_two : ∀ ⦃s : ℝ⦄, 0 < s → ContDiff ℝ 2 (q s)
/-- Construct co-moving restart data from the canonical global solution. -/
def wholeLineCauchyGlobal_positiveCoMovingRestartData
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1) (c : ℝ)
    {t₀ G : ℝ} (ht₀ : 0 < t₀)
    (hupper : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G) :
    WholeLineChiPosCoMovingRestartData p u₀ c t₀ G := by
  let q : ℝ → ℝ → ℝ := fun s z =>
    wholeLineCauchyGlobalU p u₀ (t₀ + max s 0)
      (z + c * (t₀ + max s 0))
  refine
    { q := q
      eq_global := ?_
      continuous := ?_
      mem_Icc := ?_
      positive := ?_
      time_operator := ?_
      slice_contDiff_two := ?_ }
  · intro s hs z
    simp [q, max_eq_left hs, coMovingPath]
  · rw [continuous_iff_continuousAt]
    intro z
    have hphys : 0 < t₀ + max z.1 0 := by
      have : 0 ≤ max z.1 0 := le_max_right _ _
      linarith
    have hbase := wholeLineCauchyGlobalU_joint_hasFDerivAt_positive
      p hregime u₀ hu₀ hphys
        (x := z.2 + c * (t₀ + max z.1 0))
    have hmap : ContinuousAt
        (fun a : ℝ × ℝ =>
          (t₀ + max a.1 0, a.2 + c * (t₀ + max a.1 0))) z := by
      fun_prop
    simpa [q, Function.comp_def] using
      hbase.continuousAt.comp
        (f := fun a : ℝ × ℝ =>
          (t₀ + max a.1 0, a.2 + c * (t₀ + max a.1 0))) hmap
  · intro s hs z
    have hphys : 0 ≤ t₀ + s := by linarith
    constructor
    · simpa [q, max_eq_left hs] using
        wholeLineCauchyGlobal_nonnegative p hregime u₀ hu₀ hphys
          (z + c * (t₀ + s))
    · simpa [q, max_eq_left hs] using
        hupper hphys (z + c * (t₀ + s))
  · intro s z hs
    have hphys : 0 < t₀ + s := by linarith
    simpa [q, max_eq_left hs.le] using
      wholeLineCauchyGlobal_pos_of_posAtBot
        p hregime u₀ hu₀ hleft hphys (z + c * (t₀ + s))
  · intro s z hs
    have hphysical : 0 < t₀ + s := by linarith
    have hraw :=
      wholeLineCauchyGlobal_coMovingRestart_hasDerivAt_paperWaveOperator
        p hregime u₀ hu₀ c t₀ hphysical z
    have hev : (fun r : ℝ => q r z) =ᶠ[nhds s]
        fun r => wholeLineCauchyGlobalU p u₀ (t₀ + r)
          (z + c * (t₀ + r)) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      change 0 < r at hr
      simp [q, max_eq_left hr.le]
    have hcongr := hraw.congr_of_eventuallyEq hev
    simpa [q, max_eq_left hs.le] using hcongr
  · intro s hs
    have hphysical : 0 < t₀ + s := by linarith
    simpa [q, max_eq_left hs.le] using
      wholeLineCauchyGlobal_coMovingRestart_contDiff_two
        p hregime u₀ hu₀ c t₀ hphysical
end Chemotaxis.Paper1
end
end


