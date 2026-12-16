-- Prove2me | Definitions.hex_c2.hex_d5.Def_Chemotaxis_Paper1_WholeLineChiPosCanonicalRestartNatural
-- name    : Chemotaxis_Paper1_WholeLineChiPosCanonicalRestartNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:22:31.665736+00:00
-- url     : https://prove2.me/theorems/c2d582f5-98c8-55f4-a00a-3aae5f8b5280
-- title:
--   Canonical forward restart on the whole line
-- statement:
--   Let $U$ be the canonical global Cauchy solution in the parameter regime admitting the global ceiling. The restart is formed from bounded uniformly continuous initial data $u_0$ that are nonnegative on $\mathbb R$ and uniformly positive on a left half-line. Assume $t_0>0$ and $U(t,x)\le G$ for every $t\ge0$ and $x\in\mathbb R$. The continuous representative on all relative times is defined by
--   $$
--   q(s,x)=U(t_0+\max\{s,0\},x),\qquad s,x\in\mathbb R.
--   $$
--
--   The restart records regularity and range data for the shifted orbit. For every $s\ge0$ and every $x\in\mathbb R$ it agrees exactly with $U(t_0+s,x)$.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosCanonicalRestartNatural.lean, lines 20-163, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
/-- Regularity and range data for the canonical orbit restarted at `t₀`.
The clamp by `max s 0` only supplies a globally continuous representative;
on the forward half-line it is exactly the physical restart. -/
structure WholeLineChiPosCanonicalRestartData
    (p : CMParams) (u₀ : WholeLineBUC) (t₀ G : ℝ) where
  q : ℝ → ℝ → ℝ
  eq_global : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x,
    q s x = wholeLineCauchyGlobalU p u₀ (t₀ + s) x
  continuous : Continuous (fun z : ℝ × ℝ => q z.1 z.2)
  mem_Icc : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x, q s x ∈ Set.Icc (0 : ℝ) G
  positive : ∀ ⦃s x : ℝ⦄, 0 < s → 0 < q s x
  time_operator : ∀ ⦃s x : ℝ⦄, 0 < s →
    HasDerivAt (fun r : ℝ => q r x)
      (paperWaveOperator p 0 (q s) (q s) x) s
  slice_contDiff_two : ∀ ⦃s : ℝ⦄, 0 < s → ContDiff ℝ 2 (q s)
/-- Construct the packaged restart from the canonical global solution. -/
def wholeLineCauchyGlobal_positiveRestartData
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    {t₀ G : ℝ} (ht₀ : 0 < t₀)
    (hupper : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G) :
    WholeLineChiPosCanonicalRestartData p u₀ t₀ G := by
  let q : ℝ → ℝ → ℝ := fun s x =>
    wholeLineCauchyGlobalU p u₀ (t₀ + max s 0) x
  refine
    { q := q
      eq_global := ?_
      continuous := ?_
      mem_Icc := ?_
      positive := ?_
      time_operator := ?_
      slice_contDiff_two := ?_ }
  · intro s hs x
    simp [q, max_eq_left hs]
  · rw [continuous_iff_continuousAt]
    intro z
    have hphys : 0 < t₀ + max z.1 0 := by
      have : 0 ≤ max z.1 0 := le_max_right _ _
      linarith
    have hbase := wholeLineCauchyGlobalU_joint_hasFDerivAt_positive
      p hregime u₀ hu₀ hphys (x := z.2)
    have hmap : ContinuousAt
        (fun a : ℝ × ℝ => (t₀ + max a.1 0, a.2)) z := by
      fun_prop
    simpa [q, Function.comp_def] using
      hbase.continuousAt.comp
        (f := fun a : ℝ × ℝ => (t₀ + max a.1 0, a.2)) hmap
  · intro s hs x
    have hphys : 0 ≤ t₀ + s := by linarith
    constructor
    · simpa [q, max_eq_left hs] using
        wholeLineCauchyGlobal_nonnegative p hregime u₀ hu₀ hphys x
    · simpa [q, max_eq_left hs] using hupper hphys x
  · intro s x hs
    have hphys : 0 < t₀ + s := by linarith
    simpa [q, max_eq_left hs.le] using
      wholeLineCauchyGlobal_pos_of_posAtBot
        p hregime u₀ hu₀ hleft hphys x
  · intro s x hs
    have hphysical : 0 < t₀ + s := by linarith
    have hraw :=
      wholeLineCauchyGlobal_coMovingRestart_hasDerivAt_paperWaveOperator
        p hregime u₀ hu₀ 0 t₀ hphysical x
    have hraw' : HasDerivAt
        (fun r : ℝ => wholeLineCauchyGlobalU p u₀ (t₀ + r) x)
        (paperWaveOperator p 0
          (fun y => wholeLineCauchyGlobalU p u₀ (t₀ + s) y)
          (fun y => wholeLineCauchyGlobalU p u₀ (t₀ + s) y) x) s := by
      simpa using hraw
    have hev : (fun r : ℝ => q r x) =ᶠ[nhds s]
        fun r => wholeLineCauchyGlobalU p u₀ (t₀ + r) x := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      change 0 < r at hr
      simp [q, max_eq_left hr.le]
    have hcongr := hraw'.congr_of_eventuallyEq hev
    simpa [q, max_eq_left hs.le] using hcongr
  · intro s hs
    have hphysical : 0 < t₀ + s := by linarith
    simpa [q, max_eq_left hs.le] using
      wholeLineCauchyGlobal_coMovingRestart_contDiff_two
        p hregime u₀ hu₀ 0 t₀ hphysical
end Chemotaxis.Paper1
end
end


