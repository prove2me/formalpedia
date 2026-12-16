-- Prove2me | Definitions.hex_dc.hex_7c.Def_Chemotaxis_Paper2_IntervalChiNegTruncatedRestartStrictPos
-- name    : Chemotaxis_Paper2_IntervalChiNegTruncatedRestartStrictPos
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:05:42.452617+00:00
-- url     : https://prove2.me/theorems/dc7cc680-b328-5524-aff5-3fe9093dbbee
-- title:
--   Square-root data for a positive-time restart
-- statement:
--   For an interval slice $w$, define its square-root datum on the real line by
--
--   $$
--   f(y)=\sqrt{w\bigl(\min\{1,\max\{0,y\}\}\bigr)}.
--   $$
--
--   It is continuous if $w$ is continuous. If $w$ is also nonnegative everywhere and positive at some point, then $f$ is nonnegative and nonzero and satisfies the initial comparison $f^2\le w$ on $[0,1]$. The auxiliary supremum-norm facts state that for a slice bounded in absolute value one has $|f(x)|\le\|f\|_\infty$ at every point and that $\|f\|_\infty<\varepsilon$ implies $|f(x)|<\varepsilon$ at every point. A uniform absolute bound implies boundedness in absolute value, and the difference of two functions bounded in absolute value is bounded in absolute value. For a trajectory with positive initial data, uniform initial trace, continuous slices, and the stated positive-time nonnegativity, a slice furnishing such a datum exists at some restart time $0<s<t$ for an admissible target time $t$.
--
--   The square-root datum supplies nontrivial initial comparison data for the square of a heat evolution started strictly before the target time.
-- source:
--   Chemotaxis/Paper2/IntervalChiNegTruncatedRestartStrictPos.lean, lines 35-178, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c2.hex_1b.Def_Chemotaxis_Paper2_IntervalBFormSquareHeatSubsolution
import Definitions.hex_8c.hex_16.Def_Chemotaxis_Paper2_IntervalMildPicardThreshold
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology Set MeasureTheory
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint intervalDomainSupNorm)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The square-root seed cut from a positive-time slice. -/
def restartSliceSqrtSeed
    (w : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun y => Real.sqrt (w (unitClip y))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem restartSliceSqrtSeed_continuous
    {w : intervalDomainPoint → ℝ} (hw : Continuous w) :
    Continuous (restartSliceSqrtSeed w) := by
  exact Real.continuous_sqrt.comp (hw.comp unitClip_continuous)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A nonnegative, nonzero positive-time slice supplies a square-heat seed
with initial comparison `f^2 <= w`. -/
theorem restartSliceSqrtSeed_squareHeatSeed
    {w : intervalDomainPoint → ℝ}
    (hw_cont : Continuous w)
    (hw_nonneg : ∀ x : intervalDomainPoint, 0 ≤ w x)
    (hw_pos : ∃ x : intervalDomainPoint, 0 < w x) :
    SquareHeatSeed (intervalDomainLift w) (restartSliceSqrtSeed w) where
  continuousOn := (restartSliceSqrtSeed_continuous hw_cont).continuousOn
  nonneg := by
    intro y _hy
    exact Real.sqrt_nonneg _
  pos_somewhere := by
    rcases hw_pos with ⟨x₀, hx₀_pos⟩
    refine ⟨x₀.1, x₀.2, ?_⟩
    have hclip : w (unitClip x₀.1) = w x₀ := by
      simp [unitClip_of_mem x₀.2]
    exact Real.sqrt_pos.mpr (by
      simpa [restartSliceSqrtSeed, hclip] using hx₀_pos)
  square_le_initial := by
    intro y hy
    have hclip : w (unitClip y) = intervalDomainLift w y := by
      simp [intervalDomainLift, hy, unitClip_of_mem hy]
    have hnonneg : 0 ≤ w (unitClip y) := hw_nonneg _
    calc
      restartSliceSqrtSeed w y ^ 2
          = w (unitClip y) := by
            simp [restartSliceSqrtSeed, Real.sq_sqrt hnonneg]
      _ = intervalDomainLift w y := hclip
      _ ≤ intervalDomainLift w y := le_rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- For bounded data, the concrete interval sup-norm dominates point values. -/
theorem intervalDomain_abs_le_supNorm_of_bddAbove_restart
    {f : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomainPoint => |f x|))) :
    ∀ x : intervalDomainPoint, |f x| ≤ intervalDomain.supNorm f := by
  intro x
  change |f x| ≤ intervalDomainSupNorm f
  unfold intervalDomainSupNorm
  exact le_csSup hbdd ⟨x, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomain_pointwise_abs_lt_of_supNorm_lt_restart
    {f : intervalDomainPoint → ℝ} {ε : ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomainPoint => |f x|)))
    (hsup : intervalDomain.supNorm f < ε) :
    ∀ x : intervalDomainPoint, |f x| < ε := by
  intro x
  exact lt_of_le_of_lt
    (intervalDomain_abs_le_supNorm_of_bddAbove_restart hbdd x) hsup
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- If two slices are bounded in absolute value, so is their difference. -/
theorem bddAbove_abs_sub_of_bddAbove_abs_restart
    {X : Type*} {f g : X → ℝ}
    (hf : BddAbove (Set.range (fun x : X => |f x|)))
    (hg : BddAbove (Set.range (fun x : X => |g x|))) :
    BddAbove (Set.range (fun x : X => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hf_le : |f x| ≤ Mf := hMf ⟨x, rfl⟩
  have hg_le : |g x| ≤ Mg := hMg ⟨x, rfl⟩
  calc
    |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
    _ ≤ Mf + Mg := add_le_add hf_le hg_le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem bddAbove_abs_of_uniform_bound_restart
    {X : Type*} {f : X → ℝ} {R : ℝ}
    (hf : ∀ x : X, |f x| ≤ R) :
    BddAbove (Set.range (fun x : X => |f x|)) := by
  exact ⟨R, by
    rintro _ ⟨x, rfl⟩
    exact hf x⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Initial trace and nonnegativity give a positive square-root seed at some
restart time `s` with `0 < s < t`. -/
theorem exists_restartSliceSqrtSeed_of_initialTrace
    {T R : ℝ} {u₀ : intervalDomainPoint → ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomain u₀)
    (htrace : InitialTrace intervalDomain u₀ u)
    (hcont : HasContinuousSlices T u)
    (hnonneg :
      ∀ s, 0 < s → s ≤ T → ∀ x : intervalDomainPoint, 0 ≤ u s x)
    (hbound :
      ∀ s, 0 < s → s ≤ T → ∀ x : intervalDomainPoint, |u s x| ≤ R)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ∃ s, 0 < s ∧ s < t ∧ s ≤ T ∧
      SquareHeatSeed (intervalDomainLift (u s))
        (restartSliceSqrtSeed (u s)) := by
  let xₘ : intervalDomainPoint :=
    ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
  have hxₘ_inside : xₘ ∈ intervalDomain.inside := by
    change ((1 : ℝ) / 2) ∈ Set.Ioo (0 : ℝ) 1
    constructor <;> norm_num
  have hu₀_pos : 0 < u₀ xₘ := hu₀.pos hxₘ_inside
  have hε : 0 < u₀ xₘ / 2 := by linarith
  obtain ⟨δ, hδ, hsmall⟩ := InitialTrace.eventually_small htrace hε
  let s : ℝ := min (t / 2) (δ / 2)
  have hs_pos : 0 < s := by
    dsimp [s]
    exact lt_min (by linarith) (by linarith)
  have hs_lt_t : s < t := by
    have hle : s ≤ t / 2 := min_le_left _ _
    linarith
  have hs_lt_δ : s < δ := by
    have hle : s ≤ δ / 2 := min_le_right _ _
    linarith
  have hs_le_T : s ≤ T := le_trans (le_of_lt hs_lt_t) htT
  have hsup :
      intervalDomain.supNorm (fun x : intervalDomainPoint => u s x - u₀ x)
        < u₀ xₘ / 2 :=
    hsmall s hs_pos hs_lt_δ
  have hu_bdd :
      BddAbove (Set.range (fun x : intervalDomainPoint => |u s x|)) :=
    bddAbove_abs_of_uniform_bound_restart (hbound s hs_pos hs_le_T)
  have hu₀_bdd :
      BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)) :=
    hu₀.admissible.1
  have hdiff_bdd :
      BddAbove
        (Set.range (fun x : intervalDomainPoint => |u s x - u₀ x|)) :=
    bddAbove_abs_sub_of_bddAbove_abs_restart hu_bdd hu₀_bdd
  have hpoint :
      |u s xₘ - u₀ xₘ| < u₀ xₘ / 2 :=
    intervalDomain_pointwise_abs_lt_of_supNorm_lt_restart hdiff_bdd hsup xₘ
  have hus_pos : 0 < u s xₘ := by
    have hleft := (abs_lt.mp hpoint).1
    linarith
  refine ⟨s, hs_pos, hs_lt_t, hs_le_T, ?_⟩
  exact restartSliceSqrtSeed_squareHeatSeed
    (hcont s hs_pos hs_le_T)
    (hnonneg s hs_pos hs_le_T)
    ⟨xₘ, hus_pos⟩
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


