-- Prove2me | Definitions.hex_35.hex_1f.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_QPeriodic
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_QPeriodic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:38:12.952375+00:00
-- url     : https://prove2.me/theorems/351fb20b-2ddc-5003-a229-3716c5a37597
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_QPeriodic
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_QPeriodic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_QPeriodic of the rnote repository at 10f18208.

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
UNCOMPILED / NOT RUN. Exact Mathlib pin 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
A concrete constancy producer for the theta-addition difference after its poles
are removed. Only a removable singularity at zero is needed; no elliptic-function
or Liouville library is assumed.
-/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology

theorem qperiodic_pow212 (Q : ℂ) (hQ0 : Q ≠ 0) (f : ℂ → ℂ)
    (hp : ∀ z : ℂ, z ≠ 0 → f (Q * z) = f z) (z : ℂ) (hz : z ≠ 0) (n : ℕ) :
    f (Q ^ n * z) = f z := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']
      simpa only [mul_assoc, hp (Q ^ n * z) (mul_ne_zero (pow_ne_zero n hQ0) hz)] using ih

theorem qperiodic_holomorphic_const212 (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (f : ℂ → ℂ) (hd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z)
    (hp : ∀ z : ℂ, z ≠ 0 → f (Q * z) = f z) :
    ∃ c : ℂ, ∀ z : ℂ, z ≠ 0 → f z = c := by
  have hρ : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  let K : Set ℂ := Metric.closedBall 0 1 ∩ {z : ℂ | ‖Q‖ ≤ ‖z‖}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_le continuous_const continuous_norm)
  have hK0 : ∀ z ∈ K, z ≠ 0 := by
    intro z hz hzero
    have h : ‖Q‖ ≤ ‖z‖ := hz.2
    rw [hzero, norm_zero] at h
    exact (not_le_of_gt hρ) h
  have hcont : ContinuousOn (fun z : ℂ => ‖f z‖) K := by
    intro z hz
    exact (hd z (hK0 z hz)).continuousAt.norm.continuousWithinAt
  have hKN : K.Nonempty := by
    refine ⟨1, ?_⟩
    simp only [K, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      norm_one, le_refl, Set.mem_setOf_eq, true_and]
    exact hQ.le
  obtain ⟨zmax, hzmax, hmax⟩ := hK.exists_isMaxOn hKN hcont
  let B : ℝ := ‖f zmax‖
  have hbound (z : ℂ) (hz0 : z ≠ 0) (hz1 : ‖z‖ ≤ 1) : ‖f z‖ ≤ B := by
    obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one
      (norm_pos_iff.mpr hz0) hz1 hρ hQ
    let w : ℂ := z / Q ^ n
    have hw0 : w ≠ 0 := div_ne_zero hz0 (pow_ne_zero n hQ0)
    have hnorm : ‖w‖ = ‖z‖ / ‖Q‖ ^ n := by simp only [w, norm_div, norm_pow]
    have hwK : w ∈ K := by
      constructor
      · rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact (div_le_one (pow_pos hρ n)).mpr hhi
      · change ‖Q‖ ≤ ‖w‖
        rw [hnorm, le_div_iff₀ (pow_pos hρ n)]
        simpa only [pow_succ'] using hlo.le
    have hzw : Q ^ n * w = z := by dsimp [w]; field_simp [hQ0]
    have he := qperiodic_pow212 Q hQ0 f hp w hw0 n
    rw [hzw] at he
    rw [he]
    exact hmax hwK
  have hdiff : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hd z hz
  have hsmall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < 1 := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [hball] with z hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hbounded : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (fun z => ‖f z - f 0‖) := by
    refine ⟨B + ‖f 0‖, ?_⟩
    apply eventually_map.mpr
    filter_upwards [self_mem_nhdsWithin, hsmall] with z hz hz1
    exact norm_sub_le_of_le (hbound z hz hz1.le) le_rfl
  have hlim := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    hdiff hbounded
  refine ⟨limUnder (𝓝[≠] (0 : ℂ)) f, ?_⟩
  intro z hz
  have hseq : Tendsto (fun n : ℕ => Q ^ n * z) atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).mul_const z
    · exact Filter.Eventually.of_forall fun n => mul_ne_zero (pow_ne_zero n hQ0) hz
  have hconst : Tendsto (fun _ : ℕ => f z) atTop (𝓝 (limUnder (𝓝[≠] (0 : ℂ)) f)) := by
    have h2 := hlim.comp hseq
    have hfun : (f ∘ fun n : ℕ => Q ^ n * z) = fun _ : ℕ => f z := by
      funext n; exact qperiodic_pow212 Q hQ0 f hp z hz n
    rwa [hfun] at h2
  exact tendsto_nhds_unique tendsto_const_nhds hconst

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


