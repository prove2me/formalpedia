-- Prove2me | solution 1 for PiNormality.PaperAnalysis.tendsto_analyticRemainder
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:33:14.18943+00:00
-- url     : https://prove2.me/submissions/ae287e9b-fd8a-4d75-bb7c-6e5e6928d04d

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_ba.hex_0c.Def_PiBaseB_ResearchPaperAnalysis
import Theorems.hex_81.hex_56.Thm_OAI_PiExponent_MatrixCounting_tendsto_rowCount_normalized
import Theorems.hex_ae.hex_e6.Thm_OAI_PiExponent_tendsto_natFloor_affine_div
namespace OAI

namespace PiExponent

open scoped BigOperators

namespace InterpolationMatrix

end InterpolationMatrix

namespace MatrixArithmetic

theorem ceil_log_weight_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < (⌈Real.log (q : ℝ)⌉₊ : ℝ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact lt_of_lt_of_le (Real.log_pos hqR) (Nat.le_ceil _)

end MatrixArithmetic

end PiExponent

end OAI


namespace OAI

open Filter Topology
open scoped BigOperators

namespace PiExponent

theorem tendsto_log_div_of_normalized_pow {f : ℝ → ℝ} {d : ℕ} {L : ℝ}
    (hf : Tendsto (fun H : ℝ => f H / H ^ d) atTop (𝓝 L)) (hL : 0 < L) :
    Tendsto (fun H : ℝ => Real.log (f H) / H) atTop (𝓝 0) := by
  have hlog : Tendsto (fun H : ℝ => Real.log (f H / H ^ d)) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hf
  have hslow : Tendsto (fun H : ℝ => Real.log H / H) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := (hlog.div_atTop tendsto_id).add (hslow.const_mul (d : ℝ))
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hf.eventually (eventually_ne_nhds hL.ne')] with H hH hn
  have hfne : f H ≠ 0 := by
    intro hz
    apply hn
    simp [hz]
  rw [Real.log_div hfne (pow_ne_zero _ hH.ne'), Real.log_pow]
  simp only [id_eq]
  ring

theorem tendsto_log_add_div_of_normalized_pow {f : ℝ → ℝ} {d : ℕ} {L : ℝ}
    (hf : Tendsto (fun H : ℝ => f H / H ^ d) atTop (𝓝 L)) (hL : 0 < L) (C : ℝ) :
    Tendsto (fun H : ℝ => (Real.log (f H) + C) / H) atTop (𝓝 0) := by
  have h := (tendsto_log_div_of_normalized_pow hf hL).add
    (tendsto_id.const_div_atTop C)
  simpa only [add_zero, add_div, id_eq] using h

end PiExponent

end OAI


namespace OAI

open scoped BigOperators Topology
open Filter

namespace PiExponent

theorem tendsto_collisionRemainder_of_normalized_pow {M : ℝ → ℕ} {d : ℕ} {L : ℝ}
    (hM : Tendsto (fun H : ℝ => (M H : ℝ) / H ^ d) atTop (𝓝 L)) (hL : 0 < L) :
    Tendsto (fun H => Collision.collisionRemainder (M H) H) atTop (𝓝 0) := by
  convert tendsto_log_add_div_of_normalized_pow hM hL
    (Real.log 2 / 4 - Real.log (1 - Collision.collisionRatio)) using 1
  funext H
  unfold Collision.collisionRemainder
  congr 1
  ring

end PiExponent

end OAI


namespace OAI

open Filter Topology

namespace PiExponent

theorem tendsto_natFloor_mul_add_one_div {a : ℝ} (ha : 0 < a) :
    Tendsto (fun H : ℝ => ((⌊a * H⌋₊ + 1 : ℕ) : ℝ) / H) atTop (𝓝 a) := by
  have h := (tendsto_natFloor_affine_div ha 0).add (tendsto_id.const_div_atTop (1 : ℝ))
  simpa only [add_zero, id_eq, Nat.cast_add, Nat.cast_one, add_div] using h

theorem tendsto_translationTermCount_normalized (m : ℕ) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun H : ℝ => (translationTermCount m v H : ℝ) / H ^ (2 * m + 1))
      atTop (𝓝 (1 / v)) := by
  have h₁ : Tendsto (fun H : ℝ => ((⌊H⌋₊ + 1 : ℕ) : ℝ) / H) atTop (𝓝 1) := by
    simpa only [one_mul] using tendsto_natFloor_mul_add_one_div (show (0 : ℝ) < 1 by norm_num)
  have h₂ : Tendsto (fun H : ℝ => ((⌊H / v⌋₊ + 1 : ℕ) : ℝ) / H)
      atTop (𝓝 (1 / v)) := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using
      tendsto_natFloor_mul_add_one_div (div_pos zero_lt_one hv)
  have h := (h₁.pow (2 * m)).mul h₂
  simp only [one_pow, one_mul] at h
  convert h using 1
  ext H
  simp only [translationTermCount, Nat.cast_mul, Nat.cast_pow, div_pow, div_mul_div_comm,
    pow_succ]

theorem tendsto_log_translationTermCount_div (m : ℕ) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun H : ℝ => Real.log (translationTermCount m v H : ℝ) / H)
      atTop (𝓝 0) :=
  tendsto_log_div_of_normalized_pow (tendsto_translationTermCount_normalized m hv)
    (div_pos zero_lt_one hv)

end PiExponent

end OAI


/-!
# Interpolation, simplex estimates, analytic estimate and parameters in the paper

The analytic proof adapts `OAI.PiExponent.LiteralAnalytic` from the openai/math
repository at commit 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache 2.0).
It applies to each finite tuple of approximations before any geometric or
arithmetic parameter selection.
-/

open scoped BigOperators Topology
open Filter OAI OAI.PiExponent
open PiNormality.RestrictedComparison (collisionConstant)

namespace PiNormality.PaperAnalysis

namespace AnalyticData

variable {nu : ℝ} (d : AnalyticData nu)

end AnalyticData

theorem fixedWeights_pos {nu : ℝ} (d : AnalyticData nu) (i : Fin d.m) :
    0 < fixedWeights d i := by
  change 0 < MatrixArithmetic.logWeights d.q i
  exact MatrixArithmetic.ceil_log_weight_pos (d.q_two_le i)

theorem _root_.PiBaseBProof.PiNormality_PaperAnalysis_tendsto_analyticRemainder {nu : ℝ} (d : AnalyticData nu) :
    Tendsto (analyticRemainder d) atTop (𝓝 0) := by
  have hv : 0 < d.v0 := by exact_mod_cast d.v0_pos
  have ht : 0 < d.theta := by exact_mod_cast d.theta_pos
  have hcount := MatrixCounting.tendsto_rowCount_normalized d.K d.v0 d.theta
    d.q hv ht (d.q_two_le)
  have hlead : 0 < (d.K : ℝ) * (d.theta : ℝ) ^ d.m /
      (((d.m + 1).factorial : ℝ) * (d.v0 : ℝ) *
        ∏ i, MatrixArithmetic.logWeights d.q i) := by
    apply div_pos
    · apply mul_pos
      · exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one d.K_pos
      · exact pow_pos d.theta_pos _
    · apply mul_pos
      · exact mul_pos (by positivity) d.v0_pos
      · exact Finset.prod_pos (fun i _ => fixedWeights_pos d i)
  have hr := tendsto_collisionRemainder_of_normalized_pow
    (M := actualRowCount d) hcount hlead
  have hq := tendsto_log_translationTermCount_div d.m d.v0_pos
  convert! hr.add hq using 1
  norm_num

end PiNormality.PaperAnalysis

theorem solution : type_of% @PiBaseBProof.PiNormality_PaperAnalysis_tendsto_analyticRemainder := @PiBaseBProof.PiNormality_PaperAnalysis_tendsto_analyticRemainder
