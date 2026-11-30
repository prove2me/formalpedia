-- Prove2me | solution 1 for OAI.GaussianPropeller.Polar.radial_half_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T10:58:49.678754+00:00
-- url     : https://prove2.me/submissions/9a907dcf-b90b-4877-a35c-1ac896aeb286

-- Generated from openai/math@1581d4c lean/OAI/Probability/GaussianPropeller/Polar.lean:L160-L173
-- (upload_full_project.md Phase 4): solution for node OAI.GaussianPropeller.Polar.radial_half_two. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_e2.hex_23.Def_OAI_Probability_GaussianPropeller_Moments
import Definitions.hex_0a.hex_25.Def_OAI_Probability_GaussianPropeller_Dual
import Definitions.hex_2c.hex_51.Def_OAI_Probability_GaussianPropeller_Deletion
import Definitions.hex_59.hex_fd.Def_OAI_Probability_GaussianPropeller_Translation
import Definitions.hex_0d.hex_f3.Def_OAI_Probability_GaussianPropeller_HeatConvolution
import Definitions.hex_df.hex_70.Def_OAI_Probability_GaussianPropeller_Quantile
import Definitions.hex_3f.hex_99.Def_OAI_Probability_GaussianPropeller_QuantileCalculus
import Definitions.hex_dd.hex_04.Def_OAI_Probability_GaussianPropeller_HeatMaximum
import Definitions.hex_a7.hex_3f.Def_OAI_Probability_GaussianPropeller_SmoothedConcavity
import Definitions.hex_22.hex_d5.Def_OAI_Probability_GaussianPropeller_SoftMinimum
import Definitions.hex_8d.hex_80.Def_OAI_Probability_GaussianPropeller_ConeConcavity
import Definitions.hex_b3.hex_22.Def_OAI_Probability_GaussianPropeller_OneCell
import Definitions.hex_ee.hex_fc.Def_OAI_Probability_GaussianPropeller_Mills
import Definitions.hex_b7.hex_ac.Def_OAI_Probability_GaussianPropeller_Taylor
import Definitions.hex_34.hex_1c.Def_OAI_Probability_GaussianPropeller_ProbabilityBounds
import Definitions.hex_4a.hex_f2.Def_OAI_Probability_GaussianPropeller_Attainment
import Definitions.hex_7e.hex_a1.Def_OAI_Probability_GaussianPropeller_PairIntegral
import Definitions.hex_18.hex_d7.Def_OAI_Probability_GaussianPropeller_ResidualBounds
import Definitions.hex_16.hex_62.Def_OAI_Probability_GaussianPropeller_Polar

-- ---- from OAI.Probability.GaussianPropeller.Polar ----
namespace OAI

universe uι

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

open Metric
namespace GaussianPropeller.Polar
open Translation

variable {ι : Type uι} [Fintype ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "S" => sphere (0 : E) 1
local notation "V" => (volume : Measure E)

end GaussianPropeller.Polar

namespace GaussianPropeller.Polar
open Real
lemma radial_eq (n : ℕ) {b : ℝ} (hb : 0<b) :
    radial n b = b ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) := by
  have hh := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=n) (b:=b)
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hb
  simpa only [Real.rpow_natCast, Real.rpow_two, neg_mul, radial] using hh

lemma radial_half_two : radial 2 (1/2) = sqrt (2*Real.pi)/2 := by
  rw [radial_eq 2 (by norm_num)]
  have hg := Gamma_nat_add_one_add_half 0
  norm_num at hg ⊢
  rw [hg]
  rw [show (-((3:ℝ)/2))=-(1+(1/2:ℝ)) by ring, rpow_neg (by norm_num : (0:ℝ)≤1/2),
    rpow_add (by norm_num : (0:ℝ)<1/2), rpow_one, ← sqrt_eq_rpow]
  have h1 := sq_sqrt (by norm_num : (0:ℝ)≤1/2)
  have h2 := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hp1 := sqrt_pos.mpr (by norm_num : (0:ℝ)<1/2)
  have hp2 := sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have hh : sqrt (1/2:ℝ)*sqrt 2=1 := by rw [← sqrt_mul (by norm_num : (0:ℝ)≤1/2)]; norm_num
  field_simp
  nlinarith only [hh]

variable {ι : Type uι} [Fintype ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "S" => Metric.sphere (0:E) 1

end GaussianPropeller.Polar

end OAI

-- ---- platform node ----
open OAI OAI.GaussianPropeller OAI.GaussianPropeller.Polar
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open Real


theorem solution : type_of% @_root_.OAI.GaussianPropeller.Polar.radial_half_two := @_root_.OAI.GaussianPropeller.Polar.radial_half_two
