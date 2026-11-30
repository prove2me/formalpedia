-- Prove2me | solution 1 for QEC.Coding.BDL26KeyedGeometric.key_actual_event_criterion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T09:12:08.64121+00:00
-- url     : https://prove2.me/submissions/5f7100f3-467b-4ff6-bf48-19172f4fbc4f

import Definitions.hex_3a.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_KeyedGeometricProbability
import Definitions.hex_49.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_KeyedGeometricCounts
import Definitions.hex_93.hex_91.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_GoodAssignments
import Definitions.hex_15.hex_a5.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_RandomizedEmbeddingStep
import Definitions.hex_08.hex_f3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_KeyedGeometricAvoidance
import Theorems.hex_06.hex_70.Thm_QEC_Coding_BDL26KeyedGeometric_key_event_degree_le_of_density
import Theorems.hex_aa.hex_56.Thm_QEC_Coding_BDL26KeyedGeometric_key_event_probability_real_decay
import Theorems.hex_d0.hex_a8.Thm_QEC_Coding_BDL26RandomPerturbation_GeometricParameters_probability_ratio
import Theorems.hex_4c.hex_8f.Thm_QEC_Coding_BDL26RandomPerturbation_capCutoff_bounds
import Theorems.hex_22.hex_03.Thm_QEC_Coding_BDL26RandomPerturbation_uniform_lll_criterion
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26KeyedGeometric
open BDL26FiniteTannerSquare BDL26BoundedValence BDL26ReplacementEmbedding
open BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open MeasureTheory ProbabilityTheory
namespace QEC.Coding.BDL26KeyedGeometric
theorem _root_.solution (P : TannerSquarePresentation) (key : Triangle P → ℕ)
    (hk : Function.Injective key) (J : Vertex P → Space)
    {densityLower : ℝ} (p : GeometricParameters densityLower)
    (hJ : IsBoundedDensityLocalMap P J p.t) (hv : BoundedValence P)
    (e : KeyEvent P key hk J (anchorRadius p.m)) :
    (Measure.pi (vertexLaw P ((6*p.m : ℕ)* (p.lambda : ℝ)) (capCutoff p.m))).real
      (localEvent (keySupport P key hk J (anchorRadius p.m))
        (keyBad P key hk J (anchorRadius p.m) p.lambda ((6*p.m+2)*p.lambda)) e) ≤
      lllWeight (dependencyBound p.M)*
        ∏ _j ∈ (supportGraph (keySupport P key hk J (anchorRadius p.m))).neighborFinset e,
          (1-lllWeight (dependencyBound p.M)) := by
  have hc := capCutoff_bounds p.m_two
  have ha : 0 < 6*p.m := by
    have hm := p.m_two
    omega
  have hb := key_event_probability_real_decay P key hk J (anchorRadius p.m) (6*p.m) p.lambda
    ha p.lambda_one e hc.1 hc.2
  apply uniform_lll_criterion (dependencyBound p.M) _
    (key_event_degree_le_of_density P key hk J (anchorRadius p.m) p.M p.t hJ hv p.pool e)
  exact hb.trans p.probability_ratio
end QEC.Coding.BDL26KeyedGeometric
