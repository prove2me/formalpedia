-- Prove2me | solution 1 for QEC.Coding.BDL26ConnectedSyndromeMass.actual_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T09:23:21.093892+00:00
-- url     : https://prove2.me/submissions/9d04c7c7-a49f-49dc-9032-1233eb117b11

import Definitions.hex_71.hex_27.Def_QEC_Locality_Graph_WeightedConnectedSetMass
import Definitions.hex_f3.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_ConnectedSetCounting
import Definitions.hex_25.hex_0a.Def_QEC_Coding_FiniteAlternatingConstruction_LocalSyndromeWeights
import Definitions.hex_1a.hex_e7.Def_QEC_Coding_FiniteAlternatingConstruction_ConnectedSyndromeMass
import Theorems.hex_56.hex_4c.Thm_QEC_Coding_BDL26ConnectedSyndromeMass_envelope_nonneg
import Theorems.hex_e8.hex_4d.Thm_QEC_Coding_BDL26ConnectedSyndromeMass_factor_bounds
import Theorems.hex_5f.hex_7d.Thm_QEC_Coding_BDL26ConnectedSetCounting_graph_degree_bound
import Theorems.hex_45.hex_b5.Thm_QEC_Locality_WeightedConnectedSetMass_occupied_polynomial


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26ConnectedSyndromeMass
open Classical BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26DecodingGraph BDL26GraphQuantitativeBounds
open BDL26RXLocalReplacement BDL26RZLocalReplacement BDL26BoundedValence
open BDL26LocalSyndromeWeights BDL26ReplacementSupport MultiscaleDecoder
open scoped BigOperators Classical
universe u
namespace QEC.Coding.BDL26ConnectedSyndromeMass
theorem _root_.solution (S : OddScale) (depth m : ℕ) (t : ℝ) :
    0≤actualMass S depth m t ∧ actualMass S depth m t≤
      ((BDL26ConnectedSetCounting.levelTwoAnchors S depth).card : ℝ)*
        (alphabet S*(1+envelope S t))^m :=
  QEC.Locality.WeightedConnectedSetMass.occupied_polynomial _ _ (BDL26ConnectedSetCounting.graph_degree_bound S depth)
    _ _ m _ _ (envelope_nonneg S t)
    (fun v => (factor_bounds S v.1.val v.2 t).1)
    (fun v => (factor_bounds S v.1.val v.2 t).2)
end QEC.Coding.BDL26ConnectedSyndromeMass
