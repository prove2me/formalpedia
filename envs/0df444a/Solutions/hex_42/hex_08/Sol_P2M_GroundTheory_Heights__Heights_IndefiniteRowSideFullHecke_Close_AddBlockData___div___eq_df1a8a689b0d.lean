-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockData___div___eq_df1a8a689b0d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:23.354493+00:00
-- url     : https://prove2.me/submissions/b91a706b-9fd1-4fe9-b93d-5b875edc7d70

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_c0.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartPowNeZero
import Definitions.hex_87.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartRingDescriptionAltHolds
import Theorems.hex_64.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_chartPow_ne_zero_of_isLive_a1ba777f7e71

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
variable {P : ArithVariety n} (D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
theorem _root_.solution {c : (k : ι) → Fin (n k + 1)} (hc : IsLive P c) (i j : Fin (D.m + 1)) :
    D.ξ c i / D.ξ c j = D.x i / D.x j :=
  mul_div_mul_right _ _ (chartPow_ne_zero_of_isLive hc _)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
