-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf.presChains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:40.042982+00:00
-- url     : https://prove2.me/submissions/77e67239-59ca-42dd-9ec1-e9670045005d

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b5.hex_2c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChainsSumPf
import Theorems.hex_e0.hex_ac.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_ChainsSumPf_presExtend
import Theorems.hex_86.hex_9f.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_ChainsSumPf_presAFM
import Theorems.hex_fa.hex_03.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_ChainsSumPf_presFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable (R : Type) [CommRing R]
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
theorem _root_.solution (A : Type) : PreservesColimitsOfShape (Discrete A) (chains R) := by
  have := presFree R A
  have : PreservesColimitsOfShape (Discrete A) ((SimplicialObject.whiskering PSh (Shv R)).obj (free R)) := by
    unfold SimplicialObject.whiskering; infer_instance
  have := presAFM (C := Shv R) (Discrete A)
  have := presExtend (C := Shv R) ComplexShape.embeddingDownNat (Discrete A)
  unfold chains chainsN
  infer_instance
end LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
