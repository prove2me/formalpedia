-- Prove2me | solution 1 for GlobalTheory.DualPairCompare.realAd_reAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:40:23.556915+00:00
-- url     : https://prove2.me/submissions/34e00b24-fe50-45db-bfbc-522b95b336df

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Theorems.hex_b0.hex_c1.Thm_GlobalTheory_DualPairCompare_realAd_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.DualPairCompare
theorem _root_.solution (D : D7) (x : Ainf D.host.F) : GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.realAd D (reAt D x) = pairA D.host.F x 0 := by
  rw [realAd_eq]
  congr 1
  funext v
  exact (InfinitePlace.Completion.isometryEquivRealOfIsReal (isReal D v)).symm_apply_apply (x v)
end GlobalTheory.DualPairCompare
