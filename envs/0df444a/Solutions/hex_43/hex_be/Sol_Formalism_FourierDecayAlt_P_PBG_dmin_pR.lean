-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.dmin_pR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:06:14.394521+00:00
-- url     : https://prove2.me/submissions/ca4ff999-1b7a-420b-a4de-4f5ed7cc3e84

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_af.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothWordsAll
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_da.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDomainMeasurable
import Definitions.hex_f7.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLevelMinors
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JacquetRaisingOperator
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Theorems.hex_e8.hex_2c.Thm_Formalism_FourierDecayAlt_P_PBG_inSS_pR
import Theorems.hex_e1.hex_3e.Thm_Formalism_FourierDecayAlt_P_PBG_sgs_pR
import Theorems.hex_59.hex_9b.Thm_Formalism_FourierDecayAlt_P_BigCellZetaMinors_dmin_sgs
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.ChartIntegralLocal Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (Bs : RealPlaceData k r Wp Wq) {ξ : Mt k r × Mt k r} (hξ : InR Bs ξ) (x : Mat k r) (l : Fin (r + 2)) :
    Dmin k r Bs.z Bs.z' (x * Matrix.of ξ.2 * Matrix.of ξ.1) l = Dmin k r Bs.z Bs.z' x l := by
  rw [← sgs_pR]; exact Formalism.FourierDecayAlt.P.BigCellZetaMinors.dmin_sgs Bs (inSS_pR Bs hξ) x l
end Formalism.FourierDecayAlt.P.PBG
