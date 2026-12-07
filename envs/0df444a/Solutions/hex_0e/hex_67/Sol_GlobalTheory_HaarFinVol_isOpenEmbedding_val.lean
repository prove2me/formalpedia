-- Prove2me | solution 1 for GlobalTheory.HaarFinVol.isOpenEmbedding_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:55:12.80451+00:00
-- url     : https://prove2.me/submissions/39c80ceb-c0cf-49fa-8e44-a991da0fbb03

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeft
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarInfiniteGLLtTopOfInfiniteGLHaarMeasureLtTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.HaarFinVol
open GlobalTheory.FlagMeas
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.HaarFinVol
theorem _root_.solution :
    IsOpenEmbedding (Units.val : GL (Fin j) (Cinf E) → Matrix (Fin j) (Fin j) (Cinf E)) := by
  let _ := Matrix.linftyOpNormedRing (n := Fin j) (α := Cinf E)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin j) (R := ℂ) (α := Cinf E)
  have : CompleteSpace (Matrix (Fin j) (Fin j) (Cinf E)) := FiniteDimensional.complete ℂ _
  exact Units.isOpenEmbedding_val
end GlobalTheory.HaarFinVol
