-- Prove2me | solution 2 for GroundTheory.PAdicHodge.PhiModule.coe_twistUnit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:05.095479+00:00
-- url     : https://prove2.me/submissions/d687b141-05d7-46bf-87a0-97366482805e

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M]
variable (F : FrobeniusLift K)
theorem solution (c : ℤ) : (twistUnit (K := K) c : Robba K) = Robba.single 0 (dvUnif K ^ (-c)) := by 
  rfl
