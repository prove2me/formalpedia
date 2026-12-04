-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.isCompact_openSubgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:17:10.251438+00:00
-- url     : https://prove2.me/submissions/0699c3d7-b37f-40f0-9e51-39554c5b965b

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_4b.hex_72.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_openSubgroupOf
import Theorems.hex_6f.hex_db.Thm_GroundTheory_Automorphic_AdelicGLn_isCompact_integralFiniteGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Subgroup (AdelicGLn.integralFiniteGL K n))
  (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution :
    IsCompact (finOpenSubgroup U hU : Set (AdelicGLn.FiniteAdelicGL K n)) := by
  have : CompactSpace (AdelicGLn.integralFiniteGL K n) :=
    isCompact_iff_compactSpace.1 (AdelicGLn.isCompact_integralFiniteGL K n)
  rw [coe_openSubgroupOf]
  exact (U.isClosed_of_isOpen hU).isCompact.image continuous_subtype_val
end GroundTheory.Automorphic.CuspidalSpectrum
