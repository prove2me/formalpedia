-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DegreesQ_proof_5524b81254ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:17:07.599885+00:00
-- url     : https://prove2.me/submissions/a7eafef2-536b-48a5-b307-5f99815e5da1

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Theorems.hex_73.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isProjVar_of_mem_minimalPrimes_c1e13f50ad6f
import Theorems.hex_f4.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isLocSmooth_anti_7972bfb953ca
import Theorems.hex_53.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_cast_finsum_mem_d1691776b6f2
import Theorems.hex_5d.hex_40.Thm_P2M_GroundTheory_Heights__Heights_Inter_BCDeg_intersectionNumber_baseChange_ff9a0aaa8a6f
import Theorems.hex_96.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Inter_BCCommon_intersectionNumber_baseChange_d7573acd4eb7
import Theorems.hex_41.hex_98.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_intersectionNumber_baseChange_006254404d6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open BaseChange
namespace GroundTheory.Heights₂.Heights.Inter
namespace DegreesQ
theorem _root_.solution (hDeg : Degrees.Statement) : DegreesQ.Statement := by
  intro K _ _ ι _ P0 e L hP hRes hL
  have hM : (extC P0).minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  unfold zIntQ
  rw [BCDeg.intersectionNumber_baseChange K ι P0 e _ hP, cast_finsum_mem hM]
  exact finsum_mem_congr rfl fun Z hZ => hDeg K ι Z e L (isProjVar_of_mem_minimalPrimes hP hZ)
    (hRes Z hZ) fun j => isLocSmooth_anti hZ.1.2 (hL j)
end DegreesQ
end GroundTheory.Heights₂.Heights.Inter
