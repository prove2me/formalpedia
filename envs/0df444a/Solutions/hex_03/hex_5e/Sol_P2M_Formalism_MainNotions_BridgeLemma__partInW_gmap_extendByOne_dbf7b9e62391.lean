-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__partInW_gmap_extendByOne_dbf7b9e62391
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:04:21.357139+00:00
-- url     : https://prove2.me/submissions/5d90c483-5824-41a2-90e4-a68b45f6b555

import Definitions.hex_84.hex_e2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
import Definitions.hex_7b.hex_a6.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_LatLiftIndep
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_16.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
import Theorems.hex_4d.hex_6e.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_gmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (γ : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) (𝓛 : Submodule (𝓞 D.host.E) (SumWLine D)) :
    intersectFirstSummand D (gmap (extendByOne D γ) 𝓛) = gmap γ (intersectFirstSummand D 𝓛) := by
  ext w
  rw [isomAct_mem_gmap]
  unfold intersectFirstSummand
  rw [Submodule.mem_comap, Submodule.mem_comap, isomAct_mem_gmap]
  rfl
end Formalism.MainNotions.BridgeLemma₂
