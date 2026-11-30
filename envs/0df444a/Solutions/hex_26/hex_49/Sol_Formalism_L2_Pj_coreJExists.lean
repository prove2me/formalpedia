-- Prove2me | solution 1 for Formalism.L2.Pj.coreJExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:43:18.740478+00:00
-- url     : https://prove2.me/submissions/33d6a99f-58c0-4c8f-9a85-9faea50d6417

import Definitions.hex_59.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreExists
import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Theorems.hex_a5.hex_58.Thm_Formalism_L2_Pj_lawsJ_coreJOf
import Theorems.hex_9d.hex_a9.Thm_Formalism_L2_Pj_datHolds
import Theorems.hex_c7.hex_be.Thm_Formalism_L2_Pj_parameter_record_conditions
import Theorems.hex_0e.hex_4c.Thm_Formalism_L2_Pj_parameter_record_pq_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open MeasureTheory
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (hF : OFull D) (hz : OZeta D) (hN1ab : N1ab) (hN1c : N1c)
    (chiW : ℕ → ((parameterOfRecord D hF hz (datHolds D) hN1ab).c.F →+* ℂ) → (AE D)ˣ →* Circle)
    (hRest : LawsJRest hN1c (parameterOfRecord D hF hz (datHolds D) hN1ab) (parameter_record_pq_pos D hF hz (datHolds D) hN1ab) chiW) :
    ∃ T : CoreJ D, LawsJ T :=
  ⟨coreJOf hRest, lawsJ_coreJOf hRest (parameter_record_conditions D hF hz (datHolds D) hN1ab)⟩
end Formalism.L2.Pj
