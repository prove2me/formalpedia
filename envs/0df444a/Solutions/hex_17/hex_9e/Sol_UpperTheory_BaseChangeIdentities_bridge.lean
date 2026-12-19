-- Prove2me | solution 1 for UpperTheory.BaseChangeIdentities.bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:32:25.854951+00:00
-- url     : https://prove2.me/submissions/b4af0372-2b35-46f4-885e-1e957cda63c2

import Definitions.hex_c2.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_BaseChangeIsobaricNOf
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivOfIsSubquotient
import Definitions.hex_2c.hex_f5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TwoAtCharZero
import Definitions.hex_97.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_Narrow
import Theorems.hex_21.hex_29.Thm_UpperTheory_BaseChangeIdentities_definiteN_of
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs PositivityTheory.Rg.BcN
open UpperTheory UpperTheory.BaseChangeIdentities
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.BaseChangeIdentities
theorem _root_.solution : BaseChangeIsobaricN → GlobalTheory.Published.BernsteinUnitaryProductIrreducible → DefiniteN :=
  fun h _ => definiteN_of h
end UpperTheory.BaseChangeIdentities
